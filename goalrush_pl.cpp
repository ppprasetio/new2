// Goal Rush | created by mmatcha97
// goalrush_pl.dll -- Premier League "world feed" style event card for Goal Rush (SP Football Life).
// Standalone companion to goalrush_dx.dll: same swap-chain vtable hook approach, GDI+ drawn card,
// shown as a textured quad in Present. It only draws while a card is active, so idle cost is zero.
//
// Exports (all C ABI):
//   int         glpl_init (uint64_t swap_chain, const char* root_dir)   -> 1 ok, 0 failed (see glpl_error)
//   int         glpl_push (kind, home, away, hs, as, detail, duration_ms, home_id, away_id, side)
//   void        glpl_clear(void)
//   const char* glpl_error(void)
//   int         glpl_perf_take(double* max_avg /*[2]*/, int* over)   draw cost since last call (ms, Present hook); resets
//
//   int         glpl_table_push(comp, title, matchday, data, duration_ms)  animated league table
//   void        glpl_table_clear(void)
//   int         glpl_prematch_push(comp, title, matchday, data, duration_ms)  match preview: position / points / form dots / H2H dots
// Config (root_dir\config.ini, optional):  [plfeed] position=top_right|top_left width=450 top=70
//                                          side_margin=16 opacity_percent=100
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <algorithm>
using std::min; using std::max;
#include <objidl.h>
#include <gdiplus.h>
#include <d3d11.h>
#include <dxgi.h>
#include <string>
#include <vector>
#include <cmath>
#include <cstdio>
#include <chrono>
#include <map>
#include <set>

using namespace Gdiplus;

// ---------------------------------------------------------------- state
typedef HRESULT (STDMETHODCALLTYPE *PresentFn)(IDXGISwapChain*, UINT, UINT);
typedef HRESULT (WINAPI *D3DCompileFn)(LPCVOID, SIZE_T, LPCSTR, const void*, void*, LPCSTR, LPCSTR, UINT, UINT, ID3DBlob**, ID3DBlob**);

static PresentFn         g_orig = nullptr;
static IDXGISwapChain*   g_sc = nullptr;
static void**            g_vt = nullptr;
static bool              g_hooked = false;
static ULONG_PTR         g_gdiplusToken = 0;
static bool              g_gdiplusOn = false;
static char              g_err[256] = "";
static std::wstring      g_root;          // ...\content\goalrush\ (wide)
static CRITICAL_SECTION  g_cs;
static bool              g_csInit = false;

struct Cfg { bool right = true; int width = 450; int top = 70; int margin = 16; int opacity = 100; } g_cfg;

static std::wstring g_nextComp;   // set by glpl_set_comp before glpl_push
struct Card {
    std::wstring comp, kind, home, away, main, tag;
    int hs = 0, as = 0, hid = 0, aid = 0, side = -1, dur = 4900;
    ULONGLONG t0 = 0;
    bool active = false, dirty = false;
} g_card;

// D3D resources (created lazily on the render thread)
static ID3D11Device*            g_dev = nullptr;
static ID3D11DeviceContext*     g_ctx = nullptr;
static ID3D11VertexShader*      g_vs = nullptr;
static ID3D11PixelShader*       g_ps = nullptr;
static ID3D11InputLayout*       g_il = nullptr;
static ID3D11Buffer*            g_vb = nullptr;
static ID3D11BlendState*        g_bs = nullptr;
static ID3D11SamplerState*      g_ss = nullptr;
static ID3D11RasterizerState*   g_rs = nullptr;
static ID3D11DepthStencilState* g_ds = nullptr;
static ID3D11Texture2D*         g_texA = nullptr; static ID3D11ShaderResourceView* g_srvA = nullptr;
static ID3D11Texture2D*         g_texB = nullptr; static ID3D11ShaderResourceView* g_srvB = nullptr;
static int  g_texW = 0, g_texH = 0;
static long long g_resRetryAt = 0;   // D3D setup failed: try again after this time

struct Vtx { float x, y, u, v, a; };

template <class T> static void rel(T*& p) { if (p) { p->Release(); p = nullptr; } }
static void seterr(const char* m) { strncpy(g_err, m, sizeof(g_err) - 1); g_err[sizeof(g_err) - 1] = 0; }

static std::wstring widen(const char* s) {
    if (!s || !*s) return L"";
    int n = MultiByteToWideChar(CP_UTF8, 0, s, -1, nullptr, 0);
    if (n <= 1) return L"";
    std::wstring w(n - 1, L'\0');
    MultiByteToWideChar(CP_UTF8, 0, s, -1, &w[0], n);
    return w;
}
static std::wstring upper(std::wstring s) { for (auto& c : s) c = (wchar_t)towupper(c); return s; }

// ---------------------------------------------------------------- card artwork (GDI+)
static const float DW = 446.f, DH = 176.f;          // design canvas (logical px)

static void roundPath(GraphicsPath& p, float x, float y, float w, float h, float tl, float tr, float br, float bl) {
    p.StartFigure();
    p.AddLine(x + tl, y, x + w - tr, y);
    if (tr > 0) p.AddArc(x + w - 2 * tr, y, 2 * tr, 2 * tr, 270, 90);
    p.AddLine(x + w, y + tr, x + w, y + h - br);
    if (br > 0) p.AddArc(x + w - 2 * br, y + h - 2 * br, 2 * br, 2 * br, 0, 90);
    p.AddLine(x + w - br, y + h, x + bl, y + h);
    if (bl > 0) p.AddArc(x, y + h - 2 * bl, 2 * bl, 2 * bl, 90, 90);
    p.AddLine(x, y + h - bl, x, y + tl);
    if (tl > 0) p.AddArc(x, y, 2 * tl, 2 * tl, 180, 90);
    p.CloseFigure();
}

static FontFamily* pickFamily() {
    static FontFamily* ff = nullptr;
    if (ff) return ff;
    const wchar_t* names[] = { L"Bahnschrift", L"Segoe UI", L"Arial" };
    for (auto n : names) {
        FontFamily* f = new FontFamily(n);
        if (f->IsAvailable()) { ff = f; break; }
        delete f;
    }
    if (!ff) ff = new FontFamily(L"Arial");
    return ff;
}

static Image* loadImg(const std::wstring& rel) {
    std::wstring path = g_root + rel;
    Image* im = new Image(path.c_str());
    if (!im || im->GetLastStatus() != Ok) { delete im; return nullptr; }
    return im;
}

// ---- timing helpers (frame pacing)
static long long steadyMs() { using namespace std::chrono; return duration_cast<milliseconds>(steady_clock::now().time_since_epoch()).count(); }
static double steadyMsF() { using namespace std::chrono; return duration_cast<microseconds>(steady_clock::now().time_since_epoch()).count() / 1000.0; }
static long long g_animIntervalMs = 33;   // plfeed.ini anim_fps (default 30; 0 = repaint every frame)
static long long g_lastTPaint = 0;

// ---- crest thumbnails: decoded once and pre-scaled to <=128px, so per-frame DrawImage never downsamples a big PNG.
// The full-size Image is deleted right away (no file handle or full-res bitmap kept alive). nullptr = missing file (cached too).
static std::map<std::wstring, Image*> g_crestCache;
static const int CREST_MAX = 128;
static Image* cachedCrest(const std::wstring& rel) {
    auto it = g_crestCache.find(rel);
    if (it != g_crestCache.end()) return it->second;
    Image* out = nullptr;
    if (Image* im = loadImg(rel)) {
        float w = (float)im->GetWidth(), h = (float)im->GetHeight();
        float sc = std::min(1.f, (float)CREST_MAX / std::max(w, h));
        int nw = std::max(1, (int)(w * sc)), nh = std::max(1, (int)(h * sc));
        Bitmap* th = new Bitmap(nw, nh, PixelFormat32bppPARGB);
        if (th->GetLastStatus() == Ok) {
            { Graphics gg(th); gg.SetInterpolationMode(InterpolationModeHighQualityBicubic); gg.Clear(Color(0, 0, 0, 0)); gg.DrawImage(im, 0, 0, nw, nh); }
            out = th;
        } else delete th;
        delete im;
    }
    g_crestCache[rel] = out;
    return out;
}
static Image* cachedImg(const std::wstring& rel);   // defined further down

static void drawText(Graphics& g, const std::wstring& s, FontFamily* ff, float size, int style, const Color& col,
                     float x, float y, float w, float h, StringAlignment ha, float fitW = 0) {
    if (s.empty()) return;
    StringFormat fmt(StringFormatFlagsNoWrap | StringFormatFlagsNoClip);
    fmt.SetAlignment(ha); fmt.SetLineAlignment(StringAlignmentCenter);
    float sz = size;
    if (fitW > 0) {
        for (int i = 0; i < 12; i++) {
            Font f(ff, sz, style, UnitPixel);
            RectF bound; g.MeasureString(s.c_str(), -1, &f, PointF(0, 0), &fmt, &bound);
            if (bound.Width <= fitW) break;
            sz *= 0.93f;
        }
    }
    Font font(ff, sz, style, UnitPixel);
    SolidBrush br(col);
    g.DrawString(s.c_str(), -1, &font, RectF(x, y, w, h), &fmt, &br);
}

static void drawCrest(Graphics& g, int id, const std::wstring& name, float cx, float cy, float sz, FontFamily* ff) {
    Image* im = nullptr;
    if (id > 0) { wchar_t b[64]; swprintf(b, 64, L"epl_badges\\%d.png", id); im = cachedCrest(b);
        if (!im) { swprintf(b, 64, L"laliga_badge\\%d.png", id); im = cachedCrest(b); } }
    if (im) {
        float w = (float)im->GetWidth(), h = (float)im->GetHeight();
        float sc = std::min(sz / w, sz / h);
        float dw = w * sc, dh = h * sc;
        g.DrawImage(im, cx - dw / 2, cy - dh / 2, dw, dh);   // cached thumbnail: never delete here
    } else {
        SolidBrush b(Color(255, 255, 255, 255)); Pen p(Color(255, 90, 20, 110), 1.5f);
        g.FillEllipse(&b, cx - sz / 2, cy - sz / 2, sz, sz); g.DrawEllipse(&p, cx - sz / 2, cy - sz / 2, sz, sz);
        std::wstring ini = name.empty() ? L"?" : name.substr(0, 1);
        drawText(g, upper(ini), ff, sz * 0.6f, FontStyleBold, Color(255, 74, 13, 102), cx - sz / 2, cy - sz / 2, sz, sz, StringAlignmentCenter);
    }
}

static bool isGoalKind(const std::wstring& k) { return k == L"GOAL" || k == L"LATE WINNER" || k == L"LATE EQUALISER"; }

// flash=true draws the highlighted score box of the scoring side
// Premier League lion with a solid white backing that follows the logo silhouette (edge = 3% of logo height).
// Pre-rendered once per size into a cached bitmap, so it costs one DrawImage per frame.
static std::map<std::pair<Image*, long long>, Bitmap*> g_haloCache;
static void drawLionHalo(Graphics& g, Image* lion, float x, float y, float w, float h) {
    if (!lion) return;
    const float R = std::max(0.75f, h * 0.03f);
    const float pad = std::ceil(R) + 1.f;
    const int S = 4;
    long long key = ((long long)(w * S + 0.5f) << 32) | (long long)(h * S + 0.5f);
    auto it = g_haloCache.find(std::make_pair(lion, key));
    Bitmap* bm = nullptr;
    if (it != g_haloCache.end()) bm = it->second;
    else {
        int bw = (int)std::ceil((w + 2 * pad) * S), bh = (int)std::ceil((h + 2 * pad) * S);
        bm = new Bitmap(bw, bh, PixelFormat32bppPARGB);
        if (bm->GetLastStatus() != Ok) { delete bm; bm = nullptr; }
        else {
            Graphics gg(bm);
            gg.SetSmoothingMode(SmoothingModeAntiAlias);
            gg.SetInterpolationMode(InterpolationModeHighQualityBicubic);
            gg.Clear(Color(0, 0, 0, 0));
            gg.ScaleTransform((REAL)S, (REAL)S);
            ColorMatrix cm = { 0, 0, 0, 0, 0,
                               0, 0, 0, 0, 0,
                               0, 0, 0, 0, 0,
                               0, 0, 0, 1, 0,
                               1, 1, 1, 0, 1 };   // keep alpha, force RGB to white = silhouette
            ImageAttributes ia; ia.SetColorMatrix(&cm, ColorMatrixFlagsDefault, ColorAdjustTypeBitmap);
            const float iw = (float)lion->GetWidth(), ih = (float)lion->GetHeight();
            const float rings[3] = { R, R * 0.66f, R * 0.33f };
            for (int r = 0; r < 3; r++)
                for (int q = 0; q < 24; q++) {
                    float ang = (float)q * 6.2831853f / 24.f;
                    gg.DrawImage(lion, RectF(pad + rings[r] * std::cos(ang), pad + rings[r] * std::sin(ang), w, h), 0.f, 0.f, iw, ih, UnitPixel, &ia);
                }
            gg.DrawImage(lion, RectF(pad, pad, w, h), 0.f, 0.f, iw, ih, UnitPixel, &ia);
            gg.DrawImage(lion, RectF(pad, pad, w, h), 0.f, 0.f, iw, ih, UnitPixel);
        }
        g_haloCache[std::make_pair(lion, key)] = bm;
    }
    if (bm) g.DrawImage(bm, RectF(x - pad, y - pad, w + 2 * pad, h + 2 * pad), 0.f, 0.f, (REAL)bm->GetWidth(), (REAL)bm->GetHeight(), UnitPixel);
    else g.DrawImage(lion, x, y, w, h);
}

static void paintCard(Graphics& g, const Card& c, bool flash) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();

    const float rx0 = 38, rx1 = 418, hx0 = 38, hx1 = 418;   // header now flush with the card body
    const float hy0 = 0, hy1 = 30, r1y = 30, r2y = 78, r3y = 126, r3h = 40, rh = 48;

    // league theme, same palettes as each league table (0 = Premier League)
    int lg = 0;
    { std::wstring u = c.comp; for (auto& ch : u) ch = (wchar_t)towupper(ch);
      if (u == L"LA LIGA" || u == L"LALIGA") lg = 1; else if (u == L"SERIE A") lg = 2; else if (u == L"BUNDESLIGA") lg = 3; else if (u == L"LIGUE 1") lg = 4; }
    Color rowBg(255, 255, 255, 255), rowFg(255, 58, 8, 92), hiBg(255, 58, 8, 92), hiFg(255, 255, 255, 255);
    Color detBg(255, 241, 238, 245), detFg(255, 58, 8, 92), stripe(0, 0, 0, 0), boxBg(255, 232, 68, 122);
    if (lg == 1) { rowBg = Color(255, 242, 242, 244); rowFg = Color(255, 20, 20, 28); hiBg = Color(255, 18, 34, 98); detBg = Color(255, 228, 228, 232); detFg = rowFg; stripe = boxBg = Color(255, 240, 88, 70); }
    if (lg == 2) { rowFg = Color(255, 2, 10, 67); hiBg = Color(255, 33, 56, 254); detFg = rowFg; stripe = Color(255, 84, 198, 218); boxBg = Color(255, 1, 34, 93); }
    if (lg == 3) { rowBg = Color(255, 45, 43, 46); rowFg = Color(255, 255, 255, 255); hiBg = Color(255, 73, 43, 50); detBg = Color(255, 39, 39, 39); detFg = rowFg; stripe = boxBg = Color(255, 199, 7, 24); }
    if (lg == 4) { rowBg = Color(255, 22, 22, 22); rowFg = Color(255, 255, 255, 255); hiBg = Color(255, 86, 21, 84); detBg = Color(255, 38, 38, 38); detFg = rowFg; stripe = Color(255, 255, 127, 222); boxBg = Color(255, 0, 91, 245); }

    // soft shadow
    for (int i = 0; i < 4; i++) {
        GraphicsPath sp; roundPath(sp, rx0 + 2 - i, 8 + i, rx1 - rx0 + i * 2, 160 - 2 + i, 6, 6, 12, 12);
        SolidBrush sb(Color(14, 0, 0, 0)); g.FillPath(&sb, &sp);
    }

    // header gradient by kind
    Color c1(255, 242, 108, 34), c2(255, 232, 68, 122), c3(255, 150, 70, 200);
    std::wstring label = c.kind;
    if (lg == 1) { c1 = c2 = c3 = Color(255, 18, 34, 98); }
    if (lg == 2) { c1 = Color(255, 1, 34, 93); c2 = Color(255, 14, 44, 160); c3 = Color(255, 33, 56, 254); }
    if (lg == 3) { c1 = c2 = c3 = Color(255, 47, 47, 47); }
    if (lg == 4) { c1 = c2 = c3 = Color(255, 8, 95, 255); }
    if (c.kind == L"RED CARD")             { c1 = Color(255, 214, 24, 40);  c2 = Color(255, 176, 14, 34);  c3 = Color(255, 120, 8, 28); }
    else if (c.kind == L"PENALTY MISSED")  { c1 = Color(255, 70, 70, 80);   c2 = Color(255, 52, 40, 70);   c3 = Color(255, 40, 20, 60); }
    else if (c.kind == L"VAR DECISION")    { c1 = Color(255, 36, 110, 240); c2 = Color(255, 90, 70, 220);  c3 = Color(255, 120, 50, 200); label = L"VAR"; }
    else if (c.kind == L"INJURY UPDATE")   { c1 = Color(255, 120, 120, 130); c2 = Color(255, 90, 80, 110); c3 = Color(255, 70, 40, 100); label = L"INJURY"; }
    else if (c.kind == L"UPDATE")          { label = L"UPDATE"; }
    {
        GraphicsPath hp; roundPath(hp, hx0, hy0, hx1 - hx0, hy1 + 6, 10, 10, 0, 0);
        LinearGradientBrush lg(PointF(hx0, 0), PointF(hx1, 0), c1, c3);
        Color cols[3] = { c1, c2, c3 }; REAL pos[3] = { 0.f, 0.55f, 1.f };
        lg.SetInterpolationColors(cols, pos, 3);
        g.FillPath(&lg, &hp);
    }
    if (stripe.GetA()) { SolidBrush st(stripe); g.FillRectangle(&st, hx0, hy1 - 3.f, hx1 - hx0, 3.f); }
    drawText(g, label, ff, 24, FontStyleBold, Color(255, 255, 255, 255), hx0 + 18, hy0, 220, hy1, StringAlignmentNear);
    // LIVE
    { SolidBrush dot(Color(255, 255, 255, 255)); g.FillEllipse(&dot, hx1 - 70.f, 11.f, 7.f, 7.f); }
    drawText(g, L"LIVE", ff, 15, FontStyleBold, Color(255, 255, 255, 255), hx1 - 60, hy0, 50, hy1, StringAlignmentNear);

    // rows
    const bool homeHi = (c.side == 0), awayHi = (c.side == 1);
    struct Row { float y; bool hi; const std::wstring* name; int id; int score; } rows[2] = {
        { r1y, homeHi, &c.home, c.hid, c.hs }, { r2y, awayHi, &c.away, c.aid, c.as } };
    for (int i = 0; i < 2; i++) {
        const Row& r = rows[i];
        Color bg = r.hi ? hiBg : rowBg;
        Color fg = r.hi ? hiFg : rowFg;
        SolidBrush bb(bg); g.FillRectangle(&bb, rx0, r.y, rx1 - rx0, rh);
        drawCrest(g, r.id, *r.name, rx0 + 28, r.y + rh / 2, 30, ff);
        drawText(g, upper(*r.name), ff, 25, FontStyleBold, fg, rx0 + 54, r.y, 250, rh, StringAlignmentNear, 235);
        // score (box highlighted on the scoring side while flashing)
        bool boxOn = flash && r.hi && isGoalKind(c.kind);
        if (boxOn) {
            GraphicsPath bp; roundPath(bp, rx1 - 62, r.y + 7, 40, rh - 14, 6, 6, 6, 6);
            SolidBrush pk(boxBg); g.FillPath(&pk, &bp);
        }
        wchar_t sc[16]; swprintf(sc, 16, L"%d", r.score);
        drawText(g, sc, ff, 30, FontStyleBold, fg, rx1 - 62, r.y, 40, rh, StringAlignmentCenter);
    }

    // detail row
    {
        GraphicsPath dp; roundPath(dp, rx0, r3y, rx1 - rx0, r3h, 0, 0, 10, 10);
        SolidBrush db(detBg); g.FillPath(&db, &dp);
        // ball glyph
        Pen bp(detFg, 1.6f); g.DrawEllipse(&bp, rx0 + 22.f, r3y + r3h / 2 - 5.f, 10.f, 10.f);
        SolidBrush bd(detFg); g.FillEllipse(&bd, rx0 + 25.5f, r3y + r3h / 2 - 1.5f, 3.f, 3.f);
        std::wstring m = upper(c.main);
        drawText(g, m, ff, 23, FontStyleBold, detFg, rx0 + 42, r3y, 250, r3h, StringAlignmentNear, 240);
        if (!c.tag.empty()) {
            std::wstring t = upper(c.tag);
            Font tf(ff, 15, FontStyleBold, UnitPixel); StringFormat sf; RectF bd2;
            g.MeasureString(t.c_str(), -1, &tf, PointF(0, 0), &sf, &bd2);
            float tw = bd2.Width + 14, tx = rx1 - 16 - tw;
            GraphicsPath tp; roundPath(tp, tx, r3y + 9, tw, r3h - 18, 4, 4, 4, 4);
            SolidBrush tb(lg ? hiBg : Color(255, 58, 8, 92)); g.FillPath(&tb, &tp);
            drawText(g, t, ff, 15, FontStyleBold, Color(255, 255, 255, 255), tx, r3y + 9, tw, r3h - 18, StringAlignmentCenter);
        }
    }

    // league logo on the left (Premier League lion by default)
    const wchar_t* logo = lg == 1 ? L"logos\\la_liga.png" : lg == 2 ? L"logos\\serie_a.png" : lg == 3 ? L"logos\\bundesliga.png" : lg == 4 ? L"logos\\ligue_1.png" : L"epl_badges\\premier_league_lion.png";
    Image* lion = cachedImg(logo);   // cached: used to be a disk read + PNG decode per paint
    if (lion) {
        float w = (float)lion->GetWidth(), h = (float)lion->GetHeight();
        float sc = std::min(70.f / w, 84.f / h);
        drawLionHalo(g, lion, 3.f, 36.f, w * sc, h * sc);
    }
}

static bool buildTexture(ID3D11Device* dev, const Card& c, bool flash, int pw, int ph, float ps,
                         ID3D11Texture2D*& tex, ID3D11ShaderResourceView*& srv) {
    rel(srv); rel(tex);
    Bitmap bmp(pw, ph, PixelFormat32bppPARGB);
    { Graphics g(&bmp); g.ScaleTransform(ps, ps); paintCard(g, c, flash); }
    BitmapData bd; Rect rc(0, 0, pw, ph);
    if (bmp.LockBits(&rc, ImageLockModeRead, PixelFormat32bppPARGB, &bd) != Ok) return false;
    D3D11_TEXTURE2D_DESC td = {}; td.Width = pw; td.Height = ph; td.MipLevels = 1; td.ArraySize = 1;
    td.Format = DXGI_FORMAT_B8G8R8A8_UNORM; td.SampleDesc.Count = 1; td.Usage = D3D11_USAGE_DEFAULT;
    td.BindFlags = D3D11_BIND_SHADER_RESOURCE;
    HRESULT hr;
    if (bd.Stride > 0) {   // normal top-down bitmap: upload straight from GDI+ memory, no staging copy
        D3D11_SUBRESOURCE_DATA sd = { bd.Scan0, (UINT)bd.Stride, 0 };
        hr = dev->CreateTexture2D(&td, &sd, &tex);
        bmp.UnlockBits(&bd);
    } else {
        std::vector<unsigned char> buf((size_t)pw * ph * 4);
        for (int y = 0; y < ph; y++) memcpy(&buf[(size_t)y * pw * 4], (unsigned char*)bd.Scan0 + (ptrdiff_t)y * bd.Stride, (size_t)pw * 4);
        bmp.UnlockBits(&bd);
        D3D11_SUBRESOURCE_DATA sd = { buf.data(), (UINT)pw * 4, 0 };
        hr = dev->CreateTexture2D(&td, &sd, &tex);
    }
    if (FAILED(hr)) return false;
    if (FAILED(dev->CreateShaderResourceView(tex, nullptr, &srv))) { rel(tex); return false; }
    return true;
}

// ---------------------------------------------------------------- D3D plumbing
static const char* VS_SRC =
    "struct VI{float2 p:POSITION;float2 uv:TEXCOORD0;float a:TEXCOORD1;};"
    "struct VO{float4 p:SV_POSITION;float2 uv:TEXCOORD0;float a:TEXCOORD1;};"
    "VO main(VI i){VO o;o.p=float4(i.p,0,1);o.uv=i.uv;o.a=i.a;return o;}";
static const char* PS_SRC =
    "Texture2D t:register(t0);SamplerState s:register(s0);"
    "float4 main(float4 p:SV_POSITION,float2 uv:TEXCOORD0,float a:TEXCOORD1):SV_TARGET{return t.Sample(s,uv)*a;}";

static ID3D11Texture2D* g_texT = nullptr; static ID3D11ShaderResourceView* g_srvT = nullptr;
static int g_tW = 0, g_tH = 0;
static void releaseDevRes() {
    rel(g_srvT); rel(g_texT); g_tW = g_tH = 0;
    rel(g_srvA); rel(g_texA); rel(g_srvB); rel(g_texB);
    rel(g_vs); rel(g_ps); rel(g_il); rel(g_vb); rel(g_bs); rel(g_ss); rel(g_rs); rel(g_ds);
    rel(g_ctx); rel(g_dev);
    g_texW = g_texH = 0;
}

static bool createDevRes(IDXGISwapChain* sc) {
    ID3D11Device* dev = nullptr;
    if (FAILED(sc->GetDevice(__uuidof(ID3D11Device), (void**)&dev)) || !dev) { seterr("swap chain has no D3D11 device"); return false; }
    HMODULE m = LoadLibraryA("D3DCompiler_47.dll");
    D3DCompileFn comp = m ? (D3DCompileFn)GetProcAddress(m, "D3DCompile") : nullptr;
    if (!comp) { rel(dev); seterr("D3DCompiler_47.dll not found"); return false; }
    ID3DBlob *vsb = nullptr, *psb = nullptr, *eb = nullptr;
    if (FAILED(comp(VS_SRC, strlen(VS_SRC), "vs", nullptr, nullptr, "main", "vs_4_0", 0, 0, &vsb, &eb))) { rel(dev); seterr("vs compile failed"); return false; }
    rel(eb);
    if (FAILED(comp(PS_SRC, strlen(PS_SRC), "ps", nullptr, nullptr, "main", "ps_4_0", 0, 0, &psb, &eb))) { vsb->Release(); rel(dev); seterr("ps compile failed"); return false; }
    rel(eb);
    bool ok = true;
    ok = ok && SUCCEEDED(dev->CreateVertexShader(vsb->GetBufferPointer(), vsb->GetBufferSize(), nullptr, &g_vs));
    ok = ok && SUCCEEDED(dev->CreatePixelShader(psb->GetBufferPointer(), psb->GetBufferSize(), nullptr, &g_ps));
    D3D11_INPUT_ELEMENT_DESC il[] = {
        { "POSITION", 0, DXGI_FORMAT_R32G32_FLOAT, 0, 0,  D3D11_INPUT_PER_VERTEX_DATA, 0 },
        { "TEXCOORD", 0, DXGI_FORMAT_R32G32_FLOAT, 0, 8,  D3D11_INPUT_PER_VERTEX_DATA, 0 },
        { "TEXCOORD", 1, DXGI_FORMAT_R32_FLOAT,    0, 16, D3D11_INPUT_PER_VERTEX_DATA, 0 } };
    ok = ok && SUCCEEDED(dev->CreateInputLayout(il, 3, vsb->GetBufferPointer(), vsb->GetBufferSize(), &g_il));
    vsb->Release(); psb->Release();
    D3D11_BUFFER_DESC bd = {}; bd.ByteWidth = sizeof(Vtx) * 6; bd.Usage = D3D11_USAGE_DYNAMIC;
    bd.BindFlags = D3D11_BIND_VERTEX_BUFFER; bd.CPUAccessFlags = D3D11_CPU_ACCESS_WRITE;
    ok = ok && SUCCEEDED(dev->CreateBuffer(&bd, nullptr, &g_vb));
    D3D11_BLEND_DESC bl = {}; bl.RenderTarget[0].BlendEnable = TRUE;
    bl.RenderTarget[0].SrcBlend = D3D11_BLEND_ONE; bl.RenderTarget[0].DestBlend = D3D11_BLEND_INV_SRC_ALPHA;
    bl.RenderTarget[0].BlendOp = D3D11_BLEND_OP_ADD; bl.RenderTarget[0].SrcBlendAlpha = D3D11_BLEND_ONE;
    bl.RenderTarget[0].DestBlendAlpha = D3D11_BLEND_INV_SRC_ALPHA; bl.RenderTarget[0].BlendOpAlpha = D3D11_BLEND_OP_ADD;
    bl.RenderTarget[0].RenderTargetWriteMask = D3D11_COLOR_WRITE_ENABLE_ALL;
    ok = ok && SUCCEEDED(dev->CreateBlendState(&bl, &g_bs));
    D3D11_SAMPLER_DESC sm = {}; sm.Filter = D3D11_FILTER_MIN_MAG_MIP_LINEAR;
    sm.AddressU = sm.AddressV = sm.AddressW = D3D11_TEXTURE_ADDRESS_CLAMP; sm.MaxLOD = D3D11_FLOAT32_MAX;
    sm.ComparisonFunc = D3D11_COMPARISON_NEVER;
    ok = ok && SUCCEEDED(dev->CreateSamplerState(&sm, &g_ss));
    D3D11_RASTERIZER_DESC rd = {}; rd.FillMode = D3D11_FILL_SOLID; rd.CullMode = D3D11_CULL_NONE; rd.DepthClipEnable = TRUE;
    ok = ok && SUCCEEDED(dev->CreateRasterizerState(&rd, &g_rs));
    D3D11_DEPTH_STENCIL_DESC dd = {}; dd.DepthEnable = FALSE; dd.StencilEnable = FALSE;
    ok = ok && SUCCEEDED(dev->CreateDepthStencilState(&dd, &g_ds));
    if (!ok) { rel(dev); releaseDevRes(); seterr("D3D resource creation failed"); return false; }
    g_dev = dev; dev->GetImmediateContext(&g_ctx);
    return g_ctx != nullptr;
}

static bool tryCreateDev(IDXGISwapChain* sc) {
    const long long now = steadyMs();
    if (now < g_resRetryAt) return false;
    if (createDevRes(sc)) return true;
    g_resRetryAt = now + 5000;
    return false;
}

static void drawCard(IDXGISwapChain* sc) {
    // snapshot of the card under lock
    Card c; bool dirty;
    EnterCriticalSection(&g_cs);
    if (!g_card.active) { LeaveCriticalSection(&g_cs); return; }
    c = g_card; dirty = g_card.dirty;
    LeaveCriticalSection(&g_cs);

    double t = (double)(GetTickCount64() - c.t0);
    if (t >= c.dur) { EnterCriticalSection(&g_cs); g_card.active = false; LeaveCriticalSection(&g_cs); return; }

    // device (re)creation
    if (g_dev) { ID3D11Device* d = nullptr; sc->GetDevice(__uuidof(ID3D11Device), (void**)&d); if (d != g_dev) releaseDevRes(); rel(d); }
    if (!g_dev && !tryCreateDev(sc)) return;

    ID3D11Texture2D* bb = nullptr;
    if (FAILED(sc->GetBuffer(0, __uuidof(ID3D11Texture2D), (void**)&bb)) || !bb) return;
    D3D11_TEXTURE2D_DESC bdsc; bb->GetDesc(&bdsc);
    float W = (float)bdsc.Width, H = (float)bdsc.Height;
    float ps = (g_cfg.width / DW) * (H / 1080.f);
    int pw = (int)std::ceil(DW * ps), ph = (int)std::ceil(DH * ps);
    if (pw < 16 || ph < 16) { bb->Release(); return; }

    static bool needB = false;   // flash frame is baked on the NEXT frame: spreads the cost of a goal card over two frames
    if (dirty || pw != g_texW || ph != g_texH || !g_srvA) {
        rel(g_srvB); rel(g_texB);   // never show the previous card's flash frame
        bool okA = buildTexture(g_dev, c, false, pw, ph, ps, g_texA, g_srvA);
        if (!okA) { bb->Release(); seterr("card texture build failed"); EnterCriticalSection(&g_cs); g_card.active = false; LeaveCriticalSection(&g_cs); return; }
        g_texW = pw; g_texH = ph; needB = true;
        EnterCriticalSection(&g_cs); if (g_card.t0 == c.t0) g_card.dirty = false; LeaveCriticalSection(&g_cs);
    } else if (needB) {
        needB = false;
        if (!buildTexture(g_dev, c, true, pw, ph, ps, g_texB, g_srvB)) { rel(g_srvB); rel(g_texB); }   // no flash, card still shows
    }

    ID3D11RenderTargetView* rtv = nullptr;
    if (FAILED(g_dev->CreateRenderTargetView(bb, nullptr, &rtv)) || !rtv) { bb->Release(); return; }
    bb->Release();

    // animation: slide down + fade in, hold, slide up + fade out
    const double T_IN = 380, T_OUT = 380;
    float a = (float)(g_cfg.opacity / 100.0), off = 0.f;
    if (t < T_IN)               { double k = t / T_IN; k = 1 - (1 - k) * (1 - k); off = (float)((k - 1) * (ph * 0.6)); a *= (float)k; }
    else if (t > c.dur - T_OUT) { double k = (c.dur - t) / T_OUT; k = std::max(0.0, k); off = (float)((k - 1) * (ph * 0.6)); a *= (float)k; }
    bool flash = false;
    if (isGoalKind(c.kind) && t > T_IN) { int ph2 = (int)((t - T_IN) / 390.0); flash = (ph2 < 6) && (ph2 % 2 == 0); }
    ID3D11ShaderResourceView* srv = (flash && g_srvB) ? g_srvB : g_srvA;

    float s = H / 1080.f;
    float x = g_cfg.right ? (W - g_cfg.margin * s - pw) : (g_cfg.margin * s);
    float y = g_cfg.top * s + off;
    float x0 = x / W * 2 - 1, x1 = (x + pw) / W * 2 - 1, y0 = 1 - y / H * 2, y1 = 1 - (y + ph) / H * 2;
    Vtx v[6] = { { x0, y0, 0, 0, a }, { x1, y0, 1, 0, a }, { x0, y1, 0, 1, a },
                 { x1, y0, 1, 0, a }, { x1, y1, 1, 1, a }, { x0, y1, 0, 1, a } };
    D3D11_MAPPED_SUBRESOURCE ms;
    if (FAILED(g_ctx->Map(g_vb, 0, D3D11_MAP_WRITE_DISCARD, 0, &ms))) { rel(rtv); return; }
    memcpy(ms.pData, v, sizeof(v)); g_ctx->Unmap(g_vb, 0);

    // ---- save the game's pipeline state
    ID3D11RenderTargetView* oRtv[1] = { nullptr }; ID3D11DepthStencilView* oDsv = nullptr;
    g_ctx->OMGetRenderTargets(1, oRtv, &oDsv);
    UINT nvp = 1; D3D11_VIEWPORT oVp; g_ctx->RSGetViewports(&nvp, &oVp);
    ID3D11RasterizerState* oRs = nullptr; g_ctx->RSGetState(&oRs);
    ID3D11BlendState* oBs = nullptr; FLOAT oBf[4]; UINT oSm; g_ctx->OMGetBlendState(&oBs, oBf, &oSm);
    ID3D11DepthStencilState* oDs = nullptr; UINT oSr; g_ctx->OMGetDepthStencilState(&oDs, &oSr);
    ID3D11InputLayout* oIl = nullptr; g_ctx->IAGetInputLayout(&oIl);
    D3D11_PRIMITIVE_TOPOLOGY oTop; g_ctx->IAGetPrimitiveTopology(&oTop);
    ID3D11Buffer* oVb = nullptr; UINT oStr = 0, oOff = 0; g_ctx->IAGetVertexBuffers(0, 1, &oVb, &oStr, &oOff);
    ID3D11VertexShader* oVs = nullptr; g_ctx->VSGetShader(&oVs, nullptr, nullptr);
    ID3D11PixelShader* oPs = nullptr; g_ctx->PSGetShader(&oPs, nullptr, nullptr);
    ID3D11GeometryShader* oGs = nullptr; g_ctx->GSGetShader(&oGs, nullptr, nullptr);
    ID3D11HullShader* oHs = nullptr; g_ctx->HSGetShader(&oHs, nullptr, nullptr);
    ID3D11DomainShader* oDom = nullptr; g_ctx->DSGetShader(&oDom, nullptr, nullptr);
    ID3D11ShaderResourceView* oSrv = nullptr; g_ctx->PSGetShaderResources(0, 1, &oSrv);
    ID3D11SamplerState* oSs = nullptr; g_ctx->PSGetSamplers(0, 1, &oSs);

    // ---- draw
    ID3D11RenderTargetView* rts[1] = { rtv };
    g_ctx->OMSetRenderTargets(1, rts, nullptr);
    D3D11_VIEWPORT vp = { 0, 0, W, H, 0, 1 }; g_ctx->RSSetViewports(1, &vp);
    g_ctx->RSSetState(g_rs);
    FLOAT bf[4] = { 0, 0, 0, 0 }; g_ctx->OMSetBlendState(g_bs, bf, 0xffffffff);
    g_ctx->OMSetDepthStencilState(g_ds, 0);
    g_ctx->IASetInputLayout(g_il);
    g_ctx->IASetPrimitiveTopology(D3D11_PRIMITIVE_TOPOLOGY_TRIANGLELIST);
    UINT stride = sizeof(Vtx), zero = 0; g_ctx->IASetVertexBuffers(0, 1, &g_vb, &stride, &zero);
    g_ctx->VSSetShader(g_vs, nullptr, 0); g_ctx->PSSetShader(g_ps, nullptr, 0);
    g_ctx->GSSetShader(nullptr, nullptr, 0); g_ctx->HSSetShader(nullptr, nullptr, 0); g_ctx->DSSetShader(nullptr, nullptr, 0);
    g_ctx->PSSetShaderResources(0, 1, &srv); g_ctx->PSSetSamplers(0, 1, &g_ss);
    g_ctx->Draw(6, 0);

    // ---- restore
    g_ctx->PSSetSamplers(0, 1, &oSs); g_ctx->PSSetShaderResources(0, 1, &oSrv);
    g_ctx->DSSetShader(oDom, nullptr, 0); g_ctx->HSSetShader(oHs, nullptr, 0); g_ctx->GSSetShader(oGs, nullptr, 0);
    g_ctx->PSSetShader(oPs, nullptr, 0); g_ctx->VSSetShader(oVs, nullptr, 0);
    g_ctx->IASetVertexBuffers(0, 1, &oVb, &oStr, &oOff);
    g_ctx->IASetPrimitiveTopology(oTop); g_ctx->IASetInputLayout(oIl);
    g_ctx->OMSetDepthStencilState(oDs, oSr); g_ctx->OMSetBlendState(oBs, oBf, oSm);
    g_ctx->RSSetState(oRs); g_ctx->RSSetViewports(nvp, &oVp);
    g_ctx->OMSetRenderTargets(1, oRtv, oDsv);
    rel(oSs); rel(oSrv); rel(oDom); rel(oHs); rel(oGs); rel(oPs); rel(oVs); rel(oVb); rel(oIl);
    rel(oDs); rel(oBs); rel(oRs); rel(oRtv[0]); rel(oDsv); rel(rtv);
}


// ================================================================ ANIMATED LEAGUE TABLE
// glpl_table_push(comp, title, matchday, data, duration_ms)
//   data = lines "id|pos|name|p|gd|pts|move|gf|hl|score" separated by '\n'
// When a table is pushed again (after a goal), rows start at their PREVIOUS position, then slide to the new
// one (ease in/out); rows whose points/position improved flash green, points number turns green for a while.
#include <map>
#include <set>

struct TRow {
    int id = 0, pos = 0, p = 0, gd = 0, pts = 0, move = 0, gf = 0, hl = 0;
    std::wstring name, score;
    float oldPos = -1.f;      // <0 = no previous position known
    bool up = false;          // improved: points up or position up -> green flash
    std::wstring form;        // match preview: last results, oldest -> newest ("WWDLW")
    bool ptsUp = false;
};
struct Table {
    std::vector<TRow> rows;
    std::wstring comp, title;
    int md = 0, dur = 5500;
    ULONGLONG t0 = 0;       // card lifetime (slide in/out)
    ULONGLONG tA0 = 0;      // row animation clock (restarts on every update)
    int mode = 0;           // 0 = league table, 1 = pre-match preview card
    std::wstring h2h;       // preview: head-to-head line
    std::wstring h2hForm;   // preview: last meetings from the HOME club's view, oldest -> newest ("WLWDW")
    bool active = false, dirty = false;
} g_tbl;

struct SnapRow { int pos, pts, gd; };
static std::map<int, SnapRow> g_snap;
static std::wstring g_snapComp;
static ULONGLONG g_snapTick = 0;

struct TCfg { int left = 26, bottom = 110, width = 517; } g_tcfg;

static Bitmap* g_tbmp = nullptr; static int g_tbmpW = 0, g_tbmpH = 0;   // pooled paint surface: no per-frame Bitmap allocation

static std::map<std::wstring, Image*> g_imgCache;
static Image* cachedImg(const std::wstring& rel) {
    auto it = g_imgCache.find(rel);
    if (it != g_imgCache.end()) return it->second;
    Image* im = loadImg(rel);
    g_imgCache[rel] = im;      // nullptr cached too (missing file) so we do not hit the disk every frame
    return im;
}

static std::wstring g_badgeDir;   // set per card: laliga_badge / seriea_badge / bundesliga_badge / ligue1_badge (optional crest PNGs named <club id>.png)
static Color g_crestRing(255, 90, 20, 110), g_crestInk(255, 74, 13, 102);   // initial-circle fallback colours (skins override)
static void tCrest(Graphics& g, int id, const std::wstring& name, float cx, float cy, float sz, FontFamily* ff) {
    Image* im = nullptr;
    if (id > 0) {
        wchar_t b[96];
        if (!g_badgeDir.empty()) { swprintf(b, 96, L"%ls\\%d.png", g_badgeDir.c_str(), id); im = cachedCrest(b); }
        if (!im) { swprintf(b, 96, L"epl_badges\\%d.png", id); im = cachedCrest(b); }
    }
    if (im) {
        float w = (float)im->GetWidth(), h = (float)im->GetHeight();
        float sc = std::min(sz / w, sz / h);
        g.DrawImage(im, cx - w * sc / 2, cy - h * sc / 2, w * sc, h * sc);
    } else {
        SolidBrush b(Color(255, 255, 255, 255)); Pen p(g_crestRing, 1.5f);
        g.FillEllipse(&b, cx - sz / 2, cy - sz / 2, sz, sz); g.DrawEllipse(&p, cx - sz / 2, cy - sz / 2, sz, sz);
        std::wstring ini = name.empty() ? L"?" : name.substr(0, 1);
        drawText(g, upper(ini), ff, sz * 0.6f, FontStyleBold, g_crestInk, cx - sz / 2, cy - sz / 2, sz, sz, StringAlignmentCenter);
    }
}

static const float TDW = 480.f, T_HEAD = 40.f, T_COLH = 22.f, T_RH = 44.f, T_FOOT = 8.f;
static const float LL_HEAD = 44.f, LL_COLH = 26.f, LL_RH = 42.f, LL_FOOT = 12.f;
static bool isLaLiga(const std::wstring& comp) { return upper(comp) == L"LALIGA"; }
static const float TW_PL = 470.f, PL_HEAD = 30.f, PL_RH = 30.f, PL_FOOT = 20.f, PL_BX = 46.f;   // pl_world_feed skin
static const float PM_H = 242.f;   // match preview card height
static float tableHeightPL(int n) { return PL_HEAD + PL_RH * (float)n + PL_FOOT; }
static float tableHeight(int n, bool ll = false) { return ll ? (LL_HEAD + LL_COLH + n * LL_RH + LL_FOOT) : (T_HEAD + T_COLH + n * T_RH + T_FOOT); }

static float easeIO(double k) { k = std::max(0.0, std::min(1.0, k)); return (float)(k < 0.5 ? 4 * k * k * k : 1 - std::pow(-2 * k + 2, 3) / 2); }
static const double T_MOVE0 = 550, T_MOVE = 900, T_FLASH_END = 2700, T_ANIM_END = 3400;

static void paintTable(Graphics& g, const Table& T, double t) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();
    const int n = (int)T.rows.size();
    const float H = tableHeight(n);
    const Color purple(255, 58, 8, 92), white(255, 255, 255, 255);

    // shadow
    for (int i = 0; i < 4; i++) {
        GraphicsPath sp; roundPath(sp, 2.f - i, 4.f + i, TDW + i * 2 - 2, H - 4, 10, 10, 10, 10);
        SolidBrush sb(Color(12, 0, 0, 0)); g.FillPath(&sb, &sp);
    }
    // header
    {
        GraphicsPath hp; roundPath(hp, 0, 0, TDW, T_HEAD + 4, 10, 10, 0, 0);
        LinearGradientBrush lg(PointF(0, 0), PointF(TDW, 0), Color(255, 242, 108, 34), Color(255, 150, 70, 200));
        Color cols[3] = { Color(255, 242, 108, 34), Color(255, 232, 68, 122), Color(255, 150, 70, 200) }; REAL pos[3] = { 0.f, 0.55f, 1.f };
        lg.SetInterpolationColors(cols, pos, 3);
        g.FillPath(&lg, &hp);
    }
    float tx = 14;
    if (Image* lion = cachedImg(L"epl_badges\\premier_league_lion.png")) {
        float w = (float)lion->GetWidth(), h = (float)lion->GetHeight(); float sc = std::min(40.f / w, 34.f / h);
        drawLionHalo(g, lion, 8.f, (T_HEAD - h * sc) / 2, w * sc, h * sc); tx = 8.f + w * sc + 8;
    }
    drawText(g, upper(T.comp), ff, 23, FontStyleBold, white, tx, 0, 230, T_HEAD, StringAlignmentNear, 200);
    drawText(g, upper(T.title), ff, 14, FontStyleBold, Color(235, 255, 255, 255), 250, 0, 150, T_HEAD, StringAlignmentFar, 140);
    { wchar_t b[24]; swprintf(b, 24, L"MD %d", T.md); drawText(g, b, ff, 14, FontStyleBold, white, 404, 0, 68, T_HEAD, StringAlignmentFar); }

    // column header strip
    { SolidBrush cb(Color(255, 232, 226, 240)); g.FillRectangle(&cb, 0.f, T_HEAD, TDW, T_COLH); }
    const Color dim(255, 110, 80, 140);
    drawText(g, L"CLUB", ff, 12, FontStyleBold, dim, 100, T_HEAD, 120, T_COLH, StringAlignmentNear);
    drawText(g, L"P",   ff, 12, FontStyleBold, dim, 318, T_HEAD, 34, T_COLH, StringAlignmentCenter);
    drawText(g, L"GD",  ff, 12, FontStyleBold, dim, 356, T_HEAD, 46, T_COLH, StringAlignmentCenter);
    drawText(g, L"PTS", ff, 12, FontStyleBold, dim, 412, T_HEAD, 60, T_COLH, StringAlignmentCenter);

    // rows
    const float ry0 = T_HEAD + T_COLH;
    int first = 1 << 30; for (auto& r : T.rows) first = std::min(first, r.pos);
    // rows not next to each other (MATCH PREVIEW: 2nd vs 9th) -> stack them by order instead of by position gap
    int lastPos = 0; for (auto& r : T.rows) lastPos = std::max(lastPos, r.pos);
    const bool gap = (lastPos - first + 1) != (int)T.rows.size();
    g.SetClip(RectF(0.f, ry0, TDW, n * T_RH));
    float e = easeIO((t - T_MOVE0) / T_MOVE);
    double fl = 0;
    if (t >= T_MOVE0 - 100 && t < T_FLASH_END) {
        double k = (t - (T_MOVE0 - 100)) / (T_FLASH_END - (T_MOVE0 - 100));
        fl = k < 0.15 ? k / 0.15 : 1.0 - (k - 0.15) / 0.85;      // quick ramp up, slow fade out
    }
    bool ptsGreen = (t >= T_MOVE0 - 100 && t < T_ANIM_END + 2000);

    std::vector<int> order(n); for (int i = 0; i < n; i++) order[i] = i;
    auto dist = [&](int i) { const TRow& r = T.rows[i]; return r.oldPos < 0 ? 0.f : std::fabs((float)r.pos - r.oldPos); };
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return dist(a) < dist(b); });   // movers on top

    for (int idx : order) {
        const TRow& r = T.rows[idx];
        float pr = gap ? (float)(first + idx) : ((r.oldPos < 0) ? (float)r.pos : r.oldPos + ((float)r.pos - r.oldPos) * e);
        float y = ry0 + (pr - first) * T_RH;
        if (y > ry0 + n * T_RH || y + T_RH < ry0) continue;
        bool hi = r.hl != 0;
        bool dark = hi;
        Color bg = hi ? purple : (((r.pos - first) % 2 == 0) ? white : Color(255, 247, 244, 251));
        Color fg = dark ? white : purple;
        SolidBrush bb(bg); g.FillRectangle(&bb, 0.f, y, TDW, T_RH);
        if (r.up && fl > 0.01) { SolidBrush gb(Color((BYTE)(fl * 170), 40, 205, 120)); g.FillRectangle(&gb, 0.f, y, TDW, T_RH); }
        if (r.up && fl > 0.01) { SolidBrush gb2(Color((BYTE)(fl * 255), 40, 205, 120)); g.FillRectangle(&gb2, 0.f, y, 4.f, T_RH); }
        // shown position number follows the animated position
        int shownPos = (r.oldPos < 0 || e >= 0.5f) ? r.pos : (int)(r.oldPos + 0.5f);
        wchar_t b[24]; swprintf(b, 24, L"%d", shownPos);
        drawText(g, b, ff, 22, FontStyleBold, fg, 8, y, 32, T_RH, StringAlignmentCenter);
        // move arrow (vs. start of matchday)
        if (r.move != 0) {
            bool upm = r.move > 0; Color ac = upm ? Color(255, 40, 190, 110) : Color(255, 235, 60, 80);
            float cx = 50, cy = y + T_RH / 2; PointF tri[3];
            if (upm) { tri[0] = PointF(cx, cy - 6); tri[1] = PointF(cx - 6, cy + 4); tri[2] = PointF(cx + 6, cy + 4); }
            else     { tri[0] = PointF(cx, cy + 6); tri[1] = PointF(cx - 6, cy - 4); tri[2] = PointF(cx + 6, cy - 4); }
            SolidBrush ab(ac); g.FillPolygon(&ab, tri, 3);
        } else { SolidBrush ab(Color(255, 150, 140, 160)); g.FillRectangle(&ab, 44.f, y + T_RH / 2 - 1.f, 12.f, 2.f); }
        tCrest(g, r.id, r.name, 80, y + T_RH / 2, 30, ff);
        drawText(g, upper(r.name), ff, 22, FontStyleBold, fg, 100, y, 165, T_RH, StringAlignmentNear, 160);
        if (hi && !r.score.empty()) {
            GraphicsPath cp; roundPath(cp, 268, y + 9, 46, T_RH - 18, 6, 6, 6, 6);
            SolidBrush pk(Color(255, 232, 68, 122)); g.FillPath(&pk, &cp);
            drawText(g, r.score, ff, 17, FontStyleBold, white, 268, y + 9, 46, T_RH - 18, StringAlignmentCenter);
        }
        swprintf(b, 24, L"%d", r.p);  drawText(g, b, ff, 20, FontStyleBold, fg, 318, y, 34, T_RH, StringAlignmentCenter);
        swprintf(b, 24, r.gd > 0 ? L"+%d" : L"%d", r.gd); drawText(g, b, ff, 20, FontStyleBold, fg, 356, y, 46, T_RH, StringAlignmentCenter);
        Color pc = (r.ptsUp && ptsGreen) ? Color(255, 30, 200, 110) : fg;
        swprintf(b, 24, L"%d", r.pts); drawText(g, b, ff, 26, FontStyleBold, pc, 412, y, 60, T_RH, StringAlignmentCenter);
    }
    g.ResetClip();
    // footer bar
    { GraphicsPath fp; roundPath(fp, 0, H - T_FOOT - 4, TDW, T_FOOT + 4, 0, 0, 10, 10); SolidBrush fb(purple); g.FillPath(&fb, &fp); }
}


// ---- MOTM race card (mode 2): same skin as the classic table. Rows: rank, crest, player, G, A, SH, rating.
//      TRow use: id=club id, name=player, p=goals, gd=assists, gf=shots, score=rating text, hl=leader.
static void paintMotm(Graphics& g, const Table& T, double t) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();
    const int n = (int)T.rows.size();
    const float H = tableHeight(n);
    const Color purple(255, 58, 8, 92), white(255, 255, 255, 255), pink(255, 232, 68, 122);
    for (int i = 0; i < 4; i++) {
        GraphicsPath sp; roundPath(sp, 2.f - i, 4.f + i, TDW + i * 2 - 2, H - 4, 10, 10, 10, 10);
        SolidBrush sb(Color(12, 0, 0, 0)); g.FillPath(&sb, &sp);
    }
    {
        GraphicsPath hp; roundPath(hp, 0, 0, TDW, T_HEAD + 4, 10, 10, 0, 0);
        LinearGradientBrush lg(PointF(0, 0), PointF(TDW, 0), Color(255, 242, 108, 34), Color(255, 150, 70, 200));
        Color cols[3] = { Color(255, 242, 108, 34), pink, Color(255, 150, 70, 200) }; REAL pos[3] = { 0.f, 0.55f, 1.f };
        lg.SetInterpolationColors(cols, pos, 3);
        g.FillPath(&lg, &hp);
    }
    float tx = 14;
    const wchar_t* motmLogo = L"epl_badges\\premier_league_lion.png";   // header logo follows the competition
    { std::wstring cu = upper(T.comp);
      if (cu == L"LALIGA") motmLogo = L"logos\\la_liga.png";
      else if (cu == L"CHAMPIONSHIP") motmLogo = L"logos\\championship.png";
      else if (cu == L"SKY BET ONE") motmLogo = L"logos\\league_one.png";
      else if (cu == L"SKY BET TWO") motmLogo = L"logos\\league_two.png"; }
    Image* lion = cachedImg(motmLogo);
    if (!lion) lion = cachedImg(L"epl_badges\\premier_league_lion.png");
    if (lion) {
        float w = (float)lion->GetWidth(), h = (float)lion->GetHeight(); float sc = std::min(40.f / w, 34.f / h);
        if (motmLogo[0] == L'e' || lion == cachedImg(L"epl_badges\\premier_league_lion.png")) drawLionHalo(g, lion, 8.f, (T_HEAD - h * sc) / 2, w * sc, h * sc); else g.DrawImage(lion, 8.f, (T_HEAD - h * sc) / 2, w * sc, h * sc); tx = 8.f + w * sc + 8;
    }
    drawText(g, upper(T.title.empty() ? std::wstring(L"MOTM RACE") : T.title), ff, 23, FontStyleBold, white, tx, 0, 300, T_HEAD, StringAlignmentNear, 300);
    { wchar_t b[24]; if (T.md > 0) swprintf(b, 24, L"%d'", T.md); else swprintf(b, 24, L"FT"); drawText(g, b, ff, 18, FontStyleBold, white, 392, 0, 80, T_HEAD, StringAlignmentFar); }

    { SolidBrush cb(Color(255, 232, 226, 240)); g.FillRectangle(&cb, 0.f, T_HEAD, TDW, T_COLH); }
    const Color dim(255, 110, 80, 140);
    drawText(g, L"PLAYER", ff, 12, FontStyleBold, dim, 100, T_HEAD, 120, T_COLH, StringAlignmentNear);
    drawText(g, L"G",   ff, 12, FontStyleBold, dim, 268, T_HEAD, 34, T_COLH, StringAlignmentCenter);
    drawText(g, L"A",   ff, 12, FontStyleBold, dim, 304, T_HEAD, 34, T_COLH, StringAlignmentCenter);
    drawText(g, L"SH",  ff, 12, FontStyleBold, dim, 340, T_HEAD, 40, T_COLH, StringAlignmentCenter);
    drawText(g, L"RATING", ff, 12, FontStyleBold, dim, 386, T_HEAD, 86, T_COLH, StringAlignmentCenter);

    const float ry0 = T_HEAD + T_COLH;
    g.SetClip(RectF(0.f, ry0, TDW, n * T_RH));
    for (int i = 0; i < n; i++) {
        const TRow& r = T.rows[i];
        double k = (t - 250.0 - i * 110.0) / 420.0;              // rows slide in one after another
        float e = easeIO(k); if (e <= 0.f) continue;
        float y = ry0 + i * T_RH, dx = (1.f - e) * -60.f;
        bool hi = r.hl != 0;
        Color bg = hi ? purple : ((i % 2 == 0) ? white : Color(255, 247, 244, 251));
        Color fg = hi ? white : purple;
        { SolidBrush bb(Color((BYTE)(255 * e), bg.GetR(), bg.GetG(), bg.GetB())); g.FillRectangle(&bb, 0.f, y, TDW, T_RH); }
        wchar_t b[24];
        if (hi) {   // star instead of the rank for the current leader
            PointF st[10]; float cx = 24 + dx, cy = y + T_RH / 2;
            for (int q = 0; q < 10; q++) { float rr = (q % 2) ? 5.f : 12.f; float a = -1.5707963f + q * 0.6283185f; st[q] = PointF(cx + rr * std::cos(a), cy + rr * std::sin(a)); }
            SolidBrush sb(Color(255, 255, 196, 60)); g.FillPolygon(&sb, st, 10);
        } else { swprintf(b, 24, L"%d", r.pos); drawText(g, b, ff, 22, FontStyleBold, fg, 8 + dx, y, 32, T_RH, StringAlignmentCenter); }
        tCrest(g, r.id, r.name, 66 + dx, y + T_RH / 2, 28, ff);
        drawText(g, upper(r.name), ff, 20, FontStyleBold, fg, 90 + dx, y, 176, T_RH, StringAlignmentNear, 172);
        swprintf(b, 24, L"%d", r.p);  drawText(g, b, ff, 19, FontStyleBold, fg, 268 + dx, y, 34, T_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gd); drawText(g, b, ff, 19, FontStyleBold, fg, 304 + dx, y, 34, T_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gf); drawText(g, b, ff, 19, FontStyleBold, fg, 340 + dx, y, 40, T_RH, StringAlignmentCenter);
        GraphicsPath cp; roundPath(cp, 400 + dx, y + 8, 60, T_RH - 16, 6, 6, 6, 6);
        SolidBrush pk(hi ? pink : Color(255, 232, 226, 240)); g.FillPath(&pk, &cp);
        drawText(g, r.score, ff, 19, FontStyleBold, hi ? white : purple, 400 + dx, y + 8, 60, T_RH - 16, StringAlignmentCenter);
    }
    g.ResetClip();
    { GraphicsPath fp; roundPath(fp, 0, H - T_FOOT - 4, TDW, T_FOOT + 4, 0, 0, 10, 10); SolidBrush fb(purple); g.FillPath(&fb, &fp); }
}

// ---- Premier League / EFL world-feed skin (white body, gradient header tab, league logo with white outline)
static std::map<std::wstring, Image*> g_thumbCache;
static Image* cachedThumb(const std::wstring& rel) {          // pre-downscaled copy: the table repaints every frame while moving
    auto it = g_thumbCache.find(rel);
    if (it != g_thumbCache.end()) return it->second;
    Image* out = nullptr;
    if (Image* im = cachedImg(rel)) {
        float w = (float)im->GetWidth(), h = (float)im->GetHeight();
        float sc = std::min(1.f, 400.f / std::max(w, h));
        int nw = std::max(1, (int)(w * sc)), nh = std::max(1, (int)(h * sc));
        Bitmap* th = new Bitmap(nw, nh, PixelFormat32bppPARGB);
        { Graphics gg(th); gg.SetInterpolationMode(InterpolationModeHighQualityBicubic); gg.Clear(Color(0, 0, 0, 0)); gg.DrawImage(im, 0, 0, nw, nh); }
        out = th;
    }
    g_thumbCache[rel] = out;
    return out;
}
static FontFamily* pickPLFamily() {
    static FontFamily* ff = nullptr;
    if (ff) return ff;
    const wchar_t* names[] = { L"Bahnschrift SemiBold Condensed", L"Bahnschrift", L"Segoe UI", L"Arial" };
    for (auto n : names) { FontFamily* f = new FontFamily(n); if (f->IsAvailable()) { ff = f; break; } delete f; }
    if (!ff) ff = new FontFamily(L"Arial");
    return ff;
}
static float fitWidthPL(Graphics& g, const std::wstring& s, FontFamily* ff, float size, int style, float fitW) {
    StringFormat fmt(StringFormatFlagsNoWrap | StringFormatFlagsNoClip);
    float sz = size, w = 0;
    for (int i = 0; i < 12; i++) {
        Font f(ff, sz, style, UnitPixel);
        RectF bound; g.MeasureString(s.c_str(), -1, &f, PointF(0, 0), &fmt, &bound);
        w = bound.Width;
        if (fitW <= 0 || w <= fitW) break;
        sz *= 0.93f;
    }
    return w;
}

static void paintTablePL(Graphics& g, const Table& T, double t) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAliasGridFit);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickPLFamily();
    const int n = (int)T.rows.size();
    const float H = tableHeightPL(n);
    const float THH = PL_HEAD, TRH = PL_RH, TFH = PL_FOOT, TBX = PL_BX, TW = TW_PL;
    const float hx0 = TBX + 70.f;
    const float cP = 322.f, cGS = 362.f, cGD = 402.f, cPT = 442.f, cMV = TW - 10.f;
    const Color ink(255, 45, 10, 70), purple(255, 56, 0, 92);

    // header tab (gradient)
    { GraphicsPath hp; roundPath(hp, hx0, 0.f, TW - hx0, THH + 6.f, 9.f, 9.f, 0.f, 0.f);
      LinearGradientBrush gb(PointF(hx0, 0.f), PointF(TW, 0.f), Color(255, 100, 80, 240), Color(255, 222, 90, 208));
      g.FillPath(&gb, &hp); }
    std::wstring title = upper(T.title);
    size_t bar = title.rfind(L" | ");
    if (bar != std::wstring::npos) title = title.substr(bar + 3);
    if (title == L"TABLE UPDATE" || title.empty()) title = L"AS IT STANDS";
    drawText(g, title, ff, 17.f, FontStyleBoldItalic, Color(255, 255, 255, 255), hx0 + 14.f, 0.f, 200.f, THH, StringAlignmentNear, (cP - 26.f) - (hx0 + 14.f));
    const Color hc(235, 255, 255, 255);
    drawText(g, L"P",   ff, 11.f, FontStyleBold, hc, cP - 30.f,  0.f, 60.f, THH, StringAlignmentCenter);
    drawText(g, L"GS",  ff, 11.f, FontStyleBold, hc, cGS - 30.f, 0.f, 60.f, THH, StringAlignmentCenter);
    drawText(g, L"GD",  ff, 11.f, FontStyleBold, hc, cGD - 30.f, 0.f, 60.f, THH, StringAlignmentCenter);
    drawText(g, L"PTS", ff, 11.f, FontStyleBold, hc, cPT - 30.f, 0.f, 60.f, THH, StringAlignmentCenter);

    // white body + grey position strip
    GraphicsPath body; roundPath(body, TBX, THH - 4.f, TW - TBX, H - THH + 4.f, 9.f, 9.f, 9.f, 9.f);
    { SolidBrush wb(Color(255, 255, 255, 255)); g.FillPath(&wb, &body); }
    g.SetClip(&body, CombineModeReplace);
    { SolidBrush gr(Color(255, 238, 238, 242)); g.FillRectangle(&gr, TBX, THH, 42.f, TRH * (float)n); }

    // animation state (same clock as the other skins)
    int first = 1 << 30; for (auto& r : T.rows) first = std::min(first, r.pos);
    // rows not next to each other (MATCH PREVIEW: 2nd vs 9th) -> stack them by order instead of by position gap
    int lastPos = 0; for (auto& r : T.rows) lastPos = std::max(lastPos, r.pos);
    const bool gap = (lastPos - first + 1) != (int)T.rows.size();
    float e = easeIO((t - T_MOVE0) / T_MOVE);
    double fl = 0;
    if (t >= T_MOVE0 - 100 && t < T_FLASH_END) {
        double k = (t - (T_MOVE0 - 100)) / (T_FLASH_END - (T_MOVE0 - 100));
        fl = k < 0.15 ? k / 0.15 : 1.0 - (k - 0.15) / 0.85;
    }
    bool ptsGreen = (t >= T_MOVE0 - 100 && t < T_ANIM_END + 2000);
    std::vector<int> order(n); for (int i = 0; i < n; i++) order[i] = i;
    auto dist = [&](int i) { const TRow& r = T.rows[i]; return r.oldPos < 0 ? 0.f : std::fabs((float)r.pos - r.oldPos); };
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return dist(a) < dist(b); });

    for (int idx : order) {
        const TRow& r = T.rows[idx];
        float pr = gap ? (float)(first + idx) : ((r.oldPos < 0) ? (float)r.pos : r.oldPos + ((float)r.pos - r.oldPos) * e);
        float y = THH + TRH * (pr - (float)first), cy = y + TRH / 2.f;
        if (y > THH + TRH * (float)n || y + TRH < THH) continue;
        bool hi = r.hl != 0;

        if (hi) { SolidBrush pb(purple); g.FillRectangle(&pb, TBX, y, TW - TBX, TRH); }
        else { Pen lp(Color(255, 225, 225, 232), 1.f); g.DrawLine(&lp, TBX + 42.f, y, TW, y); }
        if (r.up && fl > 0.01) { SolidBrush gb(Color((BYTE)(fl * 110), 40, 205, 120)); g.FillRectangle(&gb, TBX, y, TW - TBX, TRH); }

        Color fg = hi ? Color(255, 255, 255, 255) : ink;
        int shownPos = (r.oldPos < 0 || e >= 0.5f) ? r.pos : (int)(r.oldPos + 0.5f);
        wchar_t b[24]; swprintf(b, 24, L"%d", shownPos);
        drawText(g, b, ff, 14.f, FontStyleBold, fg, TBX + 56.f - 25.f, y, 50.f, TRH, StringAlignmentCenter);
        tCrest(g, r.id, r.name, TBX + 84.f, cy, 22.f, ff);

        std::wstring nm = upper(r.name);
        float nx = TBX + 104.f;
        float fit = (r.score.empty() ? (cP - 22.f) : (cP - 22.f - 38.f)) - nx;
        drawText(g, nm, ff, 14.f, FontStyleBold, fg, nx, y, fit + 40.f, TRH, StringAlignmentNear, fit);
        if (hi && !r.score.empty()) {
            float nw = fitWidthPL(g, nm, ff, 14.f, FontStyleBold, fit);
            float cx = nx + nw + 8.f;
            GraphicsPath cp; roundPath(cp, cx, y + 7.f, 30.f, TRH - 14.f, 3.f, 3.f, 3.f, 3.f);
            SolidBrush cb(Color(255, 235, 235, 240)); g.FillPath(&cb, &cp);
            drawText(g, r.score, ff, 10.5f, FontStyleBold, purple, cx, y + 7.f, 30.f, TRH - 14.f, StringAlignmentCenter);
        }
        Color pc = (r.ptsUp && ptsGreen) ? (hi ? Color(255, 110, 255, 160) : Color(255, 0, 160, 80)) : fg;
        swprintf(b, 24, L"%d", r.p);  drawText(g, b, ff, 12.5f, FontStyleBold, fg, cP - 30.f,  y, 60.f, TRH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gf); drawText(g, b, ff, 12.5f, FontStyleBold, fg, cGS - 30.f, y, 60.f, TRH, StringAlignmentCenter);
        if (r.gd > 0) swprintf(b, 24, L"+%d", r.gd); else swprintf(b, 24, L"%d", r.gd);
        drawText(g, b, ff, 12.5f, FontStyleBold, fg, cGD - 30.f, y, 60.f, TRH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.pts); drawText(g, b, ff, 14.f, FontStyleBold, pc, cPT - 30.f, y, 60.f, TRH, StringAlignmentCenter);

        // movement marker: live green up / red down while gliding, otherwise the table's own trend
        int mvv = r.move;
        if (r.oldPos >= 0 && std::fabs((float)r.pos - r.oldPos) > 0.01f && t < T_ANIM_END) mvv = (r.pos < r.oldPos) ? 1 : -1;
        if (mvv > 0) { SolidBrush ab(hi ? Color(255, 80, 255, 150) : Color(255, 0, 190, 85)); PointF tri[3] = { PointF(cMV, cy - 5.f), PointF(cMV - 5.f, cy + 3.5f), PointF(cMV + 5.f, cy + 3.5f) }; g.FillPolygon(&ab, tri, 3); }
        else if (mvv < 0) { SolidBrush ab(hi ? Color(255, 255, 95, 105) : Color(255, 230, 45, 60)); PointF tri[3] = { PointF(cMV, cy + 5.f), PointF(cMV - 5.f, cy - 3.5f), PointF(cMV + 5.f, cy - 3.5f) }; g.FillPolygon(&ab, tri, 3); }
        else { Pen dp(hi ? Color(255, 230, 230, 240) : Color(255, 150, 150, 160), 1.5f); g.DrawLine(&dp, cMV - 3.5f, cy, cMV + 3.5f, cy); }
    }
    g.ResetClip();

    // footer
    float fy = THH + TRH * (float)n;
    wchar_t mb[48]; swprintf(mb, 48, L"MATCHDAY %d", T.md);
    const Color fc(255, 90, 40, 120);
    drawText(g, mb, ff, 9.5f, FontStyleBold, fc, TBX + 14.f, fy, 200.f, TFH, StringAlignmentNear);
    drawText(g, L"LIVE TABLE", ff, 9.5f, FontStyleBold, fc, TW - 212.f, fy, 200.f, TFH, StringAlignmentFar);

    // league logo overlapping the left edge, white outline
    const wchar_t* logoPath = L"epl_badges\\premier_league_lion.png";
    { std::wstring cu = upper(T.comp);
      if (cu == L"CHAMPIONSHIP") logoPath = L"logos\\championship.png";
      else if (cu == L"SKY BET ONE") logoPath = L"logos\\league_one.png";
      else if (cu == L"SKY BET TWO") logoPath = L"logos\\league_two.png"; }
    Image* lion = cachedThumb(logoPath);
    if (!lion && logoPath[0] == L'l') lion = cachedThumb(L"epl_badges\\premier_league_lion.png");
    if (lion) {
        float w = (float)lion->GetWidth(), h = (float)lion->GetHeight();
        float sc = std::min(74.f / w, 92.f / h);
        float lw = w * sc, lh = h * sc;
        float lx = 4.f, ly = (H - lh) / 2.f;
        ColorMatrix cm = { 0, 0, 0, 0, 0,
                           0, 0, 0, 0, 0,
                           0, 0, 0, 0, 0,
                           0, 0, 0, 1, 0,
                           1, 1, 1, 0, 1 };
        ImageAttributes ia; ia.SetColorMatrix(&cm, ColorMatrixFlagsDefault, ColorAdjustTypeBitmap);
        const float R = 2.6f;
        for (int q = 0; q < 16; q++) {
            float ang = (float)q * 6.2831853f / 16.f;
            g.DrawImage(lion, RectF(lx + R * std::cos(ang), ly + R * std::sin(ang), lw, lh), 0.f, 0.f, w, h, UnitPixel, &ia);
        }
        g.DrawImage(lion, lx, ly, lw, lh);
    }
}

// ---- Match preview card (pre-kickoff): positions, points, last-5 form, head-to-head
static std::wstring ordinalW(int n) {
    int m100 = n % 100, m10 = n % 10;
    const wchar_t* suf = (m100 >= 11 && m100 <= 13) ? L"th" : (m10 == 1 ? L"st" : (m10 == 2 ? L"nd" : (m10 == 3 ? L"rd" : L"th")));
    wchar_t b[24]; swprintf(b, 24, L"%d%ls", n, suf); return b;
}
static void paintPrematch(Graphics& g, const Table& T) {
    // same look as the classic Premier League table (paintTable): gradient header + lion, white body, purple footer
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    if (T.rows.size() < 2) return;
    FontFamily* ff = pickFamily();
    const TRow& hm = T.rows[0]; const TRow& aw = T.rows[1];
    const float W = TDW, H = PM_H, FH = 32.f;                 // FH = purple h2h footer height
    const float cx = W / 2.f, cxL = 110.f, cxR = W - 110.f;
    const Color purple(255, 58, 8, 92), white(255, 255, 255, 255), dim(255, 110, 80, 140), pink(255, 232, 68, 122);
    const Color cWin(255, 40, 190, 110), cLoss(255, 235, 60, 80), cDraw(255, 150, 140, 160), cNone(255, 225, 220, 235);

    // shadow
    for (int i = 0; i < 4; i++) {
        GraphicsPath sp; roundPath(sp, 2.f - i, 4.f + i, W + i * 2 - 2, H - 4, 10, 10, 10, 10);
        SolidBrush sb(Color(12, 0, 0, 0)); g.FillPath(&sb, &sp);
    }
    // white body (rounded), everything below is clipped to it
    GraphicsPath card; roundPath(card, 0, 0, W, H, 10, 10, 10, 10);
    { SolidBrush wb(white); g.FillPath(&wb, &card); }
    g.SetClip(&card, CombineModeReplace);

    // header: orange -> pink -> violet gradient, lion, competition, title, matchday
    {
        GraphicsPath hp; roundPath(hp, 0, 0, W, T_HEAD + 4, 10, 10, 0, 0);
        LinearGradientBrush lg(PointF(0, 0), PointF(W, 0), Color(255, 242, 108, 34), Color(255, 150, 70, 200));
        Color cols[3] = { Color(255, 242, 108, 34), Color(255, 232, 68, 122), Color(255, 150, 70, 200) }; REAL pos[3] = { 0.f, 0.55f, 1.f };
        lg.SetInterpolationColors(cols, pos, 3);
        g.FillPath(&lg, &hp);
    }
    float tx = 14;
    if (Image* lion = cachedImg(L"epl_badges\\premier_league_lion.png")) {
        float w = (float)lion->GetWidth(), h = (float)lion->GetHeight(); float sc = std::min(40.f / w, 34.f / h);
        drawLionHalo(g, lion, 8.f, (T_HEAD - h * sc) / 2, w * sc, h * sc); tx = 8.f + w * sc + 8;
    }
    std::wstring title = upper(T.title); if (title.empty()) title = L"MATCH PREVIEW";
    drawText(g, upper(T.comp), ff, 23, FontStyleBold, white, tx, 0, 230, T_HEAD, StringAlignmentNear, 200);
    drawText(g, title, ff, 14, FontStyleBold, Color(235, 255, 255, 255), 250, 0, 150, T_HEAD, StringAlignmentFar, 140);
    { wchar_t b[24]; swprintf(b, 24, L"MD %d", T.md); drawText(g, b, ff, 14, FontStyleBold, white, 404, 0, 68, T_HEAD, StringAlignmentFar); }

    // crests, names, VS
    const float cy1 = T_HEAD + 32.f;
    tCrest(g, hm.id, hm.name, cxL, cy1, 44.f, ff);
    tCrest(g, aw.id, aw.name, cxR, cy1, 44.f, ff);
    drawText(g, upper(hm.name), ff, 20, FontStyleBold, purple, cxL - 100.f, cy1 + 25.f, 200.f, 26.f, StringAlignmentCenter, 196.f);
    drawText(g, upper(aw.name), ff, 20, FontStyleBold, purple, cxR - 100.f, cy1 + 25.f, 200.f, 26.f, StringAlignmentCenter, 196.f);
    drawText(g, L"VS", ff, 26, FontStyleBoldItalic, pink, cx - 30.f, cy1 - 16.f, 60.f, 32.f, StringAlignmentCenter);

    // stat rows: value | label | value
    float y = T_HEAD + 88.f;
    const float RH = 26.f;
    auto statRow = [&](const wchar_t* label, const std::wstring& l, const std::wstring& r, bool zebra) {
        if (zebra) { SolidBrush zb(Color(255, 247, 244, 251)); g.FillRectangle(&zb, 0.f, y, W, RH); }
        drawText(g, label, ff, 12, FontStyleBold, dim, cx - 50.f, y, 100.f, RH, StringAlignmentCenter);
        drawText(g, l, ff, 20, FontStyleBold, purple, cxL - 50.f, y, 100.f, RH, StringAlignmentCenter);
        drawText(g, r, ff, 20, FontStyleBold, purple, cxR - 50.f, y, 100.f, RH, StringAlignmentCenter);
        y += RH;
    };
    wchar_t b1[24], b2[24];
    statRow(L"POSITION", ordinalW(hm.pos), ordinalW(aw.pos), true);
    swprintf(b1, 24, L"%d", hm.pts); swprintf(b2, 24, L"%d", aw.pts);
    statRow(L"POINTS", b1, b2, false);

    // form dots (oldest -> newest, left to right)
    { SolidBrush zb(Color(255, 247, 244, 251)); g.FillRectangle(&zb, 0.f, y, W, RH + 4.f); }
    drawText(g, L"FORM", ff, 12, FontStyleBold, dim, cx - 50.f, y, 100.f, RH + 4.f, StringAlignmentCenter);
    auto dots = [&](const std::wstring& f, float ccx) {
        const float R = 9.f, gap = 22.f;
        float x0 = ccx - gap * 2.f;
        for (int i = 0; i < 5; i++) {
            wchar_t ch = (i < (int)f.size()) ? f[i] : L'-';
            Color col = ch == L'W' ? cWin : (ch == L'L' ? cLoss : (ch == L'D' ? cDraw : cNone));
            float dx = x0 + gap * (float)i, dy = y + (RH + 4.f) / 2.f;
            SolidBrush db(col); g.FillEllipse(&db, dx - R, dy - R, R * 2.f, R * 2.f);
            if (ch != L'-') { wchar_t t2[2] = { ch, 0 }; drawText(g, t2, ff, 11, FontStyleBold, white, dx - R, dy - R, R * 2.f, R * 2.f, StringAlignmentCenter); }
        }
    };
    dots(hm.form, cxL); dots(aw.form, cxR);

    // purple footer: head-to-head text left, last meetings (home club's view) as W/D/L dots right
    { SolidBrush pb(purple); g.FillRectangle(&pb, 0.f, H - FH, W, FH); }
    {
        float textX = 14.f, textW = W - 28.f;
        StringAlignment al = StringAlignmentCenter;
        const std::wstring& hf = T.h2hForm;
        if (!hf.empty()) {
            const float R = 10.f, gap = 24.f;
            int n = (int)std::min<size_t>(hf.size(), 5);
            float x0 = (W - 16.f - R) - gap * (float)(n - 1);
            for (int i = 0; i < n; i++) {
                wchar_t ch = hf[hf.size() - (size_t)n + (size_t)i];
                Color col = ch == L'W' ? cWin : (ch == L'L' ? cLoss : cDraw);
                float dx = x0 + gap * (float)i, dy = H - FH / 2.f;
                SolidBrush db(col); g.FillEllipse(&db, dx - R, dy - R, R * 2.f, R * 2.f);
                Pen wp(white, 1.5f); g.DrawEllipse(&wp, dx - R, dy - R, R * 2.f, R * 2.f);
                wchar_t t2[2] = { ch, 0 };
                drawText(g, t2, ff, 12, FontStyleBold, white, dx - R, dy - R, R * 2.f, R * 2.f, StringAlignmentCenter);
            }
            textW = (x0 - R - 12.f) - textX;
            al = StringAlignmentNear;
        }
        drawText(g, upper(T.h2h), ff, 14, FontStyleBold, white, textX, H - FH, textW, FH, al, textW - 4.f);
    }
    g.ResetClip();
}

// ---- LaLiga world-feed skin: coral header, PTS / GP / GF columns, navy position boxes
static void paintTableLL(Graphics& g, const Table& T, double t) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();
    const int n = (int)T.rows.size();
    const float H = tableHeight(n, true);
    const Color coral(255, 240, 88, 70), navy(255, 18, 34, 98), orange(255, 238, 124, 40), red(255, 205, 32, 52);
    const Color ink(255, 20, 20, 28), white(255, 255, 255, 255);

    // header (coral): status text left, LALIGA centre, matchday right
    { SolidBrush hb(coral); g.FillRectangle(&hb, 0.f, 0.f, TDW, LL_HEAD); }
    drawText(g, upper(T.title), ff, 19, FontStyleBold, white, 14, 0, 150, LL_HEAD, StringAlignmentNear, 140);
    drawText(g, L"LALIGA", ff, 32, FontStyleBold, white, 150, 0, 180, LL_HEAD, StringAlignmentCenter);
    { wchar_t b[32]; swprintf(b, 32, L"MATCHDAY %d", T.md); drawText(g, b, ff, 17, FontStyleBold, white, 320, 0, 152, LL_HEAD, StringAlignmentFar, 150); }
    // column header strip
    { SolidBrush cb(Color(255, 242, 242, 244)); g.FillRectangle(&cb, 0.f, LL_HEAD, TDW, LL_COLH); }
    const Color dim(255, 60, 60, 70);
    drawText(g, L"PTS", ff, 15, FontStyleBold, dim, 312, LL_HEAD, 42, LL_COLH, StringAlignmentCenter);
    drawText(g, L"GP",  ff, 15, FontStyleBold, dim, 364, LL_HEAD, 44, LL_COLH, StringAlignmentCenter);
    drawText(g, L"GF",  ff, 15, FontStyleBold, dim, 418, LL_HEAD, 52, LL_COLH, StringAlignmentCenter);

    const float ry0 = LL_HEAD + LL_COLH;
    int first = 1 << 30; for (auto& r : T.rows) first = std::min(first, r.pos);
    // rows not next to each other (MATCH PREVIEW: 2nd vs 9th) -> stack them by order instead of by position gap
    int lastPos = 0; for (auto& r : T.rows) lastPos = std::max(lastPos, r.pos);
    const bool gap = (lastPos - first + 1) != (int)T.rows.size();
    g.SetClip(RectF(0.f, ry0, TDW, n * LL_RH));
    float e = easeIO((t - T_MOVE0) / T_MOVE);
    double fl = 0;
    if (t >= T_MOVE0 - 100 && t < T_FLASH_END) {
        double k = (t - (T_MOVE0 - 100)) / (T_FLASH_END - (T_MOVE0 - 100));
        fl = k < 0.15 ? k / 0.15 : 1.0 - (k - 0.15) / 0.85;
    }
    bool ptsGreen = (t >= T_MOVE0 - 100 && t < T_ANIM_END + 2000);
    std::vector<int> order(n); for (int i = 0; i < n; i++) order[i] = i;
    auto dist = [&](int i) { const TRow& r = T.rows[i]; return r.oldPos < 0 ? 0.f : std::fabs((float)r.pos - r.oldPos); };
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return dist(a) < dist(b); });

    for (int idx : order) {
        const TRow& r = T.rows[idx];
        float pr = gap ? (float)(first + idx) : ((r.oldPos < 0) ? (float)r.pos : r.oldPos + ((float)r.pos - r.oldPos) * e);
        float y = ry0 + (pr - first) * LL_RH;
        if (y > ry0 + n * LL_RH || y + LL_RH < ry0) continue;
        bool hi = r.hl != 0;
        Color bg = hi ? coral : white;
        Color fg = hi ? white : ink;
        SolidBrush bb(bg); g.FillRectangle(&bb, 0.f, y, TDW, LL_RH);
        if (r.up && fl > 0.01) { SolidBrush gb(Color((BYTE)(fl * 170), 40, 205, 120)); g.FillRectangle(&gb, 0.f, y, TDW, LL_RH); }
        // position box (zone colour), number follows the animated position
        int shownPos = (r.oldPos < 0 || e >= 0.5f) ? r.pos : (int)(r.oldPos + 0.5f);
        Color zc = shownPos <= 4 ? navy : (shownPos <= 6 ? orange : (shownPos >= 18 ? red : Color(255, 70, 76, 110)));
        { SolidBrush zb(zc); g.FillRectangle(&zb, 0.f, y, 44.f, LL_RH); }
        wchar_t b[24]; swprintf(b, 24, L"%d", shownPos);
        drawText(g, b, ff, 24, FontStyleBold, white, 0, y, 44, LL_RH, StringAlignmentCenter);
        tCrest(g, r.id, r.name, 68, y + LL_RH / 2, 30, ff);
        drawText(g, upper(r.name), ff, 24, FontStyleBold, fg, 90, y, 150, LL_RH, StringAlignmentNear, 142);
        if (hi && !r.score.empty()) {
            GraphicsPath cp; roundPath(cp, 238, y + 10, 42, LL_RH - 20, 5, 5, 5, 5);
            SolidBrush cb2(Color(255, 18, 34, 98)); g.FillPath(&cb2, &cp);
            drawText(g, r.score, ff, 15, FontStyleBold, white, 238, y + 10, 42, LL_RH - 20, StringAlignmentCenter);
        }
        // movement vs. start of matchday: "=" / green up / red down
        if (r.move > 0)      { float cx = 292, cy = y + LL_RH / 2; PointF tri[3] = { PointF(cx, cy - 6), PointF(cx - 6, cy + 4), PointF(cx + 6, cy + 4) }; SolidBrush ab(Color(255, 40, 190, 110)); g.FillPolygon(&ab, tri, 3); }
        else if (r.move < 0) { float cx = 292, cy = y + LL_RH / 2; PointF tri[3] = { PointF(cx, cy + 6), PointF(cx - 6, cy - 4), PointF(cx + 6, cy - 4) }; SolidBrush ab(hi ? white : Color(255, 235, 60, 80)); g.FillPolygon(&ab, tri, 3); }
        else drawText(g, L"=", ff, 22, FontStyleBold, hi ? white : Color(255, 120, 120, 130), 280, y, 24, LL_RH, StringAlignmentCenter);
        Color pc = (r.ptsUp && ptsGreen) ? Color(255, 24, 180, 100) : (hi ? white : coral);
        swprintf(b, 24, L"%d", r.pts); drawText(g, b, ff, 27, FontStyleBold, pc, 312, y, 42, LL_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.p);   drawText(g, b, ff, 25, FontStyleBold, fg, 364, y, 44, LL_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gf);  drawText(g, b, ff, 25, FontStyleBold, fg, 418, y, 52, LL_RH, StringAlignmentCenter);
    }
    g.ResetClip();
    { SolidBrush fb(coral); g.FillRectangle(&fb, 0.f, H - LL_FOOT, TDW, LL_FOOT); }
}

// ---- MOTM race card, LaLiga skin (mode 2 + comp LALIGA): same look as paintTableLL.
//      coral header (title left, LALIGA centre, minute / FT right), flat edges, navy rank boxes, coral rating.
//      TRow use identical to paintMotm: id=club id, name=player, p=goals, gd=assists, gf=shots, score=rating text, hl=leader.
static void paintMotmLL(Graphics& g, const Table& T, double t) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();
    const int n = (int)T.rows.size();
    const float H = tableHeight(n, true);
    const Color coral(255, 240, 88, 70), navy(255, 18, 34, 98), slate(255, 70, 76, 110);
    const Color ink(255, 20, 20, 28), white(255, 255, 255, 255);

    { SolidBrush hb(coral); g.FillRectangle(&hb, 0.f, 0.f, TDW, LL_HEAD); }
    drawText(g, upper(T.title.empty() ? std::wstring(L"MOTM RACE") : T.title), ff, 19, FontStyleBold, white, 14, 0, 150, LL_HEAD, StringAlignmentNear, 140);
    drawText(g, L"LALIGA", ff, 32, FontStyleBold, white, 150, 0, 180, LL_HEAD, StringAlignmentCenter);
    { wchar_t b[32]; if (T.md > 0) swprintf(b, 32, L"%d'", T.md); else swprintf(b, 32, L"FT");
      drawText(g, b, ff, 19, FontStyleBold, white, 392, 0, 80, LL_HEAD, StringAlignmentFar); }

    { SolidBrush cb(Color(255, 242, 242, 244)); g.FillRectangle(&cb, 0.f, LL_HEAD, TDW, LL_COLH); }
    const Color dim(255, 60, 60, 70);
    drawText(g, L"PLAYER", ff, 15, FontStyleBold, dim, 90, LL_HEAD, 120, LL_COLH, StringAlignmentNear);
    drawText(g, L"G",  ff, 15, FontStyleBold, dim, 240, LL_HEAD, 42, LL_COLH, StringAlignmentCenter);
    drawText(g, L"A",  ff, 15, FontStyleBold, dim, 284, LL_HEAD, 42, LL_COLH, StringAlignmentCenter);
    drawText(g, L"SH", ff, 15, FontStyleBold, dim, 328, LL_HEAD, 46, LL_COLH, StringAlignmentCenter);
    drawText(g, L"RATING", ff, 15, FontStyleBold, dim, 380, LL_HEAD, 92, LL_COLH, StringAlignmentCenter);

    const float ry0 = LL_HEAD + LL_COLH;
    g.SetClip(RectF(0.f, ry0, TDW, n * LL_RH));
    for (int i = 0; i < n; i++) {
        const TRow& r = T.rows[i];
        double k = (t - 250.0 - i * 110.0) / 420.0;              // rows slide in one after another
        float e = easeIO(k); if (e <= 0.f) continue;
        float y = ry0 + i * LL_RH, dx = (1.f - e) * -60.f;
        bool hi = r.hl != 0;
        Color bg = hi ? coral : white;
        Color fg = hi ? white : ink;
        { SolidBrush bb(Color((BYTE)(255 * e), bg.GetR(), bg.GetG(), bg.GetB())); g.FillRectangle(&bb, 0.f, y, TDW, LL_RH); }
        // rank box (navy for the podium, slate below); the leader gets a star instead of the number
        Color zc = (hi || r.pos <= 3) ? navy : slate;
        { SolidBrush zb(Color((BYTE)(255 * e), zc.GetR(), zc.GetG(), zc.GetB())); g.FillRectangle(&zb, dx, y, 44.f, LL_RH); }
        wchar_t b[24];
        if (hi) {
            PointF st[10]; float cx = 22 + dx, cy = y + LL_RH / 2;
            for (int q = 0; q < 10; q++) { float rr = (q % 2) ? 5.f : 12.f; float a = -1.5707963f + q * 0.6283185f; st[q] = PointF(cx + rr * std::cos(a), cy + rr * std::sin(a)); }
            SolidBrush sb(Color(255, 255, 196, 60)); g.FillPolygon(&sb, st, 10);
        } else { swprintf(b, 24, L"%d", r.pos); drawText(g, b, ff, 24, FontStyleBold, white, dx, y, 44, LL_RH, StringAlignmentCenter); }
        tCrest(g, r.id, r.name, 66 + dx, y + LL_RH / 2, 28, ff);
        drawText(g, upper(r.name), ff, 22, FontStyleBold, fg, 88 + dx, y, 150, LL_RH, StringAlignmentNear, 146);
        swprintf(b, 24, L"%d", r.p);  drawText(g, b, ff, 24, FontStyleBold, fg, 240 + dx, y, 42, LL_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gd); drawText(g, b, ff, 24, FontStyleBold, fg, 284 + dx, y, 42, LL_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gf); drawText(g, b, ff, 24, FontStyleBold, fg, 328 + dx, y, 46, LL_RH, StringAlignmentCenter);
        if (hi) {   // leader: navy pill like the score tag in the table
            GraphicsPath cp; roundPath(cp, 392 + dx, y + 8, 68, LL_RH - 16, 5, 5, 5, 5);
            SolidBrush nb(navy); g.FillPath(&nb, &cp);
            drawText(g, r.score, ff, 24, FontStyleBold, white, 392 + dx, y + 8, 68, LL_RH - 16, StringAlignmentCenter);
        } else drawText(g, r.score, ff, 27, FontStyleBold, coral, 380 + dx, y, 92, LL_RH, StringAlignmentCenter);   // coral like the PTS column
    }
    g.ResetClip();
    { SolidBrush fb(coral); g.FillRectangle(&fb, 0.f, H - LL_FOOT, TDW, LL_FOOT); }
}

// ---- MOTM race card, Serie A / Bundesliga / Ligue 1 skins (skin 2 / 3 / 4). Palettes + layout cues come from the
//      world-feed themes of ML Match Day Suite (Serie A Enilive, Bundesliga world feed, Ligue 1 McDonald's).
static const float MS_HEAD = 48.f, MS_COLH = 28.f, MS_RH = 40.f, MS_FOOT = 24.f;
static int motmSkinOf(const std::wstring& comp) {   // 0 = PL/EFL look, 1 = LaLiga, 2 = Serie A, 3 = Bundesliga, 4 = Ligue 1
    std::wstring u = upper(comp);
    if (u == L"LALIGA") return 1;
    if (u == L"SERIE A") return 2;
    if (u == L"BUNDESLIGA") return 3;
    if (u == L"LIGUE 1") return 4;
    return 0;
}
static float motmHeight(int skin, int n) { return skin >= 2 ? (MS_HEAD + MS_COLH + n * MS_RH + MS_FOOT) : tableHeight(n, skin == 1); }
static void fillRound(Graphics& g, const Color& c, float x, float y, float w, float h, float r) {
    GraphicsPath p; roundPath(p, x, y, w, h, r, r, r, r); SolidBrush b(c); g.FillPath(&b, &p);
}
static void paintMotmSkin(Graphics& g, const Table& T, double t, int skin) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();
    const int n = (int)T.rows.size();
    const float H = motmHeight(skin, n);
    const bool sa = (skin == 2), bl = (skin == 3);
    const Color white(255, 255, 255, 255);
    // Serie A
    const Color saNavy(255, 1, 34, 93), saInk(255, 2, 10, 67), saActive(255, 33, 56, 254), saCyan(255, 84, 198, 218), saUcl(255, 5, 225, 219);
    // Bundesliga
    const Color blHead(255, 47, 47, 47), blStrip(255, 39, 39, 39), blOdd(255, 45, 43, 46), blEven(255, 43, 43, 40), blAct(255, 73, 43, 50);
    const Color blInk2(255, 208, 208, 212), blRule(255, 105, 105, 105), blKey(255, 255, 100, 112), blChip(255, 199, 7, 24), blChipKey(255, 244, 163, 168);
    // Ligue 1
    const Color l1Blue(255, 8, 95, 255), l1Char(255, 38, 38, 38), l1Strip(255, 24, 24, 24), l1Even(255, 22, 22, 22), l1Rose(255, 255, 127, 222), l1Plum(255, 86, 21, 84), l1Cell(255, 0, 91, 245), l1Foot(255, 200, 200, 200);

    g_crestRing = sa ? saNavy : (bl ? blKey : l1Blue);
    g_crestInk  = sa ? saNavy : (bl ? blHead : l1Blue);

    // ---- header
    const wchar_t* logoFile = sa ? L"logos\\serie_a.png" : (bl ? L"logos\\bundesliga.png" : L"logos\\ligue_1.png");
    if (sa) {
        SolidBrush hb(white); g.FillRectangle(&hb, 0.f, 0.f, TDW, MS_HEAD);
        PointF tab[4] = { PointF(250.f, 0.f), PointF(TDW, 0.f), PointF(TDW, MS_HEAD), PointF(226.f, MS_HEAD) };
        SolidBrush tb(saNavy); g.FillPolygon(&tb, tab, 4);
    } else {
        SolidBrush hb(bl ? blHead : l1Blue); g.FillRectangle(&hb, 0.f, 0.f, TDW, MS_HEAD);
    }
    float tx = 14;
    if (Image* lg = cachedImg(logoFile)) {
        float w = (float)lg->GetWidth(), h = (float)lg->GetHeight(), sc = std::min(44.f / w, 40.f / h);
        g.DrawImage(lg, 8.f, (MS_HEAD - h * sc) / 2, w * sc, h * sc); tx = 8.f + w * sc + 10;
    }
    drawText(g, upper(T.title.empty() ? std::wstring(L"MOTM RACE") : T.title), ff, 21, FontStyleBold, sa ? saInk : white, tx, 0, 220, MS_HEAD, StringAlignmentNear, 216);
    {
        wchar_t b[32];
        if (sa) {   // minute / FT sits on the navy tab
            if (T.md > 0) swprintf(b, 32, L"%d'", T.md); else swprintf(b, 32, L"FT");
            drawText(g, b, ff, 19, FontStyleBold, white, 392, 0, 80, MS_HEAD, StringAlignmentFar);
        } else if (bl) {   // red chip with keyline
            if (T.md > 0) swprintf(b, 32, L"%d'", T.md); else swprintf(b, 32, L"FT");
            fillRound(g, blChipKey, 408.f, 13.f, 64.f, 22.f, 3.f); fillRound(g, blChip, 409.f, 14.f, 62.f, 20.f, 2.f);
            drawText(g, b, ff, 16, FontStyleBold, white, 408, 13, 64, 22, StringAlignmentCenter);
        } else {           // rose pill with plum text
            if (T.md > 0) swprintf(b, 32, L"LIVE \x00B7 %d'", T.md); else swprintf(b, 32, L"FULL-TIME");
            fillRound(g, l1Rose, 366.f, 13.f, 106.f, 22.f, 11.f);
            drawText(g, b, ff, 14, FontStyleBold, l1Plum, 366, 13, 106, 22, StringAlignmentCenter);
        }
    }

    // ---- column strip
    {
        Color sb = sa ? white : (bl ? blStrip : l1Strip);
        SolidBrush cb(sb); g.FillRectangle(&cb, 0.f, MS_HEAD, TDW, MS_COLH);
        if (sa) { SolidBrush rb(saCyan); g.FillRectangle(&rb, 0.f, MS_HEAD + MS_COLH - 1, TDW, 1.f); }
    }
    {
        const Color lab = sa ? saInk : (bl ? blInk2 : white);
        drawText(g, L"PLAYER", ff, 12, FontStyleBold, lab, 90, MS_HEAD, 120, MS_COLH, StringAlignmentNear);
        drawText(g, L"G",  ff, 12, FontStyleBold, lab, 240, MS_HEAD, 42, MS_COLH, StringAlignmentCenter);
        drawText(g, L"A",  ff, 12, FontStyleBold, lab, 284, MS_HEAD, 42, MS_COLH, StringAlignmentCenter);
        drawText(g, L"SH", ff, 12, FontStyleBold, lab, 328, MS_HEAD, 46, MS_COLH, StringAlignmentCenter);
        drawText(g, L"RATING", ff, 12, FontStyleBold, lab, 380, MS_HEAD, 92, MS_COLH, StringAlignmentCenter);
    }

    // ---- rows
    const float ry0 = MS_HEAD + MS_COLH;
    g.SetClip(RectF(0.f, ry0, TDW, n * MS_RH));
    for (int i = 0; i < n; i++) {
        const TRow& r = T.rows[i];
        double k = (t - 250.0 - i * 110.0) / 420.0;              // rows slide in one after another
        float e = easeIO(k); if (e <= 0.f) continue;
        float y = ry0 + i * MS_RH, dx = (1.f - e) * -60.f, mid = y + MS_RH / 2;
        bool hi = r.hl != 0;
        Color bg, fg;
        if (sa)      { bg = hi ? saActive : white;                          fg = hi ? white : saInk; }
        else if (bl) { bg = hi ? blAct : ((i % 2 == 0) ? blOdd : blEven);   fg = white; }
        else         { bg = hi ? white : ((i % 2 == 0) ? l1Char : l1Even);  fg = hi ? l1Char : white; }
        { SolidBrush bb(Color((BYTE)(255 * e), bg.GetR(), bg.GetG(), bg.GetB())); g.FillRectangle(&bb, 0.f, y, TDW, MS_RH); }
        if (sa) {
            { SolidBrush lb(hi ? white : saCyan); g.FillRectangle(&lb, 9.f + dx, y + MS_RH - 1, TDW, 1.f); }
            if (r.pos <= 3) {   // zone rail (Champions League cyan) for the podium
                SolidBrush a(white), b(saNavy), c(saUcl);
                if (hi) g.FillRectangle(&a, dx, y, 8.f, MS_RH - 1);
                g.FillRectangle(&b, 1.f + dx, y + 1, 6.f, MS_RH - 3.f); g.FillRectangle(&c, 2.f + dx, y + 2, 4.f, MS_RH - 5.f);
            }
        } else if (bl) {
            { SolidBrush lb(blRule); g.FillRectangle(&lb, 0.f, y + MS_RH - 1, TDW, 1.f); }
            if (hi) { SolidBrush kb(blKey); g.FillRectangle(&kb, dx, y, 5.f, MS_RH - 1); }
        }
        wchar_t b[24];
        if (hi) {
            PointF st[10]; float cx = 24 + dx, cy = mid;
            for (int q = 0; q < 10; q++) { float rr = (q % 2) ? 5.f : 12.f; float a = -1.5707963f + q * 0.6283185f; st[q] = PointF(cx + rr * std::cos(a), cy + rr * std::sin(a)); }
            SolidBrush sb(Color(255, 255, 196, 60)); g.FillPolygon(&sb, st, 10);
        } else { swprintf(b, 24, L"%d", r.pos); drawText(g, b, ff, 21, FontStyleBold, fg, 8 + dx, y, 32, MS_RH, StringAlignmentCenter); }
        tCrest(g, r.id, r.name, 66 + dx, mid, 26, ff);
        drawText(g, upper(r.name), ff, 20, FontStyleBold, fg, 90 + dx, y, 150, MS_RH, StringAlignmentNear, 146);
        swprintf(b, 24, L"%d", r.p);  drawText(g, b, ff, 21, FontStyleBold, fg, 240 + dx, y, 42, MS_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gd); drawText(g, b, ff, 21, FontStyleBold, fg, 284 + dx, y, 42, MS_RH, StringAlignmentCenter);
        swprintf(b, 24, L"%d", r.gf); drawText(g, b, ff, 21, FontStyleBold, fg, 328 + dx, y, 46, MS_RH, StringAlignmentCenter);
        // rating tag
        const float cxp = 398.f + dx, cyp = mid - 11.f;
        if (sa) {
            if (hi) fillRound(g, white, cxp, cyp, 62, 22, 9);
            else { fillRound(g, saUcl, cxp, cyp, 62, 22, 9); fillRound(g, saNavy, cxp + 1, cyp + 1, 60, 20, 8); }
            drawText(g, r.score, ff, 16, FontStyleBold, hi ? saInk : white, cxp, cyp, 62, 22, StringAlignmentCenter);
        } else if (bl) {
            fillRound(g, blChipKey, cxp, cyp, 62, 22, 3); fillRound(g, blChip, cxp + 1, cyp + 1, 60, 20, 2);
            drawText(g, r.score, ff, 16, FontStyleBold, white, cxp, cyp, 62, 22, StringAlignmentCenter);
        } else {
            SolidBrush cb(l1Cell); g.FillRectangle(&cb, cxp, cyp, 62.f, 22.f);
            drawText(g, r.score, ff, 17, FontStyleBold, white, cxp, cyp, 62, 22, StringAlignmentCenter);
        }
    }
    g.ResetClip();

    // ---- footer
    {
        Color fb = sa ? saNavy : (bl ? blStrip : l1Strip);
        SolidBrush f(fb); g.FillRectangle(&f, 0.f, H - MS_FOOT, TDW, MS_FOOT);
        drawText(g, L"MAN OF THE MATCH", ff, 13, FontStyleBold, bl ? blInk2 : white, 14, H - MS_FOOT, 230, MS_FOOT, StringAlignmentNear);
        drawText(g, T.md > 0 ? L"LIVE" : L"FULL-TIME", ff, 13, FontStyleBold, sa ? white : (bl ? blInk2 : l1Foot), 240, H - MS_FOOT, 226, MS_FOOT, StringAlignmentFar);
    }
}

// ---- League table, Serie A / Bundesliga / Ligue 1 skins (same palettes + header/footer as paintMotmSkin).
//      Columns: rank + zone rail, crest, club (+ live score chip), trend, P, GD, PTS chip. Rows glide like the
//      other tables (oldPos -> pos), improved rows flash green, the PTS chip turns green while points went up.
static float tableSkinHeight(int n) { return MS_HEAD + MS_COLH + n * MS_RH + MS_FOOT; }
static void paintTableSkin(Graphics& g, const Table& T, double t, int skin) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    FontFamily* ff = pickFamily();
    const int n = (int)T.rows.size();
    const float H = tableSkinHeight(n);
    const bool sa = (skin == 2), bl = (skin == 3);
    const Color white(255, 255, 255, 255);
    const Color saNavy(255, 1, 34, 93), saInk(255, 2, 10, 67), saActive(255, 33, 56, 254), saCyan(255, 84, 198, 218), saUcl(255, 5, 225, 219);
    const Color blHead(255, 47, 47, 47), blStrip(255, 39, 39, 39), blOdd(255, 45, 43, 46), blEven(255, 43, 43, 40), blAct(255, 73, 43, 50);
    const Color blInk2(255, 208, 208, 212), blRule(255, 105, 105, 105), blKey(255, 255, 100, 112), blChip(255, 199, 7, 24), blChipKey(255, 244, 163, 168);
    const Color l1Blue(255, 8, 95, 255), l1Char(255, 38, 38, 38), l1Strip(255, 24, 24, 24), l1Even(255, 22, 22, 22), l1Rose(255, 255, 127, 222), l1Plum(255, 86, 21, 84), l1Cell(255, 0, 91, 245), l1Foot(255, 200, 200, 200);
    const Color zUcl = sa ? saUcl : (bl ? Color(255, 40, 120, 255) : l1Rose);
    const Color zUel(255, 255, 140, 20), zUecl(255, 30, 190, 100), zPo(255, 255, 196, 60), zRel(255, 230, 40, 60);
    const Color green(255, 0, 170, 90);

    g_crestRing = sa ? saNavy : (bl ? blKey : l1Blue);
    g_crestInk  = sa ? saNavy : (bl ? blHead : l1Blue);

    // league size: Serie A 20; Bundesliga / Ligue 1 18 (20 if a row says so)
    int size = sa ? 20 : 18; for (auto& r : T.rows) if (r.pos > size) size = r.pos;
    auto zone = [&](int pos, Color& c) -> bool {
        int ucl = (skin == 4) ? 3 : 4;
        if (pos <= ucl) { c = zUcl; return true; }
        if (skin == 4 && pos == 4) { c = zUcl; return true; }
        if (pos == 5) { c = zUel; return true; }
        if (pos == 6) { c = zUecl; return true; }
        if (sa) { if (pos > size - 3) { c = zRel; return true; } }
        else { if (pos > size - 2) { c = zRel; return true; } if (pos == size - 2) { c = zPo; return true; } }
        return false;
    };

    // ---- header: logo + status title, matchday on the right
    const wchar_t* logoFile = sa ? L"logos\\serie_a.png" : (bl ? L"logos\\bundesliga.png" : L"logos\\ligue_1.png");
    if (sa) {
        SolidBrush hb(white); g.FillRectangle(&hb, 0.f, 0.f, TDW, MS_HEAD);
        PointF tab[4] = { PointF(330.f, 0.f), PointF(TDW, 0.f), PointF(TDW, MS_HEAD), PointF(306.f, MS_HEAD) };
        SolidBrush tb(saNavy); g.FillPolygon(&tb, tab, 4);
    } else { SolidBrush hb(bl ? blHead : l1Blue); g.FillRectangle(&hb, 0.f, 0.f, TDW, MS_HEAD); }
    float tx = 14;
    if (Image* lg = cachedImg(logoFile)) {
        float w = (float)lg->GetWidth(), h = (float)lg->GetHeight(), sc = std::min(44.f / w, 40.f / h);
        g.DrawImage(lg, 8.f, (MS_HEAD - h * sc) / 2, w * sc, h * sc); tx = 8.f + w * sc + 10;
    }
    std::wstring title = upper(T.title);
    { size_t bar = title.rfind(L" | "); if (bar != std::wstring::npos) title = title.substr(bar + 3); }
    if (title == L"TABLE UPDATE" || title.empty()) title = L"AS IT STANDS";
    drawText(g, title, ff, 21, FontStyleBold, sa ? saInk : white, tx, 0, 290 - tx, MS_HEAD, StringAlignmentNear, 286 - tx);
    {
        wchar_t b[32]; swprintf(b, 32, L"MATCHDAY %d", T.md);
        if (sa) drawText(g, b, ff, 17, FontStyleBold, white, 330, 0, 142, MS_HEAD, StringAlignmentFar, 130);
        else if (bl) { fillRound(g, blChipKey, 352.f, 13.f, 120.f, 22.f, 3.f); fillRound(g, blChip, 353.f, 14.f, 118.f, 20.f, 2.f);
                       drawText(g, b, ff, 14, FontStyleBold, white, 352, 13, 120, 22, StringAlignmentCenter, 112); }
        else { fillRound(g, l1Rose, 352.f, 13.f, 120.f, 22.f, 11.f);
               drawText(g, b, ff, 14, FontStyleBold, l1Plum, 352, 13, 120, 22, StringAlignmentCenter, 110); }
    }

    // ---- column strip
    const float cMV = 300.f, cP = 318.f, cGD = 358.f, cPT = 404.f;
    {
        SolidBrush cb(sa ? white : (bl ? blStrip : l1Strip)); g.FillRectangle(&cb, 0.f, MS_HEAD, TDW, MS_COLH);
        if (sa) { SolidBrush rb(saCyan); g.FillRectangle(&rb, 0.f, MS_HEAD + MS_COLH - 1, TDW, 1.f); }
        const Color lab = sa ? saInk : (bl ? blInk2 : white);
        drawText(g, L"CLUB", ff, 12, FontStyleBold, lab, 84, MS_HEAD, 120, MS_COLH, StringAlignmentNear);
        drawText(g, L"P",   ff, 12, FontStyleBold, lab, cP, MS_HEAD, 38, MS_COLH, StringAlignmentCenter);
        drawText(g, L"GD",  ff, 12, FontStyleBold, lab, cGD, MS_HEAD, 42, MS_COLH, StringAlignmentCenter);
        drawText(g, L"PTS", ff, 12, FontStyleBold, lab, cPT, MS_HEAD, 62, MS_COLH, StringAlignmentCenter);
    }

    // ---- rows (animated like paintTableLL)
    const float ry0 = MS_HEAD + MS_COLH;
    int first = 1 << 30; for (auto& r : T.rows) first = std::min(first, r.pos);
    // rows not next to each other (MATCH PREVIEW: 2nd vs 9th) -> stack them by order instead of by position gap
    int lastPos = 0; for (auto& r : T.rows) lastPos = std::max(lastPos, r.pos);
    const bool gap = (lastPos - first + 1) != (int)T.rows.size();
    g.SetClip(RectF(0.f, ry0, TDW, n * MS_RH));
    { SolidBrush base(sa ? white : (bl ? blOdd : l1Char)); g.FillRectangle(&base, 0.f, ry0, TDW, n * MS_RH); }
    float e = easeIO((t - T_MOVE0) / T_MOVE);
    double fl = 0;
    if (t >= T_MOVE0 - 100 && t < T_FLASH_END) {
        double k = (t - (T_MOVE0 - 100)) / (T_FLASH_END - (T_MOVE0 - 100));
        fl = k < 0.15 ? k / 0.15 : 1.0 - (k - 0.15) / 0.85;
    }
    bool ptsGreen = (t >= T_MOVE0 - 100 && t < T_ANIM_END + 2000);
    std::vector<int> order(n); for (int i = 0; i < n; i++) order[i] = i;
    auto dist = [&](int i) { const TRow& r = T.rows[i]; return r.oldPos < 0 ? 0.f : std::fabs((float)r.pos - r.oldPos); };
    std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return dist(a) < dist(b); });

    for (int idx : order) {
        const TRow& r = T.rows[idx];
        float pr = gap ? (float)(first + idx) : ((r.oldPos < 0) ? (float)r.pos : r.oldPos + ((float)r.pos - r.oldPos) * e);
        float y = ry0 + (pr - first) * MS_RH, mid = y + MS_RH / 2;
        if (y > ry0 + n * MS_RH || y + MS_RH < ry0) continue;
        bool hi = r.hl != 0;
        int shownPos = (r.oldPos < 0 || e >= 0.5f) ? r.pos : (int)(r.oldPos + 0.5f);
        int slot = (int)std::floor(pr - first + 0.5f);
        Color bg, fg;
        if (sa)      { bg = hi ? saActive : white;                                 fg = hi ? white : saInk; }
        else if (bl) { bg = hi ? blAct : ((slot % 2 == 0) ? blOdd : blEven);       fg = white; }
        else         { bg = hi ? white : ((slot % 2 == 0) ? l1Char : l1Even);      fg = hi ? l1Char : white; }
        { SolidBrush bb(bg); g.FillRectangle(&bb, 0.f, y, TDW, MS_RH); }
        if (r.up && fl > 0.01) { SolidBrush gb(Color((BYTE)(fl * 150), 40, 205, 120)); g.FillRectangle(&gb, 0.f, y, TDW, MS_RH); }
        if (sa) { SolidBrush lb(hi ? white : saCyan); g.FillRectangle(&lb, 9.f, y + MS_RH - 1, TDW, 1.f); }
        else if (bl) { SolidBrush lb(blRule); g.FillRectangle(&lb, 0.f, y + MS_RH - 1, TDW, 1.f); }
        // zone rail
        Color zc;
        if (zone(shownPos, zc)) {
            if (sa) { SolidBrush a(white), b2(saNavy), c(zc); if (hi) g.FillRectangle(&a, 0.f, y, 8.f, MS_RH - 1);
                      g.FillRectangle(&b2, 1.f, y + 1, 6.f, MS_RH - 3.f); g.FillRectangle(&c, 2.f, y + 2, 4.f, MS_RH - 5.f); }
            else { SolidBrush c(zc); g.FillRectangle(&c, 0.f, y, bl ? 5.f : 4.f, MS_RH - 1); }
        } else if (bl && hi) { SolidBrush kb(blKey); g.FillRectangle(&kb, 0.f, y, 5.f, MS_RH - 1); }

        wchar_t b[24]; swprintf(b, 24, L"%d", shownPos);
        drawText(g, b, ff, 21, FontStyleBold, fg, 8, y, 32, MS_RH, StringAlignmentCenter);
        tCrest(g, r.id, r.name, 60, mid, 26, ff);
        std::wstring nm = upper(r.name);
        bool sc = hi && !r.score.empty();
        float nx = 82.f, nmax = (sc ? 238.f : 288.f) - nx;
        drawText(g, nm, ff, 20, FontStyleBold, fg, nx, y, nmax + 4, MS_RH, StringAlignmentNear, nmax);
        if (sc) {   // live score of the match being played
            const float cx = 242.f, cy = mid - 10.f;
            if (sa) fillRound(g, white, cx, cy, 42, 20, 9);
            else if (bl) { fillRound(g, blChipKey, cx, cy, 42, 20, 3); fillRound(g, blChip, cx + 1, cy + 1, 40, 18, 2); }
            else fillRound(g, l1Rose, cx, cy, 42, 20, 10);
            drawText(g, r.score, ff, 14, FontStyleBold, sa ? saInk : (bl ? white : l1Plum), cx, cy, 42, 20, StringAlignmentCenter);
        }
        // trend
        int mvv = r.move;
        if (r.oldPos >= 0 && std::fabs((float)r.pos - r.oldPos) > 0.01f && t < T_ANIM_END) mvv = (r.pos < r.oldPos) ? 1 : -1;
        if (mvv > 0) { SolidBrush ab(Color(255, 30, 200, 110)); PointF tri[3] = { PointF(cMV, mid - 6), PointF(cMV - 6, mid + 4), PointF(cMV + 6, mid + 4) }; g.FillPolygon(&ab, tri, 3); }
        else if (mvv < 0) { SolidBrush ab(Color(255, 235, 55, 75)); PointF tri[3] = { PointF(cMV, mid + 6), PointF(cMV - 6, mid - 4), PointF(cMV + 6, mid - 4) }; g.FillPolygon(&ab, tri, 3); }
        else { Pen dp(hi ? (sa ? white : l1Char) : (sa ? Color(255, 150, 160, 190) : Color(255, 150, 150, 155)), 2.f); g.DrawLine(&dp, cMV - 4, mid, cMV + 4, mid); }
        swprintf(b, 24, L"%d", r.p); drawText(g, b, ff, 20, FontStyleBold, fg, cP, y, 38, MS_RH, StringAlignmentCenter);
        if (r.gd > 0) swprintf(b, 24, L"+%d", r.gd); else swprintf(b, 24, L"%d", r.gd);
        drawText(g, b, ff, 20, FontStyleBold, fg, cGD, y, 42, MS_RH, StringAlignmentCenter);
        // PTS chip (green while the points just went up)
        const float px = cPT, py = mid - 12.f; bool gr = r.ptsUp && ptsGreen;
        swprintf(b, 24, L"%d", r.pts);
        if (sa) {
            if (gr) fillRound(g, green, px, py, 62, 24, 9);
            else if (hi) fillRound(g, white, px, py, 62, 24, 9);
            else { fillRound(g, saUcl, px, py, 62, 24, 9); fillRound(g, saNavy, px + 1, py + 1, 60, 22, 8); }
            drawText(g, b, ff, 18, FontStyleBold, (hi && !gr) ? saInk : white, px, py, 62, 24, StringAlignmentCenter);
        } else if (bl) {
            fillRound(g, blChipKey, px, py, 62, 24, 3); fillRound(g, gr ? green : blChip, px + 1, py + 1, 60, 22, 2);
            drawText(g, b, ff, 18, FontStyleBold, white, px, py, 62, 24, StringAlignmentCenter);
        } else {
            SolidBrush cb(gr ? green : l1Cell); g.FillRectangle(&cb, px, py, 62.f, 24.f);
            drawText(g, b, ff, 19, FontStyleBold, white, px, py, 62, 24, StringAlignmentCenter);
        }
    }
    g.ResetClip();

    // ---- footer
    {
        SolidBrush f(sa ? saNavy : (bl ? blStrip : l1Strip)); g.FillRectangle(&f, 0.f, H - MS_FOOT, TDW, MS_FOOT);
        const Color fc = bl ? blInk2 : white;
        drawText(g, upper(T.comp), ff, 13, FontStyleBold, fc, 14, H - MS_FOOT, 230, MS_FOOT, StringAlignmentNear);
        std::wstring ut = upper(T.title);
        bool fin = ut.find(L"FINAL") != std::wstring::npos, pre = ut.find(L"PREVIEW") != std::wstring::npos;
        drawText(g, pre ? L"HEAD TO HEAD" : (fin ? L"FINAL TABLE" : L"LIVE TABLE"), ff, 13, FontStyleBold, sa ? white : (bl ? blInk2 : l1Foot), 240, H - MS_FOOT, 226, MS_FOOT, StringAlignmentFar);
    }
}

// ---- Match preview card in league skins (1 LaLiga, 2 Serie A, 3 Bundesliga, 4 Ligue 1): crests + VS,
//      position / points rows, last-5 form dots, footer with this season's head-to-head record + dots.
static const float PMS_H = 250.f;
static void paintPrematchSkin(Graphics& g, const Table& T, int skin) {
    g.SetSmoothingMode(SmoothingModeAntiAlias);
    g.SetTextRenderingHint(TextRenderingHintAntiAlias);
    g.SetInterpolationMode(InterpolationModeHighQualityBicubic);
    g.Clear(Color(0, 0, 0, 0));
    if (T.rows.size() < 2) return;
    FontFamily* ff = pickFamily();
    const TRow& hm = T.rows[0]; const TRow& aw = T.rows[1];
    const float W = TDW, H = PMS_H, FH = 32.f, cx = W / 2.f, cxL = 110.f, cxR = W - 110.f;
    const bool ll = skin == 1, sa = skin == 2, bl = skin == 3;
    const Color white(255, 255, 255, 255);
    // palette per skin: header, header text, body, zebra, ink, dim label, accent (VS), footer, footer text, empty dot
    Color head, headInk, body, zebra, ink, dim, acc, foot, footInk, none;
    if (ll)      { head = Color(255, 240, 88, 70); headInk = white; body = white; zebra = Color(255, 242, 242, 244); ink = Color(255, 20, 20, 28);
                   dim = Color(255, 90, 90, 100); acc = Color(255, 240, 88, 70); foot = Color(255, 18, 34, 98); footInk = white; none = Color(255, 220, 220, 226); }
    else if (sa) { head = white; headInk = Color(255, 2, 10, 67); body = white; zebra = Color(255, 238, 243, 255); ink = Color(255, 2, 10, 67);
                   dim = Color(255, 90, 105, 150); acc = Color(255, 33, 56, 254); foot = Color(255, 1, 34, 93); footInk = white; none = Color(255, 218, 224, 240); }
    else if (bl) { head = Color(255, 47, 47, 47); headInk = white; body = Color(255, 45, 43, 46); zebra = Color(255, 39, 39, 39); ink = white;
                   dim = Color(255, 170, 170, 176); acc = Color(255, 255, 100, 112); foot = Color(255, 199, 7, 24); footInk = white; none = Color(255, 75, 75, 80); }
    else         { head = Color(255, 8, 95, 255); headInk = white; body = Color(255, 38, 38, 38); zebra = Color(255, 22, 22, 22); ink = white;
                   dim = Color(255, 180, 180, 180); acc = Color(255, 255, 127, 222); foot = Color(255, 255, 127, 222); footInk = Color(255, 86, 21, 84); none = Color(255, 70, 70, 70); }
    const Color cWin(255, 30, 190, 105), cLoss(255, 230, 50, 70), cDraw(255, 150, 150, 160);
    g_crestRing = sa ? Color(255, 1, 34, 93) : (bl ? Color(255, 255, 100, 112) : (ll ? Color(255, 18, 34, 98) : Color(255, 8, 95, 255)));
    g_crestInk = g_crestRing;

    { SolidBrush bb(body); g.FillRectangle(&bb, 0.f, 0.f, W, H); }
    // header
    { SolidBrush hb(head); g.FillRectangle(&hb, 0.f, 0.f, W, MS_HEAD); }
    if (sa) { PointF tab[4] = { PointF(350.f, 0.f), PointF(W, 0.f), PointF(W, MS_HEAD), PointF(326.f, MS_HEAD) }; SolidBrush tb(foot); g.FillPolygon(&tb, tab, 4); }
    float tx = 14;
    const wchar_t* logoFile = ll ? L"logos\\la_liga.png" : (sa ? L"logos\\serie_a.png" : (bl ? L"logos\\bundesliga.png" : L"logos\\ligue_1.png"));
    if (Image* lg = cachedImg(logoFile)) {
        float w = (float)lg->GetWidth(), h = (float)lg->GetHeight(), sc = std::min(44.f / w, 40.f / h);
        if (ll) {   // LaLiga logo is coral like the header: draw it white
            ColorMatrix cm = { 0, 0, 0, 0, 0,  0, 0, 0, 0, 0,  0, 0, 0, 0, 0,  0, 0, 0, 1, 0,  1, 1, 1, 0, 1 };
            ImageAttributes ia; ia.SetColorMatrix(&cm, ColorMatrixFlagsDefault, ColorAdjustTypeBitmap);
            g.DrawImage(lg, RectF(8.f, (MS_HEAD - h * sc) / 2, w * sc, h * sc), 0.f, 0.f, w, h, UnitPixel, &ia);
        } else g.DrawImage(lg, 8.f, (MS_HEAD - h * sc) / 2, w * sc, h * sc);
        tx = 8.f + w * sc + 10;
    }
    std::wstring title = upper(T.title); if (title.empty()) title = L"MATCH PREVIEW";
    drawText(g, title, ff, 21, FontStyleBold, headInk, tx, 0, 320 - tx, MS_HEAD, StringAlignmentNear, 316 - tx);
    {
        wchar_t b[32]; swprintf(b, 32, L"MATCHDAY %d", T.md);
        if (sa) drawText(g, b, ff, 16, FontStyleBold, white, 350, 0, 122, MS_HEAD, StringAlignmentFar, 112);
        else if (bl) { fillRound(g, Color(255, 244, 163, 168), 352.f, 13.f, 120.f, 22.f, 3.f); fillRound(g, Color(255, 199, 7, 24), 353.f, 14.f, 118.f, 20.f, 2.f);
                       drawText(g, b, ff, 14, FontStyleBold, white, 352, 13, 120, 22, StringAlignmentCenter, 112); }
        else if (ll) { fillRound(g, Color(255, 18, 34, 98), 352.f, 13.f, 120.f, 22.f, 3.f); drawText(g, b, ff, 14, FontStyleBold, white, 352, 13, 120, 22, StringAlignmentCenter, 112); }
        else { fillRound(g, Color(255, 255, 127, 222), 352.f, 13.f, 120.f, 22.f, 11.f); drawText(g, b, ff, 14, FontStyleBold, Color(255, 86, 21, 84), 352, 13, 120, 22, StringAlignmentCenter, 110); }
    }
    if (sa) { SolidBrush rb(Color(255, 84, 198, 218)); g.FillRectangle(&rb, 0.f, MS_HEAD, W, 2.f); }

    // crests, names, VS
    const float cy1 = MS_HEAD + 34.f;
    tCrest(g, hm.id, hm.name, cxL, cy1, 44.f, ff);
    tCrest(g, aw.id, aw.name, cxR, cy1, 44.f, ff);
    drawText(g, upper(hm.name), ff, 20, FontStyleBold, ink, cxL - 100.f, cy1 + 25.f, 200.f, 26.f, StringAlignmentCenter, 196.f);
    drawText(g, upper(aw.name), ff, 20, FontStyleBold, ink, cxR - 100.f, cy1 + 25.f, 200.f, 26.f, StringAlignmentCenter, 196.f);
    if (bl || ll) { fillRound(g, ll ? acc : Color(255, 199, 7, 24), cx - 26.f, cy1 - 14.f, 52.f, 28.f, 4.f); drawText(g, L"VS", ff, 20, FontStyleBold, white, cx - 26.f, cy1 - 14.f, 52.f, 28.f, StringAlignmentCenter); }
    else drawText(g, L"VS", ff, 26, FontStyleBoldItalic, acc, cx - 30.f, cy1 - 16.f, 60.f, 32.f, StringAlignmentCenter);

    // stat rows
    float y = MS_HEAD + 88.f; const float RH = 26.f;
    auto statRow = [&](const wchar_t* label, const std::wstring& l, const std::wstring& r, bool z) {
        if (z) { SolidBrush zb(zebra); g.FillRectangle(&zb, 0.f, y, W, RH); }
        drawText(g, label, ff, 12, FontStyleBold, dim, cx - 50.f, y, 100.f, RH, StringAlignmentCenter);
        drawText(g, l, ff, 20, FontStyleBold, ink, cxL - 50.f, y, 100.f, RH, StringAlignmentCenter);
        drawText(g, r, ff, 20, FontStyleBold, ink, cxR - 50.f, y, 100.f, RH, StringAlignmentCenter);
        y += RH;
    };
    wchar_t b1[24], b2[24];
    statRow(L"POSITION", ordinalW(hm.pos), ordinalW(aw.pos), true);
    swprintf(b1, 24, L"%d", hm.pts); swprintf(b2, 24, L"%d", aw.pts);
    statRow(L"POINTS", b1, b2, false);
    { SolidBrush zb(zebra); g.FillRectangle(&zb, 0.f, y, W, RH + 4.f); }
    drawText(g, L"FORM", ff, 12, FontStyleBold, dim, cx - 50.f, y, 100.f, RH + 4.f, StringAlignmentCenter);
    auto dots = [&](const std::wstring& f, float ccx) {
        const float R = 9.f, gap = 22.f; float x0 = ccx - gap * 2.f;
        for (int i = 0; i < 5; i++) {
            wchar_t ch = (i < (int)f.size()) ? f[i] : L'-';
            Color col = ch == L'W' ? cWin : (ch == L'L' ? cLoss : (ch == L'D' ? cDraw : none));
            float dx = x0 + gap * (float)i, dy = y + (RH + 4.f) / 2.f;
            if (ll || bl) fillRound(g, col, dx - R, dy - R, R * 2.f, R * 2.f, 3.f);      // square chips for LaLiga / Bundesliga
            else { SolidBrush db(col); g.FillEllipse(&db, dx - R, dy - R, R * 2.f, R * 2.f); }
            if (ch != L'-') { wchar_t t2[2] = { ch, 0 }; drawText(g, t2, ff, 11, FontStyleBold, white, dx - R, dy - R, R * 2.f, R * 2.f, StringAlignmentCenter); }
        }
    };
    dots(hm.form, cxL); dots(aw.form, cxR);

    // footer: head-to-head text + last meetings (home club's view)
    { SolidBrush pb(foot); g.FillRectangle(&pb, 0.f, H - FH, W, FH); }
    float textX = 14.f, textW = W - 28.f; StringAlignment al = StringAlignmentCenter;
    const std::wstring& hf = T.h2hForm;
    if (!hf.empty()) {
        const float R = 10.f, gap = 24.f; int n = (int)std::min<size_t>(hf.size(), 5);
        float x0 = (W - 16.f - R) - gap * (float)(n - 1);
        for (int i = 0; i < n; i++) {
            wchar_t ch = hf[hf.size() - (size_t)n + (size_t)i];
            Color col = ch == L'W' ? cWin : (ch == L'L' ? cLoss : cDraw);
            float dx = x0 + gap * (float)i, dy = H - FH / 2.f;
            SolidBrush db(col); g.FillEllipse(&db, dx - R, dy - R, R * 2.f, R * 2.f);
            Pen wp(white, 1.5f); g.DrawEllipse(&wp, dx - R, dy - R, R * 2.f, R * 2.f);
            wchar_t t2[2] = { ch, 0 }; drawText(g, t2, ff, 12, FontStyleBold, white, dx - R, dy - R, R * 2.f, R * 2.f, StringAlignmentCenter);
        }
        textW = (x0 - R - 12.f) - textX; al = StringAlignmentNear;
    }
    drawText(g, upper(T.h2h), ff, 14, FontStyleBold, footInk, textX, H - FH, textW, FH, al, textW - 4.f);
}

static bool ensureDev(IDXGISwapChain* sc) {
    if (g_dev) { ID3D11Device* d = nullptr; sc->GetDevice(__uuidof(ID3D11Device), (void**)&d); if (d != g_dev) { releaseDevRes(); } rel(d); }
    if (!g_dev && !tryCreateDev(sc)) return false;
    return true;
}

static void drawQuad(ID3D11RenderTargetView* rtv, ID3D11ShaderResourceView* srv, float W, float H,
                     float x, float y, float pw, float ph, float a) {
    float x0 = x / W * 2 - 1, x1 = (x + pw) / W * 2 - 1, y0 = 1 - y / H * 2, y1 = 1 - (y + ph) / H * 2;
    Vtx v[6] = { { x0, y0, 0, 0, a }, { x1, y0, 1, 0, a }, { x0, y1, 0, 1, a },
                 { x1, y0, 1, 0, a }, { x1, y1, 1, 1, a }, { x0, y1, 0, 1, a } };
    D3D11_MAPPED_SUBRESOURCE ms;
    if (FAILED(g_ctx->Map(g_vb, 0, D3D11_MAP_WRITE_DISCARD, 0, &ms))) return;
    memcpy(ms.pData, v, sizeof(v)); g_ctx->Unmap(g_vb, 0);

    ID3D11RenderTargetView* oRtv[1] = { nullptr }; ID3D11DepthStencilView* oDsv = nullptr;
    g_ctx->OMGetRenderTargets(1, oRtv, &oDsv);
    UINT nvp = 1; D3D11_VIEWPORT oVp; g_ctx->RSGetViewports(&nvp, &oVp);
    ID3D11RasterizerState* oRs = nullptr; g_ctx->RSGetState(&oRs);
    ID3D11BlendState* oBs = nullptr; FLOAT oBf[4]; UINT oSm; g_ctx->OMGetBlendState(&oBs, oBf, &oSm);
    ID3D11DepthStencilState* oDs = nullptr; UINT oSr; g_ctx->OMGetDepthStencilState(&oDs, &oSr);
    ID3D11InputLayout* oIl = nullptr; g_ctx->IAGetInputLayout(&oIl);
    D3D11_PRIMITIVE_TOPOLOGY oTop; g_ctx->IAGetPrimitiveTopology(&oTop);
    ID3D11Buffer* oVb = nullptr; UINT oStr = 0, oOff = 0; g_ctx->IAGetVertexBuffers(0, 1, &oVb, &oStr, &oOff);
    ID3D11VertexShader* oVs = nullptr; g_ctx->VSGetShader(&oVs, nullptr, nullptr);
    ID3D11PixelShader* oPs = nullptr; g_ctx->PSGetShader(&oPs, nullptr, nullptr);
    ID3D11GeometryShader* oGs = nullptr; g_ctx->GSGetShader(&oGs, nullptr, nullptr);
    ID3D11HullShader* oHs = nullptr; g_ctx->HSGetShader(&oHs, nullptr, nullptr);
    ID3D11DomainShader* oDom = nullptr; g_ctx->DSGetShader(&oDom, nullptr, nullptr);
    ID3D11ShaderResourceView* oSrv = nullptr; g_ctx->PSGetShaderResources(0, 1, &oSrv);
    ID3D11SamplerState* oSs = nullptr; g_ctx->PSGetSamplers(0, 1, &oSs);

    ID3D11RenderTargetView* rts[1] = { rtv };
    g_ctx->OMSetRenderTargets(1, rts, nullptr);
    D3D11_VIEWPORT vp = { 0, 0, W, H, 0, 1 }; g_ctx->RSSetViewports(1, &vp);
    g_ctx->RSSetState(g_rs);
    FLOAT bf[4] = { 0, 0, 0, 0 }; g_ctx->OMSetBlendState(g_bs, bf, 0xffffffff);
    g_ctx->OMSetDepthStencilState(g_ds, 0);
    g_ctx->IASetInputLayout(g_il);
    g_ctx->IASetPrimitiveTopology(D3D11_PRIMITIVE_TOPOLOGY_TRIANGLELIST);
    UINT stride = sizeof(Vtx), zero = 0; g_ctx->IASetVertexBuffers(0, 1, &g_vb, &stride, &zero);
    g_ctx->VSSetShader(g_vs, nullptr, 0); g_ctx->PSSetShader(g_ps, nullptr, 0);
    g_ctx->GSSetShader(nullptr, nullptr, 0); g_ctx->HSSetShader(nullptr, nullptr, 0); g_ctx->DSSetShader(nullptr, nullptr, 0);
    g_ctx->PSSetShaderResources(0, 1, &srv); g_ctx->PSSetSamplers(0, 1, &g_ss);
    g_ctx->Draw(6, 0);

    g_ctx->PSSetSamplers(0, 1, &oSs); g_ctx->PSSetShaderResources(0, 1, &oSrv);
    g_ctx->DSSetShader(oDom, nullptr, 0); g_ctx->HSSetShader(oHs, nullptr, 0); g_ctx->GSSetShader(oGs, nullptr, 0);
    g_ctx->PSSetShader(oPs, nullptr, 0); g_ctx->VSSetShader(oVs, nullptr, 0);
    g_ctx->IASetVertexBuffers(0, 1, &oVb, &oStr, &oOff);
    g_ctx->IASetPrimitiveTopology(oTop); g_ctx->IASetInputLayout(oIl);
    g_ctx->OMSetDepthStencilState(oDs, oSr); g_ctx->OMSetBlendState(oBs, oBf, oSm);
    g_ctx->RSSetState(oRs); g_ctx->RSSetViewports(nvp, &oVp);
    g_ctx->OMSetRenderTargets(1, oRtv, oDsv);
    rel(oSs); rel(oSrv); rel(oDom); rel(oHs); rel(oGs); rel(oPs); rel(oVs); rel(oVb); rel(oIl);
    rel(oDs); rel(oBs); rel(oRs); rel(oRtv[0]); rel(oDsv);
}

static void drawTable(IDXGISwapChain* sc) {
    Table T; bool dirty;
    EnterCriticalSection(&g_cs);
    if (!g_tbl.active) { LeaveCriticalSection(&g_cs); return; }
    T = g_tbl; dirty = g_tbl.dirty;
    LeaveCriticalSection(&g_cs);

    double t = (double)(GetTickCount64() - T.t0);
    if (t >= T.dur) { EnterCriticalSection(&g_cs); g_tbl.active = false; LeaveCriticalSection(&g_cs); return; }
    if (T.rows.empty()) return;
    if (!ensureDev(sc)) return;

    ID3D11Texture2D* bb = nullptr;
    if (FAILED(sc->GetBuffer(0, __uuidof(ID3D11Texture2D), (void**)&bb)) || !bb) return;
    D3D11_TEXTURE2D_DESC bdsc; bb->GetDesc(&bdsc);
    float W = (float)bdsc.Width, H = (float)bdsc.Height;
    const bool pm = (T.mode == 1);
    const bool mo = (T.mode == 2);
    const bool ll = !pm && !mo && isLaLiga(T.comp);
    const bool llm = mo && isLaLiga(T.comp);   // MOTM card in the LaLiga skin
    const int msk = mo ? motmSkinOf(T.comp) : 0;   // MOTM skin: 2 Serie A, 3 Bundesliga, 4 Ligue 1
    const int tsk = (!pm && !mo) ? motmSkinOf(T.comp) : 0;   // table skin: 2 Serie A, 3 Bundesliga, 4 Ligue 1
    const float dw = TDW;      // classic PL table, LaLiga and prematch card all share the TDW width
    float ps = (g_tcfg.width / dw) * (H / 1080.f);
    const int psk = pm ? motmSkinOf(T.comp) : 0;   // preview skin: 1 LaLiga, 2-4 Serie A / Bundesliga / Ligue 1
    float dh = pm ? (psk >= 1 ? PMS_H : PM_H) : (mo ? motmHeight(msk, (int)T.rows.size()) : (tsk >= 2 ? tableSkinHeight((int)T.rows.size()) : tableHeight((int)T.rows.size(), ll)));
    int pw = (int)std::ceil(dw * ps), ph = (int)std::ceil(dh * ps);
    double tA = (double)(GetTickCount64() - T.tA0);
    if (pw < 16 || ph < 16) { bb->Release(); return; }

    bool animating = mo ? (tA < 1400) : (!pm && tA < T_ANIM_END + 2000);
    // Row animation is time-based, so repainting at anim_fps (default 30) instead of every frame looks the same and halves the CPU cost.
    const long long nowMs = steadyMs();
    const bool paintDue = !animating || g_animIntervalMs <= 0 || (nowMs - g_lastTPaint) >= g_animIntervalMs;
    if (dirty || pw != g_tW || ph != g_tH || !g_srvT || (animating && paintDue)) {
        g_lastTPaint = nowMs;
        if (pw != g_tW || ph != g_tH || !g_texT) {
            rel(g_srvT); rel(g_texT);
            D3D11_TEXTURE2D_DESC td = {}; td.Width = pw; td.Height = ph; td.MipLevels = 1; td.ArraySize = 1;
            td.Format = DXGI_FORMAT_B8G8R8A8_UNORM; td.SampleDesc.Count = 1; td.Usage = D3D11_USAGE_DEFAULT; td.BindFlags = D3D11_BIND_SHADER_RESOURCE;
            if (FAILED(g_dev->CreateTexture2D(&td, nullptr, &g_texT)) || FAILED(g_dev->CreateShaderResourceView(g_texT, nullptr, &g_srvT))) {
                rel(g_srvT); rel(g_texT); bb->Release(); seterr("table texture failed");
                EnterCriticalSection(&g_cs); g_tbl.active = false; LeaveCriticalSection(&g_cs); return;
            }
            g_tW = pw; g_tH = ph;
        }
        if (!g_tbmp || g_tbmpW != pw || g_tbmpH != ph) {
            delete g_tbmp; g_tbmp = new Bitmap(pw, ph, PixelFormat32bppPARGB); g_tbmpW = pw; g_tbmpH = ph;
            if (g_tbmp->GetLastStatus() != Ok) { delete g_tbmp; g_tbmp = nullptr; g_tbmpW = g_tbmpH = 0; bb->Release(); return; }
        }
        Bitmap& bmp = *g_tbmp;
        { Graphics gc(&bmp); gc.Clear(Color(0, 0, 0, 0)); }
        { int sk = motmSkinOf(T.comp); g_badgeDir = sk == 1 ? L"laliga_badge" : (sk == 2 ? L"seriea_badge" : (sk == 3 ? L"bundesliga_badge" : (sk == 4 ? L"ligue1_badge" : L""))); g_crestRing = Color(255, 90, 20, 110); g_crestInk = Color(255, 74, 13, 102); }   // per-league crest folder (optional PNGs named <club id>.png)
        { Graphics g(&bmp); g.ScaleTransform(ps, ps); if (pm) { if (psk >= 1) paintPrematchSkin(g, T, psk); else paintPrematch(g, T); } else if (mo) { if (msk >= 2) paintMotmSkin(g, T, tA, msk); else if (llm) paintMotmLL(g, T, tA); else paintMotm(g, T, tA); } else if (tsk >= 2) paintTableSkin(g, T, tA, tsk); else if (ll) paintTableLL(g, T, tA); else paintTable(g, T, tA); }   // old Premier League table (was paintTablePL: laggy)
        BitmapData bd; Rect rc(0, 0, pw, ph);
        if (bmp.LockBits(&rc, ImageLockModeRead, PixelFormat32bppPARGB, &bd) == Ok) {
            if (bd.Stride > 0) {
                g_ctx->UpdateSubresource(g_texT, 0, nullptr, bd.Scan0, (UINT)bd.Stride, 0);   // straight from GDI+ memory
                bmp.UnlockBits(&bd);
            } else {
                std::vector<unsigned char> buf((size_t)pw * ph * 4);
                for (int y = 0; y < ph; y++) memcpy(&buf[(size_t)y * pw * 4], (unsigned char*)bd.Scan0 + (ptrdiff_t)y * bd.Stride, (size_t)pw * 4);
                bmp.UnlockBits(&bd);
                g_ctx->UpdateSubresource(g_texT, 0, nullptr, buf.data(), (UINT)pw * 4, 0);
            }
            EnterCriticalSection(&g_cs); if (g_tbl.tA0 == T.tA0) g_tbl.dirty = false; LeaveCriticalSection(&g_cs);
        }
    }

    ID3D11RenderTargetView* rtv = nullptr;
    if (FAILED(g_dev->CreateRenderTargetView(bb, nullptr, &rtv)) || !rtv) { bb->Release(); return; }
    bb->Release();

    // slide in from the left + fade, hold, slide out
    const double T_IN = 380, T_OUT = 380;
    float a = (float)(g_cfg.opacity / 100.0), off = 0.f;
    if (t < T_IN)               { double k = t / T_IN; k = 1 - (1 - k) * (1 - k); off = (float)((k - 1) * (pw * 0.35)); a *= (float)k; }
    else if (t > T.dur - T_OUT) { double k = std::max(0.0, (T.dur - t) / T_OUT); off = (float)((k - 1) * (pw * 0.35)); a *= (float)k; }
    float s = H / 1080.f;
    float x = g_tcfg.left * s + off;
    float y = H - g_tcfg.bottom * s - ph;
    drawQuad(rtv, g_srvT, W, H, x, y, (float)pw, (float)ph, a);
    rel(rtv);
}

static std::vector<std::string> splitStr(const std::string& s, char d) {
    std::vector<std::string> out; size_t st = 0;
    for (;;) { size_t p = s.find(d, st); if (p == std::string::npos) { out.push_back(s.substr(st)); break; } out.push_back(s.substr(st, p - st)); st = p + 1; }
    return out;
}

// ---- idle crest warm-up: decode + pre-scale badge PNGs ~10/s while no card is on screen, so the first table never pays for it.
static std::vector<std::wstring> g_warmQ; static size_t g_warmI = 0; static bool g_warmInit = false; static long long g_warmNext = 0;
// Heavy first-use work, one item per idle tick: shaders, font, lion halos, league logos.
static void warmLion(float boxW, float boxH) {
    Image* lion = cachedImg(L"epl_badges\\premier_league_lion.png");
    if (!lion) return;
    float w = (float)lion->GetWidth(), h = (float)lion->GetHeight(), sc = std::min(boxW / w, boxH / h);
    Bitmap dummy(1, 1, PixelFormat32bppPARGB); Graphics g(&dummy);
    drawLionHalo(g, lion, 0.f, 0.f, w * sc, h * sc);
}
static int g_warmStage = 0;
static bool warmAssets(IDXGISwapChain* sc) {
    static const wchar_t* logos[] = { L"logos\\la_liga.png", L"logos\\serie_a.png", L"logos\\bundesliga.png", L"logos\\ligue_1.png",
                                      L"logos\\championship.png", L"logos\\league_one.png", L"logos\\league_two.png" };
    const int nLogos = (int)(sizeof(logos) / sizeof(logos[0]));
    if (g_warmStage >= 4 + nLogos) return false;
    if (g_warmStage == 0) ensureDev(sc);
    else if (g_warmStage == 1) pickFamily();
    else if (g_warmStage == 2) warmLion(70.f, 84.f);   // goal card
    else if (g_warmStage == 3) warmLion(40.f, 34.f);   // table / preview / MOTM header
    else cachedImg(logos[g_warmStage - 4]);
    g_warmStage++;
    return true;
}

static void warmStep(IDXGISwapChain* sc) {
    if (g_warmInit && g_warmI >= g_warmQ.size()) return;
    long long now = steadyMs();
    if (now < g_warmNext) return;
    g_warmNext = now + 100;
    if (warmAssets(sc)) return;
    if (!g_warmInit) {
        g_warmInit = true;
        const wchar_t* dirs[] = { L"epl_badges", L"laliga_badge", L"seriea_badge", L"bundesliga_badge", L"ligue1_badge" };
        for (const wchar_t* d : dirs) {
            WIN32_FIND_DATAW fd; HANDLE h = FindFirstFileW((g_root + d + L"\\*.png").c_str(), &fd);
            if (h == INVALID_HANDLE_VALUE) continue;
            do { if (fd.cFileName[0] >= L'0' && fd.cFileName[0] <= L'9') g_warmQ.push_back(std::wstring(d) + L"\\" + fd.cFileName); } while (FindNextFileW(h, &fd));
            FindClose(h);
        }
        return;
    }
    cachedCrest(g_warmQ[g_warmI++]);
}

// ---- draw-cost statistics (read from Lua through glpl_perf_take)
struct FrameStat { double sum = 0, mx = 0; int n = 0, over = 0; };
static FrameStat g_fs;
static void fsAdd(double ms) {
    EnterCriticalSection(&g_cs);
    g_fs.sum += ms; g_fs.n++; if (ms > g_fs.mx) g_fs.mx = ms; if (ms > 2.0) g_fs.over++;
    LeaveCriticalSection(&g_cs);
}

static HRESULT STDMETHODCALLTYPE hkPresent(IDXGISwapChain* sc, UINT sync, UINT flags) {
    static bool busy = false;
    if (!busy && sc == g_sc && !(flags & DXGI_PRESENT_TEST)) {
        busy = true;
        const bool did = g_card.active || g_tbl.active;
        const double t0 = did ? steadyMsF() : 0.0;
        if (g_card.active) drawCard(sc);
        if (g_tbl.active) drawTable(sc);
        if (did) fsAdd(steadyMsF() - t0); else warmStep(sc);
        busy = false;
    }
    return g_orig(sc, sync, flags);
}

// ---------------------------------------------------------------- exports
static void readCfg() {
    std::wstring ini = g_root + L"plfeed.ini";
    wchar_t pos[32] = L"top_right";
    GetPrivateProfileStringW(L"plfeed", L"position", L"top_right", pos, 32, ini.c_str());
    g_cfg.right = (wcscmp(pos, L"top_left") != 0);
    g_cfg.width = std::max(200, std::min(900, (int)GetPrivateProfileIntW(L"plfeed", L"width", 450, ini.c_str())));
    g_cfg.top = (int)GetPrivateProfileIntW(L"plfeed", L"top", 70, ini.c_str());
    g_cfg.margin = (int)GetPrivateProfileIntW(L"plfeed", L"side_margin", 16, ini.c_str());
    g_cfg.opacity = std::max(10, std::min(100, (int)GetPrivateProfileIntW(L"plfeed", L"opacity_percent", 100, ini.c_str())));
    { int fps = std::max(0, std::min(240, (int)GetPrivateProfileIntW(L"plfeed", L"anim_fps", 30, ini.c_str()))); g_animIntervalMs = fps > 0 ? 1000 / fps : 0; }
    std::wstring c2 = g_root + L"config.ini";
    g_tcfg.left = (int)GetPrivateProfileIntW(L"epl_table", L"left", 26, c2.c_str());
    g_tcfg.bottom = (int)GetPrivateProfileIntW(L"epl_table", L"bottom", 110, c2.c_str());
    g_tcfg.width = std::max(240, std::min(1100, (int)GetPrivateProfileIntW(L"epl_table", L"width", 517, c2.c_str())));
}

extern "C" {

__declspec(dllexport) int glpl_init(unsigned long long swap_chain, const char* root_dir) {
    if (g_hooked) return 1;
    if (!g_csInit) { InitializeCriticalSection(&g_cs); g_csInit = true; }
    if (!swap_chain) { seterr("null swap chain"); return 0; }
    g_root = widen(root_dir);
    if (!g_root.empty() && g_root.back() != L'\\' && g_root.back() != L'/') g_root += L'\\';
    readCfg();
    if (!g_gdiplusOn) {
        GdiplusStartupInput in; if (GdiplusStartup(&g_gdiplusToken, &in, nullptr) != Ok) { seterr("GdiplusStartup failed"); return 0; }
        g_gdiplusOn = true;
    }
    g_sc = (IDXGISwapChain*)swap_chain;
    g_vt = *(void***)g_sc;
    if (!g_vt) { seterr("bad swap chain vtable"); return 0; }
    g_orig = (PresentFn)g_vt[8];
    DWORD oldp;
    if (!VirtualProtect(&g_vt[8], sizeof(void*), PAGE_EXECUTE_READWRITE, &oldp)) { seterr("VirtualProtect failed"); return 0; }
    g_vt[8] = (void*)hkPresent;
    VirtualProtect(&g_vt[8], sizeof(void*), oldp, &oldp);
    g_hooked = true;
    return 1;
}

__declspec(dllexport) int glpl_push(const char* kind, const char* home, const char* away, int hs, int as,
                                    const char* detail, int duration_ms, int home_id, int away_id, int side) {
    if (!g_hooked) return 0;
    Card c;
    EnterCriticalSection(&g_cs); c.comp = g_nextComp; g_nextComp.clear(); LeaveCriticalSection(&g_cs);
    c.kind = upper(widen(kind)); c.home = widen(home); c.away = widen(away);
    std::wstring d = widen(detail);
    size_t p = d.find(L" | ");
    if (p != std::wstring::npos) { c.main = d.substr(0, p); c.tag = d.substr(p + 3); } else c.main = d;
    c.hs = hs; c.as = as; c.hid = home_id; c.aid = away_id; c.side = side;
    c.dur = duration_ms > 1200 ? duration_ms : 1200;
    c.t0 = GetTickCount64(); c.active = true; c.dirty = true;
    EnterCriticalSection(&g_cs); g_card = c; LeaveCriticalSection(&g_cs);
    return 1;
}

__declspec(dllexport) void glpl_set_comp(const char* comp) {
    if (!g_csInit || !comp) return;
    std::wstring w = widen(comp);
    EnterCriticalSection(&g_cs); g_nextComp = w; LeaveCriticalSection(&g_cs);
}

__declspec(dllexport) int glpl_perf_take(double* out_max_avg, int* out_over) {
    if (!g_csInit) return 0;
    EnterCriticalSection(&g_cs); FrameStat st = g_fs; g_fs = FrameStat(); LeaveCriticalSection(&g_cs);
    if (out_max_avg) { out_max_avg[0] = st.mx; out_max_avg[1] = st.n ? st.sum / st.n : 0.0; }
    if (out_over) *out_over = st.over;
    return st.n;
}

__declspec(dllexport) void glpl_clear(void) {
    if (!g_csInit) return;
    EnterCriticalSection(&g_cs); g_card.active = false; g_tbl.active = false; LeaveCriticalSection(&g_cs);
}


__declspec(dllexport) int glpl_table_push(const char* comp, const char* title, int matchday, const char* data, int duration_ms) {
    if (!g_hooked || !data) return 0;
    Table T;
    T.comp = widen(comp); T.title = widen(title); T.md = matchday; T.dur = duration_ms > 1500 ? duration_ms : 1500;
    for (auto& line : splitStr(data, '\n')) {
        if (line.empty()) continue;
        auto f = splitStr(line, '|');
        if (f.size() < 7) continue;
        TRow r;
        r.id = atoi(f[0].c_str()); r.pos = atoi(f[1].c_str()); r.name = widen(f[2].c_str());
        r.p = atoi(f[3].c_str()); r.gd = atoi(f[4].c_str()); r.pts = atoi(f[5].c_str()); r.move = atoi(f[6].c_str());
        if (f.size() > 7) r.gf = atoi(f[7].c_str());
        if (f.size() > 8) r.hl = atoi(f[8].c_str());
        if (f.size() > 9) r.score = widen(f[9].c_str());
        T.rows.push_back(r);
    }
    if (T.rows.size() < 2 || T.rows.size() > 8) return 0;
    std::sort(T.rows.begin(), T.rows.end(), [](const TRow& a, const TRow& b) { return a.pos < b.pos; });
    ULONGLONG now = GetTickCount64();
    EnterCriticalSection(&g_cs);
    // previous positions -> rows animate from there
    if (g_snapComp != T.comp || now - g_snapTick > 30ull * 60 * 1000) g_snap.clear();
    for (auto& r : T.rows) {
        auto it = g_snap.find(r.id);
        if (it != g_snap.end()) {
            r.oldPos = (float)it->second.pos;
            r.ptsUp = r.pts > it->second.pts;
            r.up = r.ptsUp || r.pos < it->second.pos;
        }
    }
    for (auto& r : T.rows) g_snap[r.id] = { r.pos, r.pts, r.gd };
    g_snapComp = T.comp; g_snapTick = now;
    if (g_tbl.active && g_tbl.mode == 0 && g_tbl.comp == T.comp && (double)(now - g_tbl.t0) < (double)g_tbl.dur - 450.0) {
        // card already visible: no new slide-in, just glide the rows and extend the display time
        T.t0 = g_tbl.t0; T.dur = (int)(now - g_tbl.t0) + T.dur;
    } else T.t0 = now;
    T.tA0 = now;
    T.active = true; T.dirty = true;
    g_tbl = T;
    LeaveCriticalSection(&g_cs);
    return 1;
}

// data lines: "T|id|name|pos|pts|p|gd|form" (home first, then away) and "H|head-to-head text|WLWDW"
//   (the optional 3rd field = last meetings from the HOME club's view, oldest -> newest, drawn as dots)
__declspec(dllexport) const char* glpl_version(void) { return "Goal Rush goalrush_pl 9.0 - created by mmatcha97"; }

__declspec(dllexport) int glpl_prematch_push(const char* comp, const char* title, int matchday, const char* data, int duration_ms) {
    if (!g_hooked || !data) return 0;
    Table T; T.mode = 1;
    T.comp = widen(comp); T.title = widen(title); T.md = matchday; T.dur = duration_ms > 2500 ? duration_ms : 2500;
    for (auto& line : splitStr(data, '\n')) {
        if (line.empty()) continue;
        auto f = splitStr(line, '|');
        if (f.size() >= 2 && f[0] == "H") { T.h2h = widen(f[1].c_str()); if (f.size() > 2) T.h2hForm = widen(f[2].c_str()); continue; }
        if (f.size() < 7 || f[0] != "T") continue;
        TRow r;
        r.id = atoi(f[1].c_str()); r.name = widen(f[2].c_str()); r.pos = atoi(f[3].c_str());
        r.pts = atoi(f[4].c_str()); r.p = atoi(f[5].c_str()); r.gd = atoi(f[6].c_str());
        if (f.size() > 7) r.form = widen(f[7].c_str());
        T.rows.push_back(r);
    }
    if (T.rows.size() != 2) return 0;
    ULONGLONG now = GetTickCount64();
    T.t0 = now; T.tA0 = now; T.active = true; T.dirty = true;
    EnterCriticalSection(&g_cs); g_tbl = T; LeaveCriticalSection(&g_cs);
    return 1;
}


// MOTM card (race, or final when minute <= 0 -> header shows "FT"). data lines: "club_id|player|goals|assists|shots|rating" (best first, 3-6 rows; row 1 = leader)
__declspec(dllexport) int glpl_motm_push(const char* comp, const char* title, int minute, const char* data, int duration_ms) {
    if (!g_hooked || !data) return 0;
    Table T; T.mode = 2;
    T.comp = widen(comp); T.title = widen(title); T.md = minute; T.dur = duration_ms > 2500 ? duration_ms : 2500;
    int pos = 0;
    for (auto& line : splitStr(data, '\n')) {
        if (line.empty()) continue;
        auto f = splitStr(line, '|');
        if (f.size() < 6) continue;
        TRow r; r.pos = ++pos;
        r.id = atoi(f[0].c_str()); r.name = widen(f[1].c_str());
        r.p = atoi(f[2].c_str()); r.gd = atoi(f[3].c_str()); r.gf = atoi(f[4].c_str()); r.score = widen(f[5].c_str());
        r.hl = (pos == 1);
        T.rows.push_back(r);
    }
    if (T.rows.size() < 3 || T.rows.size() > 6) return 0;
    ULONGLONG now = GetTickCount64();
    T.t0 = now; T.tA0 = now; T.active = true; T.dirty = true;
    EnterCriticalSection(&g_cs); g_tbl = T; LeaveCriticalSection(&g_cs);
    return 1;
}

__declspec(dllexport) void glpl_table_clear(void) {
    if (!g_csInit) return;
    EnterCriticalSection(&g_cs); g_tbl.active = false; LeaveCriticalSection(&g_cs);
}

__declspec(dllexport) const char* glpl_error(void) { return g_err; }

}
