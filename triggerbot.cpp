// ============================================================================
//  Valorant External Aim Assist - legit, light, not noticeable
//  File name: triggerbot.cpp
// ============================================================================

#define WIN32_LEAN_AND_MEAN
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif

#include <windows.h>
#include <mmsystem.h>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <cstdint>
#include <cmath>

#ifdef _MSC_VER
#pragma comment(lib, "user32.lib")
#pragma comment(lib, "gdi32.lib")
#pragma comment(lib, "winmm.lib")
#pragma comment(lib, "ole32.lib")
#endif

// --------------------------------- CONFIG -----------------------------------
#define ENEMY_COLOR     1    // 1 = Purple RGB(250,100,250), 2 = Yellow RGB(255,255,0)
#define COLOR_TOLERANCE 65
#define SCAN_RADIUS     100  // مجال الرؤية حول الكروسهير (بكسيل)
#define MIN_PIXELS      5    // أقل عدد بكسلات هدف لتفعيل المساعدة

// إعدادات "Legit" تجعلها غير ملحوظة
#define AIM_SMOOTH      0.20f    // 0.01 بطيء جداً، 1.0 נגع فوري (لا تستخدم 1.0)
#define AIM_MAX_SPEED   6        // أقصى تحريك للإطار الواحد
#define AIM_DEADZONE    8        // لا يضغط إذا كان الهدف أبعد من هذا
#define CLICK_DELAY_MIN 15       // تأخير عشوائي قبل الضغط (مللي ثانية)
#define CLICK_DELAY_MAX 45
#define SHOT_HOLD       15
#define SHOT_COOLDOWN   140      // وقفة بين الطلقات
#define BURST_COUNT     3        // عدد الطلقات كل دفعة
#define BURST_GAP       25       // فاصل بين الطلقات داخل الدفعة

#define OFFSET_X        0
#define OFFSET_Y        0

#define KEY_TOGGLE      VK_F8
#define KEY_SAMPLE      VK_F9
#define KEY_QUIT        VK_F10
// ----------------------------------------------------------------------------

#if ENEMY_COLOR == 1
static const int TARGET_R = 250, TARGET_G = 100, TARGET_B = 250;
#elif ENEMY_COLOR == 2
static const int TARGET_R = 255, TARGET_G = 255, TARGET_B = 0;
#else
#error "ENEMY_COLOR must be 1 (Purple) or 2 (Yellow)"
#endif

static const int SCAN_SIZE = SCAN_RADIUS * 2 + 1;

// -------------------- Interception API ------------------
#define INTERCEPTION_MAX_KEYBOARD 10
#define INTERCEPTION_MAX_MOUSE    10
#define INTERCEPTION_MOUSE(i)     (INTERCEPTION_MAX_KEYBOARD + (i) + 1)

typedef void* InterceptionContext;
typedef int   InterceptionDevice;

enum {
    INTERCEPTION_MOUSE_LEFT_BUTTON_DOWN = 0x001,
    INTERCEPTION_MOUSE_LEFT_BUTTON_UP   = 0x002
};

typedef struct {
    unsigned short state;
    unsigned short flags;
    short          rolling;
    int            x;
    int            y;
    unsigned int   information;
} InterceptionMouseStroke;

typedef char InterceptionStroke[sizeof(InterceptionMouseStroke)];

typedef InterceptionContext (*PFN_create_context)(void);
typedef void                (*PFN_destroy_context)(InterceptionContext);
typedef int                 (*PFN_send)(InterceptionContext, InterceptionDevice, const InterceptionStroke*, unsigned int);
typedef unsigned int        (*PFN_get_hardware_id)(InterceptionContext, InterceptionDevice, void*, unsigned int);

static PFN_create_context  ic_create_context  = nullptr;
static PFN_destroy_context ic_destroy_context = nullptr;
static PFN_send            ic_send            = nullptr;
typedef unsigned int (*PFN_get_hardware_id2)(InterceptionContext, InterceptionDevice, void*, unsigned int);
static PFN_get_hardware_id2 ic_get_hardware_id = nullptr;

static bool loadInterception(void) {
    HMODULE dll = LoadLibraryA("interception.dll");
    if (!dll) {
        char exePath[MAX_PATH] = {0};
        DWORD n = GetModuleFileNameA(nullptr, exePath, MAX_PATH);
        if (n > 0) {
            char* slash = strrchr(exePath, '\\');
            if (slash) {
                strcpy(slash + 1, "interception.dll");
                dll = LoadLibraryA(exePath);
            }
        }
    }
    if (!dll) {
        printf("ERROR: cannot load interception.dll (x64).\n");
        return false;
    }
    ic_create_context  = reinterpret_cast<PFN_create_context>(GetProcAddress(dll, "interception_create_context"));
    ic_destroy_context = reinterpret_cast<PFN_destroy_context>(GetProcAddress(dll, "interception_destroy_context"));
    ic_send            = reinterpret_cast<PFN_send>(GetProcAddress(dll, "interception_send"));
    ic_get_hardware_id = reinterpret_cast<PFN_get_hardware_id2>(GetProcAddress(dll, "interception_get_hardware_id"));
    if (!ic_create_context || !ic_destroy_context || !ic_send || !ic_get_hardware_id) {
        printf("ERROR: interception.dll missing expected functions (use x64 build).\n");
        return false;
    }
    return true;
}

// ------------------------------- Globals ------------------------------------
static InterceptionContext g_ctx      = nullptr;
static InterceptionDevice  g_mouse    = 0;
static HDC                 g_screenDC = nullptr;
static HDC                 g_memDC    = nullptr;
static HBITMAP             g_dib      = nullptr;
static HGDIOBJ             g_oldBmp   = nullptr;
static void*               g_bits     = nullptr;
static uint32_t            g_rng      = 0x1234567u;
static int                 g_shots    = 0;
static HWND                g_fgHwnd   = nullptr;
static bool                g_fgIsVal  = false;

static uint32_t nextRand(void) {
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 17;
    g_rng ^= g_rng << 5;
    return g_rng;
}

static int randRange(int lo, int hi) {
    return lo + (int)(nextRand() % (uint32_t)(hi - lo + 1));
}

static inline bool isTargetPixel(int r, int g, int b) {
    return abs(r - TARGET_R) <= COLOR_TOLERANCE &&
           abs(g - TARGET_G) <= COLOR_TOLERANCE &&
           abs(b - TARGET_B) <= COLOR_TOLERANCE;
}

static void crosshairCenter(int& cx, int& cy) {
    cx = GetSystemMetrics(SM_CXSCREEN) / 2 + OFFSET_X;
    cy = GetSystemMetrics(SM_CYSCREEN) / 2 + OFFSET_Y;
}

// يبحث عن مركز ألوان الهدف ضمن مجال الرؤية ويعيد إحداثياته على الشاشة
static bool findTarget(int cx, int cy, int& outX, int& outY) {
    if (!BitBlt(g_memDC, 0, 0, SCAN_SIZE, SCAN_SIZE, g_screenDC,
                cx - SCAN_RADIUS, cy - SCAN_RADIUS, SRCCOPY))
        return false;
    GdiFlush();

    const unsigned char* p = (const unsigned char*)g_bits;
    long totalX = 0, totalY = 0;
    int count = 0;
    const int total = SCAN_SIZE * SCAN_SIZE;

    for (int i = 0; i < total; ++i, p += 4) {
        int r = p[2], g = p[1], b = p[0];
        if (isTargetPixel(r, g, b)) {
            int px = (i % SCAN_SIZE) + (cx - SCAN_RADIUS);
            int py = (i / SCAN_SIZE) + (cy - SCAN_RADIUS);
            totalX += px;
            totalY += py;
            ++count;
        }
    }

    if (count < MIN_PIXELS) return false;

    outX = (int)(totalX / count);
    outY = (int)(totalY / count);
    return true;
}

static void moveMouseRelative(int x, int y) {
    INPUT input = {0};
    input.type = INPUT_MOUSE;
    input.mi.dwFlags = MOUSEEVENTF_MOVE;
    input.mi.dx = x;
    input.mi.dy = y;
    SendInput(1, &input, sizeof(INPUT));
}

static void sendLeftClick(void) {
    InterceptionMouseStroke s;
    memset(&s, 0, sizeof(s));
    s.state = INTERCEPTION_MOUSE_LEFT_BUTTON_DOWN;
    ic_send(g_ctx, g_mouse, reinterpret_cast<const InterceptionStroke*>(&s), 1);
    Sleep(SHOT_HOLD);
    memset(&s, 0, sizeof(s));
    s.state = INTERCEPTION_MOUSE_LEFT_BUTTON_UP;
    ic_send(g_ctx, g_mouse, reinterpret_cast<const InterceptionStroke*>(&s), 1);
    ++g_shots;
}

static bool isValorantForeground(void) {
    HWND fg = GetForegroundWindow();
    if (!fg) return false;
    if (fg == g_fgHwnd) return g_fgIsVal;

    g_fgHwnd = fg;
    g_fgIsVal = false;

    char title[256] = {0};
    GetWindowTextA(fg, title, sizeof(title) - 1);
    if (strstr(title, "VALORANT") != nullptr) {
        g_fgIsVal = true;
        return true;
    }

    DWORD pid = 0;
    GetWindowThreadProcessId(fg, &pid);
    if (pid != 0) {
        HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
        if (h) {
            char path[MAX_PATH] = {0};
            DWORD len = MAX_PATH;
            if (QueryFullProcessImageNameA(h, 0, path, &len)) {
                const char* exe = strrchr(path, '\\');
                exe = exe ? exe + 1 : path;
                if (_stricmp(exe, "VALORANT-Win64-Shipping.exe") == 0)
                    g_fgIsVal = true;
            }
            CloseHandle(h);
        }
    }
    return g_fgIsVal;
}

static bool keyTapped(int vk) {
    static bool wasDown[256] = {false};
    bool down = (GetAsyncKeyState(vk) & 0x8000) != 0;
    int idx = vk & 0xFF;
    bool tapped = down && !wasDown[idx];
    wasDown[idx] = down;
    return tapped;
}

static void sampleColors(void) {
    int cx, cy;
    crosshairCenter(cx, cy);
    enum { Q = 512 };
    static int cnt[Q], sr[Q], sg[Q], sb[Q];
    memset(cnt, 0, sizeof(cnt));
    memset(sr, 0, sizeof(sr));
    memset(sg, 0, sizeof(sg));
    memset(sb, 0, sizeof(sb));
    const int R = 16;
    for (int y = cy - R; y <= cy + R; ++y) {
        for (int x = cx - R; x <= cx + R; ++x) {
            COLORREF c = GetPixel(g_screenDC, x, y);
            if (c == CLR_INVALID) continue;
            int r = GetRValue(c), g = GetGValue(c), b = GetBValue(c);
            int mx = r > g ? (r > b ? r : b) : (g > b ? g : b);
            int mn = r < g ? (r < b ? r : b) : (g < b ? g : b);
            if (mx < 110 || (mx - mn) < 70) continue;
            int k = ((r >> 5) << 6) | ((g >> 5) << 3) | (b >> 5);
            ++cnt[k]; sr[k] += r; sg[k] += g; sb[k] += b;
        }
    }
    printf("[SAMPLE] vivid colors around the crosshair (top 4):\n");
    for (int n = 0; n < 4; ++n) {
        int best = -1;
        for (int i = 0; i < Q; ++i)
            if (cnt[i] > 0 && (best < 0 || cnt[i] > cnt[best])) best = i;
        if (best < 0) break;
        int c = cnt[best];
        printf("    RGB(%3d,%3d,%3d)  x%d\n", sr[best] / c, sg[best] / c, sb[best] / c, c);
        cnt[best] = 0;
    }
    printf("[SAMPLE] matching now: RGB(%d,%d,%d) +/- %d  (ENEMY_COLOR=%d)\n",
           TARGET_R, TARGET_G, TARGET_B, COLOR_TOLERANCE, ENEMY_COLOR);
}

int main(void) {
    SetProcessDPIAware();
    timeBeginPeriod(1);

    g_rng = (uint32_t)GetTickCount64() ^ ((uint32_t)GetCurrentProcessId() << 16) ^ 0x9E3779B9u;
    if (g_rng == 0) g_rng = 0x1234567u;

    printf("=====================================================\n");
    printf("  Valorant External Aim Assist - legit / light\n");
    printf("=====================================================\n");

    if (!loadInterception()) { timeEndPeriod(1); return 1; }

    g_ctx = ic_create_context();
    if (!g_ctx) {
        printf("ERROR: interception_create_context() failed.\n");
        printf("  Run as admin: install-interception.exe /install, then reboot.\n");
        timeEndPeriod(1);
        return 1;
    }

    for (int i = 0; i < INTERCEPTION_MAX_MOUSE; ++i) {
        InterceptionDevice dev = INTERCEPTION_MOUSE(i);
        wchar_t hwid[512];
        memset(hwid, 0, sizeof(hwid));
        unsigned int n = ic_get_hardware_id(g_ctx, dev, hwid,
                                            (unsigned int)(sizeof(hwid) - 2));
        if (n > 0) { g_mouse = dev; break; }
    }
    if (g_mouse == 0) {
        printf("ERROR: no mouse found through Interception.\n");
        ic_destroy_context(g_ctx);
        timeEndPeriod(1);
        return 1;
    }

    g_screenDC = GetDC(nullptr);
    g_memDC = CreateCompatibleDC(g_screenDC);
    BITMAPINFO bmi;
    memset(&bmi, 0, sizeof(bmi));
    bmi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bmi.bmiHeader.biWidth = SCAN_SIZE;
    bmi.bmiHeader.biHeight = -SCAN_SIZE;
    bmi.bmiHeader.biPlanes = 1;
    bmi.bmiHeader.biBitCount = 32;
    bmi.bmiHeader.biCompression = BI_RGB;
    g_dib = CreateDIBSection(g_screenDC, &bmi, DIB_RGB_COLORS, &g_bits, nullptr, 0);
    if (!g_memDC || !g_dib || !g_bits) {
        printf("ERROR: GDI init failed.\n");
        timeEndPeriod(1);
        return 1;
    }
    g_oldBmp = SelectObject(g_memDC, g_dib);

    int cx, cy;
    crosshairCenter(cx, cy);
    printf("Screen       : %d x %d  (crosshair pixel %d,%d)\n",
           GetSystemMetrics(SM_CXSCREEN), GetSystemMetrics(SM_CYSCREEN), cx, cy);
    printf("Color        : RGB(%d,%d,%d) +/- %d (%s)\n", TARGET_R, TARGET_G, TARGET_B,
           COLOR_TOLERANCE, ENEMY_COLOR == 1 ? "Purple preset" : "Yellow preset");
    printf("Scan         : %dx%d px around crosshair, need %d pixels\n", SCAN_SIZE, SCAN_SIZE, MIN_PIXELS);
    printf("Aim Smooth   : %.2f  MaxSpeed: %d  Deadzone: %d\n", AIM_SMOOTH, AIM_MAX_SPEED, AIM_DEADZONE);
    printf("Burst        : %d shots, %d ms gap, %d ms pause\n", BURST_COUNT, BURST_GAP, SHOT_COOLDOWN);
    printf("Hotkeys      : F8 toggle, F9 sample color, F10 quit\n");
    printf("Status       : OFF\n\n");
    SetConsoleTitleA("Valorant Aim Assist [Legit] - OFF");

    bool active = false;
    bool armed = false;
    ULONGLONG nextShotAt = 0;

    for (;;) {
        if (keyTapped(KEY_QUIT)) break;

        if (keyTapped(KEY_TOGGLE)) {
            active = !active;
            armed = false;
            printf("Assist: %s\n", active ? "ON" : "OFF");
            SetConsoleTitleA(active ? "Valorant Aim Assist [Legit] - ON"
                                    : "Valorant Aim Assist [Legit] - OFF");
        }

        if (keyTapped(KEY_SAMPLE)) sampleColors();

        if (!active || !isValorantForeground()) {
            armed = false;
            Sleep(1);
            continue;
        }

        ULONGLONG now = GetTickCount64();
        if (now < nextShotAt) { Sleep(1); continue; }

        if ((GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0) { armed = false; Sleep(1); continue; }

        int tx, ty;
        crosshairCenter(tx, ty);
        int targetX, targetY;

        if (findTarget(tx, ty, targetX, targetY)) {
            int dx = targetX - tx;
            int dy = targetY - ty;
            int dist = (int)sqrt((double)(dx * dx + dy * dy));

            if (dist <= AIM_DEADZONE) {
                // وصل الهدف — يطلق دفعة
                if (!armed) {
                    armed = true;
                    for (int i = 0; i < BURST_COUNT; ++i) {
                        Sleep(randRange(CLICK_DELAY_MIN, CLICK_DELAY_MAX));
                        sendLeftClick();
                        if (i < BURST_COUNT - 1) Sleep(BURST_GAP);
                    }
                    nextShotAt = GetTickCount64() + SHOT_COOLDOWN;
                }
            } else {
                // يحرك الماوس ببطء نحو الهدف (legit smoothing)
                int moveX = (int)(dx * AIM_SMOOTH);
                int moveY = (int)(dy * AIM_SMOOTH);

                int moveDist = (int)sqrt((double)(moveX * moveX + moveY * moveY));
                if (moveDist > AIM_MAX_SPEED) {
                    float scale = (float)AIM_MAX_SPEED / moveDist;
                    moveX = (int)(moveX * scale);
                    moveY = (int)(moveY * scale);
                }

                moveX += randRange(-1, 1);
                moveY += randRange(-1, 1);

                moveMouseRelative(moveX, moveY);
                armed = false;
            }
        } else {
            armed = false;
        }
        Sleep(1);
    }

    if (g_memDC) { SelectObject(g_memDC, g_oldBmp); DeleteDC(g_memDC); }
    if (g_dib) DeleteObject(g_dib);
    if (g_screenDC) ReleaseDC(nullptr, g_screenDC);
    if (g_ctx) ic_destroy_context(g_ctx);
    timeEndPeriod(1);
    printf("Exit. Shots fired: %d\n", g_shots);
    return 0;
}