/* pagewatch.so (LD_PRELOAD): which large blocks does a program allocate, and how much of each has it WRITTEN?
 * For every malloc / calloc / aligned_alloc / posix_memalign / mmap block of 256 KB or more, when it is freed or at the end of the
 * program, one line on stderr: its size and the part of it that is private memory of the process. An anonymous page that was never
 * touched is absent, and one that was only read is the kernel's shared zero page (not "exclusively mapped" in /proc/self/pagemap), so
 * what is counted has been written. Huge pages are switched off for the process, so the count is exact to 4 KB. Not for timings.
 *   gcc -O2 -shared -fPIC -o pagewatch.so pagewatch.c -ldl */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <unistd.h>
static size_t big = 256u * 1024;   /* PAGEWATCH_MIN=<bytes> changes it */
#define MAX 65536
static struct { char *p; size_t n; int live; } T[MAX];
static int nt; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER; static __thread int in; static int pm = -1;
static void *(*r_malloc)(size_t), *(*r_calloc)(size_t, size_t), *(*r_aligned)(size_t, size_t), *(*r_mmap)(void *, size_t, int, int, int, off_t);
static int (*r_pma)(void **, size_t, size_t), (*r_munmap)(void *, size_t); static void (*r_free)(void *);
static char early[65536]; static size_t used;
static void init(void) {
    if (r_free) return;
    in++; r_malloc = dlsym(RTLD_NEXT, "malloc"); r_calloc = dlsym(RTLD_NEXT, "calloc"); r_aligned = dlsym(RTLD_NEXT, "aligned_alloc");
    r_mmap = dlsym(RTLD_NEXT, "mmap"); r_pma = dlsym(RTLD_NEXT, "posix_memalign"); r_munmap = dlsym(RTLD_NEXT, "munmap");
    r_free = dlsym(RTLD_NEXT, "free"); const char *m = getenv("PAGEWATCH_MIN"); if (m) big = strtoul(m, 0, 10); prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0); pm = open("/proc/self/pagemap", O_RDONLY); in--;
}
__attribute__((constructor)) static void start(void) { init(); }
static size_t written(char *p, size_t n) {
    size_t a = (uintptr_t)p / 4096, b = ((uintptr_t)p + n + 4095) / 4096, c = 0; uint64_t e[512];
    while (a < b) { size_t k = b - a < 512 ? b - a : 512; ssize_t g = pread(pm, e, k * 8, (off_t)(a * 8)); if (g <= 0) break;
        for (ssize_t i = 0; i < g / 8; i++) c += (e[i] >> 63 & 1) && (e[i] >> 56 & 1);
        a += g / 8; }
    return c * 4096;
}
static void say(int i, const char *when) {
    char b[160]; int k = snprintf(b, sizeof b, "[pagewatch] %9.2f MB block, %9.2f MB written, %s\n", T[i].n / 1048576.0, written(T[i].p, T[i].n) / 1048576.0, when);
    if (write(2, b, k) < 0) return;
}
static void *add(void *p, size_t n) {
    if (p && p != MAP_FAILED && n >= big && !in) { pthread_mutex_lock(&mu); if (nt < MAX) { T[nt].p = p; T[nt].n = n; T[nt++].live = 1; } pthread_mutex_unlock(&mu); }
    return p;
}
static void drop(void *p) {
    if (!p || in) return;
    pthread_mutex_lock(&mu);
    for (int i = nt - 1; i >= 0; i--) if (T[i].live && T[i].p == p) { say(i, "then freed"); T[i].live = 0; break; }
    pthread_mutex_unlock(&mu);
}
__attribute__((destructor)) static void stop(void) { for (int i = 0; i < nt; i++) if (T[i].live) say(i, "live at the end"); }
void *malloc(size_t n) { if (!r_malloc) init(); in++; void *p = r_malloc(n); in--; return add(p, n); }
void *calloc(size_t a, size_t b) {
    if (!r_calloc) { if (in) { void *p = early + used; used += (a * b + 63) & ~63ul; return p; } init(); }
    in++; void *p = r_calloc(a, b); in--; return add(p, a * b); }
void *aligned_alloc(size_t al, size_t n) { init(); in++; void *p = r_aligned(al, n); in--; return add(p, n); }
void *memalign(size_t al, size_t n) { return aligned_alloc(al, n); }
int posix_memalign(void **o, size_t al, size_t n) { init(); in++; int r = r_pma(o, al, n); in--; if (!r) add(*o, n); return r; }
void *mmap(void *a, size_t n, int pr, int fl, int fd, off_t o) { init(); void *p = r_mmap(a, n, pr, fl, fd, o); if (fl & MAP_ANONYMOUS) add(p, n); return p; }
int munmap(void *p, size_t n) { init(); drop(p); return r_munmap(p, n); }
void free(void *p) { if ((char *)p >= early && (char *)p < early + sizeof early) return; init(); drop(p); in++; r_free(p); in--; }
