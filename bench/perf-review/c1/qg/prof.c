#define _GNU_SOURCE
#include <signal.h>
#include <sys/time.h>
#include <ucontext.h>
#include <stdio.h>
#include <stdlib.h>
#include <link.h>
static unsigned long pc[400000]; static volatile int n; static unsigned long base;
static void h(int s, siginfo_t* i, void* u) { (void)s; (void)i; if (n < 400000) pc[n++] = ((ucontext_t*)u)->uc_mcontext.gregs[REG_RIP]; }
static int cb(struct dl_phdr_info* i, size_t z, void* d) { (void)z; (void)d; base = i->dlpi_addr; return 1; }
static void done(void) { struct itimerval t = {{0,0},{0,0}}; setitimer(ITIMER_PROF, &t, 0); FILE* f = fopen(getenv("PROF_OUT"), "w"); for (int k = 0; k < n; k++) fprintf(f, "%lx\n", pc[k] - base); fclose(f); }
__attribute__((constructor)) static void go(void) { dl_iterate_phdr(cb, 0); struct sigaction a = {0}; a.sa_sigaction = h; a.sa_flags = SA_SIGINFO | SA_RESTART; sigaction(SIGPROF, &a, 0); struct itimerval t = {{0,500},{0,500}}; setitimer(ITIMER_PROF, &t, 0); atexit(done); }
