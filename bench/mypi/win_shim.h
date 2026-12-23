/* Windows (mingw-w64 ucrt) stand-ins for the POSIX calls the myPi C sources use
   outside the compute loop. Force-included; the sources themselves are unmodified.
   POSIX rename() replaces an existing file; the Windows one refuses, so remove first. */
#include <stdio.h>
#include <io.h>
#include <malloc.h>
#define fsync _commit
#define aligned_alloc(a, s) _aligned_malloc((s), (a))
#define _SC_NPROCESSORS_ONLN 0
#define sysconf(x) 8L
static inline int shim_rename(const char *from, const char *to) { remove(to); return rename(from, to); }
#define rename shim_rename
