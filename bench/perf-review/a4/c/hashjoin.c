/* hashjoin, expert C: counting-sort CSR over the right keys, the right amounts stored in bucket order,
 * total and fingerprint in the probe pass. */
#include "common.h"
enum { n = 2003, m = 1009, nk = 401 };
int main(void) {
    double t0 = now();
    int64_t* lk = mem(8 * n), *la = mem(8 * n), *rk = mem(8 * m), *ra = mem(8 * m);
    for (int64_t i = 0; i < n; i++) { lk[i] = (int64_t)floor(lcg(i, 10000019, 0, nk)); la[i] = (int64_t)floor(lcg(i, 20000038, 0, 1024)); }
    for (int64_t j = 0; j < m; j++) { rk[j] = (int64_t)floor(lcg(j, 30000057, 0, nk)); ra[j] = (int64_t)floor(lcg(j, 40000076, 0, 1024)); }
    double t1 = now();
    int32_t off[nk + 2] = {0}; int64_t pay[m];
    for (int j = 0; j < m; j++) off[rk[j] + 2]++;
    for (int k = 0; k < nk; k++) off[k + 2] += off[k + 1];
    for (int j = 0; j < m; j++) pay[off[rk[j] + 1]++] = ra[j];
    size_t nj = 0;
    for (int i = 0; i < n; i++) nj += off[lk[i] + 1] - off[lk[i]];
    int64_t* out = mem(8 * nj), total = 0, fp = 0; size_t q = 0;
    for (int i = 0; i < n; i++)
        for (int t = off[lk[i]]; t < off[lk[i] + 1]; t++) {
            int64_t v = la[i] * pay[t];
            out[q++] = v; total += v; fp = (3 * fp + v) % 1000000007;
        }
    double cs = (double)total + (double)nj + (double)fp;
    KEEP(out);
    double t2 = now();
    int64_t s = 0;
    for (int i = 0; i < n; i++) s += lk[i] + la[i];
    for (int j = 0; j < m; j++) s += rk[j] + ra[j];
    double t3 = now();
    report("hashjoin", t0, t2 - t1, t3, cs, (double)s);
}
