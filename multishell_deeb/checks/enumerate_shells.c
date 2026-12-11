/* enumerate_shells: exact Fincke-Pohst enumerator outputting all half-vectors x in Z^n
 * with 1 <= x G x^T <= B (top nonzero coordinate positive).
 *
 * Uses the exact same input format, LDL^T pruning, SLACK = 0.5, XLIM guard, and exact 64-bit
 * integer Gram evaluation as upstream count_norms.c (kept unmodified).
 *
 * Output (stdout, binary int64_t records of length n + 1):
 *   For each half-vector: [q, x_0, x_1, ..., x_{n-1}]
 *   Trailing sentinel record: [0, total_half_vectors, 0, ..., 0]
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

#define MAXN 64
#define SLACK 0.5

static int n;
static long long G[MAXN][MAXN];
static long long B, XLIM;
static double mu[MAXN][MAXN], rdiag[MAXN];
static int64_t total_half = 0;

static void xfail(void) {
    fprintf(stderr, "enumerate_shells: coordinate limit exceeded\n");
    exit(3);
}

static void emit_vec(long long q, const long long *x_full) {
    int64_t rec[MAXN + 1];
    rec[0] = (int64_t)q;
    for (int i = 0; i < n; i++) {
        rec[i + 1] = (int64_t)x_full[i];
    }
    if (fwrite(rec, sizeof(int64_t), (size_t)(n + 1), stdout) != (size_t)(n + 1)) {
        fprintf(stderr, "enumerate_shells: stdout write failed\n");
        exit(4);
    }
    total_half++;
}

static void subtree(int top, const double *etop, const long long *lintop,
                    long long Qtop, double disttop, long long *x_full) {
    double e[MAXN][MAXN];
    long long lin[MAXN][MAXN];
    long long Q[MAXN + 1];
    double dist[MAXN + 1];
    long long x[MAXN];
    double c[MAXN];
    const double bound = (double)B + SLACK;
    int k = top;
    for (int j = 0; j <= top; j++) {
        e[top][j] = etop[j];
        lin[top][j] = lintop[j];
    }
    Q[top + 1] = Qtop;
    dist[top + 1] = disttop;
    c[k] = -e[k][k];
    {
        double lim = sqrt((bound - dist[k + 1]) / rdiag[k]);
        x[k] = (long long)ceil(c[k] - lim) - 1;
    }
    while (1) {
        if (x[k] > XLIM || x[k] < -XLIM) xfail();
        double y = (double)x[k] - c[k];
        double nd = dist[k + 1] + rdiag[k] * y * y;
        if (nd <= bound) {
            long long q = Q[k + 1] + 2 * x[k] * lin[k][k] + G[k][k] * x[k] * x[k];
            x_full[k] = x[k];
            if (k > 0) {
                dist[k] = nd;
                Q[k] = q;
                for (int j = 0; j < k; j++) {
                    e[k - 1][j] = e[k][j] + (double)x[k] * mu[k][j];
                    lin[k - 1][j] = lin[k][j] + G[j][k] * x[k];
                }
                k--;
                c[k] = -e[k][k];
                {
                    double lim = sqrt((bound - dist[k + 1]) / rdiag[k]);
                    x[k] = (long long)ceil(c[k] - lim) - 1;
                }
                continue;
            } else {
                if (q >= 1 && q <= B) {
                    emit_vec(q, x_full);
                }
                x[k]++;
                continue;
            }
        } else {
            if (y < 0) {
                x[k]++;
                continue;
            }
            k++;
            if (k > top) break;
            x[k]++;
        }
    }
}

int main(void) {
#ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) {
        fprintf(stderr, "enumerate_shells: failed to set binary stdout\n");
        return 2;
    }
#endif
    static char outbuf[1 << 20];
    setvbuf(stdout, outbuf, _IOFBF, sizeof(outbuf));

    if (scanf("%d", &n) != 1 || n < 1 || n > MAXN) return 2;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (scanf("%lld", &G[i][j]) != 1) return 2;
    if (scanf("%lld", &B) != 1 || B < 1 || B > 1000000) return 2;
    if (scanf("%lld", &XLIM) != 1 || XLIM < 1) return 2;
    for (int i = 0; i < n; i++)
        if (scanf("%lf", &rdiag[i]) != 1 || !(rdiag[i] > 0)) return 2;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (scanf("%lf", &mu[i][j]) != 1) return 2;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (G[i][j] != G[j][i]) {
                fprintf(stderr, "enumerate_shells: not symmetric\n");
                return 2;
            }

    const double bound = (double)B + SLACK;
    int bad = 0;
    long long x_full[MAXN];
    for (int t = n - 1; t >= 0; t--) {
        long long xtmax = (long long)floor(sqrt(bound / rdiag[t])) + 1;
        if (xtmax > XLIM) xtmax = XLIM;
        for (int j = t + 1; j < n; j++) x_full[j] = 0;
        for (long long xt = 1; xt <= xtmax; xt++) {
            double dist = rdiag[t] * (double)xt * (double)xt;
            if (dist > bound) continue;
            long long q = G[t][t] * xt * xt;
            x_full[t] = xt;
            if (t == 0) {
                if (q >= 1 && q <= B) {
                    emit_vec(q, x_full);
                }
                continue;
            }
            double e[MAXN];
            long long lin[MAXN];
            for (int j = 0; j < t; j++) {
                e[j] = (double)xt * mu[t][j];
                lin[j] = G[j][t] * xt;
            }
            subtree(t - 1, e, lin, q, dist, x_full);
        }
        {
            double xt = (double)xtmax;
            if (rdiag[t] * xt * xt <= bound) bad = 1;
        }
    }
    if (bad) {
        fprintf(stderr, "enumerate_shells: top-level range cut by XLIM\n");
        return 3;
    }

    int64_t sentinel[MAXN + 1];
    for (int i = 0; i <= n; i++) sentinel[i] = 0;
    sentinel[1] = total_half;
    if (fwrite(sentinel, sizeof(int64_t), (size_t)(n + 1), stdout) != (size_t)(n + 1)) {
        fprintf(stderr, "enumerate_shells: sentinel write failed\n");
        return 4;
    }
    fflush(stdout);
    return 0;
}
