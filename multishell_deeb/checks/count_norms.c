/* count_norms: exact counts of lattice vectors by norm (the enumerator of check_pair.py).
 *
 * Input (stdin): n; the n*n entries of an integer symmetric Gram matrix G; an integer bound B;
 *   a coordinate limit XLIM; then n doubles r_0..r_{n-1} and the n*n doubles mu_ij (row by row),
 *   the correctly rounded values of the exact LDL^T decomposition G = M diag(r) M^T, M unit lower
 *   triangular.  check_pair.py computes them exactly and proves the rounding bound used below.
 * Output (stdout): "m c" for every 1 <= m <= B with c = #{x in Z^n : x G x^T = m} > 0, then "OK".
 *
 * Method: Fincke-Pohst enumeration over x_{n-1}, ..., x_0.  Branches are pruned with the
 * floating-point partial sums of sum_k r_k (x_k + sum_{i>k} mu_ik x_i)^2 against B + SLACK,
 * SLACK = 0.5; the norm of every visited vector is computed exactly in 64-bit integers and a
 * vector is counted iff its exact norm is <= B.  A vector of norm <= B has all exact partial sums
 * <= B, so it is visited as long as the floating-point error of a partial sum is below SLACK
 * (README.md, "The enumeration"; check_pair.py asserts the bound before calling this program).
 * Every coordinate visited is checked against XLIM, which makes the integer arithmetic exact
 * (check_pair.py asserts n * max|G_ij| * (XLIM+1)^2 * 4 < 2^62).
 * Only vectors whose top nonzero coordinate is positive are visited; counts are doubled.
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#define MAXN 64
#define SLACK 0.5
typedef unsigned long long u64;
static int n; static long long G[MAXN][MAXN]; static long long B, XLIM;
static double mu[MAXN][MAXN], rdiag[MAXN];

static void xfail(void){ fprintf(stderr,"coordinate limit exceeded\n"); exit(3); }

/* Enumerate x_top, ..., x_0 with x_{top+1..n-1} fixed.  etop[j] = sum_{i>top} x_i mu_ij (floating),
   lintop[j] = sum_{i>top} G_ji x_i (exact), Qtop = exact form on the fixed part, disttop = floating
   partial sum of the fixed part. */
static void subtree(int top, const double *etop, const long long *lintop, long long Qtop, double disttop, u64 *cnt){
    double e[MAXN][MAXN]; long long lin[MAXN][MAXN]; long long Q[MAXN+1]; double dist[MAXN+1]; long long x[MAXN]; double c[MAXN];
    const double bound=(double)B+SLACK;
    int k=top;
    for(int j=0;j<=top;j++){ e[top][j]=etop[j]; lin[top][j]=lintop[j]; }
    Q[top+1]=Qtop; dist[top+1]=disttop;
    c[k]=-e[k][k]; { double lim=sqrt((bound-dist[k+1])/rdiag[k]); x[k]=(long long)ceil(c[k]-lim)-1; }
    while(1){
        if(x[k]>XLIM||x[k]<-XLIM) xfail();
        double y=(double)x[k]-c[k]; double nd=dist[k+1]+rdiag[k]*y*y;
        if(nd<=bound){
            long long q=Q[k+1]+2*x[k]*lin[k][k]+G[k][k]*x[k]*x[k];
            if(k>0){
                dist[k]=nd; Q[k]=q;
                for(int j=0;j<k;j++){ e[k-1][j]=e[k][j]+(double)x[k]*mu[k][j]; lin[k-1][j]=lin[k][j]+G[j][k]*x[k]; }
                k--; c[k]=-e[k][k]; { double lim=sqrt((bound-dist[k+1])/rdiag[k]); x[k]=(long long)ceil(c[k]-lim)-1; }
                continue;
            } else {
                if(q>=1 && q<=B) cnt[q]++;
                x[k]++; continue;
            }
        } else {
            if(y<0){ x[k]++; continue; }
            k++; if(k>top) break; x[k]++;
        }
    }
}
int main(void){
    if(scanf("%d",&n)!=1||n<1||n>MAXN) return 2;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(scanf("%lld",&G[i][j])!=1) return 2;
    if(scanf("%lld",&B)!=1||B<1||B>1000000) return 2;
    if(scanf("%lld",&XLIM)!=1||XLIM<1) return 2;
    for(int i=0;i<n;i++) if(scanf("%lf",&rdiag[i])!=1||!(rdiag[i]>0)) return 2;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(scanf("%lf",&mu[i][j])!=1) return 2;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(G[i][j]!=G[j][i]) {fprintf(stderr,"not symmetric\n"); return 2;}
    u64 *cnt=calloc(B+1,sizeof(u64));
    const double bound=(double)B+SLACK;
    int bad=0;
    for(int t=n-1;t>=0;t--){
        long long xtmax=(long long)floor(sqrt(bound/rdiag[t]))+1;
        if(xtmax>XLIM) xtmax=XLIM;
        #pragma omp parallel
        {
            u64 *loc=calloc(B+1,sizeof(u64));
            #pragma omp for schedule(dynamic,1)
            for(long long xt=1; xt<=xtmax; xt++){
                double dist=rdiag[t]*(double)xt*(double)xt; if(dist>bound) continue;
                long long q=G[t][t]*xt*xt;
                if(t==0){ if(q>=1&&q<=B) loc[q]++; continue; }
                double e[MAXN]; long long lin[MAXN];
                for(int j=0;j<t;j++){ e[j]=(double)xt*mu[t][j]; lin[j]=G[j][t]*xt; }
                subtree(t-1,e,lin,q,dist,loc);
            }
            #pragma omp critical
            for(long long m=1;m<=B;m++) cnt[m]+=loc[m];
            free(loc);
        }
        /* the largest candidate must have been cut by the bound, not by XLIM */
        { double xt=(double)xtmax; if(rdiag[t]*xt*xt<=bound) bad=1; }
    }
    if(bad){ fprintf(stderr,"top-level range cut by XLIM\n"); return 3; }
    for(long long m=1;m<=B;m++) if(cnt[m]) printf("%lld %llu\n",m,2*cnt[m]);
    printf("OK\n");
    return 0;
}
