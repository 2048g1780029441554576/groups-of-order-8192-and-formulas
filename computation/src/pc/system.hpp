// Abgeleitet aus pruefer/klasse4/k4_engine.hpp. Hier mit der Monomordnung
// von basis2048/eltern, bis zu vier oberen Zeilen und breiten Parametern.
#pragma once
#include "modell.hpp"
#include <immintrin.h>
inline u64 compress64(u64 v,u64 mask){return _pext_u64(v,mask);}
inline int64_t gauss_sum(u64* a, int n, u64 l, bool c) {
    int exp2 = 0;
    for (int i = 0; i < n; ++i) {
        u64 u = a[i];
        if (!u) { if ((l >> i) & 1ULL) return 0; exp2++; continue; }
        int j = lo64(u); u ^= (1ULL << j);
        u64 v = a[j]; a[j] = 0;
        for (int kk = i + 1; kk < j; ++kk) if ((a[kk] >> j) & 1ULL) { a[kk] ^= (1ULL << j); v |= (1ULL << kk); }
        bool li = (l >> i) & 1ULL, lj = (l >> j) & 1ULL;
        l &= ~(1ULL << j); c ^= (li && lj);
        if (li) l ^= v;
        if (lj) l ^= u;
        l ^= (u & v);
        for (u64 tmp = u | v; tmp; tmp &= tmp - 1) {
            int s = lo64(tmp);
            if ((u >> s) & 1ULL) a[s] ^= v & (~1ULL << s);
            if ((v >> s) & 1ULL) a[s] ^= u & (~1ULL << s);
        }
    }
    return c ? -(1LL << exp2) : (1LL << exp2);
}
struct K4System {
    int d, e, h, k, D, D3, m1, off, fstr, nvar, de, np;
    int pair_idx[8][8], cols[28], rows[28], mon3_idx[8][8][8];
    u128 cube_mul[8][28], cube_sq1[28];
    u32 E[8], q_col[28], B[8][8], S[8], dmask;
    u32 chi[4], T[4], C[4][8], F[4][8];
    u32 gz[28], f[4][8], sq[4];
    PivT<u128> A;
    u128 x0 = 0, freeX[64] = {};
    u64 stab_p[64] = {};
    u64 delta[64] = {};
    int ns = 0, nx = 0, rk_A = 0, rk_eq = 0;
    struct Tail { u32 w = 0, z = 0, u = 0; };
    struct Word { u32 x = 0; Tail t; };

    void init(const Layer& lower,int last,const u32* chi_,const u32* alt_) {
        const auto& b=lower.b;
        d=b.d; e=b.e; h=b.h; k=last; D=b.D; D3=d*(d+1)*(d+2)/6;
        m1=b.m; off=b.off; fstr=e*m1; nvar=off+k*fstr;
        de=d*e; np=de+e*h+k*h;
        assert(1<=k && k<=4 && nvar<=128 && np<=64 && k*D<64 && k*D3<=128);
        dmask=b.mask;
        for(int a=0;a<d;a++) for(int v=0;v<d;v++) {
            pair_idx[a][v]=mon[a][v];
            for(int l=0;l<d;l++) mon3_idx[a][v][l]=var[a][v][l];
        }
        for(int i=0;i<D;i++){
            cols[i]=b.cols[i]; rows[i]=b.rows[i];
            for(int v=0;v<d;v++) cube_mul[v][i]=cube[v][i];
            cube_sq1[i]=cube[d][i]; q_col[i]=b.q[i];
        }
        for(int j=0;j<e;j++){
            E[j]=b.E[j]; S[j]=lower.S[j];
            for(int v=0;v<d;v++) B[v][j]=lower.B[v][j];
        }
        memset(T, 0, sizeof(T)); memset(C, 0, sizeof(C)); memset(F, 0, sizeof(F));
        for (int s = 0; s < k; ++s) {
            chi[s] = chi_[s];
            for (int a = 0; a < h; ++a) {
                u32 x = chi[s] >> (a * m1);
                if ((x >> d) & 1) T[s] |= (1u << a);
                for (int v = 0; v < d; ++v) if ((x >> v) & 1) C[s][v] |= (1u << a);
            }
            int p = 0;
            for (int j = 0; j < e; ++j) for (int jj = j + 1; jj < e; ++jj)
                if ((alt_[s] >> (p++)) & 1) F[s][jj] |= (1u << j);
        }
    }
    void set_params(u128 x) {
        memset(gz, 0, sizeof(gz)); memset(f, 0, sizeof(f)); memset(sq, 0, sizeof(sq));
        for (int a = 0; a < h; ++a) {
            u32 row = u32(x & ((1ULL << D) - 1));
            for (u32 tmp = row; tmp; tmp &= tmp - 1) gz[__builtin_ctz(tmp)] |= (1u << a);
            x >>= D;
        }
        for (int s = 0; s < k; ++s) for (int j = 0; j < e; ++j) {
            if ((x >> d) & 1ULL) sq[s] |= (1u << j);
            for (u32 tmp = u32(x & dmask); tmp; tmp &= tmp - 1) f[s][__builtin_ctz(tmp)] |= (1u << j);
            x >>= m1;
        }
    }
    static inline u32 app32(const u32* a, u32 m) { u32 o = 0; while (m) { o ^= a[__builtin_ctz(m)]; m &= m - 1; } return o; }
    inline void appendZ(Tail& t, u32 z) const {
        u32 both = t.z & z;
        for (int s = 0; s < k; ++s) if (__builtin_parity(both & T[s])) t.u ^= (1u << s);
        t.z ^= z;
    }
    inline Tail mul(Tail l, Tail r) const {
        l.u ^= r.u; appendZ(l, r.z);
        if (r.w) {
            u32 both = l.w & r.w;
            for (int s = 0; s < k; ++s) {
                if (__builtin_parity(app32(F[s], l.w) & r.w)) l.u ^= (1u << s);
                if (__builtin_parity(sq[s] & both)) l.u ^= (1u << s);
            }
            for (u32 m = both; m; m &= m - 1) appendZ(l, S[__builtin_ctz(m)]);
            l.w ^= r.w;
        } return l;
    }
    inline Tail conj(Tail t, u32 x) const {
        for (u32 i = x; i; i &= i - 1) {
            int v = __builtin_ctz(i);
            for (int s = 0; s < k; ++s)
                if (__builtin_parity(f[s][v] & t.w) ^ __builtin_parity(C[s][v] & t.z)) t.u ^= (1u << s);
            for (u32 j = t.w; j; j &= j - 1) appendZ(t, B[v][__builtin_ctz(j)]);
        } return t;
    }
    inline Word mult(Word l, Word r) const {
        for (u32 i = r.x; i; i &= i - 1) {
            int v = __builtin_ctz(i);
            l.t = conj(l.t, 1u << v);
            u32 x = l.x & (~0u << v);
            while (x) {
                int j = 31 - __builtin_clz(x); x ^= (1u << j);
                int p = pair_idx[j][v];
                l.t = mul(conj({q_col[p], gz[p], 0}, l.x & (~1u << j)), l.t);
            }
            l.x ^= (1u << v);
        }
        l.t = mul(l.t, r.t); return l;
    }
    u128 constant_err() const {
        u128 err = 0;
        for (int i = 0; i < d; ++i) for (int j = i; j < d; ++j) for (int kk = j; kk < d; ++kk) {
            Word x{1u << i, {}}, y{1u << j, {}}, z{1u << kk, {}};
            Word L = mult(mult(z, y), x), R = mult(z, mult(y, x));
            assert(L.x==R.x && L.t.w==R.t.w && L.t.z==R.t.z);
            u32 du = L.t.u ^ R.t.u; int m3 = mon3_idx[i][j][kk];
            for (int s = 0; s < k; ++s) if ((du >> s) & 1) err |= (u128(1) << (s * D3 + m3));
        } return err;
    }
    u128 shear_col(int i) const {
        u128 y = 0;
        if (i < de) {
            int v = i / e, j = i % e;
            for (u32 m = S[j]; m; m &= m - 1) y ^= (u128(1) << (__builtin_ctz(m) * D + v));
            for (int l = 0; l < d; ++l)
                for (u32 m = B[l][j]; m; m &= m - 1) y ^= (u128(1) << (__builtin_ctz(m) * D + pair_idx[v][l]));
            for (int s = 0; s < k; ++s) for (int l = 0; l < e; ++l)
                if (((F[s][j] >> l) ^ (F[s][l] >> j)) & 1) y ^= (u128(1) << (off + s * fstr + l * m1 + v));
        } else if (i < de + e * h) {
            int j = (i - de) / h, a = (i - de) % h;
            y ^= (u128(E[j]) << (a * D));
            for (int s = 0; s < k; ++s)
                y ^= (u128((chi[s] >> (a * m1)) & ((1u << m1) - 1)) << (off + s * fstr + j * m1));
        } else {
            int idx = i - de - e * h, s = idx / h, a = idx % h;
            for (int j = 0; j < e; ++j) {
                if ((S[j] >> a) & 1) y ^= (u128(1) << (off + s * fstr + j * m1 + d));
                for (int l = 0; l < d; ++l)
                    if ((B[l][j] >> a) & 1) y ^= (u128(1) << (off + s * fstr + j * m1 + l));
            }
        } return y;
    }
    u128 eq_col(int bit_pos) const {
        if (bit_pos < off) {
            int a = bit_pos / D, m2 = bit_pos % D; u128 y = 0;
            for (int s = 0; s < k; ++s) {
                u128 c3 = ((T[s] >> a) & 1) ? cube_sq1[m2] : 0ULL;
                for (int v = 0; v < d; ++v) if ((C[s][v] >> a) & 1) c3 ^= cube_mul[v][m2];
                y |= (u128(c3) << (s * D3));
            } return y;
        }
        int rem = bit_pos - off, s = rem / fstr, rem2 = rem % fstr, j = rem2 / m1, v = rem2 % m1;
        u128 c3 = 0;
        for (u32 m = E[j]; m; m &= m - 1) { int m2 = __builtin_ctz(m); c3 ^= (v == d) ? cube_sq1[m2] : cube_mul[v][m2]; }
        return u128(c3) << (s * D3);
    }
    u64 translation(u128 x, u64 p) const {
        u64 y = 0; u32 c_all = p >> (de + e * h);
        for (int s = 0; s < k; ++s) {
            u32 cs = (c_all >> (s * h)) & ((1u << h) - 1);
            for (u32 a = cs; a; a &= a - 1) y ^= (((x >> (__builtin_ctz(a) * D)) & ((1ULL << D) - 1)) << (s * D));
        }
        u128 xf = x >> off; u32 a_mask = p & ((1u << de) - 1);
        for (int s = 0; s < k; ++s) {
            u64 xfs = (xf >> (s * fstr)) & ((1ULL << fstr) - 1); u32 pa = a_mask, ys = 0;
            for (int i = 0; i < d; ++i) {
                u32 v = 0;
                for (u32 kk = pa & ((1u << e) - 1); kk; kk &= kk - 1)
                    v ^= u32((xfs >> (__builtin_ctz(kk) * m1)) & ((1u << m1) - 1));
                if ((v >> d) & 1) ys ^= (1u << i);
                for (u32 l = v & dmask; l; l &= l - 1) ys ^= (1u << pair_idx[i][__builtin_ctz(l)]);
                pa >>= e;
            }
            y ^= (u64(ys) << (s * D));
        } return y;
    }
    struct ActionData { bool is_id; SmallMat G, H, R, Rinv, Q4, Q4inv; u32 sym[28]; };
    template <bool top>
    u128 change(const ActionData& act, u128 x, u64 p = 0) {
        set_params(x);
        Word v[8]; Tail w[8], z[6];
        u32 ae = (1u << e) - 1, ah = (1u << h) - 1;
        for (int i = 0; i < d; ++i) { v[i] = {act.G.col[i], {act.H(p & ae), 0, 0}}; p >>= e; }
        for (int i = 0; i < e; ++i) { w[i] = {act.H.col[i], act.R(p & ah), 0}; p >>= h; }
        u32 c_bits[6] = {};
        for (int s = 0; s < k; ++s) for (int a = 0; a < h; ++a) { if (p & 1) c_bits[a] |= (1u << s); p >>= 1; }
        for (int a = 0; a < h; ++a) z[a] = {0, act.R.col[a], act.Q4(c_bits[a])};
        u128 y = 0;
        for (int m2 = 0; m2 < D; ++m2) {
            int i = cols[m2], j = rows[m2];
            Word l = mult(v[j], v[i]), r = (i == j) ? Word{} : mult(v[i], v[j]);
            for (u32 m = q_col[m2]; m; m &= m - 1) r.t = mul(r.t, w[__builtin_ctz(m)]);
            for (u32 m = gz[m2]; m; m &= m - 1) r.t = mul(r.t, z[__builtin_ctz(m)]);
            assert(l.x==r.x && l.t.w==r.t.w); if constexpr(top) assert(l.t.z==r.t.z);
            if constexpr (top) {
                u32 du = act.Q4inv(l.t.u ^ r.t.u);
                for (int s = 0; s < k; ++s) if ((du >> s) & 1) y |= (1ULL << (s * D + m2));
            } else {
                for (u32 a = act.Rinv(l.t.z ^ r.t.z); a; a &= a - 1) y |= (u128(1) << (__builtin_ctz(a) * D + m2));
            }
        }
        if constexpr (!top) {
            for (int j = 0; j < e; ++j) for (int i = 0; i <= d; ++i) {
                Tail l = (i == d) ? mul(w[j], w[j]) : conj(w[j], v[i].x);
                Tail r = (i == d) ? Tail{} : w[j];
                for (u32 m = (i == d ? S[j] : B[i][j]); m; m &= m - 1) r = mul(r, z[__builtin_ctz(m)]);
                assert(l.w==r.w && l.z==r.z);
                u32 old_u = 0;
                for (int s = 0; s < k; ++s) if (((i == d ? sq[s] : f[s][i]) >> j) & 1) old_u |= (1u << s);
                r.u ^= act.Q4(old_u);
                u32 du = act.Q4inv(l.u ^ r.u);
                for (int s = 0; s < k; ++s) if ((du >> s) & 1) y |= (u128(1) << (off + s * fstr + j * m1 + i));
            }
        } return y;
    }
    u128 action_X(const ActionData& act, u128 x) const {
        if (act.is_id) return 0;
        u128 y = x;
        for (int a = 0; a < h; ++a) {
            u32 row = app32(act.sym, u32(x & ((1ULL << D) - 1)));
            for (u32 kk = act.Rinv.col[a]; kk; kk &= kk - 1) y ^= (u128(row) << (__builtin_ctz(kk) * D));
            x >>= D;
        }
        for (int s = 0; s < k; ++s) {
            u64 xs = x & ((1ULL << fstr) - 1); x >>= fstr; u64 pulled_s = 0;
            for (int j = 0; j < e; ++j) {
                u32 f0 = 0;
                for (u32 kk = act.H.col[j]; kk; kk &= kk - 1)
                    f0 ^= u32((xs >> (__builtin_ctz(kk) * m1)) & ((1u << m1) - 1));
                u32 pf = act.G.pull(f0 & dmask, d) | (f0 & (1u << d));
                pulled_s |= (u64(pf) << (j * m1));
            }
            for (u32 t = act.Q4inv.col[s]; t; t &= t - 1) y ^= (u128(pulled_s) << (off + __builtin_ctz(t) * fstr));
        } return y;
    }
    bool prepare() {
        A = PivT<u128>{}; ns = 0; nx = 0; x0 = 0;
        for (int i = 0; i < np; ++i) { u64 y = A.add(shear_col(i), 1ULL << i); if (y) stab_p[ns++] = y; }
        rk_A = A.rank;
        set_params(0); u128 err = constant_err(); PivT<u128> col;
        for (int b = 0; b < nvar; ++b) if (!A.b[b]) { u128 dep = col.add(eq_col(b), u128(1) << b); if(dep){assert(nx<63); freeX[nx++]=dep;} }
        rk_eq = col.rank;
        x0 = col.project(err); if (err) return false;
        ActionData id{}; id.is_id = true;
        for (int i = 0; i < d; ++i) id.G.col[i] = 1u << i;
        for (int i = 0; i < e; ++i) id.H.col[i] = 1u << i;
        for (int i = 0; i < h; ++i) id.R.col[i] = id.Rinv.col[i] = 1u << i;
        for (int i = 0; i < k; ++i) id.Q4.col[i] = id.Q4inv.col[i] = 1u << i;
        for (int i = 0; i < D; ++i) id.sym[i] = 1u << i;
        for (int i = 0; i < ns; ++i) delta[i] = change<true>(id, 0, stab_p[i]);
#ifdef VERIFY
        set_params(x0);assert(!constant_err());
        for(int i=0;i<nx;i++){set_params(x0^freeX[i]);assert(!constant_err());}
        for(int i=0;i<np;i++){set_params(x0^shear_col(i));assert(!constant_err());}
        for(int i=0;i<ns;i++)assert(change<true>(id,x0,stab_p[i])==(delta[i]^translation(x0,stab_p[i])));
#endif
        set_params(0); return true;
    }
};

#ifdef IDKURZ
#include "idkurz.hpp"
#endif
struct EffResult {
    u128 count = 0;
    int n_raw = 0, m_raw = 0, r_raw = 0;
    int n_eff = 0, m_eff = 0, r_eff = 0, mult_exp = 0;
    char method = 'L'; // 'E'=empty, 'L'=pure_linear, 'T'=fubini_t, 'G'=dual_gauss, 'R'=gray
    u64 work = 1;
};

inline EffResult eval_effective(K4System& sys, const K4System::ActionData& act) {
    EffResult dg{};
    u128 base_x = sys.x0; u64 base_p = 0;
    u128 X_x[64] = {}; u64 X_p[64] = {};
    int n = 0;
    if (act.is_id) { for (int i = 0; i < sys.nx; ++i) X_x[i] = sys.freeX[i]; n = sys.nx; }
    else {
        PivT<u128> cols;
        u128 y = sys.change<false>(act, 0) ^ sys.action_X(act, sys.x0);
        base_p = u64(sys.A.project(y));
        u64 sh_p[64] = {};
        for (int i = 0; i < sys.nx; ++i) {
            u128 a = sys.action_X(act, sys.freeX[i]);
            sh_p[i] = u64(sys.A.project(a));
            u64 kk = cols.add(a, 1ULL << i);
            if (kk) {
                u128 vx = 0; u64 vp = 0;
                for (u64 tmp = kk; tmp; tmp &= tmp - 1) { int b = lo64(tmp); vx ^= sys.freeX[b]; vp ^= sh_p[b]; }
                X_x[n] = vx; X_p[n] = vp; n++;
            }
        }
        u64 v = cols.project(y);
        if (y) { dg.method = 'E'; dg.work = 0; return dg; }
        for (u64 tmp = v; tmp; tmp &= tmp - 1) { int b = lo64(tmp); base_x ^= sys.freeX[b]; base_p ^= sh_p[b]; }
    }

    int kD = sys.k * sys.D;
    PivT<u64> Qp;
    for (int s = 0; s < sys.k; ++s) for (int j = 0; j < sys.e; ++j) Qp.add(u64(sys.E[j]) << (s * sys.D));
    for (int v = 0; v < sys.d; ++v) for (int a = 0; a < sys.h; ++a) {
        u64 vec = 0;
        for (int s = 0; s < sys.k; ++s) {
            u32 vs = ((sys.T[s] >> a) & 1) ? (1u << v) : 0u;
            for (int l = 0; l < sys.d; ++l) if ((sys.C[s][l] >> a) & 1) vs ^= (1u << sys.pair_idx[l][v]);
            vec |= (u64(vs) << (s * sys.D));
        }
        Qp.add(vec);
    }
    if (!act.is_id) {
        for (int s = 0; s < sys.k; ++s) for (int m2 = 0; m2 < sys.D; ++m2) {
            u64 vec = 1ULL << (s * sys.D + m2);
            for (u32 t = act.Q4inv.col[s]; t; t &= t - 1)
                vec ^= (u64(act.sym[m2]) << (__builtin_ctz(t) * sys.D));
            Qp.add(vec);
        }
    }
    u64 qmask = 0;
    for (int i = 0; i < kD; ++i) if (!Qp.b[i]) qmask |= (1ULL << i);
    int m = kD - Qp.rank, r = sys.ns;
    assert(n<63 && r<64 && n+m+r<126);
    dg.n_raw = n; dg.m_raw = m; dg.r_raw = r;
    if (m == 0) { dg.method = 'L'; dg.mult_exp = n; dg.work = 1; dg.count = 1ULL << n; return dg; }

    auto red = [&](u64 v) { return compress64(Qp.rem(v), qmask); };
    u64 phase = act.is_id ? 0ULL : red(sys.change<true>(act, base_x, base_p));
    u64 bias[64] = {};
    for (int j = 0; j < r; ++j) bias[j] = red(sys.delta[j] ^ sys.translation(base_x, sys.stab_p[j]));
    u64 sh[64][64],lin[64],cross[64][64]; bool quadratic=false;
#ifdef IDKURZ
    if(act.is_id&&m<=16&&n<32&&r<=32){
        for(int i=0;i<n;++i)for(int j=0;j<r;++j)
            sh[i][j]=red(sys.translation(X_x[i], sys.stab_p[j]));
        dg.count=sum55(n,m,r,bias,sh,dg.work);
        dg.method='I';
        return dg;
    }
#endif
    for (int i = 0; i < n; ++i) {
        cross[i][i]=0;
        for (int j = 0; j < r; ++j) sh[i][j] = red(sys.translation(X_x[i], sys.stab_p[j]));
        lin[i] = act.is_id ? 0ULL : (phase ^ red(sys.change<true>(act, base_x ^ X_x[i], base_p ^ X_p[i])));
        for (int j = 0; j < i; ++j) {
            u64 cv = act.is_id ? 0ULL : (phase ^ lin[i] ^ lin[j] ^
                red(sys.change<true>(act, base_x ^ X_x[i] ^ X_x[j], base_p ^ X_p[i] ^ X_p[j])));
            cross[i][j] = cross[j][i] = cv;
            quadratic|=cv!=0;
        }
    }

    // Für s in F_2^n ist L(s) die zu kompensierende oberste Verschiebung.
    // Die r Vektoren b_j(s) hängen affin von s ab. Gesucht ist
    // Summe_s [L(s) in <b_j(s)>] 2^(m-Rang b(s)).
    auto gray=[&]() -> U {
        U total=0;
        u64 cur[64],step[64],q=phase;
        copy_n(bias,r,cur);copy_n(lin,n,step);
        for(u64 i=0;i<one(n);i++){
            if(i){
                int a=loBit(i);
                for(int j=0;j<r;j++)cur[j]^=sh[a][j];
                q^=step[a];
                if(quadratic)for(int j=0;j<n;j++)step[j]^=cross[a][j];
            }
            Piv<u64> p;
            for(int j=0;j<r;j++)p.add(cur[j]);
            if(!q||!p.rem(q))total+=U(1)<<(m-p.rank);
        }
        return total;
    };
    auto fubini=[&]() -> U {
        assert(!quadratic); U total=0;
        u64 cur[64],q=phase; copy_n(lin,n,cur);
        for(u64 t=0;t<one(r);t++){
            if(t){
                int j=loBit(t); q^=bias[j];
                for(int a=0;a<n;a++)cur[a]^=sh[a][j];
            }
            Piv<u64> p;
            for(int a=0;a<n;a++)p.add(cur[a]);
            if(!q||!p.rem(q))total+=U(1)<<(n-p.rank);
        }
        total<<=m;
        assert(!(total&(one(r)-1)));return total>>r;
    };
    auto dual=[&]() -> U {
        assert(n+r<63);
        u64 mat[48][64]={},vec[48]={};assert(m<=48);
        for(int i=0;i<n;i++){
            BITS(b,lin[i])vec[loBit(b)]^=one(i);
            for(int j=i+1;j<n;j++)BITS(b,cross[i][j])mat[loBit(b)][i]^=one(j);
            for(int j=0;j<r;j++)BITS(b,sh[i][j])mat[loBit(b)][i]^=one(n+j);
        }
        for(int j=0;j<r;j++)BITS(b,bias[j])vec[loBit(b)]^=one(n+j);
        __int128 total=one(n+r);u64 rows[64]={},l=0;
        bool c=false;
        for(u64 i=1;i<one(m);i++){
            int t=loBit(i);u64 a[64];
            for(int j=0;j<n+r;j++){rows[j]^=mat[t][j];a[j]=rows[j];}
            l^=vec[t];c^=(phase>>t)&1;
            total+=gauss_sum(a,n+r,l,c);
        }
        assert(total>=0&&!(total&(one(r)-1)));return U(total)>>r;
    };
    U kontrollwert=dg.count;
    if(!quadratic && r+1<n && r<=m){
        dg.method='T'; dg.work=one(r); dg.count=fubini();
    }else if(m+2<n && n+r<63){
        dg.method='G'; dg.work=one(m); dg.count=dual();
    }else{
        dg.method='R'; dg.work=one(n); dg.count=gray();
    }
#ifdef IDTEST
    if(act.is_id&&m<=16&&n<32&&r<=32)assert(kontrollwert==dg.count);
#endif
#ifdef VERIFY
    if(n<=13) assert(gray()==dg.count);
    if(!quadratic && r<=12) assert(fubini()==dg.count);
    if(n+r<63 && m<=10) assert(dual()==dg.count);
    if(n>=3){
        u64 pred=phase,p=base_p; U x=base_x;
        for(int i=0;i<n;i++){
            x^=X_x[i];p^=X_p[i];pred^=lin[i];
            for(int j=0;j<i;j++)pred^=cross[i][j];
        }
        assert(red(sys.change<true>(act,x,p))==pred);
    }
#endif
    return dg;
}
