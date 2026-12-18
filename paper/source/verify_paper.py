# verify_paper.py -- recompute every number printed in main.tex and write numbers.tex (17 Dec 2026).
# Run from this folder:  python -I verify_paper.py
# Uses jerklib.py (own CVXPY/Clarabel model of (13) + spatial B&B for (10), ../jerk_fixes) and numbers_tex.py (..).
import os, sys, json, math
from fractions import Fraction as Fr
from math import isqrt
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)  # release copy: all helpers sit next to this file
import numpy as np, cvxpy as cp
from numbers_tex import Numbers
from jerklib import relax, jerk_viol, bhat, bnb, F as fval

N = Numbers(os.path.join(HERE, "numbers.tex"))
ok = lambda c, msg: (_ for _ in ()).throw(AssertionError(msg)) if not c else None

# ---------------------------------------------------------------- 1. the 77-point instance, exact part
half = [Fr(i) for i in range(18)] + [Fr(53, 3), Fr(18), Fr(18), Fr(53, 3)] + [Fr(39 - i) for i in range(22, 39)]
wrel = half + half[:-1][::-1]
ok(len(wrel) == 77 and wrel[38] == 1 and wrel[0] == wrel[76] == 0, "w_rel shape")
ok(all(abs(wrel[i + 1] - wrel[i]) <= 1 for i in range(76)), "acceleration")
sd = {i: wrel[i - 1] - 2 * wrel[i] + wrel[i + 1] for i in range(1, 76)}
ok(all(sd[i] in (0, Fr(-1, 3)) for i in sd if i != 38), "second differences")
ok(sorted(i for i in sd if sd[i] == Fr(-1, 3)) == list(range(17, 23)) + list(range(54, 60)), "cap indices")
J = Fr(9, 5); rho1 = Fr(1, 250)
nvb = (Fr(1, 3) + rho1 * 18) / J
ok(nvb == Fr(152, 675) and nvb ** 2 * 18 < 1, "non-valley jerk bound")
N.add("NonValleyBound", nvb)
ok((wrel[37] - 2 * wrel[38] + wrel[39]) / J == Fr(10, 9) and (10 - Fr(1, 50)) / 9 == Fr(499, 450), "valley violation")
# source table of (L_k, U_k), Q = 10^5 (the one formalised in Lean)
LU = [(72509, 70711), (58701, 57736), (50623, 50001), (45166, 44722), (41162, 40825), (38063, 37797),
      (35573, 35356), (33516, 33334), (31778, 31623), (30286, 30152), (28986, 28868), (27840, 27736),
      (26820, 26727), (25904, 25820), (25076, 25001), (24323, 24254)]
Q = 10 ** 5
for k, (L, U) in enumerate(LU, 1):
    ok(L * L * (500 * k + 451) <= 500 * Q * Q and Q * Q <= U * U * (k + 1), f"bracket k={k}")
pairsum = sum(L - U for L, U in LU)
bound = Fr(-1, 9) + Fr(2 * pairsum, Q)
ok(pairsum == 5663 and bound == Fr(967, 450000) and bound > Fr(1, 500), "rational bound")
N.add("PairSum", "5{,}663"); N.add("DisproofBound", bound)
rows = []
for a in range(8):
    cells = []
    for b in range(2):
        k = 1 + a + 8 * b; L, U = LU[k - 1]; cells.append(f"{k} & {L} & {U}")
    rows.append(" & ".join(cells) + r" \\")
N.add("LUTableRows", " ".join(rows))
# closed-form lower bound at rho = 0 (first inequality of the disproof theorem)
lb0 = 1 - 10 / 9 + 2 * sum(1 / math.sqrt(k + 0.9) - 1 / math.sqrt(k + 1) for k in range(1, 17))
N.add("ClosedFormBoundZero", lb0, digits=8)

# ---------------------------------------------------------------- 2. the 77-point instance, SOCP numbers
u77 = np.array([float(x) for x in wrel]); h, A, Jf = 1.0, 1.0, 1.8
def trel_sum(rho):
    return sum((1 / math.sqrt(u77[i]) if i != 38 else (2 - rho) / Jf) for i in range(1, 76))
def branch(u, rho, i, which, tol=1e-11):
    n = len(u); w = cp.Variable(n); t = cp.Variable(n - 2)
    D = (w[:-2] - (2 + rho) * w[1:-1] + w[2:]) / (h * Jf)
    ub = u.copy(); cons = [w[0] == 0, w[n - 1] == 0, w >= 0, cp.abs(w[1:] - w[:-1]) <= h * A,
                           t >= D, t >= -D, t >= h * cp.power(w[1:-1], -0.5)]
    ustar = (h * Jf / (2 * A)) ** 2
    if which == 1: ub[i] = min(ub[i], ustar)
    else:
        psi = lambda x: (2 + rho) * x + h * h * Jf / math.sqrt(x)
        cons.append(w[i - 1] + w[i + 1] <= max(psi(ustar), psi(u[i])))
    cons.append(w <= ub)
    p = cp.Problem(cp.Minimize(cp.sum(t)), cons)
    p.solve(solver="CLARABEL", tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol)
    wv = np.array(w.value); pv, nv = jerk_viol(wv, h, Jf, rho)
    return p.value, wv, max(pv.max(), nv.max())
tab = {}
for name, rho in (("Zero", 0.0), ("Small", 1e-4), ("Max", 1 / 250)):
    G, w, t = relax(u77, h, A, Jf, rho, tol=1e-11)
    B1, _, v1 = branch(u77, rho, 38, 1); B2, w2, v2 = branch(u77, rho, 38, 2)
    ok(v1 < 1e-8 and v2 < 1e-8, f"branch optima feasible for (10) rho={rho}: {v1} {v2}")
    Fst = min(B1, B2); ok(B2 < B1, "branch 2 wins")
    # robustness: Clarabel flags some of these solves 'optimal_inaccurate' at 1e-11; re-solve at 1e-10 and compare
    G9 = relax(u77, h, A, Jf, rho, tol=1e-10)[0]; B19 = branch(u77, rho, 38, 1, 1e-10)[0]; B29 = branch(u77, rho, 38, 2, 1e-10)[0]
    ok(max(abs(G9 - G), abs(B19 - B1), abs(B29 - B2)) < 1e-8, f"tolerance robustness rho={rho}: {G9-G:.2e} {B19-B1:.2e} {B29-B2:.2e}")
    tab[name] = (G, B1, B2, Fst)
    if name == "Zero": wZero = np.array(w)
    if name == "Zero":   # round 2: the branching table was cut; only the rho = 0 branch values are printed
        N.add(f"G{name}", G, digits=8); N.add(f"BOne{name}", B1, digits=8); N.add(f"BTwo{name}", B2, digits=8)
    N.add(f"Gap{name}", Fst - G, digits=8)
    if name == "Zero": N.add("RelGapZero", 100 * (Fst - G) / Fst, digits=5)   # relative to F* (the optimal travel time)
    if name == "Zero":
        N.add("TrelSumDiff", f"{abs(G - trel_sum(0.0)):.0e}".replace("e-", r"\times 10^{-") + "}")
        N.add("BoundShare", 100 * lb0 / (Fst - G), digits=1)
        Fb, wb, LB, nodes = bnb(u77, h, A, Jf, 0.0)
        ok(abs(Fb - Fst) < 1e-7, f"B&B agrees {Fb} {Fst}")
        N.add("BnbNodes", nodes)
        b = bhat(u77, h, A, Jf); bp, _ = jerk_viol(b, h, Jf)
        ok(bp[37] > 1e-6, "bhat violates P-side at the valley of the 77-point instance")
        pv, _ = jerk_viol(w, h, Jf)
        ok(abs(pv[37] - 1 / 9) < 1e-7, "relaxed optimum violation = 1/9")

# ---------------------------------------------------------------- 3. valley certificate (Theorem window)
def S_of(alpha, m): return math.fsum((1 + k * alpha) ** -1.5 for k in range(1, m + 1))
def cert(kap, alpha, m):
    S = S_of(alpha, m); R = kap * alpha * S / 2
    return S, R, min((2 - kap) / kap * (R - 1), S * (1 - kap * kap / 4))
S77, R77, c77 = cert(1.8, 1.0, 16)
ok(R77 > 1 and c77 > 0, "77-point instance satisfies the certificate")
N.add("RSixteen", R77, digits=5); N.add("CertSeventySeven", c77, digits=6)

def family(kap, alpha, m, q):
    """normalized window instance W(kappa, alpha, m, q): h = 1, valley 1, A = alpha, J = kappa*alpha (exact)."""
    T = 1 + m * alpha
    ok(T + alpha * Fr(q - 1, 2) <= kap * kap * q * q, "cap condition")
    side = [1 + k * alpha for k in range(1, m + 1)]
    for j in range(1, 2 * q):
        side.append(side[-1] + alpha * (1 - Fr(j, q)))
    ok(side[-1] == T, "cap returns to T")
    while side[-1] - alpha > 0: side.append(side[-1] - alpha)
    beta = side[-1]; ok(0 < beta <= alpha and beta <= kap * kap, "beta")
    side.append(Fr(0))
    w = side[::-1] + [Fr(1)] + side
    return w, beta
def check_family(w, kap, alpha):
    n = len(w); r = (n - 1) // 2; Jx = kap * alpha
    ok(w[0] == 0 == w[-1] and all(abs(w[i + 1] - w[i]) <= alpha for i in range(n - 1)), "family accel")
    for i in range(1, n - 1):
        s2 = w[i - 1] - 2 * w[i] + w[i + 1]
        if i == r: ok(s2 == 2 * alpha and 2 * alpha > Jx, "valley violation"); continue
        ok(s2 * s2 * w[i] <= Jx * Jx, f"family jerk at {i}")
    return r
kapE, alE = Fr(3, 2), Fr(1, 20)
mE = next(m for m in range(1, 5000) if cert(float(kapE), float(alE), m)[1] > 1)
mE = int(math.ceil(mE * 1.25))      # margin
qE = next(q for q in range(1, 1000) if (1 + mE * alE) + alE * Fr(q - 1, 2) <= kapE * kapE * q * q)
wE, betaE = family(kapE, alE, mE, qE); rE = check_family(wE, kapE, alE)
SE, RE, cE = cert(float(kapE), float(alE), mE)
ok(RE > 1 and cE > 0, "example certificate")
uE = np.array([float(x) for x in wE]); hE, AE, JE = 1.0, float(alE), float(kapE * alE)
GE, wsE, _ = relax(uE, hE, AE, JE, 0.0, tol=1e-11)
trelE = sum((1 / math.sqrt(uE[i]) if i != rE else 2 / float(kapE)) for i in range(1, len(uE) - 1))
ok(GE <= trelE + 1e-7, "G <= g(t_rel) on example")
FE, wFE, LBE, nodesE = bnb(uE, hE, AE, JE, 0.0, max_nodes=60)
ok(FE - GE >= cE - 1e-7 and LBE >= FE - 1e-6, f"example gap consistent with certificate {FE-GE} {cE} {LBE}")
N.add("ExKappa", kapE); N.add("ExAlpha", alE); N.add("ExM", mE); N.add("ExQ", qE); N.add("ExN", len(wE))
N.add("ExR", RE, digits=4); N.add("ExCert", cE, digits=6); N.add("ExGap", FE - GE, digits=6)

# ---------------------------------------------------------------- 4. mesh table (fixed physical path)
mesh = []
for n in (41, 61, 75, 81, 91, 101, 161, 201):
    hm = 80 / (n - 1); u = np.full(n, 1000.0); u[0] = u[-1] = 0; r = (n - 1) // 2; u[r] = 1.0
    G, w, t = relax(u, hm, 1.0, 1.8, 0.0, tol=1e-11); pv, nv = jerk_viol(w, hm, 1.8)
    b = bhat(u, hm, 1.0, 1.8); bp, _ = jerk_viol(b, hm, 1.8)
    kap = hm * 1.8; mv = pv.max()
    viol = (r"$\mathbf{" + f"{mv:.3f}" + "}$") if mv > 1e-6 else "exact"
    mesh.append(f"{n} & {hm:.4f} & {kap:.3f} & {G:.5f} & {viol} & {'yes' if bp.max() > 1e-9 else 'no'} \\\\")
    if n == 101: ok(mv < 1e-6 and bp.max() > 1e-9, "n=101 exact although bhat infeasible")
N.add("MeshRows", " ".join(mesh))

# ---------------------------------------------------------------- 5. random families (explore1 results)
res = json.load(open(os.path.join(HERE, "explore1_clrand_clpwc_clpwl_valley_spiky_funnel_300_1.json")))
names = {"clrand": "CL i.i.d.\\ ceilings", "clpwc": "CL piecewise constant", "clpwl": "CL piecewise linear",
         "valley": "plateau with dips", "spiky": "smooth with notches", "funnel": "funnels around a valley"}
rows, kv, tot, totv, negmax = [], [], 0, 0, 0.0
for k in names:
    R = [r for r in res if r["kind"] == k and "err" not in r]; ok(len(R) == 300, k)
    nv = sum(1 for r in R if r["viol"]); nb = sum(1 for r in R if r["nb"] > 0)
    rows.append(f"{names[k]} & {len(R)} & {nv} & {nb} \\\\"); tot += len(R); totv += nv
    for r in R:
        negmax = max(negmax, r["maxneg"])
        for v in r["viol"]:
            ok(v["at_u"] and v["bhat_contact"] and v["bhat_viol"] > 0, "violation pattern"); kv.append(v["kap"])
N.add("RandRows", " ".join(rows)); N.add("RandTotal", f"{tot:,}".replace(",", "{,}")); N.add("RandViol", totv)
N.add("KapMin", min(kv), digits=3); N.add("KapMax", max(kv), digits=3)
N.add("NegMax", f"{negmax:.1e}".replace("e-0", r"\times 10^{-") + "}")

# ---------------------------------------------------------------- 6. round-1 additions (18 Dec 2026), exact
# Thm 1(ii), case v >= 10/9: w37 + w39 <= 2(81/100 + 1) = 181/50 <= 2(1 + 9/10) = 19/5 (<= 2 c_0 for rho >= 0)
ok(2 * (Fr(81, 100) + 1) == Fr(181, 50) and Fr(181, 50) < Fr(19, 5) and (Fr(10, 9) ** -2) == Fr(81, 100), "case v >= 10/9")
# valley term: v - t_38 >= 1 - (10 - 5 rho)/9 >= -1/9 for rho >= 0
# chained profile C_p = (w_0..w_37, [w_38..w_74] * p, w_75, w_76): n = 37p + 40, valleys 37 apart,
# every non-valley index has second difference in {0, -1/3} and value <= 18, windows {r-16..r+16} disjoint
for p in range(1, 6):
    C = wrel[:38] + wrel[38:75] * p + wrel[75:]
    ok(len(C) == 37 * p + 40 and C[0] == C[-1] == 0 and all(c > 0 for c in C[1:-1]), f"chain shape p={p}")
    ok(all(abs(C[i + 1] - C[i]) <= 1 for i in range(len(C) - 1)), f"chain acceleration p={p}")
    vals = [38 + 37 * j for j in range(p)]
    for i in range(1, len(C) - 1):
        s2 = C[i - 1] - 2 * C[i] + C[i + 1]
        if i in vals:
            ok(C[i] == 1 and s2 == 2 and all(C[i - k] == C[i + k] == 1 + k for k in range(1, 17)), f"chain valley p={p}")
        else:
            ok(s2 in (0, Fr(-1, 3)) and C[i] <= 18, f"chain non-valley p={p} i={i}")
    ok(all(vals[j] + 16 < vals[j + 1] - 16 for j in range(p - 1)), f"chain windows disjoint p={p}")

# ---------------------------------------------------------------- 7. round-2 addition (18 Dec 2026): numerical gap of C_p, rho = 0
# branch at every valley with the disjunction of Prop. 1 (2^p SOCPs); all branch optima must be feasible for (10)
import itertools
def chain_gap(p, tol=1e-11):
    C = np.array([float(x) for x in wrel[:38] + wrel[38:75] * p + wrel[75:]]); n = len(C)
    vals = [38 + 37 * j for j in range(p)]
    G = relax(C, h, A, Jf, 0.0, tol=tol)[0]
    ustar = (h * Jf / (2 * A)) ** 2; chi = lambda x: 2 * x + h * h * Jf / math.sqrt(x)
    best = math.inf
    for choice in itertools.product((1, 2), repeat=p):
        w = cp.Variable(n); t = cp.Variable(n - 2); ub = C.copy()
        D = (w[:-2] - 2 * w[1:-1] + w[2:]) / (h * Jf)
        cons = [w[0] == 0, w[n - 1] == 0, w >= 0, cp.abs(w[1:] - w[:-1]) <= h * A, t >= D, t >= -D, t >= h * cp.power(w[1:-1], -0.5)]
        for i, c in zip(vals, choice):
            if c == 1: ub[i] = min(ub[i], ustar)
            else: cons.append(w[i - 1] + w[i + 1] <= max(chi(ustar), chi(C[i])))
        cons.append(w <= ub)
        pr = cp.Problem(cp.Minimize(cp.sum(t)), cons)
        pr.solve(solver="CLARABEL", tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol)
        pv, nv = jerk_viol(np.array(w.value), h, Jf, 0.0)
        ok(max(pv.max(), nv.max()) < 1e-8, f"chain p={p} branch {choice} optimum feasible for (10)")
        best = min(best, pr.value)
    return G, best
gap1 = tab["Zero"][3] - tab["Zero"][0]
Fch = {1: tab["Zero"][3]}
for p in (2, 3):
    Gp, Fp = chain_gap(p); Fch[p] = Fp
    ok(abs((Fp - Gp) - p * gap1) < 1e-7, f"chain gap additive p={p}: {Fp - Gp} vs {p * gap1}")
    if p == 3:   # round 3: relative to F* (as RelGapZero); limit p -> oo = gap per copy / F* per copy
        N.add("ChainGapThree", Fp - Gp, digits=8); N.add("ChainRelGapThree", 100 * (Fp - Gp) / Fp, digits=5)
ok(abs((Fch[3] - Fch[2]) - (Fch[2] - Fch[1])) < 1e-7, "F* of C_p grows by a constant per copy")
N.add("ChainRelGapLimit", 100 * gap1 / (Fch[3] - Fch[2]), digits=4)

# ---------------------------------------------------------------- 8. round-3 addition (18 Dec 2026): local solver of CL's Step 3, rho = 0
# CL (Sec. 8.2) run IPOPT on (10) from the relaxed optimum w*. IPOPT is not installed here; we run two standard local NLP solvers
# of SciPy (SLSQP and trust-constr) on (10) from the computed relaxed optimum and report the value they reach.
from scipy.optimize import minimize, NonlinearConstraint
def p_cons(x):
    ww = np.concatenate(([0.0], x, [0.0])); D = (ww[:-2] - 2 * ww[1:-1] + ww[2:]) / (h * Jf); s = h / np.sqrt(x); d = np.diff(ww)
    return np.concatenate([s - D, s + D, h * A - d, h * A + d])
x0 = np.clip(wZero[1:76], 1e-6, u77[1:76]); bnds = [(1e-6, u77[i]) for i in range(1, 76)]
fobj = lambda x: float(np.sum(h / np.sqrt(x))); gobj = lambda x: -0.5 * h * x ** -1.5
loc = {}
r1 = minimize(fobj, x0, jac=gobj, method="SLSQP", bounds=bnds, constraints=[{"type": "ineq", "fun": p_cons}], options={"maxiter": 2000, "ftol": 1e-12})
r2 = minimize(fobj, x0, jac=gobj, method="trust-constr", bounds=bnds, constraints=[NonlinearConstraint(p_cons, 0, np.inf)], options={"maxiter": 2000, "gtol": 1e-10, "xtol": 1e-12})
for nm, r in (("SLSQP", r1), ("trust-constr", r2)):
    ok(r.success and p_cons(r.x).min() > -1e-6, f"local solver {nm} converged to a feasible point")
    ok(abs(r.fun - tab["Zero"][3]) < 1e-5, f"local solver {nm} reaches F*: {r.fun} vs {tab['Zero'][3]}")
N.add("LocalZero", r1.fun, digits=8)
N.add("BOneRel", 100 * (tab["Zero"][1] - tab["Zero"][3]) / tab["Zero"][3], digits=2)
N.write()
print("all checks passed; numbers.tex written")
for line in open(os.path.join(HERE, "numbers.tex"), encoding="utf-8"): print(line.rstrip()[:160])
