# jerklib.py -- own tools for Consolini-Locatelli relaxation (13) vs nonconvex problem (10)
# (written from scratch, 17 Dec 2026). Indices 0..n-1, w[0]=w[n-1]=0, interior 1..n-2.
# Problem (10): min sum_i h/sqrt(w_i)  s.t. 0<=w<=u, |w_{i+1}-w_i|<=hA, |D_i(w)| <= h/sqrt(w_i)
#   with D_i(w) = (w_{i-1}-(2+rho)w_i+w_{i+1})/(hJ).
# Relaxation (13): min sum t_i, t_i >= |D_i(w)|, t_i >= h/sqrt(w_i).
import numpy as np, cvxpy as cp

_cache = {}

def _build(n):
    w = cp.Variable(n); t = cp.Variable(n - 2)
    u = cp.Parameter(n, nonneg=True)
    hA = cp.Parameter(nonneg=True)
    a = cp.Parameter(nonneg=True)      # 1/(hJ)
    b = cp.Parameter(nonneg=True)      # (2+rho)/(hJ)
    h = cp.Parameter(nonneg=True)
    D = a * w[:-2] - b * w[1:-1] + a * w[2:]
    cons = [w[0] == 0, w[n - 1] == 0, w >= 0, w <= u,
            w[1:] - w[:-1] <= hA, w[:-1] - w[1:] <= hA,
            t >= D, t >= -D, t >= h * cp.power(w[1:-1], -0.5)]
    prob = cp.Problem(cp.Minimize(cp.sum(t)), cons)
    return prob, w, t, (u, hA, a, b, h)

def relax(u, h, A, J, rho=0.0, tol=1e-10):
    """Solve relaxation (13). Returns (G, w, t)."""
    u = np.asarray(u, float); n = len(u)
    if n not in _cache: _cache[n] = _build(n)
    prob, w, t, (pu, phA, pa, pb, ph) = _cache[n]
    pu.value = np.maximum(u, 0); phA.value = h * A; pa.value = 1 / (h * J)
    pb.value = (2 + rho) / (h * J); ph.value = h
    prob.solve(solver="CLARABEL", tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol)
    return prob.value, np.array(w.value), np.array(t.value)

def Dvec(w, h, J, rho=0.0):
    return (w[:-2] - (2 + rho) * w[1:-1] + w[2:]) / (h * J)

def F(w, h):
    return float(np.sum(h / np.sqrt(w[1:-1])))

def jerk_viol(w, h, J, rho=0.0):
    """positive and negative jerk violation per interior index (>0 means violated)."""
    wi = np.maximum(w[1:-1], 1e-300); d = Dvec(w, h, J, rho); cap = h / np.sqrt(wi)
    return d - cap, -d - cap

def ginv(y, h, J, rho):
    """largest x>0 with (2+rho)x - h^2 J/sqrt(x) <= y (N-side upper bound on the centre)."""
    y = np.asarray(y, float); c = 2 + rho; k = h * h * J
    s = np.sqrt(np.maximum(y, 0) / c) + (k / c) ** (1 / 3) + 1.0   # f(s) > 0 here
    for _ in range(100):
        f = c * s ** 3 - y * s - k; fp = 3 * c * s ** 2 - y
        s_new = s - f / fp
        if np.max(np.abs(s_new - s)) < 1e-15 * (1 + np.max(s)): s = s_new; break
        s = s_new
    return s * s

def bhat(u, h, A, J, rho=0.0, iters=100000):
    """Greatest element of S = {box, acceleration, N-side jerk} (Chen-Ding Thm 1)."""
    b = np.array(u, float).copy(); b[0] = b[-1] = 0.0; n = len(b)
    for it in range(iters):
        old = b.copy()
        for i in range(1, n): b[i] = min(b[i], b[i - 1] + h * A)
        for i in range(n - 2, -1, -1): b[i] = min(b[i], b[i + 1] + h * A)
        nb = ginv(b[:-2] + b[2:], h, J, rho)
        b[1:-1] = np.minimum(b[1:-1], nb)
        if np.max(np.abs(b - old)) < 1e-14 * (1 + np.max(np.abs(b))): break
    return b

def kappa(u, h, A, J):
    return h * J / (A * np.sqrt(np.maximum(u, 1e-300)))

# ---------------- spatial branch and bound for the nonconvex problem (10) ----------------
def relax_node(u, h, A, J, rho, L, U, cuts, tol=1e-10):
    n = len(u); w = cp.Variable(n); t = cp.Variable(n - 2)
    D = (w[:-2] - (2 + rho) * w[1:-1] + w[2:]) / (h * J)
    cons = [w[0] == 0, w[n - 1] == 0, w >= L, w <= np.minimum(U, u),
            cp.abs(w[1:] - w[:-1]) <= h * A, t >= D, t >= -D, t >= h * cp.power(w[1:-1], -0.5)]
    for i in cuts:              # secant of phi(x)=h^2 J/sqrt(x) on [L_i,U_i], L_i>0
        lo, hi = L[i], min(U[i], u[i])
        if hi - lo < 1e-14:
            cons.append(w[i - 1] + w[i + 1] <= (2 + rho) * w[i] + h * h * J / np.sqrt(hi)); continue
        pl, ph = h * h * J / np.sqrt(lo), h * h * J / np.sqrt(hi)
        cons.append(w[i - 1] + w[i + 1] <= (2 + rho) * w[i] + pl + (ph - pl) * (w[i] - lo) / (hi - lo))
    prob = cp.Problem(cp.Minimize(cp.sum(t)), cons)
    try:
        prob.solve(solver="CLARABEL", tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol)
    except Exception:
        return np.inf, None
    if prob.status not in ("optimal", "optimal_inaccurate"): return np.inf, None
    return prob.value, np.array(w.value)

def bnb(u, h, A, J, rho=0.0, vtol=1e-7, gtol=1e-9, max_nodes=400):
    """Global optimum of (10) by spatial B&B on the P-side constraints. Returns (F*, w, LB, nodes)."""
    n = len(u); u = np.asarray(u, float)
    ustar = (h * J / (2 * A)) ** 2
    import heapq
    L0 = np.zeros(n); U0 = u.copy()
    G0, w0 = relax_node(u, h, A, J, rho, L0, U0, set())
    heap = [(G0, 0, L0, U0, frozenset(), w0)]; cnt = 1; inc = np.inf; winc = None; nodes = 0
    while heap and nodes < max_nodes:
        lb, _, L, U, cuts, w = heapq.heappop(heap); nodes += 1
        if lb >= inc - gtol: break
        pv, _nv = jerk_viol(w, h, J, rho)
        viol = np.maximum(pv, _nv) * np.sqrt(np.maximum(w[1:-1], 1e-300))   # in second-difference/(hJ) * sqrt units
        k = int(np.argmax(pv)); i = k + 1
        if pv[k] <= vtol:
            if lb < inc: inc, winc = lb, w
            continue
        Ui = min(U[i], u[i]); Li = L[i]; wi = w[i]
        if wi < Ui - 1e-9 and wi > Li + 1e-9: c = wi
        elif Li < ustar < Ui: c = ustar
        elif Li > 0: c = np.sqrt(Li * Ui)
        else: c = 0.5 * Ui
        for (lo, hi) in ((Li, c), (c, Ui)):
            L2 = L.copy(); U2 = U.copy(); L2[i] = lo; U2[i] = hi
            cuts2 = set(cuts)
            if lo > 0: cuts2.add(i)
            val, w2 = relax_node(u, h, A, J, rho, L2, U2, cuts2)
            if w2 is not None and val < inc - gtol:
                heapq.heappush(heap, (val, cnt, L2, U2, frozenset(cuts2), w2)); cnt += 1
    LB = min([inc] + [hh[0] for hh in heap])
    return inc, winc, LB, nodes
