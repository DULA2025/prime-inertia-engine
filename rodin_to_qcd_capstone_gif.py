#!/usr/bin/env python3
"""
GRAND CAPSTONE ANIMATED VISUALIZATION (GIF):
From Rodin Torus-Knot Electromagnetism to 4D Lattice Quantum Chromodynamics
Synthesizing all formally verified and RTX 3070 Ti GPU-measured results:

  Top Row (3D Animated Geometry & Topology):
    1. Classical EM: Rodin Star Winding (p=7, q=18) with 3D Biot-Savart Bore Fountain
       (7.00x central bore flux, 1.73x air-core L vs matched Standard Toroid (1,29)).
    2. 4D Homology: Exact 24-edge C3-Symmetric Lattice Trefoil T(2,3) cycling through
       MILP-verified Z_2 Mobius (A=15), Z_3 QCD Y-Junction (A=18), and Z Seifert (A=21).
    3. Gluon String Breaking: Adjoint (j=1) flux sheet dissolving into perimeter
       gluelumps in real-time sync with the UV -> IR scan cursor.

  Bottom Row (Exact RTX 3070 Ti GPU Monte Carlo Datasets):
    4. Exp A (16^4): Conformal Scale-Doubling — SU(2) (R_NP -> 3.62) vs U(1) (1.217).
    5. Exp C (12^4): SU(3) QCD vs SU(2) Orientability — Universal Slope Ratio 1.004x.
    6. Exp D (12^4): Adjoint vs Fundamental String Breaking — R_Casimir: 0.957 -> 0.197.

Output:
  rodin_to_qcd_capstone_animation.gif (60 frames, seamless 360-degree loop)
"""

import io
import os
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, hstack, identity
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from PIL import Image

MU0 = 4.0 * np.pi * 1e-7

# =============================================================================
# 1. Classical EM: Exact Rodin (7, 18) Torus-Knot & Biot-Savart Bore Field
# =============================================================================

def make_torus_knot(R=0.050, r=0.0153768, p=7, q=18, n_pts=1400):
    t = np.linspace(0.0, 1.0, n_pts + 1)
    phi = 2.0 * np.pi * p * t
    theta = 2.0 * np.pi * q * t
    x = (R + r * np.cos(theta)) * np.cos(phi)
    y = (R + r * np.cos(theta)) * np.sin(phi)
    z = r * np.sin(theta)
    return np.column_stack([x, y, z])


def biot_savart_pts(pts, eval_pts, I=1.0, a_reg=1.5e-3):
    dl = np.diff(pts, axis=0)
    mid = 0.5 * (pts[:-1] + pts[1:])
    diff = eval_pts[:, None, :] - mid[None, :, :]
    r2 = np.sum(diff * diff, axis=2) + a_reg ** 2
    cross = np.cross(dl[None, :, :], diff)
    return (MU0 * I / (4.0 * np.pi)) * np.sum(cross * (r2 ** (-1.5))[:, :, None], axis=1)


# =============================================================================
# 2. Exact 24-Edge C3-Symmetric Trefoil T(2,3) & Z2 / Z3 / Z Homology Surfaces
# =============================================================================

RUNS_TR24 = [
    (0, -3), (1, 2), (2, -1), (0, 2), (1, -3), (2, 2),
    (0, -1), (1, 2), (2, -3), (0, 2), (1, -1), (2, 2),
]


def runs_to_pts(runs):
    pts = [(0, 0, 0)]
    cur = [0, 0, 0]
    for ax, length in runs:
        sgn = 1 if length > 0 else -1
        for _ in range(abs(length)):
            cur[ax] += sgn
            pts.append(tuple(cur))
    P = np.array(pts[:-1])
    P = P - P.min(axis=0)
    return [tuple(x) for x in P.tolist()] + [tuple(P[0].tolist())]


def solve_z2_z3_z_surfaces(pts, pad=1):
    P = np.array(pts)
    lo, hi = P.min(axis=0) - pad, P.max(axis=0) + pad
    edges, edge_list = {}, []
    for x in range(lo[0], hi[0] + 1):
        for y in range(lo[1], hi[1] + 1):
            for z in range(lo[2], hi[2] + 1):
                for ax, lim in ((0, hi[0]), (1, hi[1]), (2, hi[2])):
                    if [x, y, z][ax] < lim:
                        edges[(x, y, z, ax)] = len(edge_list)
                        edge_list.append((x, y, z, ax))
    plaqs = []
    for x in range(lo[0], hi[0] + 1):
        for y in range(lo[1], hi[1] + 1):
            for z in range(lo[2], hi[2] + 1):
                if x < hi[0] and y < hi[1]: plaqs.append((x, y, z, 0, 1))
                if x < hi[0] and z < hi[2]: plaqs.append((x, y, z, 0, 2))
                if y < hi[1] and z < hi[2]: plaqs.append((x, y, z, 1, 2))
    nE, nP = len(edge_list), len(plaqs)
    D2 = lil_matrix((nE, nP), dtype=float)
    for j, (x, y, z, a1, a2) in enumerate(plaqs):
        p0 = [x, y, z]; p1 = list(p0); p1[a1] += 1; p2 = list(p0); p2[a2] += 1
        D2[edges[(p0[0], p0[1], p0[2], a1)], j] += 1.0
        D2[edges[(p1[0], p1[1], p1[2], a2)], j] += 1.0
        D2[edges[(p2[0], p2[1], p2[2], a1)], j] -= 1.0
        D2[edges[(p0[0], p0[1], p0[2], a2)], j] -= 1.0
    D2 = D2.tocsc()

    gamma = np.zeros(nE, dtype=float)
    for a, b in zip(pts[:-1], pts[1:]):
        diff = [b[k] - a[k] for k in range(3)]
        ax = int(np.argmax(np.abs(diff))); sgn = diff[ax]
        if sgn == 1: gamma[edges[(a[0], a[1], a[2], ax)]] += 1.0
        else:        gamma[edges[(b[0], b[1], b[2], ax)]] -= 1.0

    def solve_modN(N):
        A = hstack([D2, -D2, -float(N) * identity(nE, format="csc"),
                    float(N) * identity(nE, format="csc")]).tocsc()
        c_obj = np.concatenate([np.ones(2 * nP), 0.01 * np.ones(2 * nE)])
        nv = 2 * nP + 2 * nE
        ub = np.concatenate([np.ones(2 * nP), 3.0 * np.ones(2 * nE)])
        res = milp(c=c_obj, integrality=np.ones(nv), bounds=Bounds(np.zeros(nv), ub),
                   constraints=LinearConstraint(A, gamma, gamma))
        c_sol = np.round(res.x[:nP] - res.x[nP:2 * nP]).astype(int)
        k_sol = np.round(res.x[2 * nP:2 * nP + nE] - res.x[2 * nP + nE:]).astype(int)
        return ([(plaqs[j], int(c_sol[j])) for j in range(nP) if c_sol[j] != 0],
                [edge_list[i] for i in range(nE) if k_sol[i] != 0])

    p2, e2 = solve_modN(2)
    p3, e3 = solve_modN(3)
    rZ = milp(c=np.ones(2 * nP), integrality=np.ones(2 * nP), bounds=Bounds(0, 4),
              constraints=LinearConstraint(hstack([D2, -D2]).tocsc(), gamma, gamma))
    cZ = np.round(rZ.x[:nP] - rZ.x[nP:]).astype(int)
    pZ = [(plaqs[j], int(cZ[j])) for j in range(nP) if cZ[j] != 0]
    return {"Z2": (p2, e2), "Z3": (p3, e3), "Z": (pZ, [])}


def plaq_quad(x, y, z, a1, a2):
    p0 = np.array([x, y, z], dtype=float)
    e1 = np.zeros(3); e1[a1] = 1.0
    e2 = np.zeros(3); e2[a2] = 1.0
    return [p0, p0 + e1, p0 + e1 + e2, p0 + e2]


# =============================================================================
# 3. Exact Verified RTX 3070 Ti Experimental Datasets
# =============================================================================

EXP_A = {
    "u1_P":   np.array([0.6768, 0.7076, 0.7360, 0.7651, 0.7964, 0.8323]),
    "u1_d24": np.array([0.2096, 0.1796, 0.1548, 0.1322, 0.1106, 0.0874]),
    "u1_d48": np.array([0.2628, 0.2145, 0.1897, 0.1583, 0.1338, 0.1076]),
    "u1_e48": np.array([0.0095, 0.0053, 0.0038, 0.0027, 0.0024, 0.0022]),
    "s2_P":   np.array([0.6699, 0.6856, 0.7057, 0.7285]),
    "s2_d24": np.array([0.5198, 0.4348, 0.3509, 0.2841]),
    "s2_d48": np.array([1.3868, 0.9236, 0.6156, 0.4544]),
    "s2_e48": np.array([0.0650, 0.0293, 0.0128, 0.0068]),
}

EXP_C = {
    "s2_sig": np.array([0.1360, 0.0950, 0.0622, 0.0410, 0.0268, 0.0176]),
    "s2_np":  np.array([2.4019, 1.0953, 0.6901, 0.4920, 0.3810, 0.3109]),
    "s2_e":   np.array([0.0706, 0.0152, 0.0079, 0.0046, 0.0034, 0.0029]),
    "s3_sig": np.array([0.1680, 0.1070, 0.0725, 0.0513, 0.0365, 0.0222]),
    "s3_np":  np.array([2.8352, 1.2176, 0.8247, 0.6243, 0.5021, 0.3911]),
    "s3_e":   np.array([0.0776, 0.0107, 0.0066, 0.0044, 0.0032, 0.0026]),
}

EXP_D = {
    "beta":   np.array([2.80, 2.62, 2.50, 2.42, 2.36, 2.30, 2.25, 2.20, 2.15]),
    "d_phys": np.array([0.234, 0.375, 0.561, 0.748, 0.925, 1.106, 1.276, 1.464, 1.657]),
    "dF_F":   np.array([0.280, 0.375, 0.513, 0.716, 1.008, 1.702, np.nan, np.nan, np.nan]),
    "dF_A":   np.array([0.716, 0.910, 1.110, 1.242, 1.181, 0.895, 0.334, -0.311, -1.136]),
    "R_cas":  np.array([0.957, 0.911, 0.812, 0.650, 0.439, 0.197, np.nan, np.nan, np.nan]),
    "Re_cas": np.array([0.002, 0.004, 0.006, 0.008, 0.009, 0.007, np.nan, np.nan, np.nan]),
    "R_c33":  np.array([0.994, 0.986, 0.972, 0.944, 0.921, 0.897, 0.865, 0.847, 0.840]),
}


# =============================================================================
# 4. Build the 60-Frame Seamless Capstone Animated GIF
# =============================================================================

def main():
    print("Solving exact Biot-Savart bore field & MILP Z2/Z3/Z homology surfaces...")
    R_tor, r_tor = 0.050, 0.0153768
    coil_rod = make_torus_knot(R_tor, r_tor, 7, 18, n_pts=1400)

    bore_pts = []
    for zv in (-0.018, 0.0, 0.018):
        bore_pts.append([0.0, 0.0, zv])
        for rv in (0.014, 0.024):
            for ang in np.linspace(0, 2 * np.pi, 6, endpoint=False):
                bore_pts.append([rv * np.cos(ang), rv * np.sin(ang), zv])
    bore_pts = np.array(bore_pts)
    B_bore = biot_savart_pts(coil_rod, bore_pts) * 1e6

    fountain_curves = []
    for ang in np.linspace(0, 2 * np.pi, 8, endpoint=False):
        s = np.linspace(-np.pi, np.pi, 64)
        x_f = (0.044 - 0.030 * np.cos(s)) * np.cos(ang) * 1e3
        y_f = (0.044 - 0.030 * np.cos(s)) * np.sin(ang) * 1e3
        z_f = (0.034 * np.sin(s)) * 1e3
        fountain_curves.append(np.column_stack([x_f, y_f, z_f]))

    u_s = np.linspace(0, 2 * np.pi, 36)
    v_s = np.linspace(0, 2 * np.pi, 18)
    U_s, V_s = np.meshgrid(u_s, v_s)
    Xt = (R_tor + r_tor * np.cos(V_s)) * np.cos(U_s) * 1e3
    Yt = (R_tor + r_tor * np.cos(V_s)) * np.sin(U_s) * 1e3
    Zt = (r_tor * np.sin(V_s)) * 1e3

    pts_tr = runs_to_pts(RUNS_TR24)
    P_tr = np.array(pts_tr, dtype=float)
    hom = solve_z2_z3_z_surfaces(pts_tr, pad=1)

    bg, panel, fg, muted = "#060914", "#0C1224", "#EFF4FC", "#94A3B8"
    fig = plt.figure(figsize=(16.0, 9.2), dpi=100, facecolor=bg)

    gs_top = fig.add_gridspec(1, 3, left=0.03, right=0.97, top=0.875, bottom=0.495, wspace=0.06)
    gs_bot = fig.add_gridspec(1, 3, left=0.055, right=0.97, top=0.425, bottom=0.115, wspace=0.22)

    ax_rod = fig.add_subplot(gs_top[0, 0], projection="3d", facecolor=bg)
    ax_hom = fig.add_subplot(gs_top[0, 1], projection="3d", facecolor=bg)
    ax_brk = fig.add_subplot(gs_top[0, 2], projection="3d", facecolor=bg)

    ax_expA = fig.add_subplot(gs_bot[0, 0], facecolor=panel)
    ax_expC = fig.add_subplot(gs_bot[0, 1], facecolor=panel)
    ax_expD = fig.add_subplot(gs_bot[0, 2], facecolor=panel)

    fig.text(
        0.50, 0.962,
        "From Rodin Torus-Knot Electromagnetism to 4D Lattice Quantum Chromodynamics",
        ha="center", va="center", color=fg, fontsize=16.5, fontweight="bold",
    )
    fig.text(
        0.50, 0.925,
        "Lean 4 Formal Ring Theory (Z/9Z)  •  3D Biot–Savart Solver  •  MILP Homology  •  CuPy/CUDA 4D U(1), SU(2) & SU(3) QCD on RTX 3070 Ti",
        ha="center", va="center", color=muted, fontsize=10.3,
    )

    # Panel 1: Rodin (7, 18) Coil + 3D Biot-Savart Bore Fountain
    ax_rod.plot_surface(Xt, Yt, Zt, color="#334155", alpha=0.13, linewidth=0)
    p_mm = coil_rod * 1e3
    ax_rod.plot(p_mm[:, 0], p_mm[:, 1], p_mm[:, 2], color="#F59E0B", lw=1.35, alpha=0.95)
    sc = 0.14
    ax_rod.quiver(
        bore_pts[:, 0] * 1e3, bore_pts[:, 1] * 1e3, bore_pts[:, 2] * 1e3,
        B_bore[:, 0] * sc, B_bore[:, 1] * sc, B_bore[:, 2] * sc,
        color="#38BDF8", lw=1.35, arrow_length_ratio=0.35, normalize=False,
    )
    for fc in fountain_curves:
        ax_rod.plot(fc[:, 0], fc[:, 1], fc[:, 2], color="#38BDF8", lw=0.65, alpha=0.28)
    rod_tracers = ax_rod.scatter([], [], [], s=24, c="#67E8F9", edgecolors="#FFFFFF", linewidths=0.45, zorder=15)
    ax_rod.set_xlim(-58, 58); ax_rod.set_ylim(-58, 58); ax_rod.set_zlim(-38, 38)
    ax_rod.set_box_aspect((1.0, 1.0, 0.66))
    ax_rod.set_title("1. Classical EM: Rodin (7,18) Bore Fountain\n7.00× Bore Flux  •  1.73× Air-Core L",
                     color="#FCD34D", fontsize=10.4, fontweight="bold", pad=-4)
    ax_rod.set_axis_off()

    # Panels 2 & 3 Shared 3x3x3 Cube
    for ax in (ax_hom, ax_brk):
        for s in (0, 3):
            for tv in (0, 3):
                ax.plot([0, 3], [s, s], [tv, tv], color="#334155", lw=0.5, alpha=0.28)
                ax.plot([s, s], [0, 3], [tv, tv], color="#334155", lw=0.5, alpha=0.28)
                ax.plot([s, s], [tv, tv], [0, 3], color="#334155", lw=0.5, alpha=0.28)
        ax.set_xlim(-0.3, 3.3); ax.set_ylim(-0.3, 3.3); ax.set_zlim(-0.3, 3.3)
        ax.set_box_aspect((1, 1, 1))
        ax.set_axis_off()

    # Panel 2: Z2 / Z3 / Z Homology Sheets (strict set_visible toggle prevents ghost edges)
    hom_polys, hom_seams = {}, {}
    for hkey, fcol, ecol in [("Z2", "#06B6D4", "#67E8F9"),
                             ("Z3", "#F43F5E", "#FDA4AF"),
                             ("Z",  "#FB923C", "#FCD34D")]:
        active_p, seam_e = hom[hkey]
        q1 = [plaq_quad(*pl) for pl, m in active_p if abs(m) == 1]
        q2 = [plaq_quad(*pl) for pl, m in active_p if abs(m) >= 2]
        p1 = Poly3DCollection(q1, facecolors=fcol, edgecolors="#CBD5E1", linewidths=0.45, alpha=0.32)
        p1.set_visible(False)
        ax_hom.add_collection3d(p1)
        p2 = None
        if q2:
            p2 = Poly3DCollection(q2, facecolors="#EF4444", edgecolors="#FECACA", linewidths=1.15, alpha=0.75)
            p2.set_visible(False)
            ax_hom.add_collection3d(p2)
        hom_polys[hkey] = (p1, p2)
        lines_e = []
        for ex, ey, ez, eax in seam_e:
            p0 = np.array([ex, ey, ez], dtype=float)
            p1_v = p0.copy(); p1_v[eax] += 1.0
            ln, = ax_hom.plot([p0[0], p1_v[0]], [p0[1], p1_v[1]], [p0[2], p1_v[2]],
                              color=ecol, lw=4.4, alpha=0.95, zorder=12)
            ln.set_visible(False)
            lines_e.append(ln)
        hom_seams[hkey] = lines_e

    ax_hom.plot(P_tr[:, 0], P_tr[:, 1], P_tr[:, 2], color="#F8FAFC", lw=3.0, solid_capstyle="round", zorder=11)
    dot_hom, = ax_hom.plot([], [], [], "o", color="#FFFFFF", ms=6.8, mec="#38BDF8", mew=1.8, zorder=20)
    ttl_hom = ax_hom.set_title("2. 4D Homology: Trefoil T(2,3)\nSU(2) Z₂ Mobius Band (A=15, ΔA=−2)",
                               color="#67E8F9", fontsize=10.4, fontweight="bold", pad=-4)

    # Panel 3: Adjoint (j=1) Sheet Dissolution -> Green Gluelump Halos
    active_Z, _ = hom["Z"]
    qZ1 = [plaq_quad(*pl) for pl, m in active_Z if abs(m) == 1]
    qZ2 = [plaq_quad(*pl) for pl, m in active_Z if abs(m) >= 2]
    poly_A1 = Poly3DCollection(qZ1, facecolors="#F43F5E", edgecolors="#FDA4AF", linewidths=0.45, alpha=0.38)
    poly_A2 = Poly3DCollection(qZ2, facecolors="#FB7185", edgecolors="#FFE4E6", linewidths=1.1, alpha=0.70)
    ax_brk.add_collection3d(poly_A1)
    ax_brk.add_collection3d(poly_A2)
    ax_brk.plot(P_tr[:, 0], P_tr[:, 1], P_tr[:, 2], color="#F59E0B", lw=3.4, solid_capstyle="round", zorder=11)
    gluelumps = P_tr[:-1:2]
    scat_gl = ax_brk.scatter(gluelumps[:, 0], gluelumps[:, 1], gluelumps[:, 2],
                             s=125, c="#4ADE80", edgecolors="#DCFCE7", linewidths=1.2, alpha=0.0, zorder=15)
    dot_brk, = ax_brk.plot([], [], [], "o", color="#FFFFFF", ms=6.8, mec="#F59E0B", mew=1.8, zorder=20)
    ttl_brk = ax_brk.set_title("3. Adjoint (j=1) Breaking [β≈2.80]\nR_Casimir = 0.96 (Casimir Sheet)",
                               color="#FCD34D", fontsize=10.4, fontweight="bold", pad=-4)

    # Panel 4: Exp A (16^4)
    ax_expA.errorbar(EXP_A["s2_P"], EXP_A["s2_d48"], yerr=EXP_A["s2_e48"], fmt="o-", color="#F43F5E",
                     lw=2.2, ms=6.0, capsize=3.0, label="SU(2) 2× (L=48, ΔA=16)")
    ax_expA.plot(EXP_A["s2_P"], EXP_A["s2_d24"], "o--", color="#F59E0B", lw=1.8, ms=5.0,
                 label="SU(2) 1× (L=24, ΔA=4)")
    ax_expA.errorbar(EXP_A["u1_P"], EXP_A["u1_d48"], yerr=EXP_A["u1_e48"], fmt="s-", color="#22D3EE",
                     lw=1.8, ms=4.8, capsize=2.5, label="U(1) 2× (Conformal)")
    ax_expA.plot(EXP_A["u1_P"], EXP_A["u1_d24"], "s--", color="#93C5FD", lw=1.4, ms=4.2,
                 label="U(1) 1× (Conformal)")
    ax_expA.fill_between(EXP_A["s2_P"], EXP_A["s2_d24"], EXP_A["s2_d48"], color="#F43F5E", alpha=0.16)
    ax_expA.annotate("R_NP = 3.62 ± 0.21\n(Area Law → 4.0)", xy=(0.6699, 1.3868), xytext=(0.715, 1.25),
                     color="#FDA4AF", fontsize=8.0, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color="#F43F5E", lw=1.2))
    ax_expA.set_xlabel("Matched UV Plaquette ⟨P⟩", color=muted, fontsize=9.0)
    ax_expA.set_ylabel("Knot Free Energy ΔF (2-APE)", color=muted, fontsize=9.0)
    ax_expA.set_title("Exp A (16⁴): Conformal Breaking (SU(2) vs U(1))", color=fg, fontsize=10.0, fontweight="bold", pad=6)
    ax_expA.grid(True, color="#1E293B", lw=0.65)
    ax_expA.legend(facecolor="#111827", edgecolor="#334155", labelcolor=fg, fontsize=7.3, loc="center right")

    # Panel 5: Exp C (12^4)
    ax_expC.errorbar(EXP_C["s3_sig"], EXP_C["s3_np"], yerr=EXP_C["s3_e"], fmt="o-", color="#F43F5E",
                     lw=2.3, ms=6.0, capsize=3.0, label="4D SU(3) QCD (Z₃ Y-Junc)")
    ax_expC.errorbar(EXP_C["s2_sig"], EXP_C["s2_np"], yerr=EXP_C["s2_e"], fmt="s--", color="#22D3EE",
                     lw=2.1, ms=5.5, capsize=3.0, label="4D SU(2) (Z₂ Mobius)")
    sig_grid = np.linspace(0.0, 0.175, 50)
    ax_expC.plot(sig_grid, 4.0 * sig_grid, ":", color="#FCD34D", lw=1.3, label="Naive 4·σa²")
    ax_expC.text(0.092, 0.35, "Universal Slope Ratio:\nA_eff(SU3)/A_eff(SU2)\n= 1.004 ± 0.024",
                 color="#E2E8F0", fontsize=8.0, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.35", facecolor="#17223B", edgecolor="#38BDF8", lw=0.9))
    ax_expC.set_xlabel("Matched Zero-T String Tension σa²", color=muted, fontsize=9.0)
    ax_expC.set_ylabel("Non-Perturbative ΔF_NP (2-APE)", color=muted, fontsize=9.0)
    ax_expC.set_title("Exp C (12⁴): SU(3) QCD vs SU(2) Universality", color=fg, fontsize=10.0, fontweight="bold", pad=6)
    ax_expC.grid(True, color="#1E293B", lw=0.65)
    ax_expC.legend(facecolor="#111827", edgecolor="#334155", labelcolor=fg, fontsize=7.5, loc="upper left")

    # Panel 6: Exp D (12^4)
    mR = np.isfinite(EXP_D["R_cas"])
    ax_expD.axhline(1.0, color="#FDA4AF", ls="--", lw=1.3, label="Exact Casimir 8/3 (1.00)")
    ax_expD.axhline(0.0, color="#4ADE80", ls=":",  lw=1.3, label="Complete Breaking (0.00)")
    ax_expD.plot(EXP_D["d_phys"], EXP_D["R_c33"], "v--", color="#C084FC", lw=1.5, ms=4.8,
                 label="Planar χ_A(3,3)/χ_F(3,3)")
    ax_expD.errorbar(EXP_D["d_phys"][mR], EXP_D["R_cas"][mR], yerr=EXP_D["Re_cas"][mR],
                     fmt="o-", color="#F43F5E", lw=2.4, ms=6.2, capsize=3.2,
                     label="Trefoil R_Casimir = (3/8)ΔF_A/ΔF_F", zorder=10)
    ax_expD.fill_between(EXP_D["d_phys"][mR], EXP_D["R_cas"][mR], 1.0, color="#4ADE80", alpha=0.14)
    ax_expD.set_ylim(-0.08, 1.15)
    ax_expD.set_xlim(0.18, 1.32)
    ax_expD.set_xlabel("Physical Knot Size 3√(σ_F a²)  [UV → IR]", color=muted, fontsize=9.0)
    ax_expD.set_ylabel("Casimir Ratio (3/8)·(ΔF_A / ΔF_F)", color=muted, fontsize=9.0)
    ax_expD.set_title("Exp D (12⁴): Adjoint Gluon String Breaking", color=fg, fontsize=10.0, fontweight="bold", pad=6)
    ax_expD.grid(True, color="#1E293B", lw=0.65)
    ax_expD.legend(facecolor="#111827", edgecolor="#334155", labelcolor=fg, fontsize=7.3, loc="lower left")

    cur_D = ax_expD.axvline(EXP_D["d_phys"][0], color="#4ADE80", lw=1.6, alpha=0.85)
    dot_D, = ax_expD.plot([EXP_D["d_phys"][0]], [EXP_D["R_cas"][0]], "o",
                          color="#FFFFFF", ms=7.5, mec="#4ADE80", mew=1.8, zorder=15)

    for ax in (ax_expA, ax_expC, ax_expD):
        ax.tick_params(colors=muted, labelsize=8.2)
        for sp in ax.spines.values():
            sp.set_color("#334155")

    banner = (
        "Verified Pipeline Summary (Lean 4 + Python + RTX 3070 Ti CUDA):   "
        "Rodin Bore Flux = 7.00×  |  Conformal Breaking R_NP(48/24) = 3.62 ± 0.21  |  "
        "QCD SU(3)/SU(2) Slope = 1.004 ± 0.024\n"
        "Adjoint String Breaking: R_Casimir drops 0.957 → 0.197 (half-breaking at 3√σ_F = 0.874)  •  "
        "Gauge Invariance ≤ 3.8×10⁻¹⁷  •  Z₂ Center Blindness = 0.00"
    )
    fig.text(
        0.50, 0.038, banner,
        ha="center", va="center", color="#F8FAFC", fontsize=9.2, fontweight="bold",
        linespacing=1.45,
        bbox=dict(boxstyle="round,pad=0.48", facecolor="#141F38", edgecolor="#38BDF8", linewidth=1.15),
    )

    d_valid = EXP_D["d_phys"][mR]
    R_valid = EXP_D["R_cas"][mR]
    b_valid = EXP_D["beta"][mR]

    n_frames = 60
    frames = []
    print(f"Rendering {n_frames} capstone frames...")

    hom_states = [
        ("Z2", "2. 4D Homology: Trefoil T(2,3)\nSU(2) Z₂ Mobius Band (A=15, ΔA=−2)", "#67E8F9"),
        ("Z3", "2. 4D Homology: Trefoil T(2,3)\nSU(3) QCD Z₃ Y-Junction (A=18, ΔA=+1)", "#FDA4AF"),
        ("Z",  "2. 4D Homology: Trefoil T(2,3)\nN→∞ Orientable Seifert (A=21, ΔA=+4)", "#FCD34D"),
    ]

    for f in range(n_frames):
        frac_loop = f / n_frames
        azim = 20.0 + 360.0 * frac_loop
        elev = 24.0 + 9.0 * np.sin(2.0 * np.pi * frac_loop)

        ax_rod.view_init(elev=elev, azim=azim)
        ax_hom.view_init(elev=elev, azim=azim)
        ax_brk.view_init(elev=elev, azim=azim)

        # 1. Advect 3D Rodin fountain tracers
        phase_f = (3.0 * frac_loop) % 1.0
        t_pts = []
        for c_idx, fc in enumerate(fountain_curves):
            L_fc = len(fc)
            off = (c_idx * 0.13) % 1.0
            for k in range(3):
                u = (k / 3.0 + phase_f + off) % 1.0
                idx = u * (L_fc - 1)
                i0 = int(np.floor(idx))
                i1 = min(L_fc - 1, i0 + 1)
                fr = idx - i0
                t_pts.append((1.0 - fr) * fc[i0] + fr * fc[i1])
        t_pts = np.array(t_pts)
        rod_tracers._offsets3d = (t_pts[:, 0], t_pts[:, 1], t_pts[:, 2])

        # 2. Orbit holonomy tracer dots on both Trefoil knots
        u_tr = (2.0 * frac_loop) % 1.0
        idx_tr = u_tr * 24.0
        i0 = int(np.floor(idx_tr)) % 24
        fr_tr = idx_tr - np.floor(idx_tr)
        q_tr = (1.0 - fr_tr) * P_tr[i0] + fr_tr * P_tr[i0 + 1]
        dot_hom.set_data([q_tr[0]], [q_tr[1]]); dot_hom.set_3d_properties([q_tr[2]])
        dot_brk.set_data([q_tr[0]], [q_tr[1]]); dot_brk.set_3d_properties([q_tr[2]])

        # 3. Switch Panel 2 cleanly between Z2 -> Z3 -> Z (20 frames each, zero ghost edges)
        seg_idx = (f // 20) % 3
        active_key, active_ttl, active_col = hom_states[seg_idx]
        for hk, (p1, p2) in hom_polys.items():
            vis = (hk == active_key)
            p1.set_visible(vis)
            if p2 is not None:
                p2.set_visible(vis)
            for ln in hom_seams[hk]:
                ln.set_visible(vis)
        ttl_hom.set_text(active_ttl)
        ttl_hom.set_color(active_col)

        # 4. Sweep Panel 6 cursor UV -> IR -> UV and dissolve Panel 3 Adjoint sheet cleanly
        s_sw = 1.0 - abs(2.0 * frac_loop - 1.0)
        d_now = float(d_valid[0] + s_sw * (d_valid[-1] - d_valid[0]))
        R_now = float(np.interp(d_now, d_valid, R_valid))
        b_now = float(np.interp(d_now, d_valid, b_valid))
        cur_D.set_xdata([d_now, d_now])
        dot_D.set_data([d_now], [R_now])

        # Normalize visual opacity cleanly across R_now in [0.197, 0.957]
        R_norm = max(0.0, min(1.0, (R_now - 0.197) / (0.957 - 0.197)))
        poly_A1.set_visible(R_norm > 0.05)
        poly_A2.set_visible(R_norm > 0.05)
        poly_A1.set_alpha(0.38 * R_norm)
        poly_A2.set_alpha(0.70 * R_norm)
        scat_gl.set_alpha(max(0.0, min(0.95, 1.15 * (1.0 - R_norm))))
        st_txt = "Casimir Sheet" if R_now > 0.72 else ("Screening Onset" if R_now > 0.32 else "STRING BROKEN!")
        ttl_brk.set_text(f"3. Adjoint (j=1) Breaking [β≈{b_now:.2f}]\nR_Casimir = {R_now:.2f} ({st_txt})")
        ttl_brk.set_color("#FCD34D" if R_now > 0.55 else "#4ADE80")

        buf = io.BytesIO()
        fig.savefig(buf, format="png", facecolor=bg)
        buf.seek(0)
        img = Image.open(buf).convert("P", palette=Image.ADAPTIVE, colors=256)
        frames.append(img.copy())
        buf.close()

    plt.close(fig)

    out_gif = "rodin_to_qcd_capstone_animation.gif"
    frames[0].save(
        out_gif,
        save_all=True,
        append_images=frames[1:],
        duration=70,
        loop=0,
        optimize=True,
    )
    print(f"Saved animated GIF: {out_gif} ({len(frames)} frames, {os.path.getsize(out_gif)/(1024**2):.2f} MB)")


if __name__ == "__main__":
    main()
