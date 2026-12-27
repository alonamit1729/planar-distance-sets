"""Figures of the note distance-profiles.tex.

  fig-profiles.png   profiles of three points of the disc |z|^2 <= 1000 (3643 points, 980 distances): the centre, a point
                     halfway out, a point on the rim; bars = m_p(N), line = r(N) times the fraction of the circle
                     |z - p|^2 = N that lies in the disc (the "geometric envelope")
  fig-seen.png       d_p / d against |p| / R for every point of the disc |z|^2 <= 3000, with ((1 + rho)/2)^2 and the proved
                     lower bound (s*(rho)/2)^2

Run: python3 figures.py   (pip install numpy matplotlib; about 30 seconds)
"""
import math
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from profiles import disc, r_eis

INK, INK2, GRID = '#191919', '#666666', '#e5e5e5'
S1, S2 = '#257de0', '#f47230'
plt.rcParams.update({'font.size': 10, 'axes.edgecolor': INK2, 'axes.labelcolor': INK, 'xtick.color': INK2,
                     'ytick.color': INK2, 'axes.spines.top': False, 'axes.spines.right': False})


def profile_matrix(R2):
    a, b = disc(R2); x = 4 * R2; n = len(a)
    M = np.zeros((n, x + 1), np.int32)
    for i in range(n):
        da = a - a[i]; db = b - b[i]; M[i] = np.bincount(da * da + da * db + db * db, minlength=x + 1)
    M[:, 0] = 0
    return a, b, M


def arc_fraction(rho, s):
    """Fraction of the circle of radius s about a point at distance rho from the centre of the unit disc inside the disc."""
    if s <= 1 - rho:
        return 1.0
    if s >= 1 + rho:
        return 0.0
    c = (1 - rho * rho - s * s) / (2 * rho * s)
    return 1 - math.acos(max(-1, min(1, c))) / math.pi


def fig_profiles():
    R2 = 1000; a, b, M = profile_matrix(R2); R = math.sqrt(R2)
    r = r_eis(4 * R2); nrm = np.sqrt(a * a + a * b + b * b) / R
    picks = [int(np.argmin(nrm)), int(np.argmin(np.abs(nrm - 0.5))), int(np.argmax(nrm))]
    fig, axs = plt.subplots(3, 1, figsize=(8, 7.2), sharex=True)
    for ax, i in zip(axs, picks):
        N = np.nonzero(M[i])[0]
        ax.vlines(np.sqrt(N) / R, 0, M[i, N], color=S1, lw=1.2)
        grid = np.arange(1, 4 * R2 + 1); loes = grid[r[1:] > 0]
        env = np.array([r[k] * arc_fraction(nrm[i], math.sqrt(k) / R) for k in loes])
        # smooth: average multiplicity per unit of distance, shown as the mean of r(N) * fraction over a window
        s = np.sqrt(loes) / R; w = 0.04
        cen = np.linspace(0, 2, 201); sm = [env[(s > c0 - w) & (s <= c0 + w)].sum() / max(1, ((s > c0 - w) & (s <= c0 + w)).sum()) for c0 in cen]
        ax.plot(cen, sm, color=S2, lw=2)
        dp = int((M[i] > 0).sum())
        ax.set_title('|p|/R = %.2f:  sees %d of the %d distances,  largest entry %d' % (nrm[i], dp, int((M.sum(0) > 0).sum()), M[i].max()),
                     loc='left', fontsize=10, color=INK)
        ax.grid(axis='y', color=GRID, lw=0.8); ax.set_ylabel('points at distance')
    axs[-1].set_xlabel('distance / R')
    axs[0].text(0.62, 0.9, 'bars: the profile m_p(N)\nline: average of r(N) x (fraction of the circle inside the disc)',
                transform=axs[0].transAxes, fontsize=9, color=INK2, va='top')
    fig.suptitle('Profiles of three points of the lattice disc |z|² ≤ 1000 (3643 points)', x=0.06, ha='left', color=INK)
    fig.tight_layout(); fig.savefig('fig-profiles.png', dpi=200); plt.close(fig)


def fig_seen():
    R2 = 3000; a, b, M = profile_matrix(R2)
    supp = M.sum(0) > 0; d = supp.sum(); dp = (M[:, supp] > 0).sum(1)
    rho = np.sqrt(a * a + a * b + b * b) / math.sqrt(R2)
    t = np.linspace(0, 1, 200)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.scatter(rho, dp / d, s=8, color=S1, alpha=0.5, lw=0, label='points of the disc |z|² ≤ 3000')
    ax.plot(t, ((1 + t) / 2) ** 2, color=S2, lw=2, label='((1+ρ)/2)²')
    sstar = (np.sqrt(3) * t + np.sqrt(4 - t * t)) / 2
    ax.plot(t, (sstar / 2) ** 2, color=INK2, lw=1.5, ls='--', label='proved lower bound (s*(ρ)/2)²')
    ax.set_xlabel('ρ = |p| / R'); ax.set_ylabel('d_p / d  (share of the distances seen from p)')
    ax.grid(color=GRID, lw=0.8); ax.legend(frameon=False, fontsize=9, loc='upper left')
    fig.tight_layout(); fig.savefig('fig-seen.png', dpi=200); plt.close(fig)


if __name__ == '__main__':
    fig_profiles(); fig_seen()
