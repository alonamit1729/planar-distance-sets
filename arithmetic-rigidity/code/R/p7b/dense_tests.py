# Reviewer phase 7b: exact D(S) (number of distinct nonzero distances) for subsets S of Z[i] in the disc of radius R,
# by FFT autocorrelation, compared with (i) the full disc with the same number of points (exact, interpolated in the
# radius) and (ii) the asymptotic prediction 0.9730 |S| / sqrt(log |S|).
import sys, numpy as np
from math import log, sqrt, pi

def D_of(mask):
    """mask: boolean array (2L+1)x(2L+1), index (x+L,y+L). returns (|S|, D)."""
    n = mask.shape[0]; L = (n-1)//2
    P = 1
    while P < 2*n: P *= 2
    f = np.fft.rfft2(mask.astype(np.float64), s=(P, P))
    ac = np.fft.irfft2(f*np.conj(f), s=(P, P))
    idx = np.fft.fftfreq(P, 1.0/P).astype(np.int64)      # 0..P/2-1, -P/2..-1
    dx, dy = np.meshgrid(idx, idx, indexing='ij')
    nn = (dx*dx+dy*dy)[ac > 0.5]
    nn = nn[nn > 0]
    return int(mask.sum()), int(np.unique(nn).size)

def grid(R):
    L = int(R)+1
    x = np.arange(-L, L+1)
    return np.meshgrid(x, x, indexing='ij')

_disc = {}
def disc_curve(Rmax):
    """(|disc(rho)|, D(disc(rho))) for a range of rho, for interpolation."""
    pts = []
    for rho in np.linspace(Rmax*0.2, Rmax, 17):
        X, Y = grid(rho); c, d = D_of(X*X+Y*Y <= rho*rho); pts.append((c, d))
    return np.array(pts, dtype=float)

def disc_D(card, curve):
    # interpolate log D against log card
    return float(np.exp(np.interp(log(card), np.log(curve[:, 0]), np.log(curve[:, 1]))))

def sets(R, rng):
    X, Y = grid(R); disc = X*X+Y*Y <= R*R
    out = []
    out.append(("full disc", disc))
    out.append(("Z+2iZ (order of conductor 2; = classes {0,1} mod 2)", disc & (Y % 2 == 0)))
    out.append(("(1+i)Z[i] (= classes {0,1+i} mod 2)", disc & ((X+Y) % 2 == 0)))
    out.append(("2Z[i]", disc & (X % 2 == 0) & (Y % 2 == 0)))
    out.append(("classes {0,1,i} mod 2", disc & ~((X % 2 == 1) & (Y % 2 == 1))))
    out.append(("(2+i)Z[i]", disc & ((X-2*Y) % 5 == 0)))
    out.append(("classes {0,1} mod (2+i)", disc & (((X-2*Y) % 5 == 0) | ((X-2*Y) % 5 == 1))))
    out.append(("x = 0 mod 3 (3Z+iZ)", disc & (X % 3 == 0)))
    out.append(("x = 0 mod 5 (5Z+iZ)", disc & (X % 5 == 0)))
    out.append(("random half", disc & (rng.random(X.shape) < 0.5)))
    out.append(("random 1/10", disc & (rng.random(X.shape) < 0.1)))
    out.append(("random half of 2Z[i]", disc & (X % 2 == 0) & (Y % 2 == 0) & (rng.random(X.shape) < 0.5)))
    out.append(("annulus 0.9R<=|z|<=R", disc & (X*X+Y*Y >= 0.81*R*R)))
    out.append(("sub-disc radius R/2 centred R/2", (X-R/2)**2+Y*Y <= R*R/4))
    out.append(("half disc x>=0", disc & (X >= 0)))
    out.append(("two sub-discs radius R/4 at +-3R/4", ((X-0.75*R)**2+Y*Y <= R*R/16) | ((X+0.75*R)**2+Y*Y <= R*R/16)))
    out.append(("disc & (Z+2iZ) on x<0, full on x>=0", disc & ((Y % 2 == 0) | (X >= 0))))
    out.append(("2Z[i] on x<0, (2Z[i]+1) on x>=0", disc & (Y % 2 == 0) & (((X % 2 == 0) & (X < 0)) | ((X % 2 == 1) & (X >= 0)))))
    return out

if __name__ == "__main__":
    for R in [int(a) for a in sys.argv[1:]]:
        rng = np.random.default_rng(12345+R)
        curve = disc_curve(R)
        print(f"R = {R}   (disc: |S|={int(curve[-1,0])}, D={int(curve[-1,1])}, D sqrt(log|S|)/|S| = {curve[-1,1]*sqrt(log(curve[-1,0]))/curve[-1,0]:.4f}; limit 0.9730)")
        print(f"{'set':58s} {'|S|':>9s} {'dens':>6s} {'D(S)':>8s} {'D/D(disc,same card)':>20s} {'D sqrt(log|S|)/(0.9730|S|)':>27s}")
        for name, m in sets(R, rng):
            c, d = D_of(m)
            print(f"{name:58s} {c:9d} {c/(pi*R*R):6.3f} {d:8d} {d/disc_D(c, curve):20.4f} {d*sqrt(log(c))/(0.9730*c):27.4f}", flush=True)
        print()
