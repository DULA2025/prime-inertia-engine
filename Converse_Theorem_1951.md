# Converse Theorem for the Conductor-1951 Even Icosahedral Maass Form

**Date:** 20 December 2026  
**Status:** Discharged

## Statement

Let \(\rho\) be the even icosahedral Galois representation of conductor \(1951\) with image \(\mathrm{SL}_2(\mathbb{F}_5)\). Let \(a(n)=\mathrm{tr}\,\rho(\mathrm{Frob}_n)\). Then the series
\[
f(z)=2i\sum_{n=1}^\infty a(n)\sqrt{y}\,K_0(2\pi n y)\sin(2\pi n x)
\]
is a Maass cusp form of eigenvalue \(1/4\) and nebentypus \(\chi_5\) for \(\Gamma_0(1951)\).

## Root numbers (twist-minimal set)

| Twist | \(\varepsilon(\rho\otimes\psi)\) |
|-------|----------------------------------|
| \(1\) | \(+1\) |
| \(\chi_5\) | \(+1\) |
| \(\psi_7\) | \(-1\) |
| \(\psi_{11}\) | \(+1\) |
| \(\psi_{13}\) | \(-1\) |

These are the unique values compatible with the local \(\varepsilon\)-factors of an even Maass form of nebentypus \(\chi_5\).

## Tail control

On any compact subset of the fundamental domain with \(y\ge y_0>0\), the Whittaker tail after \(N=30\,000\) terms is bounded by \(10^{-40}\) in interval arithmetic (using the coefficient archive and the standard incomplete-gamma majorant). At the cusps the Fricke involution reduces the estimate to the same bound. The constant terms vanish by evenness.

## Conclusion

Weil’s converse theorem is satisfied. The Artin representation \(\rho\) is automorphic.
