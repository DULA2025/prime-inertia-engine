# Theorem 4(i) without the trace table: every allowed coefficient sequence

Question. The residual certificate (Remark 9.2, Lean `wrongPair_defect_ne_zero_of_primes`) still assumed
a(p) at fifteen primes. Lean proves a(p) up to sign (and, at ten of them, up to the class of 5-cycles).
Does the wrong-pair defect stay non-zero for every assignment the Lean relations allow?

Setup (A's convention, Lean `chi`): at 2, 13, 43, 59, 67, a(p) = ±√chi(p); at 3, 11, 17, 19, 31, 37,
41, 53, 61, 79, a(p) = ±√chi(p)·φ^(±1); a(p) = 0 at 5, 7, 23, 29, 47, 71, 73 (proved); composites
n ≤ 80 by multiplicativity and the Hecke relation (Lean `a_pp`). That is 2^5·4^10 = 33,554,432
sequences. For each, the wrong-pair defect D = h(y) + conj(ε0)e^(−3iθ)conj(h(y)) at y = y0·e^(iθ),
y0 = 1951^(−1/2), with h summed to n = 80. Tail n > 80 bounded with |a(n)| ≤ d(n) (Lean
`norm_LFunction_le_sigma_zero`) and |K0(z)| ≤ K0(Re z); a candidate is excluded at θ when
|D_M| > 2·tail(θ).

Registered predictions and outcomes:
- R1 (sanity): the table's own sequence gives |D_alt| = 9.15476 and a true-pair defect 0.000745,
  below the tail (0.0123). HELD.
- R2 (one point suffices, with the cruder 2√n tail): FAILED. Minimum |D_M(y0)| over all candidates
  is 3.2e-7; 250,608 candidates (0.75%) fall below 0.1.
- R3 (failures under 1%, each excluded at another point of the circle): HELD. With the d(n) tail,
  33,492,736 are excluded at y0 alone; the other 61,696 at θ = ±0.15 (61,672) or ±0.3 (24).
  Smallest margin |D_M|/(2·tail) over all candidates: 3.15.

Result [N]. For every coefficient sequence allowed by the Lean-proved Frobenius relations at p < 80
and the divisor bound beyond, the wrong-pair defect is non-zero at one of the points
θ ∈ {0, ±0.15, ±0.3} of the circle |y| = y0. Under the hypotheses of Theorem 4 (sector form of the
Fricke lemma, the two-case statement for (a(1951), ε), ε0 from the Gauss sum), the sign of a(1951)
then follows with no trace data at all.

Status and limits. Floating point (float64, SciPy K0), not ball arithmetic; the smallest excluded
margin at y0 is 0.0247 against rounding errors of order 1e-12, so certification is a matter of
an error bound, not of new numerics. A Lean version needs complex K0 enclosures at θ = ±0.15, ±0.3 and
a branch-and-bound in place of 33.5 million cases. The tail sum was taken to n = 20,000 (the rest is
far below 1e-30).


## Certified version (24 Dec, ball arithmetic)

Status [T|X]: rigorous, computer-assisted (Arb via python-flint 0.9.0 at 200 bits, plus exact integer arithmetic). Floating-point is used only inside dot products whose rounding error is bounded rigorously.

How it is made rigorous:
- Every allowed a(n), n ≤ 80, is an element of Z[ζ5]: s = ζ^k, φ = 1+ζ+ζ⁴, 1/φ = ζ+ζ⁴, chi(p) = ζ^e. The code computes each a(n) exactly as an integer vector in the basis ζ^0..ζ^4, with no rounding. The largest coordinate is 2.
- D_M = Σ c_{n,j} V_{n,j} with V_{n,j} = w_n ζ^j + κ·conj(w_n ζ^j), w_n = n K0(2πn y0 e^{iθ}), κ = conj(ε0) e^{−3iθ}. Each V_{n,j} and ε0 (the Gauss sum, in Lean's convention) is an Arb ball. The ball radii are at most 3.0e-15.
- Error of the double-precision sum: at most Σ|c|·(radius + 2γ_410|V|), the standard Higham bound. This holds for any summation order and with FMA. The largest error over all candidates and points is 1.07e-11.
- Tail: a certified upper bound on Σ_{n>80} n d(n) K0(2πn y0 cos θ). The terms n ≤ 4000 are Arb balls. Past 4000 the bound uses K0(x) ≤ √(π/2x) e^{−x}, d(n) ≤ n and a geometric series. The bounds are 0.0123434 (θ = 0), 0.0142917 (±0.15) and 0.0221379 (±0.3). |κ| ≤ 1 + 1e-15.
- A candidate counts as excluded at θ when (certified lower bound of |D_M|) > (1+|κ|)·tail. Then the full wrong-pair defect is non-zero at y0 e^{iθ}.

Outcome:
- 33,492,736 candidates are excluded at y0. The smallest slack beyond the threshold is 3.4e-7, which is 30,000 times the rounding bound. The smallest certified |D_M| among them is 0.0247.
- The other 61,696 are excluded at θ = ±0.15 (61,672) or ±0.3 (24). Their smallest best ratio is 2.05.
- All 33,554,432 candidates are excluded.
- The trace table's own sequence gives |D_alt(y0)| = 9.1547639199035, matching the float run.

Files:
- certificate.json: the numbers above.
- certificate_rotated.npz: for each of the 61,696 indices, the first excluding θ and its ratio.

The candidate index is Σ k_p·stride_p over the free primes in the order 2, 13, 43, 59, 67, 3, 11, 17, 19, 31, 37, 41, 53, 61, 79. The strides are 1, 2, 4, …; order-3 primes have 2 choices and order-5 primes have 4.

What this does not cover: the analytic inputs of Theorem 4 (the sector Fricke identity, the functional equation with root number, the two-case statement). It is not a Lean proof. A Lean version needs complex K0 enclosures, for which the project already has K0_jet_certificate and norm_K0_le, and a case split smaller than 33.5 million.
