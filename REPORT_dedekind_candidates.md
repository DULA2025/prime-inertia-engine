# Zeros of the two Dedekind zetas of the conductor-1951 field, and L(ρ₃) at those points

Dula, 2026-12-15. Pre-registration: `PREREGISTRATION_dedekind_candidates.md` (written before any zero was computed). Score: 7 of 7 held.

## The question

The field is the Doud–Moore quintic x⁵ − x⁴ − 780x³ − 1795x² + 3106x + 344. It is even (totally real) icosahedral, with Galois
group A₅ and discriminant 1951⁴, and 1951 is the smallest prime conductor of an even icosahedral representation (Doud–Moore). Its two subfields of interest are F5 (the quintic itself, fixed by A₄) and F6 (the sextic fixed by D₁₀,
here x⁶ − 75x⁴ − 70x³ + 826x² − 210x − 625, discriminant 1951⁴). Then ζ_F5 = ζ·L(χ₄) and ζ_F6 = ζ·L(χ₅).

The Heilbronn rows for D₁₀ (its sign character and one 2-dimensional character), where Artin's conjecture is known, give at any
s₀ ≠ 1: n₃ + n₃′ ≥ 0 and n₃ + n₄ + n₅ ≥ 0, with n₁ ≥ 0. At a zero of ζ the second condition means an extra zero of ζ_F5 or ζ_F6, beyond ζ's.
So a pole of L(ρ₃) at s₀ forces two things at once: L(ρ₃′)(s₀) = 0, and ζ_F5(s₀)·ζ_F6(s₀) = 0. This needs no unproved hypothesis.
The round computes the zeros of ζ_F5 and ζ_F6 on the critical line up to height 20 and tests L(ρ₃) only at those points.

## What was computed

PARI's own L-function code would need 2.3·10⁸ to 1.5·10⁹ Dirichlet coefficients at 152 bits or more for conductor 1951⁴, beyond this
7 GB machine. So a new evaluator was written (`dz_kernels.py`): the theta function on a rotated ray, with the Dirichlet coefficients
binned on a logarithmic grid, so all heights come from one pass over the coefficients.

- Frobenius cycle types for all 41,146,179 primes up to 8·10⁸ (121 s). The class shares match Chebotarev to 4–5 digits.
- Coefficients of L(χ₄), L(χ₅) and H = L(ρ₃)L(ρ₃′) up to 8·10⁸ (59 s). They equal PARI's exactly for n ≤ 10⁵.
- Validation at the same conductor, 1951⁴: H has 43 zeros below height 10. They are exactly PARI's 43 zeros of L(ρ₃) and L(ρ₃′),
  to within 9.3e-10. On L(ρ₃) itself (conductor 1951²) the evaluator reproduces all 80 PARI zeros below 30 to 2·10⁻¹⁰.
- Two rotation angles were run for each function (κ = 12 and 15). Their zeros agree to 1.7e-08 for L(χ₄) and 1.5e-08 for L(χ₅).

## Results

| | Prediction | Outcome |
|---|---|---|
| D1 | The evaluator finds H's 43 known zeros below 10 to within 10⁻⁸, and nothing else | held: largest error 9.3e-10, no extra zero |
| D2 | Zero counts within 2 of the smooth count at T = 10 and 20 | held: L(χ₄) 44 and 97 (44.33, 97.97); L(χ₅) 43 and 99 (43.35, 98.35) |
| D3 | The two rays agree to 10⁻⁷; functional-equation identity to 10⁻¹⁰ | held: 1.7e-08; 1.7e-14 |
| D4 | No Dedekind zero within 10⁻⁶ of a zero of L(ρ₃′); smallest distance above 10⁻⁵ | held: smallest distance 1.28e-03 |
| D5 | Residue bound for L(ρ₃) below 10⁻⁸⁰ at every candidate | held: at most 10^-92.3 |
| D6 | \|L(ρ₃′)\| < 10⁻²⁰ at its own zeros; > 10⁻⁴ at every candidate | held: 4e-36; smallest 4.2e-03 |
| D7 | \|L(χ₄)L(χ₅)\| > 10⁻⁴ at every zero of L(ρ₃′) and at the ζ zero | held: smallest 1.18e-02 |

There are 197 candidate points below height 20: 97 zeros of L(χ₄), 99 zeros of L(χ₅), and the first ζ zero 14.1347
(a zero of both Dedekind zetas). At that ζ zero neither quotient vanishes: |L(χ₄)| = 2.93 and |L(χ₅)| = 0.476.

The closest approach is a near-cluster at height 19.20. L(χ₅) has a zero at 19.201931, L(ρ₃′) one at
19.203207, and L(χ₄) one at 19.207675. The gaps are 1.3·10⁻³ and 4.5·10⁻³. The zero positions are good to about
10⁻⁸ there, so the gaps are resolved by five orders of magnitude. Gaps of this size are expected by chance: with 196 Dedekind zeros
and about 2.5 zeros of L(ρ₃′) per unit height, the typical smallest gap is about 10⁻³.

![Candidate test](dedekind_candidates.png)

**a**, distance from each zero of ζ_F5 (blue) or ζ_F6 (red) below height 20, and from the ζ zero, to the nearest zero of L(ρ₃′).
Grey ticks show the zero-location error, taken as the difference between the two rays. **b**, |L(χ₄)L(χ₅)| at each of the 49 zeros
of L(ρ₃′) below 20, and at the ζ zero. **c**, upper bound on |Res L(ρ₃)| at each Dedekind zero, from the theta-defect fit of
2026-12-14.

## What this shows, and what it does not

Taken together, D4, D6 and D7 say that L(ρ₃′) never vanishes at a zero of ζ_F5·ζ_F6 on the critical line below height 20. By the
Heilbronn rows, L(ρ₃) then has no pole on that segment. This is consistent with the earlier residue bounds, and reached by a
different route.

Limits:
- **Numerical, not certified.** The computation uses double precision and no interval arithmetic.
- **One assumption inside the evaluator.** It uses the theta functional equation without polar terms, so it assumes L(χ₄) and L(χ₅)
  are entire. That is Dedekind's conjecture for F5 and F6, and the Heilbronn rows alone do not prove it for A₅. The two-ray agreement
  and the functional-equation identity check this numerically. The logical step from the computed values to "no pole" does not use it.
- **Only the critical line.** Off-line zeros of the Dedekind zetas were not searched for. The zero counts match the smooth count to
  within 1, which is consistent with there being none below 20, but this is not Turing's method and proves nothing.
- **Height 20 only.** Each step up in height costs more coefficients, roughly as t^(d/2).

## Prior work

Booker (2006, *Experimental Math.* 15) tests Artin's conjecture for S₅ representations up to |t| ≤ 100, and the Riemann hypothesis for
the Dedekind zetas of five A₅ quintics. All five have one real root, so their icosahedral representations are odd, and Artin's
conjecture is known there. 1951 does not appear in his paper. The conductor-1951 field is totally real, the even case, where Artin's
conjecture is open. No earlier list of zeros of ζ_F5 or ζ_F6 for this field was found, but LMFDB was not checked.

## Files

- `dedekind_candidates.csv`: the 197 candidates, with distances, \|L(ρ₃′)\|, \|L(ρ₃)\| and the residue bound.
- `dedekind_dual_check.csv`: \|L(χ₄)\|, \|L(χ₅)\| at the zeros of L(ρ₃′) and at the ζ zero.
- `dedekind_zeros.csv`: all zeros of L(χ₄), L(χ₅) (to 20.5) and of H (to 10.5), on both rays.
- `dz_kernels.py`: the classification, sieve and kernel code.
