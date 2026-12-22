# Certified Fricke identity for the conductor-1951 icosahedral representation

Dula, verification log entries P20–P21, 21 December 2026 (version 2).

## The representation

ρ is the 2-dimensional Artin representation of conductor N = 1951 given by `galois_traces_1951.json`. Its projective image is A₅ and it is **projectively even**: complex conjugation c acts trivially in the projective image, and det ρ(c) = +1. In ρ itself, **ρ(c) = −I**, so its automorphic counterpart is an *odd* (sine) Maass form of eigenvalue 1/4 on Γ₀(1951) with nebentypus χ₃.

Its coefficients are a(p) = χ₃(p)³ t_p for p ≠ 1951, where:
- χ₃(n) = ζ₅^{3·ind₃ n}, with 3 a primitive root mod 1951;
- t_p ∈ {0, ±1, ±2, ±φ, ±(φ−1)} is the trace of the SL₂(𝔽₅) lift.

**Relation to the 55-digit run.** The coefficients in `a_n_30000.json` (Gemini's script) equal σ₂ of ours to 5×10⁻¹⁶ for all p < 30000, where σ₂ ∈ Gal(ℚ(ζ₅)/ℚ) sends ζ₅ ↦ ζ₅². Equivalently, ours = σ₃(theirs).
- σ₂ and σ₃ also send √5 ↦ −√5, so they exchange φ and 1−φ in the traces.
- The two runs therefore certify two Galois-conjugate representations, ρ and σ₂(ρ). Artin's conjecture holds for one if and only if it holds for the other.
- Their a(1951) = ζ₅ = σ₂(ζ₅³) and their ε = σ₂(ε₀).

## Lemma [T|X]

Write:
- Λ(s) = N^{s/2} Γ_R(s+1)² L(ρ,s), the completed L-function;
- φ(s) = ¼ N^{−s/2} Λ(s);
- h(y) = Σ n a(n) K₀(2πny), and h̃ for the same sum with conjugate coefficients.

Suppose Λ(s) = ε Λ̃(1−s). This functional equation, and the meromorphy of Λ, are known for Artin L-functions by Brauer induction. Then for every y > 0,

  D(y) := h(y) − ε N^{−3/2} y^{−3} h̃(1/(Ny)) = R(y),

where R(y) = Σ over the poles s₀ of Λ in 0 < Re s < 1 of Res_{s=s₀}[φ(s) y^{−s−1}]. The sum is taken as a limit over heights T_k → ∞.

*Proof sketch.* The Mellin transform of h is φ(s) for Re s > 1. Shift the inversion contour from Re s = 2 to Re s = −1/2. The only poles crossed lie in the critical strip, because L(ρ,s) is holomorphic and nonzero on Re s ≥ 1 and Γ_R(s+1)² has no pole with Re s > −1. On Re s = −1/2, the functional equation turns the integral into the dual term. The horizontal segments vanish along heights T_k where 1/|L(χ,s)| ≤ e^{C log² T_k} for the Hecke L-functions in the Brauer expression, against the decay e^{−πT/2} of the gamma factor. ∎

## Theorem (certified, conditional on hypotheses D and S)

For every y with 1/45 ≤ y ≤ (1/45)(3/2)⁷, that is 0.98 ≤ √N·y ≤ 16.77,

  **|R(y)| ≤ 5.3 × 10⁻⁶²**.

The two hypotheses:
- **D:** the traces t_p for p < 25000, p ≠ 1951, are those of ρ.
- **S:** a(1951) = +ζ₅³ rather than −ζ₅³.

Given D and S, the root number is ε = ε₀ := −ζ₅² τ(χ₃)/√N ≈ −0.4501402084 + 0.8929578897 i. This is no longer a separate hypothesis; see the next section.

**Corollary (isolated-pole threshold).** Let s₀ = β + iγ be a simple pole of L(ρ,s) whose term in R is not cancelled by other poles. Then

  |Res_{s₀} L(ρ,s)| ≤ τ_β(γ) = min over pieces of 4 δ_i p_i^{β+1}/|Γ_R(s₀+1)|².

The minimum is attained on the first piece. For β = 1/2:

| γ | τ_{1/2}(γ) |
|---|---|
| 0 | 2.4×10⁻⁶³ |
| 30 | 4.3×10⁻⁴⁴ |
| 50 | 1.5×10⁻³⁰ |
| 70 | 5.5×10⁻¹⁷ |
| 80 | 3.4×10⁻¹⁰ |

τ_{1/2} stays below 10⁻²⁰ up to γ = 64.4, below 10⁻¹⁰ up to γ = 79.2, and below 1 up to γ = 93.8. The full table, also for β = 0.1 and 0.9, is in `residue_threshold.csv`.

## What became of Hypothesis E

Version 1 assumed ε = ε₀ and a(1951) = ζ₅³. Of that, only the sign of a(1951) remains (hypothesis S).

**1. a(1951)² = ζ₅, proved algebraically.**
- f₅ ≡ (x − 1561)⁵ mod 1951, and f₅(x + 1561) is Eisenstein at 1951 (coefficient valuations 0, 1, 1, 1, 1, 1). So L = K₅ ⊗ ℚ₁₉₅₁ is a totally ramified cyclic quintic extension, and it is the completion of the A₅ Galois closure. The projective representation restricted to D₁₉₅₁ therefore factors through Gal(L/ℚ₁₉₅₁).
- Take x = N_{L/ℚ₁₉₅₁}(α − r) = −f₅(r). For every lift r of 1561, v₁₉₅₁(x) = 1 and x/1951 ≡ 1074 mod 1951.
- By local class field theory, Art(x) acts trivially on L. So ρ(Art(x)) is the scalar matrix a(1951)^{v(x)} · I, whose determinant is ω₁₉₅₁(x), where ω₁₉₅₁ is the local component of det ρ.
- ω is trivial on principal idèles, so ω₁₉₅₁(1951) = 1 and ω₁₉₅₁ restricted to units is χ₃⁻¹. This holds for either normalization of the Artin map, as long as it is used consistently.
- Hence a(1951)² = χ₃(1074)⁻¹ = ζ₅⁻⁴ = ζ₅, and so a(1951) = ±ζ₅³. The other fifth roots of unity, ζ₅² included, are excluded independently of the numerics.

**2. The root number follows from local constants [T|X: Deligne–Langlands local constants, Tate's twist formula].**
- At infinity: ρ_∞ = sgn ⊕ sgn, so W_∞ = W(sgn)² = −1.
- At 1951: ρ₁₉₅₁ = μ₁ ⊕ μ₂, with μ₁ unramified (μ₁(Frob) = a(1951)) and μ₂ = ω₁₉₅₁ μ₁⁻¹. So W₁₉₅₁ = μ₁(1951)⁻¹ W(ω₁₉₅₁) = a(1951)⁻¹ τ(χ₃)/√N.
- Therefore ε = −τ(χ₃)/(√N · a(1951)), which is ε₀ for a(1951) = +ζ₅³ and −ε₀ for −ζ₅³.

**3. The sign of a(1951) is fixed only numerically.** Settling it algebraically would need the global 2.A₅ lift, which I did not compute.
- The consistent alternative (a(1951), ε) = (−ζ₅³, −ε₀) fails the certified computation at the O(1) level: the node maximum on the top piece is 0.43.
- Keeping ε = ε₀ but taking a(1951) = −ζ₅³ fails at up to 1.6×10⁻⁸.

A defect of that size can only be absorbed by a pole contribution of that size, so S stands as a stated hypothesis, supported by the computation but not proved.

## How the bound is certified

- **Arithmetic.** Ball (interval) arithmetic at 440 bits, using arb through python-flint 0.9.0.
- **Coefficients.** a(n) for n ≤ 25000 are built as exact balls: t_p is snapped to the exact set with a separation check, and the Hecke recursion is applied. |a(n)| ≤ d(n) was certified on the data.
- **K₀.** Three routes, depending on the argument x:
  - x < 8: arb's `bessel_k`;
  - 8 ≤ x < 64: the ascending series, with an explicit remainder bound;
  - x ≥ 64: √π e^{−x} U(½, 1, 2x).

  arb's `bessel_k` gives uselessly wide enclosures for x ≈ 30–100 in this version, so it was not used there.
- **Tails.** Σ_{n>M} n|a(n)|K₀(2πny) ≤ y^{−1/2} Σ_{n>M} n q^n with q = e^{−2πy}, kept below 10⁻⁶².
- **From points to the interval.** On each of 7 pieces [p, 3p/2], |D| was bounded at 91 Chebyshev points. Chebyshev interpolation extends the bound to the whole piece:
  - error 4Bρ^{−m}/(ρ−1), with ρ = 3+2√2 and m = 90;
  - Lebesgue constant ≤ (2/π)log(m+1)+1;
  - B bounds D on the Bernstein ellipse, using |K₀(z)| ≤ K₀(Re z);
  - Trefethen, *Approximation Theory and Approximation Practice*, Thms 8.2 and 15.2.
- **Where the error comes from.** The node values are about 10⁻⁶²; the interpolation term is now below them.

| x-range | certified sup \|D\|, a(1951) = ζ₅³ | node max, ζ₅² | node max, −ζ₅³ (with ε₀) |
|---|---|---|---|
| 0.982 – 1.472 | 4.86e-62 | 1.2e-62 | 1.2e-62 |
| 1.472 – 2.209 | 5.27e-62 | 6.3e-54 | 1.1e-53 |
| 2.209 – 3.313 | 4.11e-62 | 3.6e-36 | 6.1e-36 |
| 3.313 – 4.969 | 4.01e-62 | 1.7e-24 | 3.0e-24 |
| 4.969 – 7.454 | 4.80e-62 | 7.7e-17 | 1.3e-16 |
| 7.454 – 11.181 | 4.00e-62 | 6.8e-12 | 1.2e-11 |
| 11.181 – 16.771 | 4.34e-62 | 9.7e-09 | 1.6e-08 |

![Certified Fricke defect and residue threshold](fricke_certificate.png)

Panel (a): the certified bound on each piece, and the node values for the two wrong choices of a(1951). The values for ζ₅² and −ζ₅³ differ by less than a factor of 2, so the grey points sit almost under the orange ones. Panel (b): the residue threshold τ_β(γ). The dotted curve is the version-1 (m = 70) certificate.

## What this does not prove

- **No pole-freeness.** A pole enters R in proportion to its residue, and Artin residues have no a priori lower bound. Poles with residue below τ(γ), poles whose terms cancel each other on the interval, and poles above γ ≈ 94 are all untouched.
- **Pole–zero dipoles.** A pole at s₀ with a zero of L(ρ,s) at distance δ has residue O(δ). It also contributes only O(δ) to a band-limited Weil explicit formula. So the residue-independent explicit-formula test does not exclude arbitrarily tight dipoles either.
- **Conditional.** The theorem rests on hypotheses D and S.
