# Blueprint: the converse theorem and the existence of ρ (conductor 1951)

Status as of 24 Dec 2026. Labels: DONE = in this Lean project, with no sorry and only the standard axioms; OPEN = not started.

## What already exists elsewhere (checked 24 Dec 2026)

- **Lean proof of Fermat's Last Theorem** (github.com/anthropics/fermats-last-theorem, Lean 4.33.1, Mathlib v4.33.0). Its Langlands–Tunnell step contains:
  - A converse theorem for GL₂ over a number field, in adelic form with Rankin–Selberg integrals: `LanglandsTunnell.Converse.exists_isArithGenuineCuspRealizable_of_isJLNice`. Its hypothesis `IsJLNice` covers the twisted L-functions.
  - `LanglandsTunnell.Converse.isNicePinned_of_entire_pair`, which turns "entire, bounded in vertical strips, functional equation" into the form the converse theorem needs.
  - Artin L-functions: conductor, Euler factors, a functional equation for odd two-dimensional ρ (`ArtinL.exists_completedLSeries_functionalEquation_of_odd`) and for abelian characters.
  - An explicit lift for the octahedral case (`LanglandsTunnell.ExplicitLift.*`).
  - Its stated scope is "the octahedral case with explicit lift"; general soluble image is not proved. Even representations and the icosahedral case are not covered.
- **Booker–Lee–Zubrilina** (arXiv:2611.07921): Lean formalization of their finiteness Theorems 1.1–1.3. These cover Dirichlet series with the Euler product and functional equation of holomorphic newforms, even weight. That is not weight 0 or 1, and not a classical Weil converse theorem.
- **Mathlib** already has Mellin inversion (`Mathlib/Analysis/MellinInversion.lean`), Phragmén–Lindelöf (`Mathlib/Analysis/Complex/PhragmenLindelof.lean`), the abstract functional-equation machinery and Γ₀(N).
- **Existence:** no Lean construction of any icosahedral Artin representation was found.

## Target C: converse theorem (`WeilConverse1951`, in `ConverseTarget.lean`)

Statement: Artin's conjecture implies `IsMaassForm1951 A`, i.e. W(γz) = χ(d) W(z) on Γ₀(1951), where W(z) = Σ_{n≠0} a(|n|) √y K₀(2π|n|y) e(nx).

| Step | Content | Status |
|---|---|---|
| C1 | Statement; invariance under T (`maassW_T_smul`) | DONE |
| C2 | Absolute convergence of W: each term ≤ e^{−2π\|n\|y} (`norm_maassTerm_le`, `summable_maassTerm`, `norm_maassW_le`) | DONE |
| C3 | Functional equation of L(ρ, s) for even ρ, with Γ_ℝ(s)². Adapt FLT's odd proof (Brauer induction to Hecke characters) | OPEN |
| C4 | Functional equations of the twists ρ⊗ψ, ψ mod q, q ≠ 1951 | OPEN |
| C5 | Boundedness in vertical strips: finite order plus Mathlib's Phragmén–Lindelöf | OPEN |
| C6a | Route 1: port FLT's adelic converse theorem to this toolchain, and identify its cusp form with W | OPEN, large |
| C6b | Route 2: classical Weil converse theorem for weight-0 Maass forms, in the sub-steps below | in progress |
| C6b.1 | Mellin transform of K₀: ∫₀^∞ t^{s−1}K₀(t)dt = 2^{s−2}Γ(s/2)², real s > 0, with integrability (`K0Mellin.lean`: `integral_rpow_mul_K0r`, `integrableOn_rpow_mul_K0r`, `K0r_eq_half_integral`) | DONE |
| C6b.2 | Hecke's identity on the imaginary axis: ∫₀^∞ y^{s−3/2}W(iy)dy = ½π^{−s}Γ(s/2)²L(ρ,s), real s > 3/2 (`HeckeMellin.lean`: `mellin_maassW_axis`, `maassW_eq_Waxis`) | DONE |
| C6b.3 | The same for complex s with Re s > 3/2, by holomorphy and the identity theorem (`HeckeMellinC.lean`: `mellin_Waxis_complex`; also \|W(iy)\| ≤ 2/(e^{2πy}−1), continuity of K₀ and of W(iy), holomorphy of the Mellin transform) | DONE |
| C6b.4 | Mellin inversion plus a contour shift: the functional equation and growth bounds (C3, C5, as explicit hypotheses) give W(iy) = ε·conj W(i/(1951y)) for y > 0 (`FrickeAxis.lean`: `fricke_axis`; abstract form `fricke_of_functionalEquation` and line shift `integral_vertical_shift` in `FrickeShift.lean`) | DONE (conditional on C3, C5) |
| C6b.5 | The odd companion is not needed: ρ is even, W(−x+iy) = W(x+iy) (`FrickeEven.lean`: `maassW_refl`), so ∂ₓW = 0 on the axis | DONE |
| C6b.6 | From the axis to all of ℍ, in the sub-steps below | in progress |
| C6b.6a | F(z) = W(z) − ε·conj W(−1/(1951z)) is even (`frickeDiff_refl`, via `fricke_refl`) and vanishes on the imaginary axis under C3, C5 (`frickeDiff_axis`) | DONE |
| C6b.6b | y²(∂ₓ²+∂ᵧ²)W = −¼W (along coordinate lines) | DONE |
| C6b.6b.1 | Term level: ψ(y) = √y K₀(cy) has ψ'' = (c² − 1/(4y²))ψ, and each term u_n = a(\|n\|)√y K₀(2π\|n\|y)e(nx) satisfies y²(∂ₓ²+∂ᵧ²)u_n = −¼u_n (`TermEigen.lean`: `prof2_eq`, `iteratedDeriv_two_prof`, `iteratedDeriv_two_eAdd`, `termXY_eigen`) | DONE |
| C6b.6b.2 | Series level: y²(∂ₓ²W + ∂ᵧ²W) = −¼W for y > 0, by term-by-term differentiation (`SeriesEigen.lean`: `WXY_eigen`; bounds `norm_K0d_le` \|K₀'(x)\| ≤ (2/x)(π/x)^{1/2}e^{−x/2}, `norm_prof_le`, `norm_prof1_le`, `norm_prof2_le`) | DONE |
| C6b.6c | The same for z ↦ W(−1/(1951z)): the Laplacian commutes with the Fricke map. Needs joint C² smoothness of W on ℍ (not only along coordinate lines) and the two-variable chain rule; or the coordinates z = e^{s+iθ}, where Fricke∘reflection is s ↦ −log 1951 − s | OPEN |
| C6b.6d | `EvenEigenfunctionVanishes` (stated in `FrickeEven.lean`): an even smooth Laplace eigenfunction vanishing on the axis vanishes on ℍ (all x-derivatives vanish on the axis by the recurrence from the equation; then real analyticity) | OPEN |
| C6b.7 | Weil's twisting argument: invariance under all of Γ₀(1951) from the twisted functional equations (C4) | OPEN |

Holomorphy of the twists given Artin's conjecture is already in the project (`artin_twist_dirichlet`).

Blocker for C6a: FLT is about 13 million lines on Lean 4.33.1. It cannot be built here (no Mathlib cache; cache.mathlib.org answers 403), and its files do not compile against this project's Mathlib.

## Target E: existence (`Rho1951Exists`, in `Statement.lean`)

Plan: ρ = (ρ₀ ∘ π) ⊗ χ³, where
- π : Gal(N/ℚ) → SL₂(𝔽₅) comes from a quadratic extension K̃ of the A₅-field K (splitting field of f₅);
- N = K̃ · (the quintic subfield of ℚ(ζ₁₉₅₁));
- det ρ = (χ³)² = χ, since det ρ₀ = 1.

| Step | Content | Status |
|---|---|---|
| E1 | Gal(f₅) ≅ A₅ (`card_galF5`, `range_galPerm`) | DONE |
| E2 | Faithful ρ₀ : SL₂(𝔽₅) → SL₂(ℂ) (`Icosa.rho0`, `rho0_injective`, `rho0_negOne`) | DONE |
| E3 | An explicit polynomial for K̃ (SL₂(𝔽₅)-extension unramified outside 1951), found by computer algebra; Lean proof that its Galois group maps onto SL₂(𝔽₅) compatibly with f₅ | OPEN, hard |
| E4 | N, π and the twist by χ³; checking `projField_eq` and `det_frob` | OPEN |
| E5 | Unramified outside 1951 and `tame_1951` (inertia invariants of dimension 1) | OPEN, hard (ramification in degree 120 and 600) |
| E6 | Assemble the `ArtinRep2` witness | OPEN |

## Files added on 24 Dec

- `Artin1951/K0Mellin.lean`, `Artin1951/HeckeMellin.lean`, `Artin1951/HeckeMellinC.lean`: C6b.1–C6b.3.
- `Artin1951/FrickeShift.lean`, `Artin1951/FrickeAxis.lean`: C6b.4.
- `Artin1951/FrickeEven.lean`: C6b.5, C6b.6a, and the statement of C6b.6d.
- `Artin1951/TermEigen.lean`: C6b.6b.1.
- `Artin1951/SeriesEigen.lean`: C6b.6b.2.

- `Artin1951/Icosa.lean`: the 120 matrices of √5·ρ₀ over ℤ[ζ₅].
  - The kernel checks the relation at the generators S and T for every element, a word in S and T for every element, the determinants, and triviality of the kernel.
  - The homomorphism property follows by induction on words.
  - Also proves that evaluation ℤ[ζ₅] → ℂ is injective, from the minimal polynomial of ζ₅.
- `Artin1951/ConverseTarget.lean`: C1.
- `scripts/AxiomsIcosa.lean`: prints the axioms used.
