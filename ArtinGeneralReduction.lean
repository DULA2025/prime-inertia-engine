/-
ArtinGeneralReduction.lean  (author: Dula; written with Claude, 2026-12-14)

Track A, round G1. Reduces the general case of the holomorphy half of L. Alpöge's
ArtinHolomorphy statement to three sets:
  * the critical line Re s = 1/2;
  * the line Re s = 1;
  * the half-plane Re s ≤ 0.

The input is OpenAI's checked theorem, taken as the hypothesis `ArtinCriticalStrip`
(openai/math, `exists_artinLFunction`; the outside checks by Sutherland and Rubinstein pass).
It says every Artin L-function is meromorphic on ℂ, with no zero or pole in the open strip
off the critical line.

Proved here, if it compiles:
  * `eulerFactor_eq`: every admissible Euler factor of the statement is OpenAI's Euler
    denominator.
  * `exists_continuation` (A1): for every ρ and every admissible family of Euler factors, the
    Euler product continues to a meromorphic function in normal form. It is analytic and
    nonzero for Re s > 1 and on the open strip off the critical line.
  * `holomorphyHalf_iff_linesHalf` (A2): given `ArtinCriticalStrip`, `HolomorphyHalf` holds
    exactly when every such continuation is analytic on all three sets.

The sets Re s = 1 and Re s ≤ 0 are classical (Hecke nonvanishing on Re s = 1, functional
equations), but they are not in Lean yet. Once they are, the open content is the critical line
alone.
Not proved: `HolomorphyHalf` itself. That is Artin's conjecture, and it is open.

STATUS: compiled clean in round 1 (Dula's build, 2026-12-15): 0 errors, standard axioms only.
G1–G3 all held. Pre-registered in PREREGISTRATION_artin_general.md. The line Re s = 1 is now
handled in `ArtinEdgeOne.lean`.
-/
import ArtinHolomorphyAbelian
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors
import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticContinuation
import Mathlib

namespace ArtinHolomorphy

namespace ArtinLSeries

open NumberField IsDedekindDomain
open OAI.NumberTheory.ExtendedRiemannHypothesis
  (HasArtinEulerFactors IsLFunction RegularOffCriticalLine ArtinCriticalStrip FinitePrime)

/-- The general case with the open strip removed. For every irreducible nontrivial `ρ` and every
admissible family of Euler factors, every meromorphic continuation in normal form of the Euler
product is analytic on three sets: the critical line `Re s = 1/2`, the line `Re s = 1`, and the
half-plane `Re s ≤ 0`. -/
def LinesHalf : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V),
    Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
    ∀ F : ℂ → ℂ, MeromorphicNFOn F Set.univ →
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (F s)) →
      ∀ s : ℂ, (s.re = 1 / 2 ∨ s.re = 1 ∨ s.re ≤ 0) → AnalyticAt ℂ F s

/-- Every admissible Euler factor of the statement agrees with OpenAI's Euler denominator at
`z = N(v)^(-s)`. This is the argument of Step 5 of `holomorphy_abelian`, for a general `ρ`. -/
theorem eulerFactor_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V} {D : FinitePrime K → ℂ → ℂ}
    (hD : HasArtinEulerFactors ρ D) {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (hP : IsEulerFactor ρ v P) (s : ℂ) :
    P ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) = D v s := by
  obtain ⟨Q, hQ, hQv, σ, hσ, A', hA', hPz⟩ := hP
  have hQne : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv]
    exact Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L))
      (RingOfIntegers.algebraMap.injective K L)
  obtain ⟨w, hwQ⟩ : ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal = Q := ⟨⟨Q, hQ, hQne⟩, rfl⟩
  subst hwQ
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [Ideal.under_def]; exact hQv.symm⟩
  have hfrob : IsArithFrobAt (𝓞 K) σ w.asIdeal := by
    intro x
    have h := hσ x
    rw [show w.asIdeal.under (𝓞 K) = v.asIdeal from hQv]
    simpa [MulSemiringAction.toAlgHom_apply] using h
  obtain ⟨h', hDf⟩ := hD.formula v w hw σ hfrob
  have hAB : A' = (ρ σ).restrict h' :=
    LinearMap.ext fun x => Subtype.ext (by rw [hA' x]; rfl)
  rw [hPz, hAB]
  exact (hDf s).symm

/-- **A1: the general case off the critical line.** Assume OpenAI's theorem. Take any Galois
extension of number fields, any finite-dimensional `ρ` and any admissible family of Euler
factors. The Euler product continues to a meromorphic function on `ℂ` in normal form. It is
analytic and nonzero for `Re s > 1`, and on the open strip `0 < Re s < 1` off the critical line. -/
theorem exists_continuation (hAS : ArtinCriticalStrip)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F Set.univ ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (F s)) ∧
      (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ F s ∧ F s ≠ 0) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → AnalyticAt ℂ F s ∧ F s ≠ 0) := by
  obtain ⟨D, hD, hL⟩ := hAS K L V ρ
  obtain ⟨F, hF, hreg⟩ := hL ∅
  -- the Euler product of the statement is OpenAI's, factor by factor
  have hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (F s) := by
    intro s hs
    have h1 : HasProd (fun v : FinitePrime K => (D v s)⁻¹) (F s) := by
      simpa using hF.euler s hs
    have hfun : (fun v : HeightOneSpectrum (𝓞 K) =>
        (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun v => (D v s)⁻¹ := by
      funext v
      rw [eulerFactor_eq hD (hP v) s]
    rw [hfun]
    exact h1
  refine ⟨F, hF.nf, hprod, fun s hs => ⟨?_, hF.ne s hs⟩, hreg⟩
  -- for `Re s > 1`: normal form and a nonzero value rule out a pole
  exact (meromorphicNFAt_iff_analyticAt_or.1 (hF.nf (Set.mem_univ s))).resolve_right
    fun h => hF.ne s hs h.2.2

/-- **A2: the general case reduced to three sets.** Assume OpenAI's theorem. Then the
holomorphy half of the statement holds, for all Galois extensions and all irreducible
nontrivial `ρ`, exactly when every continuation is analytic on `Re s = 1/2`, on `Re s = 1` and
on `Re s ≤ 0`. -/
theorem holomorphyHalf_iff_linesHalf (hAS : ArtinCriticalStrip) :
    HolomorphyHalf ↔ LinesHalf := by
  constructor
  · -- An entire continuation exists, and a continuation in normal form is unique.
    intro h K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hnt P hP F hF hFprod s _
    obtain ⟨f, hf, hfprod⟩ := h K L V ρ hV hirr hnt P hP
    have hfF : f = F :=
      OAI.NumberTheory.Transcendence.Arith.Thesis.meroNF_ext
        (fun z _ => (hf.analyticAt z).meromorphicNFAt) hF
        (OAI.NumberTheory.Transcendence.Artin.near_two.mono fun z hz =>
          (hfprod z hz).unique (hFprod z hz))
    rw [← hfF]
    exact hf.analyticAt s
  · -- Off the three sets, OpenAI's theorem already gives analyticity.
    intro h K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hnt P hP
    obtain ⟨F, hFnf, hFprod, hgt, hstrip⟩ := exists_continuation hAS K L V ρ P hP
    have hlines := h K L V ρ hV hirr hnt P hP F hFnf hFprod
    refine ⟨F, fun s => AnalyticAt.differentiableAt ?_, hFprod⟩
    by_cases h0 : s.re ≤ 0
    · exact hlines s (Or.inr (Or.inr h0))
    by_cases h1 : 1 < s.re
    · exact (hgt s h1).1
    by_cases hhalf : s.re = 1 / 2
    · exact hlines s (Or.inl hhalf)
    by_cases hone : s.re = 1
    · exact hlines s (Or.inr (Or.inl hone))
    exact (hstrip s (not_le.mp h0) (lt_of_le_of_ne (not_lt.mp h1) hone) hhalf).1

end ArtinLSeries

end ArtinHolomorphy

-- Expected: each depends on axioms [propext, Classical.choice, Quot.sound]
#print axioms ArtinHolomorphy.ArtinLSeries.eulerFactor_eq
#print axioms ArtinHolomorphy.ArtinLSeries.exists_continuation
#print axioms ArtinHolomorphy.ArtinLSeries.holomorphyHalf_iff_linesHalf
