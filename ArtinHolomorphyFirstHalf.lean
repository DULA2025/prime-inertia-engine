/-
ArtinHolomorphyFirstHalf.lean  (author: Dula; written with Claude, 2026-12-14)

The ArtinHolomorphy statement (L. Alpöge's "statements only" archive, file 3 of 41) is a
conjunction for every nontrivial irreducible ρ:
  (1) at every prime v of K an Euler factor exists:  ∀ v, ∃ P, IsEulerFactor ρ v P;
  (2) holomorphy: the Euler product extends to an entire function.

This file proves (1) for every representation (irreducibility is not needed), and records that
`ArtinConjecture` therefore follows from (2) alone. Nothing here touches (2), which is Artin's
conjecture itself.

STATUS (2026-12-14): compiles. Dula built this file with `lake env lean` in a project on
Mathlib v4.37.0-rc2 (commit 0c200c9, toolchain leanprover/lean4:v4.37.0-rc2), with no errors
and no warnings. (The first build had one error, in the step `hconj`; that step now uses
Mathlib's `Ideal.inertia_smul`.)
Build: the file is self-contained (it does not import ArtinHolomorphy.lean). Put it in a Lean
project on that Mathlib, fetch the cache with `lake exe cache get`, and run
`lake env lean ArtinHolomorphyFirstHalf.lean`.

The definitions below are copied verbatim from the statement file (with `s.re` where the
pasted text read `http://s.re`), so the theorems apply to exactly those definitions.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

@[expose] public section

namespace ArtinHolomorphy

namespace ArtinLSeries

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ### The statement's definitions (verbatim) -/

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) : Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧ ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

def ArtinConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V),
    Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        ∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)

/-! ### Galois invariance of the ring of integers -/

/-- A Galois-fixed integer of `L` comes from `𝓞 K`. (Mathlib proves this for the action built
with `galRestrict`; this is the same fact for the instance on `𝓞 L` used by the statement.) -/
theorem isInvariant_ringOfIntegers [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ f : L ≃ₐ[K] L, f (b : L) = (b : L) := fun f => by
    have h := congrArg (fun y : 𝓞 L => (y : L)) (hb f)
    simpa [RingOfIntegers.coe_smul', AlgEquiv.smul_def] using h
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed (b : L)).2 hfix)
  have hint : IsIntegral ℤ k := by
    have hb_int : IsIntegral ℤ (algebraMap K L k) := by
      rw [hk]
      exact RingOfIntegers.isIntegral_coe b
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K L) (algebraMap K L).injective).1 hb_int
  refine ⟨⟨k, hint⟩, ?_⟩
  ext
  exact hk

/-! ### The first half: an Euler factor exists at every prime -/

open scoped Pointwise in
/-- At every prime `v` of `K`, every representation of `Gal(L/K)` has an Euler factor in the
sense of `IsEulerFactor`: pick a prime `Q` of `𝓞 L` over `v` and a Frobenius `σ` at `Q`; `σ`
stabilizes `Q`, hence normalizes the inertia group, hence preserves the inertia invariants, and
`P z = det(1 - z • (ρ σ restricted to the invariants))`. -/
theorem exists_isEulerFactor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) : ∃ P : ℂ → ℂ, IsEulerFactor ρ v P := by
  have := isInvariant_ringOfIntegers (K := K) (L := L)
  -- a maximal ideal of `𝓞 L` lying over `v`
  obtain ⟨Q, hQmax, hQv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by rw [RingOfIntegers.ker_algebraMap_eq_bot K L]; exact bot_le)
  have : Q.IsPrime := hQmax.isPrime
  have hQne : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQv]
    exact Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L))
      (RingOfIntegers.algebraMap.injective K L)
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQne
  -- a Frobenius element at `Q`
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  have hstab : σ • Q = Q := MulAction.mem_stabilizer_iff.1 (IsArithFrobAt.mem_stabilizer hσ)
  -- `σ` normalizes the inertia group of `Q`: by `Ideal.inertia_smul`, the inertia group of
  -- `σ • Q` is the conjugate by `σ` of the inertia group of `Q`, and `σ • Q = Q`
  have hconj : ∀ τ ∈ Q.inertia (L ≃ₐ[K] L), σ⁻¹ * τ * σ ∈ Q.inertia (L ≃ₐ[K] L) := by
    intro τ hτ
    have hI := Ideal.inertia_smul σ Q
    rw [hstab] at hI
    rw [hI] at hτ
    simp only [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_ofClass,
      MulAut.conj_symm_apply] at hτ
    exact hτ
  -- so `ρ σ` preserves the inertia invariants
  have hmaps : ∀ x ∈ inertiaInvariants ρ Q, ρ σ x ∈ inertiaInvariants ρ Q := by
    intro x hx
    simp only [inertiaInvariants, Representation.mem_invariants, MonoidHom.coe_comp,
      Function.comp_apply, Subgroup.coe_subtype] at hx ⊢
    rintro ⟨τ, hτ⟩
    have h : ρ (σ⁻¹ * τ * σ) x = x := hx ⟨σ⁻¹ * τ * σ, hconj τ hτ⟩
    have e : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
    calc ρ τ (ρ σ x) = ρ (τ * σ) x := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (σ * (σ⁻¹ * τ * σ)) x := by rw [e]
      _ = ρ σ (ρ (σ⁻¹ * τ * σ) x) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ σ x := by rw [h]
  let A : Module.End ℂ (inertiaInvariants ρ Q) := (ρ σ).restrict hmaps
  refine ⟨fun z => LinearMap.det (1 - z • A), Q, hQmax.isPrime, hQv, σ, ?_, A,
    fun x => rfl, fun z => rfl⟩
  -- `IsArithFrobAt` is exactly `IsFrobeniusAt` once `Q.under (𝓞 K)` is identified with `v`
  intro x
  have h := hσ x
  rw [hQv] at h
  simpa [MulSemiringAction.toAlgHom_apply] using h

/-- The statement's first conjunct holds unconditionally, so `ArtinConjecture` is exactly its
holomorphy half. -/
theorem artinConjecture_of_holomorphy
    (h : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) → (∃ g, ρ g ≠ 1) →
      ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          ∀ s : ℂ, 1 < s.re →
            HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) :
    ArtinConjecture := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hnt
  exact ⟨fun v => exists_isEulerFactor ρ v, h K L V ρ hV hirr hnt⟩

end

end ArtinLSeries

end ArtinHolomorphy
