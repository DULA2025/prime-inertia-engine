/-
ArtinHolomorphyCombined.lean  (author: Dula; written with Claude, 2026-12-14)

Everything proved so far about L. Alpöge's ArtinHolomorphy statement ("statements only"
archive, file 3 of 41), in one self-contained file. The statement's definitions are copied
verbatim, so every theorem below is about exactly those definitions.

For every Galois extension L/K of number fields and every irreducible nontrivial ρ, the
statement asserts (1) that an Euler factor exists at every prime and (2) that the Euler product
extends to an entire function.

Proved here, with no `sorry`:
  * `exists_isEulerFactor`: (1), for every K, L and every representation ρ.
  * `artinConjecture_iff_holomorphyHalf`: `ArtinConjecture ↔ HolomorphyHalf`, so the
    conjecture is exactly its second half.
  * `holomorphy_cyclotomic`: (2) for K = ℚ and L = ℚ(ζ_ℓ), ℓ prime, every irreducible
    nontrivial ρ. There ρ is a Dirichlet character and the Euler product is L(s, χ).
  * `artinConjecture_cyclotomic`: (1) and (2) together, the statement's whole conclusion,
    for K = ℚ and L = ℚ(ζ_ℓ).
Not proved: `HolomorphyHalf` in general. That is Artin's conjecture, and it is open.

STATUS (2026-12-14): compiles, with no `sorry`. Dula built it on the first round with
`lake env lean` against Mathlib v4.37.0-rc2 (commit 0c200c9), and in the online Lean editor's
newer Mathlib for Lean v4.37.0-rc2. Both print only the two `#print axioms` lines below, each
ending in [propext, Classical.choice, Quot.sound]. Merged from ArtinHolomorphyFirstHalf.lean
and ArtinHolomorphySecondHalf.lean; pre-registered in PREREGISTRATION_artin_single_file.md.
Build: put it in a Lean project on that Mathlib, fetch the cache with `lake exe cache get`, and
run `lake env lean ArtinHolomorphyCombined.lean`. It should print only two `#print axioms`
lines, each ending in [propext, Classical.choice, Quot.sound].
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
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Int

@[expose] public section

namespace ArtinHolomorphy

namespace ArtinLSeries

open NumberField IsDedekindDomain

noncomputable section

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

/-- The statement's second conjunct (holomorphy) on its own. In general this is Artin's
conjecture. -/
def HolomorphyHalf : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V),
    Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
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

/-- `ArtinConjecture` is exactly its holomorphy half: the first half always holds. -/
theorem artinConjecture_iff_holomorphyHalf : ArtinConjecture ↔ HolomorphyHalf := by
  constructor
  · intro h K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hnt
    exact (h K L V ρ hV hirr hnt).2
  · exact artinConjecture_of_holomorphy

end

/-! ### Step 1: irreducible representations of an abelian group are scalar -/

/-- If the group is commutative and `ρ` is irreducible in the statement's sense, every `ρ g`
is a scalar: an eigenspace of `ρ g` is invariant under every `ρ h`, so it is everything. -/
theorem exists_scalar {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (ρ : Representation ℂ G W)
    (hcomm : ∀ g h : G, g * h = h * g)
    (hirr : ∀ U : Submodule ℂ W, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) (g : G) :
    ∃ μ : ℂ, ∀ x, ρ g x = μ • x := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ g)
  refine ⟨μ, fun x => ?_⟩
  have hinv : ∀ h, ∀ y ∈ Module.End.eigenspace (ρ g) μ,
      ρ h y ∈ Module.End.eigenspace (ρ g) μ := by
    intro h y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    calc ρ g (ρ h y) = ρ (g * h) y := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (h * g) y := by rw [hcomm g h]
      _ = ρ h (ρ g y) := by rw [map_mul, mul_apply_eq_comp]
      _ = μ • ρ h y := by rw [hy, map_smul]
  rcases hirr _ hinv with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 hμ)
  · have hx : x ∈ Module.End.eigenspace (ρ g) μ := by
      rw [h]
      exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 hx

/-! ### Steps 2–4: the second half for `ℚ(ζ_ℓ)` -/

/-- **The second half of ArtinHolomorphy for `ℚ(ζ_ℓ)`.** For a prime `ℓ`, `L = ℚ(ζ_ℓ)` and every
irreducible nontrivial `ρ` of `Gal(L/ℚ)`, every family of Euler factors in the statement's sense
has an Euler product that extends to an entire function (namely `L(s, χ)`). This is the second
conjunct of the statement's `ArtinConjecture`, word for word, for `K = ℚ` and this `L`. -/
theorem holomorphy_cyclotomic (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] [IsCyclotomicExtension {ℓ} ℚ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) (hV : Nontrivial V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnt : ∃ g, ρ g ≠ 1) :
    ∀ P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        ∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  intro P hP
  classical
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have : Nontrivial V := hV
  -- Step 1: `ρ` is a nontrivial character `c`, and `dim V = 1`
  have hcomm : ∀ g h : L ≃ₐ[ℚ] L, g * h = h * g := fun g h =>
    (IsCyclotomicExtension.Rat.galEquivZMod ℓ L).injective (by rw [map_mul, map_mul, mul_comm])
  choose c hc using fun g => exists_scalar ρ hcomm hirr g
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  have hc_mul : ∀ g h, c (g * h) = c g * c h := by
    intro g h
    apply smul_left_injective (R := ℂ) hx₀
    show c (g * h) • x₀ = (c g * c h) • x₀
    rw [← hc, map_mul, mul_apply_eq_comp, hc, hc, smul_smul]
  have hc_one : c 1 = 1 := by
    apply smul_left_injective (R := ℂ) hx₀
    have h1 := hc 1 x₀
    rw [map_one, one_apply_eq_self] at h1
    show c 1 • x₀ = (1 : ℂ) • x₀
    rw [one_smul, ← h1]
  have hdim : Module.finrank ℂ V = 1 := by
    have hspan : Submodule.span ℂ {x₀} = ⊤ := by
      rcases hirr (Submodule.span ℂ {x₀})
          (fun g x hx => by rw [hc]; exact Submodule.smul_mem _ _ hx) with h | h
      · exfalso
        apply hx₀
        have hmem : x₀ ∈ Submodule.span ℂ {x₀} := Submodule.mem_span_singleton_self x₀
        rw [h, Submodule.mem_bot] at hmem
        exact hmem
      · exact h
    have h1 := finrank_span_singleton (K := ℂ) hx₀
    rw [hspan, finrank_top] at h1
    exact h1
  let c' : (L ≃ₐ[ℚ] L) →* ℂ := { toFun := c, map_one' := hc_one, map_mul' := hc_mul }
  obtain ⟨χ, hχ⟩ : ∃ χ : DirichletCharacter ℂ ℓ, ∀ g : L ≃ₐ[ℚ] L,
      χ ((IsCyclotomicExtension.Rat.galEquivZMod ℓ L g : (ZMod ℓ)ˣ) : ZMod ℓ) = c g :=
    ⟨MulChar.ofUnitHom (c'.toHomUnits.comp
      (IsCyclotomicExtension.Rat.galEquivZMod ℓ L).symm.toMonoidHom),
      fun g => by simp [c']⟩
  have hχ1 : χ ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := hnt
    apply hg
    have hcg : c g = 1 := by rw [← hχ g, h1, MulChar.one_apply_coe]
    refine LinearMap.ext fun y => ?_
    rw [hc, hcg, one_smul, one_apply_eq_self]
  -- The primes of `𝓞 ℚ`: residue field size, norm, and the prime of `ℤ` below `Q`
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nat.card (𝓞 ℚ ⧸ v.asIdeal) = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
    intro v
    rw [Nat.card_congr (Ideal.quotientEquiv v.asIdeal _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
      (Rat.HeightOneSpectrum.span_natGenerator v)).toEquiv]
    exact Int.card_ideal_quot _
  have habs : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
    intro v
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hnorm v
  have hlies : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (𝓞 L)),
      Q.comap (algebraMap (𝓞 ℚ) (𝓞 L)) = v.asIdeal →
      Q.LiesOver (Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℤ)}) := by
    intro v Q hQv
    have h1 : algebraMap ℤ (𝓞 L) = (algebraMap (𝓞 ℚ) (𝓞 L)).comp (algebraMap ℤ (𝓞 ℚ)) :=
      RingHom.ext_int _ _
    have h2 : ∀ n : ℤ, algebraMap ℤ (𝓞 ℚ) n = (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm n :=
      fun n => by rw [eq_intCast, eq_intCast]
    refine ⟨?_⟩
    calc Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℤ)}
        = v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) :=
          Rat.HeightOneSpectrum.span_natGenerator v
      _ = v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) := by
          ext n
          rw [Ideal.mem_comap, h2, Ideal.mem_map_of_equiv]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [RingEquiv.symm_apply_apply]
          · intro hn
            exact ⟨_, hn, RingEquiv.apply_symm_apply _ n⟩
      _ = Q.under ℤ := by
          rw [Ideal.under_def, h1, ← Ideal.comap_comap, hQv]
  -- Steps 2 and 3: every admissible Euler factor at `v = (p)` is `z ↦ 1 - χ(p) z`
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∀ z : ℂ,
      P v z = 1 - χ (((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ZMod ℓ) * z := by
    intro v z
    obtain ⟨Q, hQ, hQv, σ, hσ, A, hA, hPz⟩ := hP v
    obtain ⟨p, hpv⟩ : ∃ p : ℕ, ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p :=
      ⟨_, rfl⟩
    have hp : p.Prime := hpv ▸ (Rat.HeightOneSpectrum.primesEquiv v).property
    have : Fact p.Prime := ⟨hp⟩
    have : Q.IsPrime := hQ
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hpv ▸ hlies v Q hQv
    have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p := (hnorm v).trans hpv
    rw [hpv, hPz]
    -- `A` is the scalar `c σ`, so `det (1 - z • A) = (1 - z c(σ)) ^ dim`
    have hAc : A = c σ • (1 : Module.End ℂ (inertiaInvariants ρ Q)) := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      simp [hA x, hc]
    have hsub : (1 : Module.End ℂ (inertiaInvariants ρ Q)) - z • A
        = (1 - z * c σ) • (1 : Module.End ℂ (inertiaInvariants ρ Q)) := by
      rw [hAc]
      refine LinearMap.ext fun x => Subtype.ext ?_
      simp [sub_smul, smul_smul]
    rw [hsub, LinearMap.det_smul, map_one, mul_one]
    by_cases hpl : p = ℓ
    · -- Step 3: `p = ℓ`. The inertia group is everything, so the invariants are `0`.
      have hI : Q.inertia (L ≃ₐ[ℚ] L) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (Ideal.span {(p : ℤ)}) Q,
          hpl, IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime ℓ L,
          Nat.card_congr (IsCyclotomicExtension.Rat.galEquivZMod ℓ L).toEquiv,
          Nat.card_eq_fintype_card, ZMod.card_units ℓ]
      have hW : inertiaInvariants ρ Q = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        simp only [inertiaInvariants, Representation.mem_invariants, MonoidHom.coe_comp,
          Function.comp_apply, Subgroup.coe_subtype] at hx
        obtain ⟨g, hg⟩ := hnt
        have hcg : c g ≠ 1 := fun h => hg (LinearMap.ext fun y => by
          rw [hc, h, one_smul, one_apply_eq_self])
        have hgI : g ∈ Q.inertia (L ≃ₐ[ℚ] L) := by
          rw [hI]
          exact Subgroup.mem_top g
        have hx' : c g • x = x := by
          rw [← hc]
          exact hx ⟨g, hgI⟩
        have h0 : (c g - 1) • x = 0 := by rw [sub_smul, one_smul, hx', sub_self]
        exact (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hcg)
      have hχp : χ (p : ZMod ℓ) = 0 := by
        rw [hpl, ZMod.natCast_self]
        exact MulChar.map_zero χ
      rw [hW, finrank_bot, pow_zero, hχp, zero_mul, sub_zero]
    · -- Step 2: `p ≠ ℓ`. The inertia group is trivial and the Frobenius is `[p]`.
      have hndvd : ¬ p ∣ ℓ := fun h => hpl ((Nat.prime_dvd_prime_iff_eq hp hℓ.out).1 h)
      have hI : Q.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
        apply Subgroup.eq_bot_of_card_eq
        rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (Ideal.span {(p : ℤ)}) Q,
          IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p L hndvd]
      have hW : inertiaInvariants ρ Q = ⊤ := by
        rw [eq_top_iff]
        intro x _
        simp only [inertiaInvariants, Representation.mem_invariants, MonoidHom.coe_comp,
          Function.comp_apply, Subgroup.coe_subtype]
        rintro ⟨τ, hτ⟩
        have hτ1 : τ = 1 := Subgroup.mem_bot.1 (hI ▸ hτ)
        subst hτ1
        simp
      have hσp : ((IsCyclotomicExtension.Rat.galEquivZMod ℓ L σ : (ZMod ℓ)ˣ) : ZMod ℓ)
          = (p : ZMod ℓ) := by
        have hζ := IsCyclotomicExtension.zeta_spec ℓ ℚ L
        have hζi := hζ.toInteger_isPrimitiveRoot
        have hI1 : Ideal.absNorm Q ≠ 1 := by
          rw [Ne, Ideal.absNorm_eq_one_iff]
          exact hQ.ne_top
        have hI2 : (Ideal.absNorm Q).Coprime ℓ := by
          rw [← Ideal.pow_inertiaDeg p Q]
          exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hℓ.out).2 hpl)
        have h0 : IsPrimitiveRoot (Ideal.Quotient.mk Q hζ.toInteger) ℓ :=
          hζi.idealQuotient_mk hI1 hI2
        have h1 := hσ hζ.toInteger
        rw [hcard, IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq ℓ L σ hζi.pow_eq_one,
          ← Ideal.Quotient.eq, map_pow, map_pow, (h0.isOfFinOrder (NeZero.ne ℓ)).pow_inj_mod,
          ← h0.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val] at h1
        exact h1
      rw [hW, finrank_top, hdim, pow_one, ← hχ σ, hσp, mul_comm]
  -- Step 4: reindex by the primes and use the Dirichlet Euler product
  refine ⟨DirichletCharacter.LFunction χ, DirichletCharacter.differentiable_LFunction hχ1,
    fun s hs => ?_⟩
  have hfun : (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      (fun p : Nat.Primes => (1 - χ ((p : ℕ) : ZMod ℓ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) ∘
        Rat.HeightOneSpectrum.primesEquiv := by
    funext v
    simp only [Function.comp_apply, key v, habs v]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hfun, Equiv.hasProd_iff]
  exact DirichletCharacter.LSeries_eulerProduct_hasProd χ hs

/-! ### Both halves together for `ℚ(ζ_ℓ)` -/

/-- **The statement's whole conclusion for `K = ℚ`, `L = ℚ(ζ_ℓ)`.** For a prime `ℓ` and every
irreducible nontrivial `ρ` of `Gal(ℚ(ζ_ℓ)/ℚ)`, an Euler factor exists at every prime, and every
family of Euler factors has an Euler product that extends to an entire function. These are the
two conjuncts of `ArtinConjecture`, word for word, for these fields. -/
theorem artinConjecture_cyclotomic (ℓ : ℕ) [Fact ℓ.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] [IsCyclotomicExtension {ℓ} ℚ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) (hV : Nontrivial V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnt : ∃ g, ρ g ≠ 1) :
    (∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        ∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) :=
  ⟨fun v => exists_isEulerFactor ρ v, holomorphy_cyclotomic ℓ L V ρ hV hirr hnt⟩

end ArtinLSeries

end ArtinHolomorphy

-- Expected: both depend on axioms [propext, Classical.choice, Quot.sound]
#print axioms ArtinHolomorphy.ArtinLSeries.artinConjecture_iff_holomorphyHalf
#print axioms ArtinHolomorphy.ArtinLSeries.artinConjecture_cyclotomic
