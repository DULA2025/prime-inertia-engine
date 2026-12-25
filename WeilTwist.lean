/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.FrickeAnalytic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Step C6b.7, part 1: twisted relations and character orthogonality

For a prime `q ≠ 1951` and a Dirichlet character `ψ ≠ 1` mod `q`:

* `twW q ψ` is the twisted series `Σ ψ(n) a(|n|) √y K₀(2π|n|y) e(nx)` and `twWt q ψ` the series
  with coefficients `ψ(n) conj a(|n|)`.
* `gauss_twW`: `Σ_u ψ̄(u) W(z + u/q) = τ(ψ̄) W_ψ(z)`; `gauss_twWt`:
  `Σ_v ψ(v) conj W(w + v/q) = τ(ψ) W̃_{ψ̄}(w)`; `gaussSum_mul_inv`: `τ(ψ) τ(ψ̄) = ψ(-1) q`.
* `twist_relation`: from the twisted Fricke relation
  `W_ψ(z) = ε χ(q) ψ(1951) τ(ψ)² / q · W̃_{ψ̄}(-1/(1951 q² z))` (hypothesis `TwistedFricke`, what the
  functional equation of `L(ρ ⊗ ψ, s)` gives) and the Fricke relation of `W`,
  `Σ_u ψ̄(u) [W(z + u/q) - χ(q) ε conj W(-1/(1951 q² z) + v(u)/q)] = 0`, `v(u) = -(1951 u)⁻¹`.
* `eq_of_char_sums`: if `Σ_u ψ̄(u) F(u) = 0` for every `ψ ≠ 1`, then `F` is constant on units.

No `sorry`.
-/

namespace Artin1951

open Complex Filter Topology

theorem eAdd_add (a b : ℝ) : eAdd (a + b) = eAdd a * eAdd b := by
  unfold eAdd; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem eAdd_int_mul_int (n k : ℤ) : eAdd ((n : ℝ) * (k : ℝ)) = 1 := by
  unfold eAdd
  have : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * (k : ℝ) : ℝ) : ℂ) =
      ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem conj_eAdd (a : ℝ) : (starRingEnd ℂ) (eAdd a) = eAdd (-a) := by
  unfold eAdd; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring

theorem eAdd_zmod (q : ℕ) [NeZero q] (n : ℤ) (u : ZMod q) :
    eAdd (n * ((u.val : ℝ) / q)) = ZMod.stdAddChar ((n : ZMod q) * u) := by
  have h := ZMod.stdAddChar_coe (N := q) (n * u.val)
  have hc : (((n * u.val : ℤ)) : ZMod q) = (n : ZMod q) * u := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hc] at h
  rw [h]; unfold eAdd; congr 1; push_cast; ring

/-- A nontrivial character of prime modulus is primitive. -/
theorem isPrimitive_of_prime {q : ℕ} [hq : Fact q.Prime] {ψ : DirichletCharacter ℂ q}
    (h : ψ ≠ 1) : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime hq.out).mp (DirichletCharacter.conductor_dvd_level ψ) with h1 | h1
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1) h
  · exact h1

theorem stdAddChar_inv (q : ℕ) [NeZero q] :
    (ZMod.stdAddChar (N := q))⁻¹ = (ZMod.stdAddChar (N := q)).mulShift (-1) := by
  ext x; simp [AddChar.inv_apply, AddChar.mulShift_apply]

/-- `τ(ψ) τ(ψ̄) = ψ(-1) q`. -/
theorem gaussSum_mul_inv {q : ℕ} [Fact q.Prime] {ψ : DirichletCharacter ℂ q} (h : ψ ≠ 1) :
    gaussSum ψ ZMod.stdAddChar * gaussSum ψ⁻¹ ZMod.stdAddChar = ψ (-1) * q := by
  have h1 := gaussSum_mul_gaussSum_eq_card h (ZMod.isPrimitive_stdAddChar q)
  have hinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr h
  rw [stdAddChar_inv, gaussSum_mulShift_of_isPrimitive _ (isPrimitive_of_prime hinv), inv_inv,
    ZMod.card] at h1
  have hsq : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
  calc _ = ψ (-1) * (ψ (-1) * gaussSum ψ⁻¹ ZMod.stdAddChar) * gaussSum ψ ZMod.stdAddChar := by
        rw [← mul_assoc, hsq, one_mul, mul_comm]
    _ = ψ (-1) * (gaussSum ψ ZMod.stdAddChar * (ψ (-1) * gaussSum ψ⁻¹ ZMod.stdAddChar)) := by ring
    _ = _ := by rw [h1]

theorem gaussSum_ne_zero {q : ℕ} [Fact q.Prime] {ψ : DirichletCharacter ℂ q} (h : ψ ≠ 1) :
    gaussSum ψ ZMod.stdAddChar ≠ 0 := by
  intro h0
  have := gaussSum_mul_inv h
  rw [h0, zero_mul] at this
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hm : ψ (-1) ≠ 0 := by
    intro h1
    have : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
    rw [h1, zero_mul] at this; exact zero_ne_one this
  exact mul_ne_zero hm hq this.symm

/-- **Orthogonality.** If `Σ_u ψ̄(u) F(u) = 0` for every `ψ ≠ 1`, `F` is constant on units. -/
theorem eq_of_char_sums {q : ℕ} [Fact q.Prime] (F : ZMod q → ℂ)
    (h : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∑ u, ψ⁻¹ u * F u = 0) {a b : ZMod q}
    (ha : a ≠ 0) (hb : b ≠ 0) : F a = F b := by
  have key : ∀ c : ZMod q, c ≠ 0 →
      ((q.totient : ℕ) : ℂ) * F c = ∑ u, (1 : DirichletCharacter ℂ q) u * F u := by
    intro c hc
    have hcu : IsUnit c := isUnit_iff_ne_zero.mpr hc
    have h1 : ∑ ψ : DirichletCharacter ℂ q, ψ c * ∑ u, ψ⁻¹ u * F u =
        ∑ u, (1 : DirichletCharacter ℂ q) u * F u := by
      rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
      · simp [MulChar.one_apply hcu]
      · intro ψ _ hψ; rw [h ψ hψ, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h2 : ∑ ψ : DirichletCharacter ℂ q, ψ c * ∑ u, ψ⁻¹ u * F u =
        ((q.totient : ℕ) : ℂ) * F c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hu : ∀ u : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ψ c * (ψ⁻¹ u * F u) =
          (if u = c then ((q.totient : ℕ) : ℂ) else 0) * F u := by
        intro u
        by_cases hu0 : u = 0
        · subst hu0
          have : ∀ ψ : DirichletCharacter ℂ q, ψ⁻¹ 0 = 0 := fun ψ => MulChar.map_nonunit _
            not_isUnit_zero
          simp only [this, zero_mul, mul_zero, Finset.sum_const_zero]
          rw [if_neg (Ne.symm hc), zero_mul]
        · have huu : IsUnit u := isUnit_iff_ne_zero.mpr hu0
          have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ huu c
          simp_rw [MulChar.inv_apply'] at *
          calc _ = (∑ ψ : DirichletCharacter ℂ q, ψ u⁻¹ * ψ c) * F u := by
                rw [Finset.sum_mul]; congr 1; funext ψ; ring
            _ = _ := by rw [this]
      rw [Finset.sum_congr rfl (fun u _ => hu u)]
      simp
    rw [← h2, h1]
  have hφ : ((q.totient : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Fact.out : q.Prime).pos).ne'
  exact mul_left_cancel₀ hφ ((key a ha).trans (key b hb).symm)

namespace ArtinRep2

variable (A : ArtinRep2)

theorem termXY_add (n : ℤ) (x t y : ℝ) :
    A.termXY n (x + t) y = A.termXY n x y * eAdd (n * t) := by
  unfold termXY
  split_ifs
  · simp
  · rw [mul_add, eAdd_add]; ring

theorem Wc_add_real {z : ℂ} (t : ℝ) :
    A.Wc (z + t) = ∑' n : ℤ, A.termXY n z.re z.im * eAdd (n * t) := by
  unfold Wc WXY
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  congr 1; funext n; exact A.termXY_add n z.re t z.im

theorem Wc_add_int (z : ℂ) (k : ℤ) : A.Wc (z + (k : ℝ)) = A.Wc z := by
  rw [A.Wc_add_real]
  unfold Wc WXY
  congr 1; funext n; rw [eAdd_int_mul_int, mul_one]

theorem Wc_add_congr (z : ℂ) {t t' : ℝ} (k : ℤ) (h : t' = t + k) :
    A.Wc (z + (t' : ℝ)) = A.Wc (z + (t : ℝ)) := by
  rw [h, Complex.ofReal_add, ← add_assoc, A.Wc_add_int]

theorem summable_termXY_mul {y : ℝ} (hy : 0 < y) (x : ℝ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    Summable fun n => A.termXY n x y * f n := by
  have hs := summable_pow_abs_mul_geom (Real.exp_pos (-(2 * Real.pi * y))).le
    (exp_lt_one_of_pos (by positivity)) 0
  refine Summable.of_norm_bounded (g := fun n : ℤ => Real.exp (-(2 * Real.pi * y)) ^ n.natAbs)
    (by simpa using hs) (fun n => ?_)
  rw [norm_mul]
  calc _ ≤ ‖A.termXY n x y‖ * 1 := by gcongr; exact hf n
    _ ≤ _ := by rw [mul_one]; exact A.norm_termXY_le hy n x

/-- The twisted series `W_ψ(z) = Σ ψ(n) a(|n|) √y K₀(2π|n|y) e(nx)`. -/
noncomputable def twW (q : ℕ) (ψ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑' n : ℤ, ψ (n : ZMod q) * A.termXY n z.re z.im

/-- The series with coefficients `ψ(n) conj a(|n|)`. -/
noncomputable def twWt (q : ℕ) (ψ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑' n : ℤ, ψ (n : ZMod q) * (starRingEnd ℂ) (A.termXY (-n) z.re z.im)

theorem norm_dirichlet_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖ψ a‖ ≤ 1 := DirichletCharacter.norm_le_one ψ a

/-- **`Σ_u ψ̄(u) W(z + u/q) = τ(ψ̄) W_ψ(z)`.** -/
theorem gauss_twW {q : ℕ} [Fact q.Prime] {ψ : DirichletCharacter ℂ q} (h : ψ ≠ 1) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ u : ZMod q, ψ⁻¹ u * A.Wc (z + ((u.val : ℝ) / q : ℝ)) =
      gaussSum ψ⁻¹ ZMod.stdAddChar * A.twW q ψ z := by
  have hprim := isPrimitive_of_prime (inv_ne_one.mpr h)
  have hs : ∀ u : ZMod q, Summable fun n : ℤ =>
      ψ⁻¹ u * (A.termXY n z.re z.im * eAdd (n * ((u.val : ℝ) / q))) := by
    intro u
    exact (A.summable_termXY_mul hz z.re _ (fun n => by rw [norm_eAdd])).mul_left _
  calc ∑ u : ZMod q, ψ⁻¹ u * A.Wc (z + ((u.val : ℝ) / q : ℝ))
      = ∑ u : ZMod q, ∑' n : ℤ,
          ψ⁻¹ u * (A.termXY n z.re z.im * eAdd (n * ((u.val : ℝ) / q))) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [A.Wc_add_real, tsum_mul_left]
    _ = ∑' n : ℤ, ∑ u : ZMod q,
          ψ⁻¹ u * (A.termXY n z.re z.im * eAdd (n * ((u.val : ℝ) / q))) :=
        (Summable.tsum_finsetSum (fun u _ => hs u)).symm
    _ = ∑' n : ℤ, A.termXY n z.re z.im *
          gaussSum ψ⁻¹ ((ZMod.stdAddChar (N := q)).mulShift (n : ZMod q)) := by
        congr 1; funext n
        unfold gaussSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [eAdd_zmod, AddChar.mulShift_apply]; ring
    _ = ∑' n : ℤ, gaussSum ψ⁻¹ ZMod.stdAddChar * (ψ (n : ZMod q) * A.termXY n z.re z.im) := by
        congr 1; funext n
        rw [gaussSum_mulShift_of_isPrimitive _ hprim, inv_inv]; ring
    _ = _ := by rw [tsum_mul_left]; rfl

/-- **`Σ_v ψ(v) conj W(w + v/q) = τ(ψ) W̃_{ψ̄}(w)`.** -/
theorem gauss_twWt {q : ℕ} [Fact q.Prime] {ψ : DirichletCharacter ℂ q} (h : ψ ≠ 1) {w : ℂ}
    (hw : 0 < w.im) :
    ∑ v : ZMod q, ψ v * (starRingEnd ℂ) (A.Wc (w + ((v.val : ℝ) / q : ℝ))) =
      gaussSum ψ ZMod.stdAddChar * A.twWt q ψ⁻¹ w := by
  have hprim := isPrimitive_of_prime h
  set e := ZMod.stdAddChar (N := q)
  have hconj : ∀ v : ZMod q, (starRingEnd ℂ) (A.Wc (w + ((v.val : ℝ) / q : ℝ))) =
      ∑' n : ℤ, (starRingEnd ℂ) (A.termXY n w.re w.im) * e (((-n : ℤ) : ZMod q) * v) := by
    intro v
    rw [A.Wc_add_real, Complex.conj_tsum]
    congr 1; funext n
    rw [map_mul, conj_eAdd, ← eAdd_zmod]
    congr 1; push_cast; ring
  have hgeom := summable_pow_abs_mul_geom (Real.exp_pos (-(2 * Real.pi * w.im))).le
    (exp_lt_one_of_pos (by positivity)) 0
  have hs : ∀ v : ZMod q, Summable fun n : ℤ =>
      ψ v * ((starRingEnd ℂ) (A.termXY n w.re w.im) * e (((-n : ℤ) : ZMod q) * v)) := by
    intro v
    apply Summable.mul_left
    refine Summable.of_norm_bounded
      (g := fun n : ℤ => Real.exp (-(2 * Real.pi * w.im)) ^ n.natAbs) (by simpa using hgeom)
      (fun n => ?_)
    rw [norm_mul, Complex.norm_conj]
    have he : ‖e (((-n : ℤ) : ZMod q) * v)‖ = 1 := by simp [e, ZMod.stdAddChar_apply]
    rw [he, mul_one]
    exact A.norm_termXY_le hw n w.re
  calc ∑ v : ZMod q, ψ v * (starRingEnd ℂ) (A.Wc (w + ((v.val : ℝ) / q : ℝ)))
      = ∑ v : ZMod q, ∑' n : ℤ,
          ψ v * ((starRingEnd ℂ) (A.termXY n w.re w.im) * e (((-n : ℤ) : ZMod q) * v)) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [hconj, tsum_mul_left]
    _ = ∑' n : ℤ, ∑ v : ZMod q,
          ψ v * ((starRingEnd ℂ) (A.termXY n w.re w.im) * e (((-n : ℤ) : ZMod q) * v)) :=
        (Summable.tsum_finsetSum (fun v _ => hs v)).symm
    _ = ∑' n : ℤ, (starRingEnd ℂ) (A.termXY n w.re w.im) *
          gaussSum ψ (e.mulShift ((-n : ℤ) : ZMod q)) := by
        congr 1; funext n
        unfold gaussSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [AddChar.mulShift_apply]; ring
    _ = ∑' n : ℤ, gaussSum ψ e *
          (ψ⁻¹ ((-n : ℤ) : ZMod q) * (starRingEnd ℂ) (A.termXY n w.re w.im)) := by
        congr 1; funext n
        rw [gaussSum_mulShift_of_isPrimitive _ hprim]; ring
    _ = gaussSum ψ e * ∑' n : ℤ,
          ψ⁻¹ ((-n : ℤ) : ZMod q) * (starRingEnd ℂ) (A.termXY n w.re w.im) := tsum_mul_left
    _ = _ := by
        congr 1
        unfold twWt
        rw [← (Equiv.neg ℤ).tsum_eq]
        congr 1; funext c
        simp

/-- `v(u) = -(1951 u)⁻¹` in `ZMod q`. -/
def vmap (q : ℕ) (u : ZMod q) : ZMod q := -((1951 : ZMod q) * u)⁻¹

theorem vmap_involutive {q : ℕ} [Fact q.Prime] (hq : (1951 : ZMod q) ≠ 0) :
    Function.Involutive (vmap q) := by
  intro u
  unfold vmap
  rw [mul_neg, inv_neg, neg_neg, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- The Fricke relation of `W` on `ℂ` (proved in `fricke_everywhere` from C3/C5). -/
def FrickeRel (ε : ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → A.Wc z = ε * (starRingEnd ℂ) (A.Wc (-1 / (((1951 : ℝ) : ℂ) * z)))

/-- **The twisted Fricke relation** for a character `ψ` mod `q`: what the functional equation of
`L(ρ ⊗ ψ, s)`, with root number `ε χ(q) ψ(1951) τ(ψ)²/q`, gives through steps C6b.4–C6b.6 at level
`1951 q²` (step C4). -/
def TwistedFricke (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (ε : ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → A.twW q ψ z =
    ε * chi (q : ZMod 1951) * ψ (1951 : ZMod q) * gaussSum ψ ZMod.stdAddChar ^ 2 / q *
      A.twWt q ψ⁻¹ (-1 / (((1951 * (q : ℝ) ^ 2 : ℝ) : ℂ) * z))

/-- **The twisted relation (Weil).** -/
theorem twist_relation {q : ℕ} [Fact q.Prime] (hq : (1951 : ZMod q) ≠ 0)
    {ψ : DirichletCharacter ℂ q} (h : ψ ≠ 1) {ε : ℂ} (hT : A.TwistedFricke q ψ ε) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ u : ZMod q, ψ⁻¹ u * (A.Wc (z + ((u.val : ℝ) / q : ℝ)) -
      chi (q : ZMod 1951) * (ε * (starRingEnd ℂ) (A.Wc
        (-1 / (((1951 * (q : ℝ) ^ 2 : ℝ) : ℂ) * z) + (((vmap q u).val : ℝ) / q : ℝ))))) =
      0 := by
  set w := -1 / (((1951 * (q : ℝ) ^ 2 : ℝ) : ℂ) * z) with hwdef
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hNq : (0 : ℝ) < 1951 * (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    positivity
  have hw : 0 < w.im := by
    rw [hwdef, fricke_im hNq hz0]
    have := Complex.normSq_pos.mpr hz0
    positivity
  set τ := gaussSum ψ ZMod.stdAddChar
  set τ' := gaussSum ψ⁻¹ ZMod.stdAddChar
  set χq := chi (q : ZMod 1951)
  set S3 := ∑ u : ZMod q, ψ⁻¹ u * (starRingEnd ℂ) (A.Wc (w + (((vmap q u).val : ℝ) / q : ℝ)))
  have h1 := A.gauss_twW h hz
  have h2 := A.gauss_twWt h hw
  have h3 := hT z hz
  have hprod : τ * τ' = ψ (-1) * q := gaussSum_mul_inv h
  have hNN : ψ (1951 : ZMod q) * ψ⁻¹ (1951 : ZMod q) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq, map_one]
  have hm1 : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
  have hreidx : ∑ v : ZMod q, ψ v * (starRingEnd ℂ) (A.Wc (w + ((v.val : ℝ) / q : ℝ))) =
      ψ (-1) * ψ⁻¹ (1951 : ZMod q) * S3 := by
    rw [← Equiv.sum_comp ((vmap_involutive hq).toPerm _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [Function.Involutive.coe_toPerm]
    have hv : ψ (vmap q u) = ψ (-1) * ψ⁻¹ (1951 : ZMod q) * ψ⁻¹ u := by
      unfold vmap
      rw [neg_eq_neg_one_mul, map_mul, ← MulChar.inv_apply', map_mul, mul_assoc]
    rw [hv]; ring
  have hT' : τ * A.twWt q ψ⁻¹ w = ψ (-1) * ψ⁻¹ (1951 : ZMod q) * S3 := by
    rw [← h2, hreidx]
  have hS1 : ∑ u : ZMod q, ψ⁻¹ u * A.Wc (z + ((u.val : ℝ) / q : ℝ)) = ε * χq * S3 := by
    rw [h1, h3]
    calc τ' * (ε * χq * ψ (1951 : ZMod q) * τ ^ 2 / q * A.twWt q ψ⁻¹ w)
        = ε * χq * ψ (1951 : ZMod q) / q * (τ * τ') * (τ * A.twWt q ψ⁻¹ w) := by ring
      _ = ε * χq * ψ (1951 : ZMod q) / q * (ψ (-1) * q) *
          (ψ (-1) * ψ⁻¹ (1951 : ZMod q) * S3) := by rw [hprod, hT']
      _ = ε * χq * (ψ (1951 : ZMod q) * ψ⁻¹ (1951 : ZMod q)) * (ψ (-1) * ψ (-1)) *
          ((q : ℂ) / q) * S3 := by ring
      _ = ε * χq * S3 := by rw [hNN, hm1, div_self hq0]; ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hS1]
  simp only [S3, Finset.mul_sum]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring

/-! ## Real Möbius maps -/

end ArtinRep2

/-- `z ↦ (a z + b)/(c z + d)`. -/
noncomputable def mob (a b c d : ℝ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

theorem mob_den_ne {c d : ℝ} {z : ℂ} (hz : 0 < z.im) (h : c ≠ 0 ∨ d ≠ 0) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  rcases him with hc | hz'
  · subst hc; simp at hre; rcases h with h | h <;> simp_all
  · linarith

theorem mob_im (a b c d : ℝ) (z : ℂ) :
    (mob a b c d z).im = (a * d - b * c) * z.im / Complex.normSq ((c : ℂ) * z + d) := by
  unfold mob
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.normSq_apply]
  rw [div_sub_div_same]
  congr 1; ring

theorem mob_im_pos {a b c d : ℝ} (hdet : 0 < a * d - b * c) {z : ℂ} (hz : 0 < z.im) :
    0 < (mob a b c d z).im := by
  rw [mob_im]
  have h : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  have := Complex.normSq_pos.mpr (mob_den_ne hz h)
  positivity

theorem mob_mob {a b c d a' b' c' d' : ℝ} (h1 : 0 < a * d - b * c) (h2 : 0 < a' * d' - b' * c')
    {z : ℂ} (hz : 0 < z.im) :
    mob a b c d (mob a' b' c' d' z) =
      mob (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') z := by
  have hnz : ∀ {c d : ℝ}, (∃ a b : ℝ, 0 < a * d - b * c) → c ≠ 0 ∨ d ≠ 0 := by
    intro c d ⟨a, b, h⟩
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at h; simp at h
  have hv : (c' : ℂ) * z + d' ≠ 0 := mob_den_ne hz (hnz ⟨a', b', h2⟩)
  have hw : ((c * a' + d * c' : ℝ) : ℂ) * z + ((c * b' + d * d' : ℝ) : ℂ) ≠ 0 := by
    apply mob_den_ne hz
    apply hnz
    refine ⟨a * a' + b * c', a * b' + b * d', ?_⟩
    nlinarith [mul_pos h1 h2]
  have hw' : (c : ℂ) * ((a' : ℂ) * z + b') + d * ((c' : ℂ) * z + d') ≠ 0 := by
    convert hw using 1; push_cast; ring
  unfold mob
  rw [mul_div_assoc', div_add' _ _ _ hv, mul_div_assoc', div_add' _ _ _ hv,
    div_div_div_cancel_right₀ hv]
  congr 1 <;> push_cast <;> ring

theorem mob_id (z : ℂ) : mob 1 0 0 1 z = z := by simp [mob]

theorem mob_congr {a b c d a' b' c' d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (z : ℂ) : mob a b c d z = mob a' b' c' d' z := by subst ha hb hc hd; rfl

theorem mob_translate (t : ℝ) (z : ℂ) : mob 1 t 0 1 z = z + t := by simp [mob]

theorem mob_add_right (a b c d t : ℝ) (z : ℂ) :
    mob a b c d (z + t) = mob a (a * t + b) c (c * t + d) z := by
  unfold mob; congr 1 <;> push_cast <;> ring

theorem mob_add_left {a b c d : ℝ} (hdet : 0 < a * d - b * c) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    mob a b c d z + t = mob (a + t * c) (b + t * d) c d z := by
  have h : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  have hd := mob_den_ne hz h
  unfold mob
  rw [div_add' _ _ _ hd]
  congr 1; push_cast; ring

theorem val_div_eq (q : ℕ) [NeZero q] (m : ℤ) :
    ∃ k : ℤ, (((m : ZMod q).val : ℝ) / q) = (m : ℝ) / q + k := by
  refine ⟨-(m / (q : ℤ)), ?_⟩
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h1 : (((m : ZMod q).val : ℤ)) = m % (q : ℤ) := ZMod.val_intCast m
  have h2 : m % (q : ℤ) = m - q * (m / (q : ℤ)) := Int.emod_def m q
  have h3 : (((m : ZMod q).val : ℝ)) = (m : ℝ) - q * ((m / (q : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) (h1.trans h2)
    push_cast at this; exact_mod_cast this
  rw [h3]; field_simp; push_cast; ring

namespace ArtinRep2

variable (A : ArtinRep2)

theorem Wc_add_val (q : ℕ) [NeZero q] (z : ℂ) (m : ℤ) :
    A.Wc (z + ((((m : ZMod q).val : ℝ) / q : ℝ))) = A.Wc (z + (((m : ℝ) / q : ℝ))) := by
  obtain ⟨k, hk⟩ := val_div_eq q m
  exact A.Wc_add_congr z k hk

theorem fricke_inv {ε : ℂ} (hF : A.FrickeRel ε) {x : ℂ} (hx : 0 < x.im) :
    ε * (starRingEnd ℂ) (A.Wc x) = A.Wc (-1 / (((1951 : ℝ) : ℂ) * x)) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h := hF _ (fricke_im_pos hx)
  have hN : ((1951 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hinv : -1 / (((1951 : ℝ) : ℂ) * (-1 / (((1951 : ℝ) : ℂ) * x))) = x := by
    field_simp
  rw [hinv] at h
  exact h.symm

/-- **The pair relation.** For a prime `q ≠ 2, 1951` and integers with `q s = 1 + 1951 r c`:
`W(z - r/q) - χ(q) W(A₊(z - r/q)) = W(z + r/q) - χ(q) W(A₋(z + r/q))`, where
`A₊ = (q r; 1951c s)` and `A₋ = (q -r; -1951c s)`. -/
theorem pair_relation {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq : (1951 : ZMod q) ≠ 0)
    {r c s : ℤ} (hqs : (q : ℤ) * s = 1 + 1951 * r * c) {ε : ℂ} (hF : A.FrickeRel ε)
    (hT : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → A.TwistedFricke q ψ ε) {z : ℂ}
    (hz : 0 < z.im) :
    A.Wc (z - ((r : ℝ) / q : ℝ)) - chi (q : ZMod 1951) *
        A.Wc (mob q r (1951 * c) s (z - ((r : ℝ) / q : ℝ))) =
      A.Wc (z + ((r : ℝ) / q : ℝ)) - chi (q : ZMod 1951) *
        A.Wc (mob q (-r) (-(1951 * c)) s (z + ((r : ℝ) / q : ℝ))) := by
  set w := -1 / (((1951 * (q : ℝ) ^ 2 : ℝ) : ℂ) * z) with hwdef
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hNq : (0 : ℝ) < 1951 * (q : ℝ) ^ 2 := by positivity
  have hw : 0 < w.im := by
    rw [hwdef, fricke_im hNq hz0]
    have := Complex.normSq_pos.mpr hz0
    positivity
  -- the relation in `ZMod q`
  have hmod : (1951 : ZMod q) * r * c = -1 := by
    have := congrArg (fun t : ℤ => (t : ZMod q)) hqs
    push_cast at this
    rw [ZMod.natCast_self, zero_mul] at this
    linear_combination -this
  have hr0 : (r : ZMod q) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hmod
    exact one_ne_zero (neg_eq_zero.mp hmod.symm)
  have hneg : (-(r : ZMod q)) ≠ (r : ZMod q) := by
    intro h
    have h2 : (2 : ZMod q) * r = 0 := by linear_combination -h
    have h20 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have : (q : ℕ) ∣ 2 := by
        exact (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
      have := (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp this
      exact hq2 this
    exact hr0 ((mul_eq_zero.mp h2).resolve_left h20)
  have hvm1 : vmap q (-(r : ZMod q)) = ((-c : ℤ) : ZMod q) := by
    unfold vmap
    rw [mul_neg, inv_neg, neg_neg]
    apply inv_eq_of_mul_eq_one_right
    push_cast; linear_combination -hmod
  have hvm2 : vmap q (r : ZMod q) = ((c : ℤ) : ZMod q) := by
    unfold vmap
    rw [neg_eq_iff_eq_neg]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hmod
  -- orthogonality
  set F : ZMod q → ℂ := fun u => A.Wc (z + ((u.val : ℝ) / q : ℝ)) - chi (q : ZMod 1951) *
    (ε * (starRingEnd ℂ) (A.Wc (w + (((vmap q u).val : ℝ) / q : ℝ)))) with hFdef
  have hR : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → ∑ u, ψ⁻¹ u * F u = 0 :=
    fun ψ hψ => A.twist_relation hq hψ (hT ψ hψ) hz
  have hneg0 : (-(r : ZMod q)) ≠ 0 := neg_ne_zero.mpr hr0
  have heq := eq_of_char_sums F hR hneg0 hr0
  simp only [hFdef] at heq
  rw [hvm1, hvm2] at heq
  have e1 : (-(r : ZMod q)) = (((-r : ℤ)) : ZMod q) := by push_cast; ring
  rw [e1, A.Wc_add_val, A.Wc_add_val, A.Wc_add_val, A.Wc_add_val] at heq
  -- the Fricke step and the Möbius identities
  have hwm : 0 < (w + (((-c : ℤ) : ℝ) / q : ℝ)).im := by simpa using hw
  have hwp : 0 < (w + (((c : ℤ) : ℝ) / q : ℝ)).im := by simpa using hw
  rw [A.fricke_inv hF hwm, A.fricke_inv hF hwp] at heq
  have hden1 : (((1951 : ℝ) : ℂ) * (w + (((-c : ℤ) : ℝ) / q : ℝ))) ≠ 0 := by
    apply mul_ne_zero (by norm_num); intro h0; rw [h0] at hwm; simp at hwm
  have hden2 : (((1951 : ℝ) : ℂ) * (w + (((c : ℤ) : ℝ) / q : ℝ))) ≠ 0 := by
    apply mul_ne_zero (by norm_num); intro h0; rw [h0] at hwp; simp at hwp
  have hqs' : (q : ℂ) * s = 1 + 1951 * r * c := by exact_mod_cast hqs
  have hm1 : -1 / (((1951 : ℝ) : ℂ) * (w + (((-c : ℤ) : ℝ) / q : ℝ))) =
      mob q r (1951 * c) s (z - ((r : ℝ) / q : ℝ)) := by
    have hd : ((((1951 * c : ℤ) : ℝ)) : ℂ) * (z - ((r : ℝ) / q : ℝ)) + (s : ℝ) ≠ 0 := by
      apply mob_den_ne (by simpa using hz)
      by_contra h'; push_neg at h'
      have hs0 : (s : ℝ) = 0 := h'.2
      have : (s : ℤ) = 0 := by exact_mod_cast hs0
      rw [this, mul_zero] at hqs
      have hc : ((1951 * c : ℤ) : ℝ) = 0 := h'.1
      have hc' : (1951 * c : ℤ) = 0 := by exact_mod_cast hc
      have : (1951 : ℤ) * r * c = 0 := by rw [mul_assoc, mul_comm r, ← mul_assoc, hc', zero_mul]
      omega
    unfold mob
    rw [hwdef]
    push_cast at hd ⊢
    field_simp
    have hden : (1951 * (c : ℂ) * (q * z - r) + q * s) = 1 + 1951 * q * z * c := by
      rw [hqs']; ring
    rw [hden, show (-1 + -(1951 * (q : ℂ) * z * c)) = -(1 + 1951 * q * z * c) by ring,
      div_neg, neg_neg]
    ring
  have hm2 : -1 / (((1951 : ℝ) : ℂ) * (w + (((c : ℤ) : ℝ) / q : ℝ))) =
      mob q (-r) (-(1951 * c)) s (z + ((r : ℝ) / q : ℝ)) := by
    have hd : ((((-(1951 * c) : ℤ) : ℝ)) : ℂ) * (z + ((r : ℝ) / q : ℝ)) + (s : ℝ) ≠ 0 := by
      apply mob_den_ne (by simpa using hz)
      by_contra h'; push_neg at h'
      have hs0 : (s : ℝ) = 0 := h'.2
      have : (s : ℤ) = 0 := by exact_mod_cast hs0
      rw [this, mul_zero] at hqs
      have hc : ((-(1951 * c) : ℤ) : ℝ) = 0 := h'.1
      have hc' : (-(1951 * c) : ℤ) = 0 := by exact_mod_cast hc
      have : (1951 : ℤ) * r * c = 0 := by
        have : (1951 * c : ℤ) = 0 := by omega
        rw [mul_assoc, mul_comm r, ← mul_assoc, this, zero_mul]
      omega
    unfold mob
    rw [hwdef]
    push_cast at hd ⊢
    field_simp
    have hden : (-(1951 * (c : ℂ) * (q * z + r)) + q * s) = 1 - 1951 * q * z * c := by
      rw [hqs']; ring
    rw [hden]
    rw [show (-1 + 1951 * (q : ℂ) * z * c) = -(1 - 1951 * q * z * c) by ring, div_neg, neg_neg]
    ring
  rw [hm1, hm2] at heq
  have e2 : z + ((((-r : ℤ) : ℝ) / q : ℝ) : ℂ) = z - ((r : ℝ) / q : ℝ) := by push_cast; ring
  rw [e2] at heq
  exact heq

/-- `H = W - χ(q) W ∘ A₊` with `A₊ = (q r; 1951c s)`. -/
noncomputable def Hfun (q : ℕ) (r c s : ℤ) (ζ : ℂ) : ℂ :=
  A.Wc ζ - chi (q : ZMod 1951) * A.Wc (mob q r (1951 * c) s ζ)

/-- `M(q, s, r) = (1, 2r/q; -2·1951c/s, -3 + 4/(qs))`. -/
noncomputable def Mmat (q s : ℕ) (r c : ℤ) : ℂ → ℂ :=
  mob 1 (2 * r / q) (-(2 * 1951 * c) / s) (-3 + 4 / ((q : ℝ) * s))

theorem chi_mul_eq_one {q s : ℕ} {r c : ℤ} (hqs : (q : ℤ) * s = 1 + 1951 * r * c) :
    chi (q : ZMod 1951) * chi (s : ZMod 1951) = 1 := by
  rw [← map_mul]
  have : ((q : ZMod 1951) * (s : ZMod 1951)) = 1 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 1951)) hqs
    push_cast at h
    rw [h]
    have : ((1951 : ℕ) : ZMod 1951) = 0 := ZMod.natCast_self 1951
    push_cast at this
    rw [this]; ring
  rw [this, map_one]

/-- **`H` is invariant under the elliptic matrix `M(q, s, r)`** (Neururer–Oliver, Prop. 3.9). -/
theorem Hfun_invariant {q s : ℕ} [Fact q.Prime] [Fact s.Prime] (hq2 : q ≠ 2) (hs2 : s ≠ 2)
    (hq : (1951 : ZMod q) ≠ 0) (hs : (1951 : ZMod s) ≠ 0) {r c : ℤ}
    (hqs : (q : ℤ) * s = 1 + 1951 * r * c) {ε : ℂ} (hF : A.FrickeRel ε)
    (hTq : ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → A.TwistedFricke q ψ ε)
    (hTs : ∀ ψ : DirichletCharacter ℂ s, ψ ≠ 1 → A.TwistedFricke s ψ ε) {ζ : ℂ}
    (hζ : 0 < ζ.im) : A.Hfun q r c s (Mmat q s r c ζ) = A.Hfun q r c s ζ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hspos : (0 : ℝ) < s := by exact_mod_cast (Fact.out : s.Prime).pos
  have hqsR : (q : ℝ) * s = 1 + 1951 * r * c := by exact_mod_cast hqs
  have hsq : ((s : ℕ) : ℤ) * (q : ℕ) = 1 + 1951 * r * c := by rw [mul_comm]; exact hqs
  have hdetA : (0 : ℝ) < (q : ℝ) * s - (r : ℝ) * (1951 * c) := by nlinarith
  have hdetAm : (0 : ℝ) < (q : ℝ) * s - (-(r : ℝ)) * (-(1951 * c)) := by nlinarith
  have hdetBm : (0 : ℝ) < (s : ℝ) * q - (-(r : ℝ)) * (-(1951 * c)) := by nlinarith
  have hdetT : ∀ t : ℝ, (0 : ℝ) < 1 * 1 - t * 0 := fun t => by norm_num
  set ξ : ℂ := ζ + ((2 * r / q : ℝ) : ℂ) with hξ
  have hξim : 0 < ξ.im := by simpa [hξ] using hζ
  set η : ℂ := mob q (-r) (-(1951 * c)) s ξ with hη
  have hηim : 0 < η.im := by
    have := mob_im_pos (a := q) (b := -r) (c := -(1951 * c)) (d := s) (by push_cast; linarith) hξim
    simpa [hη] using this
  set η' : ℂ := η + ((2 * r / s : ℝ) : ℂ) with hη'
  have hη'im : 0 < η'.im := by simpa [hη'] using hηim
  set θ : ℂ := mob s (-r) (-(1951 * c)) q η' with hθ
  -- the pair relations
  have hP1 := A.pair_relation hq2 hq hqs hF hTq (z := ζ + ((r / q : ℝ) : ℂ)) (by simpa using hζ)
  have hP2 := A.pair_relation hs2 hs hsq hF hTs (z := η + ((r / s : ℝ) : ℂ)) (by simpa using hηim)
  have e1 : ζ + ((r / q : ℝ) : ℂ) - ((r : ℝ) / q : ℝ) = ζ := by push_cast; ring
  have e2 : ζ + ((r / q : ℝ) : ℂ) + ((r : ℝ) / q : ℝ) = ξ := by rw [hξ]; push_cast; ring
  have e3 : η + ((r / s : ℝ) : ℂ) - ((r : ℝ) / s : ℝ) = η := by push_cast; ring
  have e4 : η + ((r / s : ℝ) : ℂ) + ((r : ℝ) / s : ℝ) = η' := by rw [hη']; push_cast; ring
  rw [e1, e2] at hP1
  rw [e3, e4] at hP2
  simp only [Int.cast_natCast] at hP1 hP2
  -- Möbius identities
  have hi : mob s r (1951 * c) q η = ξ := by
    rw [hη, mob_mob (by push_cast at hdetBm ⊢; nlinarith) (by push_cast at hdetAm ⊢; linarith) hξim]
    refine (mob_congr ?_ ?_ ?_ ?_ ξ).trans (mob_id ξ) <;> first | ring1 | linear_combination hqsR
  have hii : mob q r (1951 * c) s θ = η' := by
    rw [hθ, mob_mob (by push_cast; linarith) (by push_cast at hdetBm ⊢; linarith) hη'im]
    refine (mob_congr ?_ ?_ ?_ ?_ η').trans (mob_id η') <;> first | ring1 | linear_combination hqsR
  have hiii : θ = Mmat q s r c ζ := by
    have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
    have hs_eq : (s : ℝ) = (1 + 1951 * r * c) / q := by field_simp; linarith
    set d1 : ℝ := -(1951 * c) * (2 * r / q) + s with hd1
    have hdet1 : (0 : ℝ) < q * d1 - (q * (2 * r / q) + -r) * (-(1951 * c)) := by
      have : q * d1 - (q * (2 * r / q) + -r) * (-(1951 * c)) = 1 := by
        rw [hd1, hs_eq]; field_simp; ring
      linarith
    have hdet2 : (0 : ℝ) < (q + 2 * r / s * (-(1951 * c))) * d1 -
        ((q * (2 * r / q) + -r) + 2 * r / s * d1) * (-(1951 * c)) := by
      have : (q + 2 * r / s * (-(1951 * c))) * d1 -
          ((q * (2 * r / q) + -r) + 2 * r / s * d1) * (-(1951 * c)) =
          q * d1 - (q * (2 * r / q) + -r) * (-(1951 * c)) := by ring
      linarith
    rw [hθ, hη', hη, hξ, mob_add_right (q : ℝ) (-r) (-(1951 * c)) s (2 * r / q) ζ, ← hd1,
      mob_add_left hdet1 _ hζ,
      mob_mob (by push_cast at hdetBm ⊢; linarith) hdet2 hζ]
    unfold Mmat
    have hs0 : (s : ℝ) ≠ 0 := hspos.ne'
    have hne : (1 + 1951 * (r : ℝ) * c) ≠ 0 := by rw [← hqsR]; positivity
    have hne' : (1 + (c : ℝ) * r * 1951) ≠ 0 := by
      convert hne using 1; ring
    have hne'' : (1 + 1951 * (c : ℝ) * r) ≠ 0 := by
      convert hne using 1; ring
    apply mob_congr
    · simp only [hs_eq]; field_simp; ring
    · simp only [hd1, hs_eq]; field_simp; ring
    · simp only [hd1, hs_eq]; field_simp; ring
    · simp only [hd1, hs_eq]; field_simp; ring
  have hχ := chi_mul_eq_one hqs
  rw [← hiii]
  unfold Hfun
  simp only [Int.cast_natCast]
  rw [hii]
  rw [hi] at hP2
  rw [← hη] at hP1
  rw [← hθ] at hP2
  linear_combination (-1 : ℂ) * hP1 + chi (q : ZMod 1951) * hP2 - (A.Wc θ - A.Wc ξ) * hχ

end ArtinRep2

end Artin1951
