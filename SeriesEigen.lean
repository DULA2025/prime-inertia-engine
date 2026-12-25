/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.TermEigen
import Artin1951.HeckeMellinC
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# `W` is a Laplace eigenfunction (step C6b.6b, series level)

`W(x, y) = ∑_{n ≠ 0} a(|n|) √y K₀(2π|n|y) e(nx)` satisfies

`y² (∂ₓ² W + ∂ᵧ² W) = -¼ W` for `y > 0` (`WXY_eigen`),

by differentiating the series twice term by term (`termXY_eigen` for each term):
* in `x` with global bounds, since `|e(nx)| = 1` (`hasDerivAt_tsum`);
* in `y` on the interval `(y/2, 2y)`, with the bounds
  `|K₀(ct)| ≤ (π/2a)^{1/2} e^{-ca}` and `|K₀'(ct)| ≤ (2/a)(π/a)^{1/2} e^{-ca/2}` for `t > a`, `c ≥ 1`
  (`hasDerivAt_tsum_of_isPreconnected`).
No `sorry`.
-/

namespace Artin1951

open Real Complex Filter Topology MeasureTheory Set UpperHalfPlane

/-! ## Bounds on `K₀` and `K₀'` -/

/-- `|K₀'(x)| ≤ (2/x) K₀(x/2) ≤ (2/x)(π/x)^{1/2} e^{-x/2}` for `x > 0`. -/
theorem norm_K0d_le {x : ℝ} (hx : 0 < x) :
    ‖K0d (x : ℂ)‖ ≤ (2 / x) * (√(π / x) * Real.exp (-(x / 2))) := by
  unfold K0d
  have hg : Integrable (fun t : ℝ => (2 / x) * Real.exp (-(x / 2) * Real.cosh t))
      (volume.restrict (Ioi 0)) := (integrableOn_K0r (by positivity)).const_mul _
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun t => ?_)).trans ?_
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le,
      norm_cexp_neg_mul_cosh]
    simpa using cosh_mul_exp_le (a := x) (u := Real.cosh t) hx
  · rw [integral_const_mul]
    have h := K0r_le (x := x / 2) (by positivity)
    unfold K0r at h
    have : √(π / (2 * (x / 2))) = √(π / x) := by congr 1; ring
    rw [this] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)

theorem norm_K0_ct_le {a c t : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (ht : a < t) :
    ‖K0 ((c * t : ℝ) : ℂ)‖ ≤ √(π / (2 * a)) * Real.exp (-(c * a)) := by
  have hca : 0 < c * a := by positivity
  refine (norm_K0_le_of_re (x := c * a) hca (by simp; nlinarith)).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)

theorem norm_K0d_ct_le {a c t : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (ht : a < t) :
    ‖K0d ((c * t : ℝ) : ℂ)‖ ≤ (2 / a) * (√(π / a) * Real.exp (-(c * a / 2))) := by
  have hct : a ≤ c * t := by nlinarith
  have hpos : 0 < c * t := by linarith
  refine (norm_K0d_le hpos).trans ?_
  have h1 : 2 / (c * t) ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha hct
  have h2 : √(π / (c * t)) ≤ √(π / a) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le ha hct)
  have h3 : Real.exp (-(c * t / 2)) ≤ Real.exp (-(c * a / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  gcongr

/-! ## Summability of polynomially weighted geometric series over `ℤ` -/

theorem summable_pow_abs_mul_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ℕ) :
    Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ k * r ^ n.natAbs := by
  have hb : ∀ m : ℕ, (1 + (m : ℝ)) ^ k ≤ 2 ^ k * (1 + (m : ℝ) ^ k) := by
    intro m
    rcases le_total (1 : ℝ) m with h | h
    · calc (1 + (m : ℝ)) ^ k ≤ (2 * m) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ k * (m : ℝ) ^ k := by rw [mul_pow]
        _ ≤ 2 ^ k * (1 + (m : ℝ) ^ k) := by nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]
    · calc (1 + (m : ℝ)) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ 2 ^ k * (1 + (m : ℝ) ^ k) := by
          nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k, pow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) k]
  have hN : Summable fun m : ℕ => (1 + (m : ℝ)) ^ k * r ^ m := by
    have hg : Summable fun m : ℕ => r ^ m := summable_geometric_of_lt_one h0 h1
    have hp : Summable fun m : ℕ => (m : ℝ) ^ k * r ^ m :=
      summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg h0])
    refine ((hg.add hp).mul_left (2 ^ k)).of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    calc (1 + (m : ℝ)) ^ k * r ^ m ≤ 2 ^ k * (1 + (m : ℝ) ^ k) * r ^ m :=
          mul_le_mul_of_nonneg_right (hb m) (pow_nonneg h0 _)
      _ = 2 ^ k * (r ^ m + (m : ℝ) ^ k * r ^ m) := by ring
  apply Summable.of_nat_of_neg
  · refine hN.congr fun m => ?_
    simp
  · refine hN.congr fun m => ?_
    simp

/-! ## Bounds on the profile and its derivatives on `(a, b)` -/

theorem norm_prof_le {a b c t : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (hat : a < t) (htb : t < b) :
    ‖prof c t‖ ≤ √b * (√(π / (2 * a)) * Real.exp (-(c * a))) := by
  unfold prof
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt htb.le) (norm_K0_ct_le ha hc hat) (norm_nonneg _)
    (Real.sqrt_nonneg _)

theorem norm_prof1_le {a b c t : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (hat : a < t) (htb : t < b) :
    ‖prof1 c t‖ ≤ ((1 / (2 * √a)) * √(π / (2 * a)) + √b * ((2 / a) * √(π / a))) * (1 + c) *
      Real.exp (-(c * a / 2)) := by
  have ht : 0 < t := lt_trans ha hat
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hK := norm_K0_ct_le ha hc hat
  have hKd := norm_K0d_ct_le ha hc hat
  have he : Real.exp (-(c * a)) ≤ Real.exp (-(c * a / 2)) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (1 / (2 * √t)) ≤ 1 / (2 * √a) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : √t ≤ √b := Real.sqrt_le_sqrt htb.le
  unfold prof1
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by linarith)]
  have hE := (Real.exp_pos (-(c * a / 2))).le
  calc 1 / (2 * √t) * ‖K0 ((c * t : ℝ) : ℂ)‖ + √t * (c * ‖K0d ((c * t : ℝ) : ℂ)‖)
      ≤ 1 / (2 * √a) * (√(π / (2 * a)) * Real.exp (-(c * a / 2))) +
          √b * (c * ((2 / a) * (√(π / a) * Real.exp (-(c * a / 2))))) := by
        gcongr
        exact hK.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
    _ ≤ _ := by
        have hA : 0 ≤ 1 / (2 * √a) * √(π / (2 * a)) := by positivity
        have hB : 0 ≤ √b * ((2 / a) * √(π / a)) := by positivity
        nlinarith [mul_nonneg hA hE, mul_nonneg hB hE, mul_nonneg (mul_nonneg hA hE) (by linarith : (0:ℝ) ≤ c),
          mul_nonneg (mul_nonneg hB hE) (by linarith : (0:ℝ) ≤ 1)]

theorem norm_prof2_le {a b c t : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (hat : a < t) (htb : t < b) :
    ‖prof2 c t‖ ≤ (c ^ 2 + 1 / (4 * a ^ 2)) * (√b * (√(π / (2 * a)) * Real.exp (-(c * a)))) := by
  have ht : 0 < t := lt_trans ha hat
  rw [prof2_eq (by linarith) ht, norm_mul]
  refine mul_le_mul ?_ (norm_prof_le ha hc hat htb) (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div, norm_one, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  norm_num
  gcongr

namespace ArtinRep2

variable (A : ArtinRep2)

/-- `W(x + iy)` as a function on `ℝ²`. -/
noncomputable def WXY (x y : ℝ) : ℂ := ∑' n : ℤ, A.termXY n x y

theorem termXY_eq_axis (n : ℤ) (x y : ℝ) : A.termXY n x y = A.axisTerm y n * eAdd (n * x) := by
  unfold termXY axisTerm
  split_ifs
  · simp
  · push_cast; ring

theorem norm_termXY_le {y : ℝ} (hy : 0 < y) (n : ℤ) (x : ℝ) :
    ‖A.termXY n x y‖ ≤ Real.exp (-(2 * π * y)) ^ n.natAbs := by
  rw [A.termXY_eq_axis, norm_mul, norm_eAdd, mul_one]
  refine (A.norm_axisTerm_le hy n).trans ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem exp_lt_one_of_pos {u : ℝ} (hu : 0 < u) : Real.exp (-u) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

theorem summable_termXY {y : ℝ} (hy : 0 < y) (x : ℝ) : Summable fun n => A.termXY n x y := by
  refine Summable.of_norm_bounded ?_ (fun n => A.norm_termXY_le hy n x)
  have := summable_pow_abs_mul_geom (Real.exp_pos (-(2 * π * y))).le
    (exp_lt_one_of_pos (by positivity)) 0
  simpa using this

/-! ### Derivatives in `x` -/

/-- `∂ₓ` of the `n`-th term. -/
noncomputable def dx1 (y : ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  A.axisTerm y n * (2 * π * Complex.I * n * eAdd (n * s))
/-- `∂ₓ²` of the `n`-th term. -/
noncomputable def dx2 (y : ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  A.axisTerm y n * (-(2 * π * n) ^ 2 * eAdd (n * s))

theorem hasDerivAt_dx0 (y : ℝ) (n : ℤ) (s : ℝ) :
    HasDerivAt (fun s => A.termXY n s y) (A.dx1 y n s) s := by
  have h : (fun s => A.termXY n s y) = fun s => A.axisTerm y n * eAdd (n * s) :=
    funext fun s => A.termXY_eq_axis n s y
  rw [h]; exact (hasDerivAt_eAdd n s).const_mul _

theorem hasDerivAt_dx1 (y : ℝ) (n : ℤ) (s : ℝ) :
    HasDerivAt (A.dx1 y n) (A.dx2 y n s) s := by
  have h := ((hasDerivAt_eAdd n s).const_mul (2 * π * Complex.I * (n : ℂ))).const_mul (A.axisTerm y n)
  convert h using 1
  · funext s; simp only [dx1]
  unfold dx2
  push_cast
  linear_combination (-(A.axisTerm y n * (2 * π * (n : ℂ)) ^ 2 * eAdd (n * s))) * Complex.I_sq

theorem norm_dx1_le {y : ℝ} (hy : 0 < y) (n : ℤ) (s : ℝ) :
    ‖A.dx1 y n s‖ ≤ (2 * π) * ((1 + |(n : ℝ)|) ^ 2 * Real.exp (-(2 * π * y)) ^ n.natAbs) := by
  unfold dx1
  have hT := A.norm_axisTerm_le hy n
  have hT' : ‖A.axisTerm y n‖ ≤ Real.exp (-(2 * π * y)) ^ n.natAbs := by
    refine hT.trans ?_; split_ifs <;> [positivity; exact le_rfl]
  rw [norm_mul, norm_mul, norm_eAdd, mul_one]
  have hn : ‖(2 * (π : ℂ) * Complex.I * (n : ℂ))‖ = 2 * π * |(n : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn]
  have h1 : |(n : ℝ)| ≤ (1 + |(n : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (n : ℝ)]
  calc ‖A.axisTerm y n‖ * (2 * π * |(n : ℝ)|)
      ≤ Real.exp (-(2 * π * y)) ^ n.natAbs * (2 * π * (1 + |(n : ℝ)|) ^ 2) := by
        gcongr
    _ = _ := by ring

theorem norm_dx2_le {y : ℝ} (hy : 0 < y) (n : ℤ) (s : ℝ) :
    ‖A.dx2 y n s‖ ≤ (2 * π) ^ 2 * ((1 + |(n : ℝ)|) ^ 2 * Real.exp (-(2 * π * y)) ^ n.natAbs) := by
  unfold dx2
  have hT := A.norm_axisTerm_le hy n
  have hT' : ‖A.axisTerm y n‖ ≤ Real.exp (-(2 * π * y)) ^ n.natAbs := by
    refine hT.trans ?_; split_ifs <;> [positivity; exact le_rfl]
  rw [norm_mul, norm_mul, norm_eAdd, mul_one, norm_neg, norm_pow]
  have hn : ‖(2 * (π : ℂ) * (n : ℂ))‖ = 2 * π * |(n : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn]
  have h1 : |(n : ℝ)| ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by
    have := abs_nonneg (n : ℝ); nlinarith
  calc ‖A.axisTerm y n‖ * (2 * π * |(n : ℝ)|) ^ 2
      ≤ Real.exp (-(2 * π * y)) ^ n.natAbs * ((2 * π) ^ 2 * (1 + |(n : ℝ)|) ^ 2) := by
        rw [mul_pow]; gcongr
    _ = _ := by ring

theorem iteratedDeriv_two_termXY_x (y : ℝ) (n : ℤ) (x : ℝ) :
    iteratedDeriv 2 (fun s => A.termXY n s y) x = A.dx2 y n x := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have h : deriv (fun s => A.termXY n s y) = A.dx1 y n :=
    funext fun s => (A.hasDerivAt_dx0 y n s).deriv
  rw [h, (A.hasDerivAt_dx1 y n x).deriv]

theorem iteratedDeriv_two_WXY_x {y : ℝ} (hy : 0 < y) (x : ℝ) :
    iteratedDeriv 2 (fun s => A.WXY s y) x = ∑' n, A.dx2 y n x := by
  have hr0 := (Real.exp_pos (-(2 * π * y))).le
  have hr1 := exp_lt_one_of_pos (show 0 < 2 * π * y by positivity)
  have hu := (summable_pow_abs_mul_geom hr0 hr1 2)
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have h1 : deriv (fun s => A.WXY s y) = fun s => ∑' n, A.dx1 y n s := by
    funext s
    exact (hasDerivAt_tsum (hu.mul_left (2 * π)) (fun n s => A.hasDerivAt_dx0 y n s)
      (fun n s => A.norm_dx1_le hy n s) (A.summable_termXY hy 0) s).deriv
  rw [h1]
  exact (hasDerivAt_tsum (hu.mul_left ((2 * π) ^ 2)) (fun n s => A.hasDerivAt_dx1 y n s)
    (fun n s => A.norm_dx2_le hy n s)
    (Summable.of_norm_bounded (hu.mul_left (2 * π)) (fun n => A.norm_dx1_le hy n 0)) x).deriv

/-! ### Derivatives in `y` -/

/-- `∂ᵧ` of the `n`-th term. -/
noncomputable def dy1 (x : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then 0 else A.LFunction n.natAbs * eAdd (n * x) * prof1 (2 * π * |(n : ℝ)|) t
/-- `∂ᵧ²` of the `n`-th term. -/
noncomputable def dy2 (x : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then 0 else A.LFunction n.natAbs * eAdd (n * x) * prof2 (2 * π * |(n : ℝ)|) t

theorem c_ge_one {n : ℤ} (hn : n ≠ 0) : 1 ≤ 2 * π * |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have := Real.pi_gt_three
  nlinarith

theorem hasDerivAt_dy0 (x : ℝ) (n : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => A.termXY n x t) (A.dy1 x n t) t := by
  by_cases hn : n = 0
  · have : (fun t => A.termXY n x t) = fun _ => 0 := by funext t; simp [termXY, hn]
    rw [this]; simpa [dy1, hn] using hasDerivAt_const t (0 : ℂ)
  have h : (fun t => A.termXY n x t) =
      fun t => (A.LFunction n.natAbs * eAdd (n * x)) * prof (2 * π * |(n : ℝ)|) t :=
    funext fun t => A.termXY_eq n hn x t
  rw [h]
  simpa [dy1, hn] using (hasDerivAt_prof (by linarith [c_ge_one hn]) ht).const_mul
    (A.LFunction n.natAbs * eAdd (n * x))

theorem hasDerivAt_dy1 (x : ℝ) (n : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (A.dy1 x n) (A.dy2 x n t) t := by
  by_cases hn : n = 0
  · have : A.dy1 x n = fun _ => 0 := by funext t; simp [dy1, hn]
    rw [this]; simpa [dy2, hn] using hasDerivAt_const t (0 : ℂ)
  have h : A.dy1 x n = fun t => (A.LFunction n.natAbs * eAdd (n * x)) *
      prof1 (2 * π * |(n : ℝ)|) t := funext fun t => by simp [dy1, hn]
  rw [h]
  simpa [dy2, hn] using (hasDerivAt_prof1 (by linarith [c_ge_one hn]) ht).const_mul
    (A.LFunction n.natAbs * eAdd (n * x))

theorem norm_coeff_le (n : ℤ) : ‖A.LFunction n.natAbs‖ ≤ 2 * (1 + |(n : ℝ)|) := by
  have h := A.norm_LFunction_le_two_sqrt n.natAbs
  have hnat : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hnat] at h
  have hs : √|(n : ℝ)| ≤ 1 + |(n : ℝ)| := by
    rw [Real.sqrt_le_left]; · nlinarith [abs_nonneg (n : ℝ)]
    · positivity
  linarith

theorem exp_c_eq (n : ℤ) (a : ℝ) :
    Real.exp (-(2 * π * |(n : ℝ)| * a / 2)) = Real.exp (-(π * a)) ^ n.natAbs := by
  rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]; congr 1; ring

theorem norm_dy1_le {y : ℝ} (hy : 0 < y) (x : ℝ) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (y / 2) (2 * y)) :
    ‖A.dy1 x n t‖ ≤ (2 * (((1 / (2 * √(y / 2))) * √(π / (2 * (y / 2))) + √(2 * y) *
      ((2 / (y / 2)) * √(π / (y / 2)))) * (1 + 2 * π))) *
      ((1 + |(n : ℝ)|) ^ 2 * Real.exp (-(π * (y / 2))) ^ n.natAbs) := by
  have ha : 0 < y / 2 := by positivity
  set P := (1 / (2 * √(y / 2))) * √(π / (2 * (y / 2))) + √(2 * y) * ((2 / (y / 2)) * √(π / (y / 2)))
  have hP : 0 ≤ P := by positivity
  by_cases hn : n = 0
  · simp only [dy1, hn, if_true, norm_zero]; positivity
  simp only [dy1, if_neg hn]
  rw [norm_mul, norm_mul, norm_eAdd, mul_one]
  have hc := c_ge_one hn
  have h1 := norm_prof1_le ha hc ht.1 ht.2
  rw [exp_c_eq] at h1
  have h2 := A.norm_coeff_le n
  have h3 : 1 + 2 * π * |(n : ℝ)| ≤ (1 + 2 * π) * (1 + |(n : ℝ)|) := by
    nlinarith [abs_nonneg (n : ℝ), Real.pi_pos]
  have hr : 0 ≤ Real.exp (-(π * (y / 2))) ^ n.natAbs := by positivity
  calc ‖A.LFunction n.natAbs‖ * ‖prof1 (2 * π * |(n : ℝ)|) t‖
      ≤ (2 * (1 + |(n : ℝ)|)) * (P * ((1 + 2 * π) * (1 + |(n : ℝ)|)) *
          Real.exp (-(π * (y / 2))) ^ n.natAbs) := by
        refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

theorem norm_dy2_le {y : ℝ} (hy : 0 < y) (x : ℝ) (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (y / 2) (2 * y)) :
    ‖A.dy2 x n t‖ ≤ (2 * (((2 * π) ^ 2 + 1 / (4 * (y / 2) ^ 2)) * (√(2 * y) * √(π / (2 * (y / 2)))))) *
      ((1 + |(n : ℝ)|) ^ 3 * Real.exp (-(π * (y / 2))) ^ n.natAbs) := by
  have ha : 0 < y / 2 := by positivity
  by_cases hn : n = 0
  · simp only [dy2, hn, if_true, norm_zero]; positivity
  simp only [dy2, if_neg hn]
  rw [norm_mul, norm_mul, norm_eAdd, mul_one]
  have hc := c_ge_one hn
  have h1 := norm_prof2_le ha hc ht.1 ht.2
  have h2 := A.norm_coeff_le n
  have he : Real.exp (-(2 * π * |(n : ℝ)| * (y / 2))) ≤ Real.exp (-(π * (y / 2))) ^ n.natAbs := by
    rw [← exp_c_eq]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ), Real.pi_pos])
  have hm : 1 ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hcc : (2 * π * |(n : ℝ)|) ^ 2 + 1 / (4 * (y / 2) ^ 2) ≤
      ((2 * π) ^ 2 + 1 / (4 * (y / 2) ^ 2)) * (1 + |(n : ℝ)|) ^ 2 := by
    have h1' : |(n : ℝ)| ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (n : ℝ)]
    have h2' : (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ 2 := by nlinarith
    have hq : 0 ≤ 1 / (4 * (y / 2) ^ 2) := by positivity
    rw [mul_pow]; nlinarith [sq_nonneg (2 * π)]
  set Q := √(2 * y) * √(π / (2 * (y / 2)))
  have hQ : 0 ≤ Q := by positivity
  calc ‖A.LFunction n.natAbs‖ * ‖prof2 (2 * π * |(n : ℝ)|) t‖
      ≤ (2 * (1 + |(n : ℝ)|)) * ((((2 * π) ^ 2 + 1 / (4 * (y / 2) ^ 2)) * (1 + |(n : ℝ)|) ^ 2) *
          (Q * Real.exp (-(π * (y / 2))) ^ n.natAbs)) := by
        refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) (by positivity)
        rw [show √(2 * y) * (√(π / (2 * (y / 2))) * Real.exp (-(2 * π * |(n : ℝ)| * (y / 2)))) =
          Q * Real.exp (-(2 * π * |(n : ℝ)| * (y / 2))) by ring]
        gcongr
    _ = _ := by ring

theorem iteratedDeriv_two_termXY_y (x : ℝ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (fun t => A.termXY n x t) y = A.dy2 x n y := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hev : deriv (fun t => A.termXY n x t) =ᶠ[𝓝 y] A.dy1 x n := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (A.hasDerivAt_dy0 x n ht).deriv
  rw [hev.deriv_eq, (A.hasDerivAt_dy1 x n hy).deriv]

theorem iteratedDeriv_two_WXY_y {y : ℝ} (hy : 0 < y) (x : ℝ) :
    iteratedDeriv 2 (fun t => A.WXY x t) y = ∑' n, A.dy2 x n y := by
  have ha : 0 < y / 2 := by positivity
  have hr0 := (Real.exp_pos (-(π * (y / 2)))).le
  have hr1 := exp_lt_one_of_pos (show 0 < π * (y / 2) by positivity)
  set U := Ioo (y / 2) (2 * y) with hU
  have hmem : y ∈ U := ⟨by linarith, by linarith⟩
  have hpos : ∀ t ∈ U, 0 < t := fun t ht => lt_trans ha ht.1
  have hu1 := (summable_pow_abs_mul_geom hr0 hr1 2).mul_left
    (2 * (((1 / (2 * √(y / 2))) * √(π / (2 * (y / 2))) + √(2 * y) *
      ((2 / (y / 2)) * √(π / (y / 2)))) * (1 + 2 * π)))
  have hu2 := (summable_pow_abs_mul_geom hr0 hr1 3).mul_left
    (2 * (((2 * π) ^ 2 + 1 / (4 * (y / 2) ^ 2)) * (√(2 * y) * √(π / (2 * (y / 2))))))
  have h1 : ∀ t ∈ U, HasDerivAt (fun t => A.WXY x t) (∑' n, A.dy1 x n t) t := fun t ht =>
    hasDerivAt_tsum_of_isPreconnected hu1 isOpen_Ioo isPreconnected_Ioo
      (fun n t ht => A.hasDerivAt_dy0 x n (hpos t ht)) (fun n t ht => A.norm_dy1_le hy x n ht)
      hmem (A.summable_termXY hy x) ht
  have hev : deriv (fun t => A.WXY x t) =ᶠ[𝓝 y] fun t => ∑' n, A.dy1 x n t := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    exact (h1 t ht).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  exact (hasDerivAt_tsum_of_isPreconnected hu2 isOpen_Ioo isPreconnected_Ioo
    (fun n t ht => A.hasDerivAt_dy1 x n (hpos t ht)) (fun n t ht => A.norm_dy2_le hy x n ht)
    hmem (Summable.of_norm_bounded hu1 (fun n => A.norm_dy1_le hy x n hmem)) hmem).deriv

/-! ### The eigenvalue equation for `W` -/

/-- **Step C6b.6b.** `y² (∂ₓ² W + ∂ᵧ² W) = -¼ W` for `y > 0`: `W` is an eigenfunction of the
hyperbolic Laplacian `Δ = -y²(∂ₓ² + ∂ᵧ²)` with eigenvalue `1/4`. -/
theorem WXY_eigen {x y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ 2 * (iteratedDeriv 2 (fun s => A.WXY s y) x +
      iteratedDeriv 2 (fun t => A.WXY x t) y) = -(1 / 4) * A.WXY x y := by
  have hr0 := (Real.exp_pos (-(2 * π * y))).le
  have hr1 := exp_lt_one_of_pos (show 0 < 2 * π * y by positivity)
  have hS1 : Summable fun n => A.dx2 y n x :=
    Summable.of_norm_bounded ((summable_pow_abs_mul_geom hr0 hr1 2).mul_left ((2 * π) ^ 2))
      (fun n => A.norm_dx2_le hy n x)
  have ha : 0 < y / 2 := by positivity
  have hs0 := (Real.exp_pos (-(π * (y / 2)))).le
  have hs1 := exp_lt_one_of_pos (show 0 < π * (y / 2) by positivity)
  have hS2 : Summable fun n => A.dy2 x n y :=
    Summable.of_norm_bounded ((summable_pow_abs_mul_geom hs0 hs1 3).mul_left
      (2 * (((2 * π) ^ 2 + 1 / (4 * (y / 2) ^ 2)) * (√(2 * y) * √(π / (2 * (y / 2)))))))
      (fun n => A.norm_dy2_le hy x n ⟨by linarith, by linarith⟩)
  rw [A.iteratedDeriv_two_WXY_x hy, A.iteratedDeriv_two_WXY_y hy, ← hS1.tsum_add hS2,
    ← tsum_mul_left, WXY, ← tsum_mul_left]
  congr 1; funext n
  have := A.termXY_eigen n (x := x) hy
  rw [A.iteratedDeriv_two_termXY_x, A.iteratedDeriv_two_termXY_y x n hy] at this
  exact this

theorem maassW_eq_WXY (z : ℍ) : A.maassW z = A.WXY z.re z.im := rfl

end ArtinRep2

end Artin1951
