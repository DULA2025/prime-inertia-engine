/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.HeckeMellin
import Artin1951.BesselK0Holo
import Artin1951.ResidualCert3
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Hecke's identity on the imaginary axis for complex `s` (step C6b.3)

For every complex `s` with `Re s > 3/2`,

`∫₀^∞ y^{s - 3/2} W(iy) dy = ½ π^{-s} Γ(s/2)² L(ρ, s)` (`mellin_Waxis_complex`).

Route: both sides are holomorphic on `Re s > 3/2` and agree on the real half-line
(`mellin_maassW_axis`), so they agree by the identity theorem. Holomorphy of the left side is
Mathlib's `mellin_differentiableAt_of_isBigO_rpow_exp`, from the bounds
`|W(iy)| ≤ 2/(e^{2πy} − 1)`: `O(e^{-2πy})` as `y → ∞` and `O(1/y)` as `y → 0`.
Along the way: `K₀` is continuous on `(0, ∞)` and `W(iy)` is continuous in `y > 0`. No `sorry`.
-/

namespace Artin1951

open Real MeasureTheory Set Filter Topology Asymptotics UpperHalfPlane

/-! ## Continuity of `K₀` -/

theorem K0r_eq_re (x : ℝ) : K0r x = (K0 (x : ℂ)).re := by
  rw [Residual.K0_ofReal, Complex.ofReal_re]

theorem continuousOn_K0r : ContinuousOn K0r (Ioi 0) := by
  have h : ContinuousOn (fun x : ℝ => (K0 (x : ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      (differentiableOn_K0.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x hx => by simpa using hx))
  exact h.congr (fun x _ => K0r_eq_re x)

/-! ## Geometric bounds -/

/-- `∑_{n ≠ 0} r^{|n|} = 2r/(1 − r)`. -/
theorem hasSum_bnd {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if n = 0 then (0 : ℝ) else r ^ n.natAbs) (2 * (r / (1 - r))) := by
  have hg : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one h0 h1
  have hg1 : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    have := hg.mul_left r
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using this
  have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => if n = 0 then (0 : ℝ) else r ^ n.natAbs)
    (m := r / (1 - r)) (m' := r / (1 - r)) ?_ ?_
  · convert this using 1; ring
  · refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, if_true, sub_zero]
    refine hg1.congr_fun fun n => ?_
    rw [if_neg (by omega)]
    congr 1
  · refine hg1.congr_fun fun n => ?_
    have : (-((n : ℤ) + 1)) ≠ 0 := by omega
    simp only [this, if_false, Int.natAbs_neg]
    norm_cast

theorem two_r_div_le {c : ℝ} (hc : 0 < c) :
    2 * (Real.exp (-c) / (1 - Real.exp (-c))) = 2 / (Real.exp c - 1) := by
  have he : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  rw [Real.exp_neg]
  field_simp

namespace ArtinRep2

variable (A : ArtinRep2)

/-- The point `iy` of `ℍ`. -/
noncomputable def ipt (y : ℝ) (hy : 0 < y) : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩

theorem ipt_re (y : ℝ) (hy : 0 < y) : (ipt y hy).re = 0 := by simp [ipt, UpperHalfPlane.re]
theorem ipt_im (y : ℝ) (hy : 0 < y) : (ipt y hy).im = y := by simp [ipt, UpperHalfPlane.im]

theorem norm_axisTerm_le {y : ℝ} (hy : 0 < y) (n : ℤ) :
    ‖A.axisTerm y n‖ ≤ if n = 0 then 0 else Real.exp (-(2 * π * y)) ^ n.natAbs := by
  by_cases hn : n = 0
  · simp [axisTerm, hn]
  have h := A.norm_maassTerm_le (ipt y hy) n
  rw [A.maassTerm_eq_axisTerm _ (ipt_re y hy), ipt_im] at h
  rw [if_neg hn, ← Real.exp_nat_mul]
  convert h using 2
  rw [Nat.cast_natAbs, Int.cast_abs]; ring

theorem summable_axisTerm {y : ℝ} (hy : 0 < y) : Summable fun n : ℤ => ‖A.axisTerm y n‖ :=
  (hasSum_bnd (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith))).summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (A.norm_axisTerm_le hy)

/-- `|W(iy)| ≤ 2/(e^{2πy} − 1)`. -/
theorem norm_Waxis_le {y : ℝ} (hy : 0 < y) : ‖A.Waxis y‖ ≤ 2 / (Real.exp (2 * π * y) - 1) := by
  have hr1 : Real.exp (-(2 * π * y)) < 1 := Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hb := hasSum_bnd (Real.exp_pos (-(2 * π * y))).le hr1
  rw [← two_r_div_le (by have := Real.pi_pos; positivity), ← hb.tsum_eq]
  exact (norm_tsum_le_tsum_norm (A.summable_axisTerm hy)).trans
    ((A.summable_axisTerm hy).tsum_le_tsum (A.norm_axisTerm_le hy) hb.summable)

theorem continuousOn_axisTerm (n : ℤ) : ContinuousOn (fun y => A.axisTerm y n) (Ioi 0) := by
  by_cases hn : n = 0
  · simp only [axisTerm, hn, if_true]; exact continuousOn_const
  simp only [axisTerm, if_neg hn]
  have hm : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
  refine (Real.continuous_sqrt.continuousOn).mul ?_
  refine continuousOn_K0r.comp (by fun_prop) (fun y hy => ?_)
  have hy : (0 : ℝ) < y := hy
  show 0 < 2 * π * |(n : ℝ)| * y
  positivity

theorem continuousOn_Waxis : ContinuousOn A.Waxis (Ioi 0) := by
  intro x hx
  have hx : (0 : ℝ) < x := hx
  have hr1 : Real.exp (-(2 * π * (x / 2))) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hon : ContinuousOn A.Waxis (Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => (A.continuousOn_axisTerm n).mono
      (fun y hy => lt_trans (by linarith : (0 : ℝ) < x / 2) hy)) (hasSum_bnd (Real.exp_pos _).le hr1).summable ?_
    intro n y hy
    have hy : x / 2 < y := hy
    refine (A.norm_axisTerm_le (by linarith) n).trans ?_
    split_ifs
    · exact le_rfl
    · exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (by have := Real.pi_pos; nlinarith)) _
  exact (hon.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

/-! ## The function whose Mellin transform is the completed `L`-function -/

/-- `f(y) = y^{-1/2} W(iy)`: `mellin f s = ∫₀^∞ y^{s-3/2} W(iy) dy`. -/
noncomputable def fAx (y : ℝ) : ℂ := ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * A.Waxis y

theorem continuousOn_fAx : ContinuousOn A.fAx (Ioi 0) := by
  refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul A.continuousOn_Waxis
  exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))

theorem norm_fAx {y : ℝ} (hy : 0 < y) : ‖A.fAx y‖ = y ^ (-(1 / 2) : ℝ) * ‖A.Waxis y‖ := by
  rw [fAx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]

theorem fAx_isBigO_top : A.fAx =O[atTop] fun y => Real.exp (-(2 * π) * y) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hE : 2 ≤ Real.exp (2 * π * y) := by
    have := Real.add_one_le_exp (2 * π * y); have := Real.pi_gt_three; nlinarith
  rw [A.norm_fAx hy0, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : y ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  have h2 := A.norm_Waxis_le hy0
  have h3 : 2 / (Real.exp (2 * π * y) - 1) ≤ 4 * Real.exp (-(2 * π) * y) := by
    rw [show -(2 * π) * y = -(2 * π * y) by ring, Real.exp_neg, div_le_iff₀ (by linarith)]
    field_simp
    nlinarith
  calc y ^ (-(1 / 2) : ℝ) * ‖A.Waxis y‖ ≤ 1 * (2 / (Real.exp (2 * π * y) - 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ ≤ 4 * Real.exp (-(2 * π) * y) := by rw [one_mul]; exact h3

theorem fAx_isBigO_bot : A.fAx =O[𝓝[>] 0] fun y : ℝ => y ^ (-(3 / 2 : ℝ)) := by
  refine IsBigO.of_bound (1 / π) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : (0 : ℝ) < y := hy
  rw [A.norm_fAx hy0, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have h2 := A.norm_Waxis_le hy0
  have hE : 2 * π * y ≤ Real.exp (2 * π * y) - 1 := by
    have := Real.add_one_le_exp (2 * π * y); linarith
  have hpos : 0 < 2 * π * y := by positivity
  have h3 : 2 / (Real.exp (2 * π * y) - 1) ≤ 1 / π * y⁻¹ := by
    rw [div_le_iff₀ (by linarith)]
    calc (2 : ℝ) = 1 / π * y⁻¹ * (2 * π * y) := by field_simp
      _ ≤ 1 / π * y⁻¹ * (Real.exp (2 * π * y) - 1) := by gcongr
  have h4 : y ^ (-(1 / 2) : ℝ) * y⁻¹ = y ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy0]; norm_num
  calc y ^ (-(1 / 2) : ℝ) * ‖A.Waxis y‖ ≤ y ^ (-(1 / 2) : ℝ) * (1 / π * y⁻¹) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.rpow_nonneg hy0.le _)
    _ = 1 / π * y ^ (-(3 / 2) : ℝ) := by rw [← h4]; ring

theorem differentiableAt_mellin_fAx {s : ℂ} (hs : 3 / 2 < s.re) :
    DifferentiableAt ℂ (mellin A.fAx) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp (a := 2 * π) (b := 3 / 2) (by positivity)
    (A.continuousOn_fAx.locallyIntegrableOn measurableSet_Ioi) A.fAx_isBigO_top A.fAx_isBigO_bot hs

/-- The completed `L`-function `½ π^{-s} Γ(s/2)² L(ρ, s)`. -/
noncomputable def compL (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((π : ℂ) ^ (-s) * Complex.Gamma (s / 2) ^ 2) *
    _root_.LSeries (fun m => A.LFunction m) s

theorem abscissa_le : LSeries.abscissaOfAbsConv (fun m => A.LFunction m) ≤ ((1 / 2 + 1 : ℝ) : EReal) := by
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨2, fun n _ => ?_⟩
  have := A.norm_LFunction_le_two_sqrt n
  rwa [Real.sqrt_eq_rpow] at this

theorem differentiableAt_compL {s : ℂ} (hs : 3 / 2 < s.re) : DifferentiableAt ℂ A.compL s := by
  have hL : DifferentiableAt ℂ (_root_.LSeries (fun m => A.LFunction m)) s := by
    refine (LSeries_hasDerivAt (A.abscissa_le.trans_lt ?_)).differentiableAt
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
    refine (Complex.differentiableAt_Gamma _ (fun m h => ?_)).comp s
      (differentiableAt_id.div_const 2)
    have := congrArg Complex.re h
    simp only [id, Complex.div_re, Complex.neg_re, Complex.natCast_re] at this
    norm_num at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hP : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  unfold compL
  exact ((differentiableAt_const _).mul (hP.mul (hG.pow 2))).mul hL

theorem mellin_fAx_ofReal {s : ℝ} (hs : 3 / 2 < s) :
    mellin A.fAx s = ∫ y in Ioi 0, ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.Waxis y := by
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy : (0 : ℝ) < y := hy
  rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hy.le,
    fAx, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hy]
  congr 3; ring

theorem compL_ofReal (s : ℝ) :
    A.compL s = (((1 / 2) * (π ^ (-s) * Real.Gamma (s / 2) ^ 2) : ℝ) : ℂ) *
      _root_.LSeries (fun m => A.LFunction m) s := by
  unfold compL
  rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow Real.pi_pos.le,
    show (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast; ring

/-- `mellin f = ½ π^{-s} Γ(s/2)² L(ρ, s)` on `Re s > 3/2`, by the identity theorem. -/
theorem mellin_fAx_eq {s : ℂ} (hs : 3 / 2 < s.re) : mellin A.fAx s = A.compL s := by
  set U : Set ℂ := {z : ℂ | 3 / 2 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ (mellin A.fAx) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (A.differentiableAt_mellin_fAx hz).differentiableWithinAt) hUo
  have hG : AnalyticOnNhd ℂ A.compL U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (A.differentiableAt_compL hz).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 3 / 2 < x → mellin A.fAx x = A.compL x := by
    intro x hx
    rw [A.mellin_fAx_ofReal hx, A.mellin_maassW_axis hx, A.compL_ofReal]
  have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Complex.continuous_ofReal.tendsto (2 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {2}ᶜ))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff] at hx ⊢
      exact_mod_cast hx
  have hE : ∀ᶠ x : ℝ in 𝓝[≠] (2 : ℝ), mellin A.fAx (x : ℂ) = A.compL (x : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2))] with x hx
    exact hreal x hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), mellin A.fAx z = A.compL z :=
    hT.frequently hE.frequently
  exact hF.eqOn_of_preconnected_of_frequently_eq hG (convex_halfSpace_re_gt _).isPreconnected
    (by simp [hU]; norm_num) hfreq hs

/-- **Step C6b.3.** For complex `s` with `Re s > 3/2`,
`∫₀^∞ y^{s - 3/2} W(iy) dy = ½ π^{-s} Γ(s/2)² L(ρ, s)`. -/
theorem mellin_Waxis_complex {s : ℂ} (hs : 3 / 2 < s.re) :
    ∫ y : ℝ in Ioi 0, (y : ℂ) ^ (s - 3 / 2) * A.Waxis y =
      (1 / 2 : ℂ) * ((π : ℂ) ^ (-s) * Complex.Gamma (s / 2) ^ 2) *
        _root_.LSeries (fun m => A.LFunction m) s := by
  rw [← compL, ← A.mellin_fAx_eq hs]
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy : (0 : ℝ) < y := hy
  rw [fAx, smul_eq_mul, ← mul_assoc, Complex.ofReal_cpow hy.le, ← Complex.cpow_add _ _
    (by exact_mod_cast hy.ne')]
  congr 2; push_cast; ring

end ArtinRep2

end Artin1951
