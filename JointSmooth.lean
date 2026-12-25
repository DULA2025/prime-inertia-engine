/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.FrickeLaplace
import Artin1951.BesselK0Holo
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Step C6b.6b.3: `W` is `C^∞` on `ℍ` as a function of two real variables

For `δ > 0` put `P(w) = (δ + eʷ)^{1/2} K₀(c(δ + eʷ))`. It is holomorphic on the strip `|Im w| < 1`,
bounded there by `M_δ e^{-cδ}` for `c ≥ 1` (`norm_Pc_le`), so Cauchy's estimate bounds all its
derivatives at real points (`norm_iteratedDeriv_Pc_le`). The terms
`f_n(x, t) = a(|n|) P_n(t) e(nx)` on `ℝ × ℝ` then have summable bounds on all derivatives, and
`contDiff_tsum` gives a `C^∞` sum `S_δ`. Since `δ + e^{log(y-δ)} = y`,
`W(x + iy) = S_δ(x, log(y - δ))` for `y > δ`, so `W` is `C^∞` near every point of `ℍ`
(`Wc_contDiffAt`).

No `sorry`.
-/

open scoped ContDiff

namespace Artin1951

open Complex Filter Topology Metric

/-! ## Generic facts -/

/-- Iterated derivatives of the restriction to `ℝ` of a function holomorphic near `ℝ`. -/
theorem iteratedDeriv_ofReal_comp {g : ℂ → ℂ} (hg : ∀ t : ℝ, AnalyticAt ℂ g t) (j : ℕ) :
    iteratedDeriv j (fun s : ℝ => g s) = fun s : ℝ => iteratedDeriv j g s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [iteratedDeriv_succ]
    simp only [iteratedDeriv_eq_iterate]
    exact (((hg s).iterated_deriv j).differentiableAt.hasDerivAt.comp_ofReal).deriv

theorem contDiff_ofReal_comp {g : ℂ → ℂ} (hg : ∀ t : ℝ, AnalyticAt ℂ g t) :
    ContDiff ℝ ∞ (fun s : ℝ => g s) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have h1 : ContDiffAt ℝ ∞ g (ofRealCLM s) := ((hg s).contDiffAt).restrict_scalars ℝ
  exact h1.comp s ofRealCLM.contDiff.contDiffAt

theorem norm_iteratedFDeriv_comp_snd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.2) p‖ ≤ ‖iteratedDeriv i f p.2‖ := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hf p (i := i)
    (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ ≤ _
  rw [h, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc _ ≤ ‖iteratedFDeriv ℝ i f p.2‖ * ∏ _ : Fin i, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i f p.2‖ * 1 := by
        gcongr
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    _ = _ := mul_one _

theorem norm_iteratedFDeriv_comp_fst {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ ≤ ‖iteratedDeriv i f p.1‖ := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hf p (i := i)
    (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p‖ ≤ _
  rw [h, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc _ ≤ ‖iteratedFDeriv ℝ i f p.1‖ * ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i f p.1‖ * 1 := by
        gcongr
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    _ = _ := mul_one _

/-- Derivatives of `x ↦ a e^{bx}` on `ℝ`. -/
theorem iteratedDeriv_cexp_real (a b : ℂ) (j : ℕ) :
    iteratedDeriv j (fun x : ℝ => a * Complex.exp (b * x)) =
      fun x : ℝ => a * b ^ j * Complex.exp (b * x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h : HasDerivAt (fun x : ℝ => a * b ^ j * Complex.exp (b * x))
        (a * b ^ j * (Complex.exp (b * x) * (b * 1))) x := by
      have h1 : HasDerivAt (fun x : ℝ => b * (x : ℂ)) (b * 1) x :=
        ((hasDerivAt_id x).ofReal_comp).const_mul b
      exact (h1.cexp).const_mul _
    rw [h.deriv]; ring

/-! ## The holomorphic profile `P` -/

/-- `P(w) = (δ + eʷ)^{1/2} K₀(c(δ + eʷ))`. -/
noncomputable def Pc (δ c : ℝ) (w : ℂ) : ℂ :=
  ((δ : ℂ) + Complex.exp w) ^ (1 / 2 : ℂ) * K0 ((c : ℂ) * ((δ : ℂ) + Complex.exp w))

theorem cos_pos_of_abs_lt_one {θ : ℝ} (h : |θ| < 1) : 0 < Real.cos θ := by
  apply Real.cos_pos_of_mem_Ioo
  have := Real.pi_gt_three
  constructor <;> [linarith [neg_abs_le θ]; linarith [le_abs_self θ]]

theorem half_le_cos {θ : ℝ} (h : |θ| ≤ 1 / 2) : 1 / 2 ≤ Real.cos θ := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 : θ ^ 2 ≤ 1 / 4 := by
    have : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
    rw [this]; nlinarith [abs_nonneg θ]
  linarith

theorem re_delta_add_exp {δ : ℝ} (w : ℂ) :
    ((δ : ℂ) + Complex.exp w).re = δ + Real.exp w.re * Real.cos w.im := by
  simp [Complex.exp_re]

theorem differentiableAt_Pc {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {w : ℂ} (hw : |w.im| < 1) :
    DifferentiableAt ℂ (Pc δ c) w := by
  have hre : 0 < ((δ : ℂ) + Complex.exp w).re := by
    rw [re_delta_add_exp]
    have := cos_pos_of_abs_lt_one hw
    positivity
  have hre' : 0 < ((c : ℂ) * ((δ : ℂ) + Complex.exp w)).re := by
    rw [Complex.re_ofReal_mul]; positivity
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (δ : ℂ) + Complex.exp w) w := by fun_prop
  have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) (mem_slitPlane_iff.mpr (Or.inl hre))
  have h3 : DifferentiableAt ℂ (fun w : ℂ => K0 ((c : ℂ) * ((δ : ℂ) + Complex.exp w))) w :=
    (hasDerivAt_K0 hre').differentiableAt.comp
      (f := fun w : ℂ => (c : ℂ) * ((δ : ℂ) + Complex.exp w)) w (h1.const_mul _)
  exact h2.mul h3

theorem analyticAt_Pc {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (t : ℝ) : AnalyticAt ℂ (Pc δ c) t := by
  have ho : IsOpen {w : ℂ | |w.im| < 1} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have h : AnalyticOnNhd ℂ (Pc δ c) {w : ℂ | |w.im| < 1} :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      fun w hw => (differentiableAt_Pc hδ hc hw).differentiableWithinAt
  exact h _ (by simp)

/-- The constant `M_δ`. -/
noncomputable def Mδ (δ : ℝ) : ℝ := √(Real.pi / (2 * δ)) * (√δ + 1)

theorem sqrt_mul_exp_neg_half_le {u : ℝ} (hu : 0 ≤ u) : √u * Real.exp (-(u / 2)) ≤ 1 := by
  have h1 : √u ≤ Real.exp (u / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le]
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp u
    have h2 : (2 : ℕ) * (u / 2) = u := by push_cast; ring
    rw [h2]; linarith
  calc √u * Real.exp (-(u / 2)) ≤ Real.exp (u / 2) * Real.exp (-(u / 2)) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

theorem norm_Pc_le {δ c : ℝ} (hδ : 0 < δ) (hc : 1 ≤ c) {w : ℂ} (hw : |w.im| ≤ 1 / 2) :
    ‖Pc δ c w‖ ≤ Mδ δ * Real.exp (-(c * δ)) := by
  set u := Real.exp w.re
  have hu0 : 0 < u := Real.exp_pos _
  have hcos := half_le_cos hw
  have hc0 : 0 < c := by linarith
  set R := ((c : ℂ) * ((δ : ℂ) + Complex.exp w)).re with hR
  have hRe : R = c * (δ + u * Real.cos w.im) := by
    rw [hR, Complex.re_ofReal_mul, re_delta_add_exp]
  have hRlow : c * δ + c * u / 2 ≤ R := by
    rw [hRe]; nlinarith [mul_nonneg (mul_nonneg hc0.le hu0.le) (sub_nonneg.mpr hcos)]
  have hRpos : 0 < R := by nlinarith
  -- the Bessel factor
  have hK : ‖K0 ((c : ℂ) * ((δ : ℂ) + Complex.exp w))‖ ≤
      √(Real.pi / (2 * δ)) * (Real.exp (-(c * δ)) * Real.exp (-(u / 2))) := by
    refine (norm_K0_le _).trans ((K0r_le hRpos).trans ?_)
    have hs : √(Real.pi / (2 * R)) ≤ √(Real.pi / (2 * δ)) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      nlinarith
    have he : Real.exp (-R) ≤ Real.exp (-(c * δ)) * Real.exp (-(u / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    exact mul_le_mul hs he (Real.exp_pos _).le (Real.sqrt_nonneg _)
  -- the square-root factor
  have hS : ‖((δ : ℂ) + Complex.exp w) ^ (1 / 2 : ℂ)‖ ≤ √δ + √u := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h12, norm_cpow_real, ← Real.sqrt_eq_rpow]
    have hn : ‖(δ : ℂ) + Complex.exp w‖ ≤ δ + u := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, Complex.norm_exp]
    calc √‖(δ : ℂ) + Complex.exp w‖ ≤ √(δ + u) := Real.sqrt_le_sqrt hn
      _ ≤ √δ + √u := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt hδ.le, Real.sq_sqrt hu0.le, Real.sqrt_nonneg δ,
          Real.sqrt_nonneg u, mul_nonneg (Real.sqrt_nonneg δ) (Real.sqrt_nonneg u)]
  have hcomb : (√δ + √u) * Real.exp (-(u / 2)) ≤ √δ + 1 := by
    have h1 := sqrt_mul_exp_neg_half_le hu0.le
    have h2 : √δ * Real.exp (-(u / 2)) ≤ √δ := by
      have : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.sqrt_nonneg δ]
    nlinarith
  unfold Pc
  rw [norm_mul]
  calc _ ≤ (√δ + √u) * (√(Real.pi / (2 * δ)) * (Real.exp (-(c * δ)) * Real.exp (-(u / 2)))) :=
        mul_le_mul hS hK (norm_nonneg _) (by positivity)
    _ = √(Real.pi / (2 * δ)) * Real.exp (-(c * δ)) * ((√δ + √u) * Real.exp (-(u / 2))) := by ring
    _ ≤ √(Real.pi / (2 * δ)) * Real.exp (-(c * δ)) * (√δ + 1) := by gcongr
    _ = Mδ δ * Real.exp (-(c * δ)) := by unfold Mδ; ring

/-- **Cauchy's estimate for `P` at real points.** -/
theorem norm_iteratedDeriv_Pc_le {δ c : ℝ} (hδ : 0 < δ) (hc : 1 ≤ c) (t : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (fun s : ℝ => Pc δ c s) t‖ ≤
      j.factorial * (Mδ δ * Real.exp (-(c * δ))) / (1 / 2) ^ j := by
  have hc0 : 0 < c := by linarith
  rw [iteratedDeriv_ofReal_comp (analyticAt_Pc hδ hc0) j]
  have hball : ∀ w ∈ closedBall (t : ℂ) (1 / 2), |w.im| ≤ 1 / 2 := by
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have : |(w - t).im| ≤ ‖w - t‖ := Complex.abs_im_le_norm _
    simpa using this.trans hw
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    intro w hw
    exact (differentiableAt_Pc hδ hc0 (by linarith [hball w hw])).differentiableWithinAt
  · intro w hw
    exact norm_Pc_le hδ hc (hball w (sphere_subset_closedBall hw))

/-! ## The terms on `ℝ × ℝ` and their sum -/

namespace ArtinRep2

variable (A : ArtinRep2)

/-- `a'(n)`, with `a'(0) = 0`. -/
noncomputable def cf (n : ℤ) : ℂ := if n = 0 then 0 else A.LFunction n.natAbs

/-- `c_n = 2π max(|n|, 1)`. -/
noncomputable def cn (n : ℤ) : ℝ := 2 * Real.pi * max |(n : ℝ)| 1

theorem one_le_cn (n : ℤ) : 1 ≤ cn n := by
  unfold cn
  have := Real.pi_gt_three
  nlinarith [le_max_right |(n : ℝ)| 1]

theorem cn_ge (n : ℤ) : 2 * Real.pi * |(n : ℝ)| ≤ cn n := by
  unfold cn
  have := Real.pi_pos
  gcongr; exact le_max_left _ _

theorem cn_of_ne {n : ℤ} (hn : n ≠ 0) : cn n = 2 * Real.pi * |(n : ℝ)| := by
  unfold cn
  have : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  rw [max_eq_left this]

theorem norm_cf_le (n : ℤ) : ‖A.cf n‖ ≤ 2 * (1 + |(n : ℝ)|) := by
  unfold cf
  split_ifs
  · simp; positivity
  · exact A.norm_coeff_le n

/-- `x ↦ a'(n) e^{2πinx}`. -/
noncomputable def ex (n : ℤ) (x : ℝ) : ℂ :=
  A.cf n * Complex.exp ((2 * Real.pi * Complex.I * n) * x)

theorem contDiff_ex (n : ℤ) : ContDiff ℝ ∞ (A.ex n) := by
  unfold ex
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  exact contDiff_const.mul ((contDiff_const.mul h).cexp)

theorem norm_iteratedDeriv_ex (n : ℤ) (m : ℕ) (x : ℝ) :
    ‖iteratedDeriv m (A.ex n) x‖ ≤ 2 * (1 + |(n : ℝ)|) * (2 * Real.pi * (1 + |(n : ℝ)|)) ^ m := by
  have h := congrFun (iteratedDeriv_cexp_real (A.cf n) (2 * Real.pi * Complex.I * n) m) x
  change iteratedDeriv m (A.ex n) x = _ at h
  rw [h, norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  have hre : ((2 * Real.pi * Complex.I * n) * (x : ℂ)).re = 0 := by simp
  have hb : ‖2 * (Real.pi : ℂ) * Complex.I * n‖ = 2 * Real.pi * |(n : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hre, Real.exp_zero, mul_one, hb]
  have h1 : 2 * Real.pi * |(n : ℝ)| ≤ 2 * Real.pi * (1 + |(n : ℝ)|) := by
    have := Real.pi_pos; nlinarith
  exact mul_le_mul (A.norm_cf_le n) (pow_le_pow_left₀ (by positivity) h1 m) (by positivity)
    (by positivity)

/-- The terms `f_n(x, t) = P_n(t) e_n(x)`. -/
noncomputable def fT (δ : ℝ) (n : ℤ) (p : ℝ × ℝ) : ℂ := Pc δ (cn n) p.2 * A.ex n p.1

theorem contDiff_Pn {δ : ℝ} (hδ : 0 < δ) (n : ℤ) : ContDiff ℝ ∞ (fun s : ℝ => Pc δ (cn n) s) :=
  contDiff_ofReal_comp (analyticAt_Pc hδ (by linarith [one_le_cn n]))

theorem contDiff_fT {δ : ℝ} (hδ : 0 < δ) (n : ℤ) : ContDiff ℝ ∞ (A.fT δ n) :=
  ((contDiff_Pn hδ n).comp contDiff_snd).mul ((A.contDiff_ex n).comp contDiff_fst)

/-- The summable majorant of the `k`-th derivatives. -/
noncomputable def vB (δ : ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  2 ^ k * (k.factorial * (Mδ δ * Real.exp (-(2 * Real.pi * δ)) ^ n.natAbs) * 2 ^ k *
    (2 * (1 + |(n : ℝ)|) * (2 * Real.pi * (1 + |(n : ℝ)|)) ^ k))

theorem Mδ_nonneg (δ : ℝ) : 0 ≤ Mδ δ := by unfold Mδ; positivity

theorem summable_vB {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : Summable (vB δ k) := by
  have hr0 : 0 ≤ Real.exp (-(2 * Real.pi * δ)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * Real.pi * δ)) < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_lt_exp.mpr; have := Real.pi_pos; nlinarith
  have hs := (summable_pow_abs_mul_geom hr0 hr1 (k + 1)).mul_left
    (2 ^ k * (k.factorial * Mδ δ) * 2 ^ k * 2 * (2 * Real.pi) ^ k)
  convert hs using 1
  funext n
  unfold vB
  simp only [mul_pow, pow_succ]
  ring

theorem norm_iteratedFDeriv_fT_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (n : ℤ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (A.fT δ n) p‖ ≤ vB δ k n := by
  set r := Real.exp (-(2 * Real.pi * δ)) with hr
  have hexp : Real.exp (-(cn n * δ)) ≤ r ^ n.natAbs := by
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 := cn_ge n
    have h2 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]; nlinarith
  have hP : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => Pc δ (cn n) q.2) p‖ ≤
      i.factorial * (Mδ δ * r ^ n.natAbs) * 2 ^ i := by
    intro i
    refine (norm_iteratedFDeriv_comp_snd (contDiff_Pn hδ n) p i).trans
      ((norm_iteratedDeriv_Pc_le hδ (one_le_cn n) p.2 i).trans ?_)
    rw [one_div, inv_pow, div_inv_eq_mul]
    gcongr
    exact Mδ_nonneg δ
  have hE : ∀ m : ℕ, ‖iteratedFDeriv ℝ m (fun q : ℝ × ℝ => A.ex n q.1) p‖ ≤
      2 * (1 + |(n : ℝ)|) * (2 * Real.pi * (1 + |(n : ℝ)|)) ^ m := fun m =>
    (norm_iteratedFDeriv_comp_fst (A.contDiff_ex n) p m).trans (A.norm_iteratedDeriv_ex n m p.1)
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
    ((contDiff_Pn hδ n).comp contDiff_snd) ((A.contDiff_ex n).comp contDiff_fst) p
    (n := k) (by exact_mod_cast le_top)
  have hX : 1 ≤ 2 * Real.pi * (1 + |(n : ℝ)|) := by
    have := Real.pi_gt_three; nlinarith [abs_nonneg (n : ℝ)]
  set B := k.factorial * (Mδ δ * r ^ n.natAbs) * 2 ^ k *
    (2 * (1 + |(n : ℝ)|) * (2 * Real.pi * (1 + |(n : ℝ)|)) ^ k) with hB
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => Pc δ (cn n) q.2) p‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun q : ℝ × ℝ => A.ex n q.1) p‖ ≤ (k.choose i : ℝ) * B := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    gcongr
    calc _ ≤ (i.factorial * (Mδ δ * r ^ n.natAbs) * 2 ^ i) *
          (2 * (1 + |(n : ℝ)|) * (2 * Real.pi * (1 + |(n : ℝ)|)) ^ (k - i)) :=
          mul_le_mul (hP i) (hE (k - i)) (norm_nonneg _) (by
            have := Mδ_nonneg δ; positivity)
      _ ≤ B := by
          rw [hB]
          have hMr : 0 ≤ Mδ δ * r ^ n.natAbs := by have := Mδ_nonneg δ; positivity
          have h1 : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hik
          have h2 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hik
          have h3 : (2 * Real.pi * (1 + |(n : ℝ)|)) ^ (k - i) ≤
              (2 * Real.pi * (1 + |(n : ℝ)|)) ^ k := pow_le_pow_right₀ hX (Nat.sub_le k i)
          gcongr
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B = 2 ^ k * B := by
    rw [← Finset.sum_mul]
    congr 1
    have := Nat.sum_range_choose k
    exact_mod_cast this
  calc ‖iteratedFDeriv ℝ k (A.fT δ n) p‖ ≤ _ := hmul
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B := Finset.sum_le_sum hterm
    _ = vB δ k n := by rw [hsum, hB]; rfl

/-- The sum `S_δ(x, t) = Σ f_n(x, t)`. -/
noncomputable def Sδ (δ : ℝ) (p : ℝ × ℝ) : ℂ := ∑' n : ℤ, A.fT δ n p

/-- **`S_δ` is `C^∞` on `ℝ × ℝ`.** -/
theorem contDiff_Sδ {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (A.Sδ δ) :=
  contDiff_tsum (fun n => A.contDiff_fT hδ n) (fun k _ => summable_vB hδ k)
    (fun k n p _ => A.norm_iteratedFDeriv_fT_le hδ k n p)

theorem termXY_eq_fT {δ y : ℝ} (hδ : 0 < δ) (hδy : δ < y) (n : ℤ) (x : ℝ) :
    A.termXY n x y = A.fT δ n (x, Real.log (y - δ)) := by
  have hy : 0 < y := by linarith
  have key : (δ : ℂ) + Complex.exp ((Real.log (y - δ) : ℝ) : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]; push_cast; ring
  unfold fT Pc ex cf
  simp only
  rw [key]
  by_cases hn : n = 0
  · simp [termXY, hn]
  · rw [if_neg hn, cn_of_ne hn, termXY, if_neg hn]
    have hsq : (y : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt y : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]; push_cast; ring_nf
    have hK : K0 (((2 * Real.pi * |(n : ℝ)| : ℝ) : ℂ) * (y : ℂ)) =
        ((K0r (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ) := by
      rw [← Residual.K0_ofReal]; push_cast; ring_nf
    rw [hsq, hK]
    unfold eAdd
    have he : 2 * (Real.pi : ℂ) * Complex.I * ((n * x : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * n * x := by push_cast; ring
    rw [he]
    ring

/-- `W(x + iy) = S_δ(x, log(y - δ))` for `y > δ`. -/
theorem Wc_eq_Sδ {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ < z.im) :
    A.Wc z = A.Sδ δ (z.re, Real.log (z.im - δ)) := by
  unfold Wc WXY Sδ
  congr 1
  funext n
  exact A.termXY_eq_fT hδ hz n z.re

/-- **C6b.6b.3: `W` is `C^∞` near every point of `ℍ`.** -/
theorem Wc_contDiffAt {w : ℂ} (hw : 0 < w.im) : ContDiffAt ℝ ∞ A.Wc w := by
  set δ := w.im / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hlt : δ < w.im := by linarith
  have hin : ContDiffAt ℝ ∞ (fun z : ℂ => (z.re, Real.log (z.im - δ))) w := by
    apply ContDiffAt.prodMk Complex.reCLM.contDiff.contDiffAt
    have hne : w.im - δ ≠ 0 := by linarith
    exact (Real.contDiffAt_log.mpr hne).comp w
      ((Complex.imCLM.contDiff.contDiffAt).sub contDiffAt_const)
  have hcomp := (A.contDiff_Sδ hδ).contDiffAt.comp w hin
  apply hcomp.congr_of_eventuallyEq
  have hev : ∀ᶠ z in 𝓝 w, δ < z.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hlt)
  filter_upwards [hev] with z hz
  exact A.Wc_eq_Sδ hδ hz

/-- **C6b.6 with smoothness discharged.** The Fricke relation on all of `ℍ` from the
functional-equation data and the uniqueness statement `EvenEigenVanishesC` alone. -/
theorem fricke_everywhere_of_uniq {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : MeasureTheory.Integrable fun t : ℝ => Λ ((2 : ℝ) + t * Complex.I))
    (hi' : MeasureTheory.Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * Complex.I))
    (hdec : DecaysInStrip Λ (-1) 2) (huniq : EvenEigenVanishesC) (z : UpperHalfPlane) :
    A.maassW z = ε * (starRingEnd ℂ) (A.maassW (fricke 1951 (by norm_num) z)) :=
  A.fricke_everywhere_of ε hΛ hΛc hΛ'c hFE hi hi' hdec (fun _ hw => A.Wc_contDiffAt hw) huniq z

end ArtinRep2

end Artin1951
