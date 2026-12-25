/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.EigenUnique

/-!
# Step C6b.6d, specific part, and the Fricke relation on all of `ℍ`

`x ↦ F(x + iy)` is real analytic for `F(z) = W(z) - ε·conj W(-1/(1951 z))`:

* `whT n u v = v^{1/2} K₀(c_n v) a'(n) e^{2πinu}` is holomorphic in `(u, v)` for `Re v > 0`, and
  `W(x + iy) = Σ whT n x y` (`Wc_eq_tsum_whT`).
* `differentiableOn_tsum_whT`: for holomorphic `U, V` on an open set with `Re V ≥ a`,
  `|Im U| ≤ a - η`, `|V| ≤ M`, the series `Σ whT n (U ξ) (V ξ)` is holomorphic.
* `W(x + iy)`: `U ξ = ξ`, `V ξ = y` on `|Im ξ| < y/2`.
* `W(-1/(1951(x + iy)))`: `U = (Φ₁ + Φ₂)/2`, `V = (Φ₁ - Φ₂)/(2i)` with
  `Φ₁(ξ) = -1/(1951(ξ + iy))`, `Φ₂(ξ) = -1/(1951(ξ - iy))`, on a small open set around each real
  point. On `ℝ`, `Φ₂ = conj Φ₁`, so `U, V` are the real and imaginary parts of `Φ₁`.

With `even_eigen_vanishes` this proves the Fricke relation on all of `ℍ` from the
functional-equation data alone (`fricke_everywhere`). No `sorry`.
-/

open scoped ContDiff

namespace Artin1951

open Complex Filter Topology Metric Set

/-- Restriction to `ℝ` of a function holomorphic on an open set. -/
theorem analyticAt_real_of_differentiableOn {F : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℂ F Ω) {x₀ : ℝ} (hx : (x₀ : ℂ) ∈ Ω) :
    AnalyticAt ℝ (fun s : ℝ => F s) x₀ := by
  have h : AnalyticAt ℝ F (ofRealCLM x₀) :=
    ((analyticOnNhd_iff_differentiableOn hΩ).mpr hF _ hx).restrictScalars
  exact h.comp (ofRealCLM.analyticAt x₀)

namespace ArtinRep2

variable (A : ArtinRep2)

/-- The holomorphic term `v^{1/2} K₀(c_n v) a'(n) e^{2πinu}`. -/
noncomputable def whT (n : ℤ) (u v : ℂ) : ℂ :=
  v ^ (1 / 2 : ℂ) * K0 ((cn n : ℂ) * v) *
    (A.cf n * Complex.exp ((2 * Real.pi * Complex.I * n) * u))

theorem termXY_eq_whT {x y : ℝ} (hy : 0 < y) (n : ℤ) : A.termXY n x y = A.whT n x y := by
  have h := A.termXY_eq_fT (δ := y / 2) (y := y) (by positivity) (by linarith) n x
  have key : ((y / 2 : ℝ) : ℂ) + Complex.exp ((Real.log (y - y / 2) : ℝ) : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]; push_cast; ring
  rw [h]
  unfold fT Pc ex whT
  simp only
  rw [key]

theorem Wc_eq_tsum_whT {z : ℂ} (hz : 0 < z.im) : A.Wc z = ∑' n : ℤ, A.whT n z.re z.im := by
  unfold Wc WXY
  congr 1
  funext n
  exact A.termXY_eq_whT hz n

theorem norm_whT_le (n : ℤ) {u v : ℂ} {a η M : ℝ} (ha : 0 < a) (hv : a ≤ v.re)
    (hu : |u.im| ≤ a - η) (hM : ‖v‖ ≤ M) :
    ‖A.whT n u v‖ ≤ √M * √(Real.pi / (2 * a)) * 2 *
      ((1 + |(n : ℝ)|) ^ 1 * Real.exp (-(2 * Real.pi * η)) ^ n.natAbs) := by
  by_cases hn : n = 0
  · subst hn
    simp only [whT, cf, if_true, zero_mul, mul_zero, norm_zero]
    positivity
  have hc := cn_of_ne hn
  have hc1 := one_le_cn n
  have hv0 : 0 < v.re := by linarith
  set c := cn n
  have hS : ‖v ^ (1 / 2 : ℂ)‖ ≤ √M := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h12, norm_cpow_real, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hM
  have hRe : ((c : ℂ) * v).re = c * v.re := Complex.re_ofReal_mul _ _
  have hK : ‖K0 ((c : ℂ) * v)‖ ≤ √(Real.pi / (2 * a)) * Real.exp (-(c * a)) := by
    have hpos : 0 < ((c : ℂ) * v).re := by rw [hRe]; positivity
    refine (norm_K0_le _).trans ((K0r_le hpos).trans ?_)
    rw [hRe]
    have hca : a ≤ c * v.re := by nlinarith
    apply mul_le_mul _ _ (Real.exp_pos _).le (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      linarith
    · apply Real.exp_le_exp.mpr; nlinarith
  have hE : ‖Complex.exp ((2 * Real.pi * Complex.I * n) * u)‖ ≤
      Real.exp (2 * Real.pi * |(n : ℝ)| * (a - η)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((2 * Real.pi * Complex.I * n) * u).re = -(2 * Real.pi * n * u.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have h1 : -(2 * Real.pi * n * u.im) ≤ 2 * Real.pi * |(n : ℝ)| * |u.im| := by
      have : |(n : ℝ) * u.im| = |(n : ℝ)| * |u.im| := abs_mul _ _
      have h2 := neg_abs_le ((n : ℝ) * u.im)
      have := Real.pi_pos
      nlinarith
    have h3 : 2 * Real.pi * |(n : ℝ)| * |u.im| ≤ 2 * Real.pi * |(n : ℝ)| * (a - η) := by
      have := Real.pi_pos
      have := abs_nonneg (n : ℝ)
      gcongr
    linarith
  have hcf := A.norm_cf_le n
  have hexp : Real.exp (-(c * a)) * Real.exp (2 * Real.pi * |(n : ℝ)| * (a - η)) =
      Real.exp (-(2 * Real.pi * η)) ^ n.natAbs := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, hc]
    congr 1
    have h2 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]; ring
  unfold whT
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖v ^ (1 / 2 : ℂ)‖ * ‖K0 ((c : ℂ) * v)‖ *
        (‖A.cf n‖ * ‖Complex.exp ((2 * Real.pi * Complex.I * n) * u)‖)
      ≤ √M * (√(Real.pi / (2 * a)) * Real.exp (-(c * a))) *
        (2 * (1 + |(n : ℝ)|) * Real.exp (2 * Real.pi * |(n : ℝ)| * (a - η))) := by
        gcongr
    _ = √M * √(Real.pi / (2 * a)) * 2 * ((1 + |(n : ℝ)|) *
        (Real.exp (-(c * a)) * Real.exp (2 * Real.pi * |(n : ℝ)| * (a - η)))) := by ring
    _ = _ := by rw [hexp, pow_one]

/-- **Holomorphy of the series along holomorphic `U, V`.** -/
theorem differentiableOn_tsum_whT {Ω : Set ℂ} (hΩ : IsOpen Ω) {U V : ℂ → ℂ}
    (hU : DifferentiableOn ℂ U Ω) (hV : DifferentiableOn ℂ V Ω) {a η M : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hv : ∀ ξ ∈ Ω, a ≤ (V ξ).re) (hu : ∀ ξ ∈ Ω, |(U ξ).im| ≤ a - η)
    (hM : ∀ ξ ∈ Ω, ‖V ξ‖ ≤ M) :
    DifferentiableOn ℂ (fun ξ => ∑' n : ℤ, A.whT n (U ξ) (V ξ)) Ω := by
  have hr0 : 0 ≤ Real.exp (-(2 * Real.pi * η)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * Real.pi * η)) < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_lt_exp.mpr; have := Real.pi_pos; nlinarith
  refine differentiableOn_tsum_of_summable_norm
    ((summable_pow_abs_mul_geom hr0 hr1 1).mul_left (√M * √(Real.pi / (2 * a)) * 2)) ?_ hΩ
    (fun n ξ hξ => A.norm_whT_le n ha (hv ξ hξ) (hu ξ hξ) (hM ξ hξ))
  intro n ξ hξ
  have hnhd := hΩ.mem_nhds hξ
  have hVd := (hV.differentiableAt hnhd)
  have hUd := (hU.differentiableAt hnhd)
  have hre : 0 < (V ξ).re := by linarith [hv ξ hξ]
  have hc : 0 < cn n := by linarith [one_le_cn n]
  have h1 : DifferentiableAt ℂ (fun ξ => V ξ ^ (1 / 2 : ℂ)) ξ :=
    hVd.cpow_const (mem_slitPlane_iff.mpr (Or.inl hre))
  have hre' : 0 < ((cn n : ℂ) * V ξ).re := by rw [Complex.re_ofReal_mul]; positivity
  have h2 : DifferentiableAt ℂ (fun ξ => K0 ((cn n : ℂ) * V ξ)) ξ :=
    (hasDerivAt_K0 hre').differentiableAt.comp (f := fun ξ => (cn n : ℂ) * V ξ) ξ
      (hVd.const_mul _)
  have h3 : DifferentiableAt ℂ
      (fun ξ => A.cf n * Complex.exp ((2 * Real.pi * Complex.I * n) * U ξ)) ξ :=
    ((hUd.const_mul _).cexp).const_mul _
  exact ((h1.mul h2).mul h3).differentiableWithinAt

/-- `x ↦ W(x + iy)` is real analytic. -/
theorem analyticAt_Wc_line {y : ℝ} (hy : 0 < y) (x₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => A.Wc ((s : ℂ) + (y : ℂ) * I)) x₀ := by
  set Ω : Set ℂ := {ξ | |ξ.im| < y / 2}
  have hΩ : IsOpen Ω := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hD := A.differentiableOn_tsum_whT hΩ (U := fun ξ => ξ) (V := fun _ => (y : ℂ))
    differentiableOn_id (differentiableOn_const _) (a := y) (η := y / 2) (M := y) hy
    (by positivity) (fun _ _ => by simp) (fun ξ hξ => by simp only [Ω, mem_setOf_eq] at hξ; linarith)
    (fun _ _ => by simp [abs_of_pos hy])
  have h := analyticAt_real_of_differentiableOn hΩ hD (x₀ := x₀) (by simp [Ω]; positivity)
  convert h using 1
  funext s
  rw [A.Wc_eq_tsum_whT (by simp [hy])]
  simp

/-- `x ↦ W(-1/(1951(x + iy)))` is real analytic. -/
theorem analyticAt_Wc_fricke_line {y : ℝ} (hy : 0 < y) (x₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => A.Wc (-1 / (((1951 : ℝ) : ℂ) * ((s : ℂ) + (y : ℂ) * I)))) x₀ := by
  set N : ℂ := ((1951 : ℝ) : ℂ)
  have hN : N ≠ 0 := by norm_num [N]
  set Φ₁ : ℂ → ℂ := fun ξ => -1 / (N * (ξ + (y : ℂ) * I))
  set Φ₂ : ℂ → ℂ := fun ξ => -1 / (N * (ξ - (y : ℂ) * I))
  set U : ℂ → ℂ := fun ξ => (Φ₁ ξ + Φ₂ ξ) / 2
  set V : ℂ → ℂ := fun ξ => (Φ₁ ξ - Φ₂ ξ) / (2 * I)
  set S : Set ℂ := {ξ | |ξ.im| < y}
  have hS : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hne1 : ∀ ξ ∈ S, ξ + (y : ℂ) * I ≠ 0 := by
    intro ξ hξ h
    have := congrArg Complex.im h
    simp only [S, mem_setOf_eq] at hξ
    simp at this
    rw [abs_lt] at hξ; linarith
  have hne2 : ∀ ξ ∈ S, ξ - (y : ℂ) * I ≠ 0 := by
    intro ξ hξ h
    have := congrArg Complex.im h
    simp only [S, mem_setOf_eq] at hξ
    simp at this
    rw [abs_lt] at hξ; linarith
  have hΦ₁ : DifferentiableOn ℂ Φ₁ S := by
    intro ξ hξ
    have : DifferentiableAt ℂ (fun ξ : ℂ => -1 / (N * (ξ + (y : ℂ) * I))) ξ := by
      exact DifferentiableAt.div (c := fun _ : ℂ => (-1 : ℂ))
        (d := fun ξ : ℂ => N * (ξ + (y : ℂ) * I)) (differentiableAt_const _) (by fun_prop)
        (mul_ne_zero hN (hne1 ξ hξ))
    exact this.differentiableWithinAt
  have hΦ₂ : DifferentiableOn ℂ Φ₂ S := by
    intro ξ hξ
    have : DifferentiableAt ℂ (fun ξ : ℂ => -1 / (N * (ξ - (y : ℂ) * I))) ξ := by
      exact DifferentiableAt.div (c := fun _ : ℂ => (-1 : ℂ))
        (d := fun ξ : ℂ => N * (ξ - (y : ℂ) * I)) (differentiableAt_const _) (by fun_prop)
        (mul_ne_zero hN (hne2 ξ hξ))
    exact this.differentiableWithinAt
  have hUd : DifferentiableOn ℂ U S := (hΦ₁.add hΦ₂).div_const _
  have hVd : DifferentiableOn ℂ V S := (hΦ₁.sub hΦ₂).div_const _
  -- values on the real line
  have hreal : ∀ s : ℝ, Φ₂ s = (starRingEnd ℂ) (Φ₁ s) := by
    intro s
    simp only [Φ₁, Φ₂, N, map_div₀, map_neg, map_one, map_mul, Complex.conj_ofReal, map_add,
      Complex.conj_I]
    congr 2; ring
  have hUr : ∀ s : ℝ, U s = ((Φ₁ s).re : ℂ) := by
    intro s
    simp only [U]
    rw [hreal s, Complex.add_conj]; push_cast; ring
  have hVr : ∀ s : ℝ, V s = ((Φ₁ s).im : ℂ) := by
    intro s
    simp only [V]
    rw [hreal s, Complex.sub_conj]; field_simp; push_cast; ring
  have him : ∀ s : ℝ, 0 < (Φ₁ s).im := fun s => fricke_im_pos (by simp [hy])
  set v₀ := (Φ₁ x₀).im
  have hv₀ : 0 < v₀ := him x₀
  set m₀ := ‖V x₀‖
  -- the open set `Ω`
  set Ω₁ : Set ℂ := S ∩ V ⁻¹' {w | v₀ / 2 < w.re ∧ ‖w‖ < m₀ + 1}
  have hΩ₁ : IsOpen Ω₁ :=
    hVd.continuousOn.isOpen_inter_preimage hS
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const))
  set Ω : Set ℂ := Ω₁ ∩ U ⁻¹' {w | |w.im| < v₀ / 4}
  have hΩ : IsOpen Ω :=
    (hUd.continuousOn.mono inter_subset_left).isOpen_inter_preimage hΩ₁
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hΩS : Ω ⊆ S := fun ξ hξ => hξ.1.1
  have hx₀ : (x₀ : ℂ) ∈ Ω := by
    have h1 : (x₀ : ℂ) ∈ S := by simp [S, hy]
    have h2 : v₀ / 2 < (V x₀).re := by rw [hVr]; simp only [Complex.ofReal_re]; linarith
    have h3 : ‖V x₀‖ < m₀ + 1 := by linarith
    have h4 : |(U x₀).im| < v₀ / 4 := by rw [hUr]; simp only [Complex.ofReal_im, abs_zero]; positivity
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  have hu' : ∀ ξ ∈ Ω, |(U ξ).im| ≤ v₀ / 2 - v₀ / 4 := by
    intro ξ hξ
    have h := hξ.2
    change |(U ξ).im| < v₀ / 4 at h
    linarith
  have hD := A.differentiableOn_tsum_whT hΩ (hUd.mono hΩS) (hVd.mono hΩS)
    (a := v₀ / 2) (η := v₀ / 4) (M := m₀ + 1) (by positivity) (by positivity)
    (fun ξ hξ => hξ.1.2.1.le) hu' (fun ξ hξ => hξ.1.2.2.le)
  have h := analyticAt_real_of_differentiableOn hΩ hD hx₀
  convert h using 1
  funext s
  change A.Wc (Φ₁ s) = _
  rw [A.Wc_eq_tsum_whT (him s), hUr s, hVr s]

/-- `x ↦ F(x + iy)` is real analytic. -/
theorem analyticAt_frickeDiffC_line (ε : ℂ) {y : ℝ} (hy : 0 < y) (x₀ : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => A.frickeDiffC ε ((s : ℂ) + (y : ℂ) * I)) x₀ := by
  have h1 := A.analyticAt_Wc_line hy x₀
  have h2 := A.analyticAt_Wc_fricke_line hy x₀
  have h3 : AnalyticAt ℝ (fun s : ℝ => (starRingEnd ℂ)
      (A.Wc (-1 / (((1951 : ℝ) : ℂ) * ((s : ℂ) + (y : ℂ) * I))))) x₀ :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp h2
  exact h1.sub (analyticAt_const.mul h3)

/-- **The Fricke relation on all of `ℍ` (C6b.6, complete).** From the functional-equation data
of `frickeDiff_axis` alone: `W(z) = ε · conj W(-1/(1951 z))` for every `z ∈ ℍ`. -/
theorem fricke_everywhere {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : MeasureTheory.Integrable fun t : ℝ => Λ ((2 : ℝ) + t * Complex.I))
    (hi' : MeasureTheory.Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * Complex.I))
    (hdec : DecaysInStrip Λ (-1) 2) (z : UpperHalfPlane) :
    A.maassW z = ε * (starRingEnd ℂ) (A.maassW (fricke 1951 (by norm_num) z)) := by
  have hC2 : ∀ w : ℂ, 0 < w.im → ContDiffAt ℝ 2 A.Wc w :=
    fun w hw => (A.Wc_contDiffAt hw).of_le (by simp)
  have hG : ContDiffOn ℝ ∞ (A.frickeDiffC ε) UHP := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw'
    have hN' : ((1951 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hgA : AnalyticAt ℂ (fun u : ℂ => -1 / (((1951 : ℝ) : ℂ) * u)) w := by
      apply AnalyticAt.div analyticAt_const (analyticAt_const.mul analyticAt_id)
      exact mul_ne_zero hN' hw0
    have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => A.Wc (-1 / (((1951 : ℝ) : ℂ) * u))) w :=
      (A.Wc_contDiffAt (fricke_im_pos hw')).comp w ((hgA.contDiffAt).restrict_scalars ℝ)
    have h2 : ContDiffAt ℝ ∞
        (fun u : ℂ => (starRingEnd ℂ) (A.Wc (-1 / (((1951 : ℝ) : ℂ) * u)))) w :=
      (Complex.conjCLE.contDiff.contDiffAt).comp w h1
    exact ((A.Wc_contDiffAt hw').sub (contDiffAt_const.mul h2)).contDiffWithinAt
  have heven : ∀ w : ℂ, 0 < w.im →
      A.frickeDiffC ε (-(starRingEnd ℂ) w) = A.frickeDiffC ε w := by
    intro w hw
    have h := A.frickeDiff_refl ε ⟨w, hw⟩
    rw [← A.frickeDiffC_coe, ← A.frickeDiffC_coe] at h
    simpa [refl] using h
  have heig : ∀ w : ℂ, 0 < w.im → ((w.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian (A.frickeDiffC ε) w =
      (-(1 / 4) : ℂ) * A.frickeDiffC ε w := fun w hw => A.frickeDiffC_eigen ε hw hC2
  have haxis : ∀ y : ℝ, 0 < y → A.frickeDiffC ε ((y : ℂ) * I) = 0 := by
    intro y hy
    have h := A.frickeDiff_axis ε hΛ hΛc hΛ'c hFE hi hi' hdec hy
    rw [← A.frickeDiffC_coe] at h
    simpa [ipt] using h
  have h0 := even_eigen_vanishes (A.frickeDiffC ε) (-(1 / 4)) hG heven heig haxis
    (fun y hy x => A.analyticAt_frickeDiffC_line ε hy x) z z.im_pos
  rw [A.frickeDiffC_coe] at h0
  exact sub_eq_zero.mp h0

end ArtinRep2

end Artin1951
