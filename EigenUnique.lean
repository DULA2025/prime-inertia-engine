/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.JointSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Step C6b.6d, generic part: uniqueness for even eigenfunctions

Let `G` be `C^∞` on `ℍ`, even (`G(-z̄) = G(z)`), with `(Im z)² ΔG = λG`, vanishing on the imaginary
axis, and real analytic along every horizontal line. Then `G = 0` on `ℍ`
(`even_eigen_vanishes`).

Proof. With `X = ∂ₓ`, `Y = ∂ᵧ` (as `fderiv` in the directions `1`, `i`), `X` and `Y` commute on
`ℍ` (symmetry of second derivatives), so `Xᵏ Y² G = Y² Xᵏ G`. Put `D_k(y) = (XᵏG)(iy)`.
`D_0 = 0` (axis), `D_1 = 0` (evenness), and the equation `X²G = λ y⁻² G - Y²G` gives
`D_{k+2}(y) = λ y⁻² D_k(y) - D_k''(y)`. So all `D_k` vanish; on each horizontal line the Taylor
series at `x = 0` is zero, and the identity theorem gives `G = 0` there.

No `sorry`.
-/

open scoped ContDiff

namespace Artin1951

open Complex Filter Topology Metric Set

/-- The upper half plane as a subset of `ℂ`. -/
def UHP : Set ℂ := {z | 0 < z.im}

theorem isOpen_UHP : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im

/-- `∂ₓ`. -/
noncomputable def Xop (H : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ H z 1

/-- `∂ᵧ`. -/
noncomputable def Yop (H : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ H z I

theorem top_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact le_of_eq (by norm_cast)

theorem contDiffOn_dir {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ H z v) UHP :=
  (hH.fderiv_of_isOpen isOpen_UHP top_add_one_le).clm_apply contDiffOn_const

theorem contDiffOn_X {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) : ContDiffOn ℝ ∞ (Xop H) UHP :=
  contDiffOn_dir hH 1

theorem contDiffOn_Y {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) : ContDiffOn ℝ ∞ (Yop H) UHP :=
  contDiffOn_dir hH I

theorem contDiffOn_Xiter {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) (k : ℕ) :
    ContDiffOn ℝ ∞ (Xop^[k] H) UHP := by
  induction k with
  | zero => simpa using hH
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiffOn_X ih

theorem contDiffAt_of_UHP {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) {z : ℂ} (hz : z ∈ UHP) :
    ContDiffAt ℝ ∞ H z := hH.contDiffAt (isOpen_UHP.mem_nhds hz)

theorem differentiableAt_of_UHP {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) {z : ℂ} (hz : z ∈ UHP) :
    DifferentiableAt ℝ H z := (contDiffAt_of_UHP hH hz).differentiableAt (by simp)

theorem fderiv_dir_apply {H : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ (fderiv ℝ H) z) (u v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ H w v) z u = fderiv ℝ (fderiv ℝ H) z u v := by
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem differentiableAt_fderiv_of_UHP {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) {z : ℂ}
    (hz : z ∈ UHP) : DifferentiableAt ℝ (fderiv ℝ H) z :=
  ((contDiffAt_of_UHP hH hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

/-- `∂ₓ∂ᵧ = ∂ᵧ∂ₓ` on `ℍ`. -/
theorem XY_comm {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) {z : ℂ} (hz : z ∈ UHP) :
    Xop (Yop H) z = Yop (Xop H) z := by
  have hd := differentiableAt_fderiv_of_UHP hH hz
  have hsym := (contDiffAt_of_UHP hH hz).isSymmSndFDerivAt (by simp [minSmoothness])
  unfold Xop Yop
  rw [fderiv_dir_apply hd, fderiv_dir_apply hd]
  exact hsym 1 I

theorem dir_congr {F G : ℂ → ℂ} (h : EqOn F G UHP) (v : ℂ) :
    EqOn (fun z => fderiv ℝ F z v) (fun z => fderiv ℝ G z v) UHP := by
  intro z hz
  have : F =ᶠ[𝓝 z] G := Filter.eventuallyEq_of_mem (isOpen_UHP.mem_nhds hz) h
  simp only [this.fderiv_eq]

theorem X_congr {F G : ℂ → ℂ} (h : EqOn F G UHP) : EqOn (Xop F) (Xop G) UHP := dir_congr h 1

theorem Y_congr {F G : ℂ → ℂ} (h : EqOn F G UHP) : EqOn (Yop F) (Yop G) UHP := dir_congr h I

/-- `Xᵏ Y² H = Y² Xᵏ H` on `ℍ`. -/
theorem Xiter_YY {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) (k : ℕ) :
    EqOn (Xop^[k] (Yop (Yop H))) (Yop (Yop (Xop^[k] H))) UHP := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hK := contDiffOn_Xiter hH k
    rw [X_congr ih hz, XY_comm (contDiffOn_Y hK) hz]
    exact Y_congr (fun w hw => XY_comm hK hw) hz

/-- Iterated derivatives along a horizontal line. -/
theorem iteratedDeriv_xline {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) {y : ℝ} (hy : 0 < y)
    (k : ℕ) : iteratedDeriv k (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) =
      fun x : ℝ => (Xop^[k] H) ((x : ℂ) + (y : ℂ) * I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply']
    have hmem : (x : ℂ) + (y : ℂ) * I ∈ UHP := by simp [UHP, hy]
    have hd := differentiableAt_of_UHP (contDiffOn_Xiter hH k) hmem
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
    exact (hd.hasFDerivAt.comp_hasDerivAt x hline).deriv

/-- Second derivative along a vertical line. -/
theorem iteratedDeriv_two_yline {K : ℂ → ℂ} (hK : ContDiffOn ℝ ∞ K UHP) (x₀ : ℝ) {y : ℝ}
    (hy : 0 < y) : iteratedDeriv 2 (fun t : ℝ => K ((x₀ : ℂ) + (t : ℂ) * I)) y =
      Yop (Yop K) ((x₀ : ℂ) + (y : ℂ) * I) := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (x₀ : ℂ) + (s : ℂ) * I) I t := by
    intro t
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (x₀ : ℂ)
  have hmem : ∀ t : ℝ, 0 < t → (x₀ : ℂ) + (t : ℂ) * I ∈ UHP := fun t ht => by simp [UHP, ht]
  have hev : deriv (fun t : ℝ => K ((x₀ : ℂ) + (t : ℂ) * I)) =ᶠ[𝓝 y]
      fun t : ℝ => Yop K ((x₀ : ℂ) + (t : ℂ) * I) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact ((differentiableAt_of_UHP hK (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  exact ((differentiableAt_of_UHP (contDiffOn_Y hK) (hmem y hy)).hasFDerivAt.comp_hasDerivAt y
    (hline y)).deriv

/-- `ΔH = X²H + Y²H` on `ℍ`. -/
theorem laplacian_eq_XY {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H UHP) {z : ℂ} (hz : z ∈ UHP) :
    Laplacian.laplacian H z = Xop (Xop H) z + Yop (Yop H) z := by
  have hd := differentiableAt_fderiv_of_UHP hH hz
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Xop Yop
  rw [fderiv_dir_apply hd, fderiv_dir_apply hd]

/-- An analytic function on `ℝ` all of whose derivatives vanish at a point is zero. -/
theorem eq_zero_of_iteratedDeriv_eq_zero {g : ℝ → ℂ} (han : ∀ x, AnalyticAt ℝ g x) {x₀ : ℝ}
    (h0 : ∀ n : ℕ, iteratedDeriv n g x₀ = 0) (x : ℝ) : g x = 0 := by
  have hloc : g =ᶠ[𝓝 x₀] 0 := by
    obtain ⟨p, r, hp⟩ := han x₀
    have hball : Metric.eball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.eball_mem_nhds 0 hp.r_pos
    have hball' : ∀ᶠ s in 𝓝 x₀, s - x₀ ∈ Metric.eball (0 : ℝ) r := by
      have hc : Tendsto (fun s : ℝ => s - x₀) (𝓝 x₀) (𝓝 0) := by
        simpa using (tendsto_id.sub_const x₀ : Tendsto (fun s : ℝ => s - x₀) (𝓝 x₀) _)
      exact hc hball
    filter_upwards [hball'] with s hs
    have hsum := hp.hasSum_iteratedFDeriv hs
    have hz : (fun n : ℕ => ((n.factorial : ℝ))⁻¹ •
        iteratedFDeriv ℝ n g x₀ fun _ => s - x₀) = fun _ => 0 := by
      funext n
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h0 n, smul_zero, smul_zero]
    rw [hz, add_sub_cancel] at hsum
    exact (hasSum_zero.unique hsum).symm
  have hU : AnalyticOnNhd ℝ g univ := fun x _ => han x
  exact hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀) hloc
    (mem_univ x)

/-- **Uniqueness for even eigenfunctions (C6b.6d, with analyticity along horizontal lines).** -/
theorem even_eigen_vanishes (G : ℂ → ℂ) (lam : ℂ) (hG : ContDiffOn ℝ ∞ G UHP)
    (heven : ∀ w : ℂ, 0 < w.im → G (-(starRingEnd ℂ) w) = G w)
    (heig : ∀ w : ℂ, 0 < w.im →
      ((w.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian G w = lam * G w)
    (haxis : ∀ y : ℝ, 0 < y → G ((y : ℂ) * I) = 0)
    (han : ∀ y : ℝ, 0 < y → ∀ x : ℝ, AnalyticAt ℝ (fun s : ℝ => G ((s : ℂ) + (y : ℂ) * I)) x) :
    ∀ w : ℂ, 0 < w.im → G w = 0 := by
  -- the line functions and the coefficients `D_k`
  have hpt : ∀ y : ℝ, ((0 : ℝ) : ℂ) + (y : ℂ) * I = (y : ℂ) * I := fun y => by simp
  have hD : ∀ k : ℕ, ∀ y : ℝ, 0 < y →
      iteratedDeriv k (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * I)) 0 = (Xop^[k] G) ((y : ℂ) * I) := by
    intro k y hy
    rw [iteratedDeriv_xline hG hy k]
    simp only [Complex.ofReal_zero, zero_add]
  have hmemI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ UHP := fun y hy => by simp [UHP, hy]
  have hline_cd : ∀ (K : ℂ → ℂ), ContDiffOn ℝ ∞ K UHP → ∀ y : ℝ, 0 < y →
      ContDiff ℝ ∞ (fun x : ℝ => K ((x : ℂ) + (y : ℂ) * I)) := by
    intro K hK y hy
    rw [contDiff_iff_contDiffAt]
    intro x
    have hmem : (x : ℂ) + (y : ℂ) * I ∈ UHP := by simp [UHP, hy]
    have hl : ContDiffAt ℝ ∞ (fun s : ℝ => (s : ℂ) + (y : ℂ) * I) x :=
      (ofRealCLM.contDiff.contDiffAt).add contDiffAt_const
    exact (contDiffAt_of_UHP hK hmem).comp x hl
  -- odd derivatives vanish by evenness
  have hodd : ∀ k : ℕ, Odd k → ∀ y : ℝ, 0 < y → (Xop^[k] G) ((y : ℂ) * I) = 0 := by
    intro k hk y hy
    have hev : (fun x : ℝ => G (((-x : ℝ) : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ => G ((x : ℂ) + (y : ℂ) * I) := by
      funext x
      have h := heven ((x : ℂ) + (y : ℂ) * I) (by simp [hy])
      rw [← h]; congr 1
      apply Complex.ext <;> simp
    have h1 := iteratedDeriv_comp_neg k (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * I)) 0
    simp only [Complex.ofReal_neg] at h1
    have h2 : iteratedDeriv k (fun x : ℝ => G (-(x : ℂ) + (y : ℂ) * I)) 0 =
        iteratedDeriv k (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * I)) 0 := by
      congr 1; funext x; have := congrFun hev x; simpa using this
    rw [h2, neg_zero, hk.neg_one_pow, hD k y hy] at h1
    have h3 : (Xop^[k] G) ((y : ℂ) * I) = -(Xop^[k] G) ((y : ℂ) * I) := by
      rw [neg_one_smul] at h1; exact h1
    have := CharZero.eq_neg_self_iff.mp h3
    exact this
  -- the recurrence
  have hall : ∀ k : ℕ, ∀ y : ℝ, 0 < y → (Xop^[k] G) ((y : ℂ) * I) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => intro y hy; simpa using haxis y hy
      | 1, _ => exact hodd 1 odd_one
      | k + 2, ih =>
        intro y hy
        have ihk := ih k (by omega)
        -- `X²G = λ y⁻² G - Y²G` along the line
        have hy2 : (y : ℂ) ^ 2 ≠ 0 := by
          have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
          exact pow_ne_zero 2 this
        have hrel : (fun x : ℝ => (Xop (Xop G)) ((x : ℂ) + (y : ℂ) * I)) =
            fun x : ℝ => lam / (y : ℂ) ^ 2 * G ((x : ℂ) + (y : ℂ) * I) -
              (Yop (Yop G)) ((x : ℂ) + (y : ℂ) * I) := by
          funext x
          have hmem : (x : ℂ) + (y : ℂ) * I ∈ UHP := by simp [UHP, hy]
          have he := heig _ hmem
          rw [laplacian_eq_XY hG hmem] at he
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_zero, mul_one, zero_add, add_zero] at he
          push_cast at he
          rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, eq_div_iff hy2]
          linear_combination he
        have hX2 := iteratedDeriv_xline (contDiffOn_X (contDiffOn_X hG)) hy k
        have hlhs : (Xop^[k + 2] G) ((y : ℂ) * I) =
            iteratedDeriv k (fun x : ℝ => (Xop (Xop G)) ((x : ℂ) + (y : ℂ) * I)) 0 := by
          rw [hX2]
          simp only [Complex.ofReal_zero, zero_add, Function.iterate_add_apply]
          rfl
        rw [hlhs, hrel]
        have hg := hline_cd G hG y hy
        have hh := hline_cd _ (contDiffOn_Y (contDiffOn_Y hG)) y hy
        rw [iteratedDeriv_fun_sub ((contDiffAt_const.mul hg.contDiffAt).of_le
            (by exact_mod_cast le_top)) (hh.contDiffAt.of_le (by exact_mod_cast le_top))]
        rw [iteratedDeriv_const_mul _ (hg.contDiffAt.of_le (by exact_mod_cast le_top)),
          hD k y hy, ihk y hy, mul_zero, zero_sub, neg_eq_zero]
        -- the `Y²` term: `Xᵏ Y² G = Y² Xᵏ G`, and `t ↦ (XᵏG)(it)` vanishes near `y`
        rw [iteratedDeriv_xline (contDiffOn_Y (contDiffOn_Y hG)) hy k]
        simp only [Complex.ofReal_zero, zero_add]
        rw [Xiter_YY hG k (hmemI y hy)]
        have h2 := iteratedDeriv_two_yline (contDiffOn_Xiter hG k) 0 hy
        rw [hpt] at h2
        rw [← h2]
        have hz : (fun t : ℝ => (Xop^[k] G) (((0 : ℝ) : ℂ) + (t : ℂ) * I)) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [lt_mem_nhds hy] with t ht
          rw [hpt]; exact ihk t ht
        rw [hz.iteratedDeriv_eq]
        simp
  -- conclusion on each horizontal line
  intro w hw
  have hzero := eq_zero_of_iteratedDeriv_eq_zero (han w.im hw) (x₀ := 0)
    (fun n => by rw [hD n w.im hw]; exact hall n w.im hw) w.re
  simpa [Complex.re_add_im] using hzero

end Artin1951
