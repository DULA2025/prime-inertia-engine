/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.LaplacianComp
import Artin1951.SeriesEigen
import Artin1951.FrickeEven

/-!
# Step C6b.6c: the hyperbolic Laplacian commutes with the Fricke map

* `iteratedDeriv_two_line`, `laplacian_eq_lines`: for `f` of class `C²` at `z`, Mathlib's Laplacian
  `Δ f z` is the sum of the second derivatives along the horizontal and vertical lines through `z`.
* `hypLap_comp_fricke`: `(Im z)² Δ(f ∘ φ)(z) = (Im φz)² (Δ f)(φ z)` for `φ z = -1/(N z)`.
* `Wc`: the series `W` as a function on `ℂ`; `Wc_eigen`: `(Im z)² Δ Wc = -¼ Wc` wherever `Wc` is
  `C²` (from `WXY_eigen`, step C6b.6b).
* `frickeDiffC_eigen`: `F(z) = W(z) - ε·conj W(-1/(1951 z))` satisfies the same equation, under the
  single hypothesis that `W` is `C²` at `z` and at `φ z` (joint smoothness, step C6b.6b.3).
* `EvenEigenVanishesC` (stated, open) and `frickeDiffC_eq_zero_of`: the reduction of the Fricke
  relation on all of `ℍ` to joint smoothness plus uniqueness for even eigenfunctions vanishing on
  the imaginary axis (step C6b.6d).

No `sorry`.
-/

namespace Artin1951

open Complex InnerProductSpace Filter Topology

section line

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative of `f` along the line `t ↦ a + t v`. -/
theorem iteratedDeriv_two_line {f : ℂ → F} (a v : ℂ) {t₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f (a + (t₀ : ℂ) * v)) :
    iteratedDeriv 2 (fun t : ℝ => f (a + (t : ℂ) * v)) t₀ =
      iteratedFDeriv ℝ 2 f (a + (t₀ : ℂ) * v) ![v, v] := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => a + (s : ℂ) * v) v t := by
    intro t
    have h := ((hasDerivAt_id t).ofReal_comp).mul_const v
    simpa using h.const_add a
  have hcont : Continuous (fun s : ℝ => a + (s : ℂ) * v) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 t₀, DifferentiableAt ℝ f (a + (t : ℂ) * v) := by
    have h1 : ∀ᶠ u in 𝓝 (a + (t₀ : ℂ) * v), DifferentiableAt ℝ f u := by
      filter_upwards [hf.eventually (by norm_num)] with u hu
      exact hu.differentiableAt (by norm_num)
    exact hcont.continuousAt.eventually h1
  have hd1 : deriv (fun t : ℝ => f (a + (t : ℂ) * v)) =ᶠ[𝓝 t₀]
      fun t : ℝ => fderiv ℝ f (a + (t : ℂ) * v) v := by
    filter_upwards [hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) (a + (t₀ : ℂ) * v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD : HasDerivAt (fun t : ℝ => fderiv ℝ f (a + (t : ℂ) * v) v)
      (fderiv ℝ (fderiv ℝ f) (a + (t₀ : ℂ) * v) v v) t₀ := by
    have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ f (a + (t : ℂ) * v))
        (fderiv ℝ (fderiv ℝ f) (a + (t₀ : ℂ) * v) v) t₀ :=
      h2.hasFDerivAt.comp_hasDerivAt t₀ (hline t₀)
    have h5 : HasDerivAt (fun _ : ℝ => v) (0 : ℂ) t₀ := hasDerivAt_const t₀ v
    have h3 := h4.clm_apply h5
    rw [map_zero, add_zero] at h3
    exact h3
  rw [iteratedDeriv_succ', iteratedDeriv_one, hd1.deriv_eq, hD.deriv, iteratedFDeriv_two_apply]
  simp

/-- **Laplacian as a sum of second derivatives along coordinate lines.** -/
theorem laplacian_eq_lines {f : ℂ → F} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z =
      iteratedDeriv 2 (fun t : ℝ => f ((z.im : ℂ) * I + (t : ℂ) * 1)) z.re +
        iteratedDeriv 2 (fun t : ℝ => f ((z.re : ℂ) + (t : ℂ) * I)) z.im := by
  have e1 : (z.im : ℂ) * I + (z.re : ℂ) * 1 = z := by
    apply Complex.ext <;> simp
  have e2 : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
  rw [iteratedDeriv_two_line _ _ (by rwa [e1]), iteratedDeriv_two_line _ _ (by rwa [e2]), e1, e2,
    laplacian_eq_iteratedFDeriv_complexPlane]

end line

theorem fricke_im {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : z ≠ 0) :
    (-1 / ((N : ℂ) * z)).im = z.im / (N * Complex.normSq z) := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp

/-- `|d/dz (-1/(N z))|² · (Im z)² = (Im(-1/(N z)))²`. -/
theorem fricke_factor {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : z ≠ 0) :
    z.im ^ 2 * ‖deriv (fun w : ℂ => -1 / ((N : ℂ) * w)) z‖ ^ 2 =
      (-1 / ((N : ℂ) * z)).im ^ 2 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : HasDerivAt (fun w : ℂ => -1 / ((N : ℂ) * w)) (1 / ((N : ℂ) * z ^ 2)) z := by
    have h := ((hasDerivAt_id z).const_mul (N : ℂ)).inv (mul_ne_zero hN' hz)
    have h' := h.neg
    convert h' using 1
    · ext w; simp [div_eq_mul_inv]
    · simp only [id]; field_simp
  rw [hd.deriv, fricke_im hN hz]
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN, Complex.sq_norm]
  field_simp

/-- **The hyperbolic Laplacian under a holomorphic map** with `Im z · |g'| = Im g(z)`. -/
theorem hypLap_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {g : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z)
    (hfac : z.im ^ 2 * ‖deriv g z‖ ^ 2 = (g z).im ^ 2) :
    (z.im ^ 2) • Laplacian.laplacian (f ∘ g) z = ((g z).im ^ 2) • Laplacian.laplacian f (g z) := by
  rw [laplacian_comp_analyticAt hf hg, smul_smul, hfac]

/-- **C6b.6c, abstract form.** The hyperbolic Laplacian `y² Δ` commutes with the Fricke map. -/
theorem hypLap_comp_fricke {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : z ≠ 0)
    (hf : ContDiffAt ℝ 2 f (-1 / ((N : ℂ) * z))) :
    (z.im ^ 2) • Laplacian.laplacian (f ∘ fun w : ℂ => -1 / ((N : ℂ) * w)) z =
      ((-1 / ((N : ℂ) * z)).im ^ 2) • Laplacian.laplacian f (-1 / ((N : ℂ) * z)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hg : AnalyticAt ℂ (fun w : ℂ => -1 / ((N : ℂ) * w)) z := by
    apply AnalyticAt.div analyticAt_const (analyticAt_const.mul analyticAt_id)
    exact mul_ne_zero hN' hz
  exact hypLap_comp (g := fun w : ℂ => -1 / ((N : ℂ) * w)) hf hg (fricke_factor hN hz)

/-- The Laplacian commutes with complex conjugation. -/
theorem laplacian_conj (h : ℂ → ℂ) (z : ℂ) :
    Laplacian.laplacian (fun w => (starRingEnd ℂ) (h w)) z =
      (starRingEnd ℂ) (Laplacian.laplacian h z) := by
  have := congrFun (laplacian_CLE_comp_left (l := Complex.conjCLE) (f := h)) z
  simpa [Function.comp_def] using this

namespace ArtinRep2

variable (A : ArtinRep2)

/-- The series `W` as a function on `ℂ` (meaningful on `Im z > 0`). -/
noncomputable def Wc (z : ℂ) : ℂ := A.WXY z.re z.im

/-- **`(Im z)² Δ W = -¼ W`** in Mathlib's Laplacian, wherever `W` is `C²`. -/
theorem Wc_eigen {z : ℂ} (hz : 0 < z.im) (hC : ContDiffAt ℝ 2 A.Wc z) :
    ((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian A.Wc z = -(1 / 4) * A.Wc z := by
  rw [laplacian_eq_lines hC]
  have h1 : (fun t : ℝ => A.Wc ((z.im : ℂ) * I + (t : ℂ) * 1)) = fun s => A.WXY s z.im := by
    funext t; simp [Wc]
  have h2 : (fun t : ℝ => A.Wc ((z.re : ℂ) + (t : ℂ) * I)) = fun t => A.WXY z.re t := by
    funext t; simp [Wc]
  rw [h1, h2]
  have := A.WXY_eigen (x := z.re) hz
  push_cast
  simpa [Wc] using this

/-- `F(z) = W(z) - ε·conj W(-1/(1951 z))` on `ℂ`. -/
noncomputable def frickeDiffC (ε : ℂ) (z : ℂ) : ℂ :=
  A.Wc z - ε * (starRingEnd ℂ) (A.Wc (-1 / (((1951 : ℝ) : ℂ) * z)))

theorem frickeDiffC_coe (ε : ℂ) (z : UpperHalfPlane) :
    A.frickeDiffC ε z = A.frickeDiff ε z := by
  simp only [frickeDiffC, frickeDiff, maassW_eq_WXY, Wc]
  rfl

theorem fricke_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / (((1951 : ℝ) : ℂ) * z)).im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [neg_div, neg_neg]
  positivity

/-- **C6b.6c.** If `W` is `C²` near `z` and near `φ z`, then `F` satisfies
`(Im z)² Δ F = -¼ F` at `z`. -/
theorem frickeDiffC_eigen (ε : ℂ) {z : ℂ} (hz : 0 < z.im)
    (hC : ∀ w : ℂ, 0 < w.im → ContDiffAt ℝ 2 A.Wc w) :
    ((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian (A.frickeDiffC ε) z =
      -(1 / 4) * A.frickeDiffC ε z := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun w => -1 / (((1951 : ℝ) : ℂ) * w) := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hN : (0 : ℝ) < 1951 := by norm_num
  have hφz : 0 < (φ z).im := by rw [hφ]; exact fricke_im_pos hz
  have hN' : ((1951 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hgA : AnalyticAt ℂ φ z := by
    rw [hφ]
    apply AnalyticAt.div analyticAt_const (analyticAt_const.mul analyticAt_id)
    exact mul_ne_zero hN' hz0
  have hfac : z.im ^ 2 * ‖deriv φ z‖ ^ 2 = (φ z).im ^ 2 := by
    rw [hφ]; exact fricke_factor hN hz0
  have hCφ : ContDiffAt ℝ 2 (A.Wc ∘ φ) z :=
    (hC _ hφz).comp z ((hgA.contDiffAt (n := 2)).restrict_scalars ℝ)
  have hCc' : ContDiffAt ℝ 2 (fun w => (starRingEnd ℂ) ((A.Wc ∘ φ) w)) z :=
    (Complex.conjCLE.contDiff.contDiffAt).comp z hCφ
  have hCc : ContDiffAt ℝ 2 (ε • fun w => (starRingEnd ℂ) ((A.Wc ∘ φ) w)) z :=
    hCc'.const_smul ε
  have hsplit : A.frickeDiffC ε = A.Wc - ε • fun w => (starRingEnd ℂ) ((A.Wc ∘ φ) w) := by
    funext w; simp [frickeDiffC, hφ, smul_eq_mul]
  have hval : A.frickeDiffC ε z = A.Wc z - ε * (starRingEnd ℂ) (A.Wc (φ z)) := by
    rw [hφ]; rfl
  rw [hval, hsplit, (hC z hz).laplacian_sub hCc, laplacian_smul ε hCc', laplacian_conj]
  have hF := hypLap_comp (f := A.Wc) (hC _ hφz) hgA hfac
  have hE := A.Wc_eigen hφz (hC _ hφz)
  have hE0 := A.Wc_eigen hz (hC z hz)
  rw [Complex.real_smul, Complex.real_smul] at hF
  have hconj := congrArg (starRingEnd ℂ) hF
  rw [hE] at hconj
  simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal] at hconj
  simp only [smul_eq_mul]
  linear_combination hE0 - ε * hconj

/-- **Uniqueness for even eigenfunctions (step C6b.6d, open).** An even eigenfunction of the
hyperbolic Laplacian on `ℍ` that vanishes on the imaginary axis vanishes identically. -/
def EvenEigenVanishesC : Prop :=
  ∀ (G : ℂ → ℂ) (lam : ℂ),
    (∀ w : ℂ, 0 < w.im → ContDiffAt ℝ ⊤ G w) →
    (∀ w : ℂ, 0 < w.im → G (-(starRingEnd ℂ) w) = G w) →
    (∀ w : ℂ, 0 < w.im → ((w.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian G w = lam * G w) →
    (∀ y : ℝ, 0 < y → G ((y : ℂ) * I) = 0) →
    ∀ w : ℂ, 0 < w.im → G w = 0

/-- **C6b.6, reduction.** Assume the functional-equation data of `frickeDiff_axis`, that `W` is
smooth on `ℍ` (C6b.6b.3) and the uniqueness statement `EvenEigenVanishesC` (C6b.6d). Then the
Fricke relation `W(z) = ε · conj W(-1/(1951 z))` holds on all of `ℍ`. -/
theorem fricke_everywhere_of {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : MeasureTheory.Integrable fun t : ℝ => Λ ((2 : ℝ) + t * Complex.I))
    (hi' : MeasureTheory.Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * Complex.I))
    (hdec : DecaysInStrip Λ (-1) 2)
    (hsmooth : ∀ w : ℂ, 0 < w.im → ContDiffAt ℝ ⊤ A.Wc w)
    (huniq : EvenEigenVanishesC) (z : UpperHalfPlane) :
    A.maassW z = ε * (starRingEnd ℂ) (A.maassW (fricke 1951 (by norm_num) z)) := by
  have hC2 : ∀ w : ℂ, 0 < w.im → ContDiffAt ℝ 2 A.Wc w :=
    fun w hw => (hsmooth w hw).of_le le_top
  have hG : ∀ w : ℂ, 0 < w.im → ContDiffAt ℝ ⊤ (A.frickeDiffC ε) w := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hN' : ((1951 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hgA : AnalyticAt ℂ (fun u : ℂ => -1 / (((1951 : ℝ) : ℂ) * u)) w := by
      apply AnalyticAt.div analyticAt_const (analyticAt_const.mul analyticAt_id)
      exact mul_ne_zero hN' hw0
    have h1 : ContDiffAt ℝ ⊤ (fun u : ℂ => A.Wc (-1 / (((1951 : ℝ) : ℂ) * u))) w :=
      (hsmooth _ (fricke_im_pos hw)).comp w ((hgA.contDiffAt).restrict_scalars ℝ)
    have h2 : ContDiffAt ℝ ⊤ (fun u : ℂ => (starRingEnd ℂ) (A.Wc (-1 / (((1951 : ℝ) : ℂ) * u))))
        w := (Complex.conjCLE.contDiff.contDiffAt).comp w h1
    exact (hsmooth w hw).sub (contDiffAt_const.mul h2)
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
  have h0 := huniq (A.frickeDiffC ε) (-(1 / 4)) hG heven heig haxis z z.im_pos
  rw [A.frickeDiffC_coe] at h0
  exact sub_eq_zero.mp h0

end ArtinRep2

end Artin1951
