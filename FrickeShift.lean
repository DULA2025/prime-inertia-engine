/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Hecke's step: the functional equation gives the Fricke relation (step C6b.4, abstract form)

Let `f, g : (0, ∞) → ℂ` be continuous, with Mellin transforms convergent at `σ = 2` and equal there
to entire functions `Λ`, `Λ'`. Suppose
* `Λ(s) = ε N^{1/2 - s} Λ'(1 - s)` for all `s` (the functional equation),
* `Λ` and `Λ'` are integrable on the line `Re s = 2`,
* `Λ(s) → 0` as `|Im s| → ∞`, uniformly for `-1 ≤ Re s ≤ 2`.

Then `f(y) = ε N^{-1/2} y^{-1} g(1/(Ny))` for every `y > 0` (`fricke_of_functionalEquation`).

Proof: Mellin inversion on `Re s = 2`; move the line to `Re s = -1` (`integral_vertical_shift`,
from Mathlib's deformation of unbounded rectangles, applied above and, after `s ↦ -s`, below the
real axis); on `Re s = -1` use the functional equation and `s ↦ 1 - s`; Mellin inversion for `g`.

For `ρ`: `f(y) = y^{-1/2} W(iy)` (`HeckeMellinC`), `g` the same for the dual coefficients, and the
three hypotheses are the functional equation (C3) and the growth bounds (C5). The conclusion is
`W(iy) = ε W̃(i/(Ny))`, the Fricke relation on the imaginary axis. No `sorry`.
-/

namespace Artin1951

open Complex MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

/-- Uniform decay in a vertical strip: `Φ(s) → 0` as `|Im s| → ∞`, for `a ≤ Re s ≤ b`. -/
def DecaysInStrip (Φ : ℂ → ℂ) (a b : ℝ) : Prop :=
  Tendsto Φ (comap (fun z : ℂ => |z.im|) atTop ⊓ 𝓟 ([[a, b]] ×ℂ univ)) (𝓝 0)

theorem comap_im_le_comap_abs_im :
    comap (fun z : ℂ => z.im) atTop ≤ comap (fun z : ℂ => |z.im|) atTop :=
  (tendsto_abs_atTop_atTop.comp tendsto_comap).le_comap

theorem DecaysInStrip.up {Φ : ℂ → ℂ} {a b : ℝ} (h : DecaysInStrip Φ a b) :
    Tendsto Φ (comap im atTop ⊓ 𝓟 ([[a, b]] ×ℂ univ)) (𝓝 0) :=
  h.mono_left (inf_le_inf_right _ comap_im_le_comap_abs_im)

theorem DecaysInStrip.neg {Φ : ℂ → ℂ} {a b : ℝ} (h : DecaysInStrip Φ a b) :
    DecaysInStrip (fun z => Φ (-z)) (-b) (-a) := by
  unfold DecaysInStrip at *
  refine h.comp (Tendsto.inf ?_ ?_)
  · refine tendsto_comap_iff.mpr ?_
    have : (fun z : ℂ => |z.im|) ∘ (fun z : ℂ => -z) = fun z : ℂ => |z.im| := by
      funext z; simp
    rw [this]; exact tendsto_comap
  · refine tendsto_principal_principal.mpr (fun z hz => ?_)
    simp only [mem_reProdIm, mem_univ, and_true, Complex.neg_re] at hz ⊢
    rw [Set.mem_uIcc] at hz ⊢
    rcases hz with h1 | h1
    · left; constructor <;> linarith [h1.1, h1.2]
    · right; constructor <;> linarith [h1.1, h1.2]

/-- **Shifting a vertical line of integration.** If `Φ` is entire, integrable on the lines
`Re s = a` and `Re s = b`, and tends to `0` in the strip between them, the two line integrals
agree. -/
theorem integral_vertical_shift {Φ : ℂ → ℂ} {a b : ℝ} (hΦ : Differentiable ℂ Φ)
    (ha : Integrable fun t : ℝ => Φ (a + t * I)) (hb : Integrable fun t : ℝ => Φ (b + t * I))
    (hdec : DecaysInStrip Φ a b) :
    ∫ t : ℝ, Φ (a + t * I) = ∫ t : ℝ, Φ (b + t * I) := by
  -- the upper half
  have hup := integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    (f := Φ) (x₁ := a) (x₂ := b) 0 hΦ.continuous.continuousOn ∅ countable_empty
    (fun z _ => hΦ z) ha.integrableOn hb.integrableOn hdec.up
  -- the lower half, through `Ψ(z) = Φ(-z)`
  set Ψ : ℂ → ℂ := fun z => Φ (-z) with hΨ
  have hΨd : Differentiable ℂ Ψ := hΦ.comp differentiable_neg
  have hΨa : Integrable fun t : ℝ => Ψ ((-a : ℝ) + t * I) := by
    have := ha.comp_neg
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [hΨ]; congr 1; push_cast; ring
  have hΨb : Integrable fun t : ℝ => Ψ ((-b : ℝ) + t * I) := by
    have := hb.comp_neg
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [hΨ]; congr 1; push_cast; ring
  have hlow := integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
    (f := Ψ) (x₁ := -b) (x₂ := -a) 0 hΨd.continuous.continuousOn ∅ countable_empty
    (fun z _ => hΨd z) hΨb.integrableOn hΨa.integrableOn hdec.neg.up
  -- the horizontal pieces agree
  have hhor : (∫ x in (-b)..(-a), Ψ (x + (0 : ℝ) * I)) = ∫ x in a..b, Φ (x + (0 : ℝ) * I) := by
    rw [← intervalIntegral.integral_comp_neg (fun x : ℝ => Ψ (x + (0 : ℝ) * I))]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [hΨ]; congr 1; push_cast; ring
  -- split the full lines
  have split : ∀ c : ℝ, Integrable (fun t : ℝ => Φ (c + t * I)) →
      ∫ t : ℝ, Φ (c + t * I) = (∫ t in Ioi (0 : ℝ), Φ (c + t * I)) +
        ∫ t in Ioi (0 : ℝ), Ψ ((-c : ℝ) + t * I) := by
    intro c hc
    rw [← integral_Iic_add_Ioi hc.integrableOn hc.integrableOn, add_comm]
    congr 1
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => Φ (c + t * I))
    rw [neg_zero] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hΨ]; congr 1; push_cast; ring
  rw [split a ha, split b hb]
  simp only [smul_eq_mul] at hup hlow
  rw [hhor] at hlow
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ hI
  linear_combination hlow - hup

/-- `a^w = exp(w log a)` for `a > 0`. -/
theorem cpow_ofReal_pos {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (a : ℂ) ^ w = Complex.exp (w * (Real.log a : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le, mul_comm]

theorem norm_cpow_le_of_strip {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z.re ∈ Icc (-1 : ℝ) 2) :
    ‖(y : ℂ) ^ (-z)‖ ≤ y + y ^ (-2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.neg_re]
  have h1 : 0 ≤ y := hy.le
  rcases le_or_gt 1 y with h | h
  · have : y ^ (-z.re) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith [hz.1])
    rw [Real.rpow_one] at this
    linarith [Real.rpow_nonneg h1 (-2 : ℝ)]
  · have : y ^ (-z.re) ≤ y ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy h.le (by linarith [hz.2])
    linarith

/-- **Hecke's step (abstract form).** The functional equation `Λ(s) = ε N^{1/2-s} Λ'(1-s)` of
the Mellin transforms gives `f(y) = ε N^{-1/2} y^{-1} g(1/(Ny))`. -/
theorem fricke_of_functionalEquation (f g : ℝ → ℂ) (Λ Λ' : ℂ → ℂ) (ε : ℂ) {N : ℝ} (hN : 0 < N)
    (hΛ : Differentiable ℂ Λ)
    (hfM : MellinConvergent f 2) (hgM : MellinConvergent g 2)
    (hfΛ : ∀ t : ℝ, mellin f ((2 : ℝ) + t * I) = Λ ((2 : ℝ) + t * I))
    (hgΛ : ∀ t : ℝ, mellin g ((2 : ℝ) + t * I) = Λ' ((2 : ℝ) + t * I))
    (hFE : ∀ s : ℂ, Λ s = ε * (N : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : Integrable fun t : ℝ => Λ ((2 : ℝ) + t * I))
    (hi' : Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * I))
    (hdec : DecaysInStrip Λ (-1) 2)
    (hfc : ∀ y : ℝ, 0 < y → ContinuousAt f y) (hgc : ∀ y : ℝ, 0 < y → ContinuousAt g y)
    {y : ℝ} (hy : 0 < y) :
    f y = ε * (N : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-1 : ℂ) * g (1 / (N * y)) := by
  have hx : 0 < 1 / (N * y) := by positivity
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  -- Mellin inversion for `f` and `g` on `Re s = 2`
  have hfV : VerticalIntegrable (mellin f) 2 := hi.congr (Eventually.of_forall fun t => (hfΛ t).symm)
  have hgV : VerticalIntegrable (mellin g) 2 := hi'.congr (Eventually.of_forall fun t => (hgΛ t).symm)
  have invf := mellinInv_mellin_eq 2 f hy hfM hfV (hfc y hy)
  have invg := mellinInv_mellin_eq 2 g hx hgM hgV (hgc _ hx)
  have hmf : mellinInv 2 (mellin f) y = mellinInv 2 Λ y := by
    unfold mellinInv; congr 1; congr 1; funext t; rw [hfΛ t]
  have hmg : mellinInv 2 (mellin g) (1 / (N * y)) = mellinInv 2 Λ' (1 / (N * y)) := by
    unfold mellinInv; congr 1; congr 1; funext t; rw [hgΛ t]
  -- the integrand and its properties
  set Φ : ℂ → ℂ := fun z => (y : ℂ) ^ (-z) * Λ z with hΦ
  have hΦd : Differentiable ℂ Φ := by
    intro z
    exact (differentiableAt_neg_iff.mpr differentiableAt_id).const_cpow
      (Or.inl (by exact_mod_cast hy.ne')) |>.mul (hΛ z)
  have hΦ2 : Integrable fun t : ℝ => Φ ((2 : ℝ) + t * I) := by
    refine hi.bdd_mul (c := y + y ^ (-2 : ℝ)) ?_ (Eventually.of_forall fun t => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop (disch := assumption)))
    · exact norm_cpow_le_of_strip hy (by norm_num)
  have hFEline : ∀ t : ℝ, Λ ((-1 : ℝ) + t * I) =
      ε * (N : ℂ) ^ ((3 / 2 : ℂ) - t * I) * Λ' ((2 : ℝ) + (-t : ℝ) * I) := by
    intro t; rw [hFE]; congr 3 <;> push_cast <;> ring
  have hΦm1 : Integrable fun t : ℝ => Φ ((-1 : ℝ) + t * I) := by
    have hneg : Integrable fun t : ℝ => Λ' ((2 : ℝ) + (-t : ℝ) * I) := hi'.comp_neg
    have hb := hneg.const_mul ε
    have hb2 := hb.bdd_mul (c := (y + y ^ (-2 : ℝ)) * N ^ (3 / 2 : ℝ))
      (f := fun t : ℝ => (y : ℂ) ^ (-((-1 : ℝ) + t * I)) * (N : ℂ) ^ ((3 / 2 : ℂ) - t * I))
      (Continuous.aestronglyMeasurable (by fun_prop (disch := assumption))) (Eventually.of_forall fun t => ?_)
    · refine hb2.congr (Eventually.of_forall fun t => ?_)
      simp only [hΦ, hFEline]; ring
    · rw [norm_mul]
      have h1 := norm_cpow_le_of_strip hy (z := (-1 : ℝ) + t * I) (by norm_num)
      have h2 : ‖(N : ℂ) ^ ((3 / 2 : ℂ) - t * I)‖ = N ^ (3 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN]; simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN.le _)
  have hΦdec : DecaysInStrip Φ (-1) 2 := by
    unfold DecaysInStrip at hdec ⊢
    have hC := hdec.norm.const_mul (y + y ^ (-2 : ℝ))
    rw [norm_zero, mul_zero] at hC
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [inf_le_right (a := comap (fun z : ℂ => |z.im|) atTop)
      (mem_principal_self ([[(-1 : ℝ), 2]] ×ℂ univ))] with z hz
    simp only [mem_reProdIm, mem_univ, and_true] at hz
    rw [Set.uIcc_of_le (by norm_num)] at hz
    simp only [hΦ, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cpow_le_of_strip hy hz) (norm_nonneg _)
  -- shift the line from `Re s = 2` to `Re s = -1`
  have hshift := integral_vertical_shift hΦd hΦm1 hΦ2 hΦdec
  -- on `Re s = -1`: the functional equation and `t ↦ -t`
  have hline : ∫ t : ℝ, Φ ((-1 : ℝ) + t * I) =
      ε * (N : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-1 : ℂ) *
        ∫ t : ℝ, ((1 / (N * y) : ℝ) : ℂ) ^ (-((2 : ℝ) + t * I)) * Λ' ((2 : ℝ) + t * I) := by
    rw [← integral_neg_eq_self, ← MeasureTheory.integral_const_mul]
    congr 1; funext t
    simp only [hΦ, hFEline, neg_neg]
    rw [cpow_ofReal_pos hy, cpow_ofReal_pos hN, cpow_ofReal_pos hN, cpow_ofReal_pos hy,
      cpow_ofReal_pos hx]
    have hlog : Real.log (1 / (N * y)) = -(Real.log N + Real.log y) := by
      rw [one_div, Real.log_inv, Real.log_mul hN.ne' hy.ne']
    rw [hlog]
    have key : ∀ (a b c d e L : ℂ), a + b = c + d + e →
        Complex.exp a * (ε * Complex.exp b * L) =
          ε * Complex.exp c * Complex.exp d * (Complex.exp e * L) := by
      intro a b c d e L h
      have : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d * Complex.exp e := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, h]
      linear_combination (ε * L) * this
    push_cast
    refine key _ _ _ _ _ _ ?_
    ring
  -- assemble
  rw [← invf, hmf]
  unfold mellinInv
  have h1 : ∫ t : ℝ, (y : ℂ) ^ (-(((2 : ℝ) : ℂ) + t * I)) • Λ (((2 : ℝ) : ℂ) + t * I) =
      ∫ t : ℝ, Φ ((2 : ℝ) + t * I) := rfl
  rw [h1, ← hshift, hline, ← invg, hmg]
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul]
  ring

end Artin1951
