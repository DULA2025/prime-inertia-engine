/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.BesselK0
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Mellin transform of `K₀`

`∫₀^∞ t^{s-1} K₀(t) dt = 2^{s-2} Γ(s/2)²` for real `s > 0` (`integral_rpow_mul_K0r`).

Route: `K₀(t) = ½ ∫₀^∞ x⁻¹ e^{-x - t²/(4x)} dx` (`K0r_eq_half_integral`, from the definition by
evenness of `cosh` and the substitution `u = log(2x/t)`); then exchange the integrals and use
the Gamma integrals in `t` and in `x`.

This is the identity behind Hecke's correspondence for Maass forms: the Mellin transform of
`√y K₀(2πny)` is `(2πn)^{-s} 2^{s-2} Γ(s/2)²`, so that `W(iy)` has Mellin transform
`½ π^{-s} Γ(s/2)² L(ρ, s)`. No `sorry`.
-/

namespace Artin1951

open Real MeasureTheory Set

theorem K0r_eq_half_integral_line {t : ℝ} :
    K0r t = (1 / 2) * ∫ u, Real.exp (-t * Real.cosh u) := by
  have h := integral_comp_abs (f := fun u => Real.exp (-t * Real.cosh u))
  simp only [Real.cosh_abs] at h
  rw [h, K0r]; ring

theorem cosh_log_sub {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    t * Real.cosh (Real.log x - Real.log (t / 2)) = x + t ^ 2 / (4 * x) := by
  rw [Real.cosh_eq, Real.exp_sub, Real.exp_log hx, Real.exp_log (by positivity), neg_sub,
    Real.exp_sub, Real.exp_log hx, Real.exp_log (by positivity)]
  field_simp; ring

/-- `K₀(t) = ½ ∫₀^∞ x⁻¹ e^{-x - t²/(4x)} dx` for `t > 0`. -/
theorem K0r_eq_half_integral {t : ℝ} (ht : 0 < t) :
    K0r t = (1 / 2) * ∫ x in Ioi 0, x⁻¹ * Real.exp (-x - t ^ 2 / (4 * x)) := by
  rw [K0r_eq_half_integral_line]
  congr 1
  have h1 : ∫ u, Real.exp (-t * Real.cosh u) =
      ∫ u, Real.exp (-t * Real.cosh (u - Real.log (t / 2))) :=
    (integral_sub_right_eq_self (fun u => Real.exp (-t * Real.cosh u)) (Real.log (t / 2))).symm
  rw [h1, ← integral_comp_log_Ioi_zero (fun u => Real.exp (-t * Real.cosh (u - Real.log (t / 2))))]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [neg_mul, cosh_log_sub ht hx]; ring

/-- The inner Gamma integral: `∫₀^∞ t^{s-1} e^{-t²/(4x)} dt = ½ (4x)^{s/2} Γ(s/2)`. -/
theorem integral_rpow_mul_exp_neg_sq_div {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ∫ t in Ioi 0, t ^ (s - 1) * Real.exp (-(1 / (4 * x)) * t ^ (2 : ℝ)) =
      (4 * x) ^ (s / 2) * (1 / 2) * Real.Gamma (s / 2) := by
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by positivity)]
  have : (-(s - 1 + 1) / 2) = -(s / 2) := by ring
  rw [this, show (s - 1 + 1) / 2 = s / 2 by ring, Real.rpow_neg (by positivity), one_div,
    Real.inv_rpow (by positivity), inv_inv]

/-- The integrand on `(0, ∞)²` after writing `K₀` as an integral. -/
noncomputable def kerK0 (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * (p.1⁻¹ * Real.exp (-p.1)) * (p.2 ^ (s - 1) * Real.exp (-(1 / (4 * p.1)) * p.2 ^ (2 : ℝ)))

theorem kerK0_val {s : ℝ} (hs : 0 < s) : ∀ x ∈ Ioi (0 : ℝ), ∫ t in Ioi 0, kerK0 s (x, t) =
    (1 / 4 * 4 ^ (s / 2) * Real.Gamma (s / 2)) * (x ^ (s / 2 - 1) * Real.exp (-x)) := by
  intro x hx
  have hx : (0 : ℝ) < x := hx
  simp only [kerK0]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_sq_div hs hx,
    Real.mul_rpow (by norm_num) hx.le, Real.rpow_sub hx, Real.rpow_one]
  field_simp
  all_goals norm_num

theorem rpow_mul_K0r_eq {s : ℝ} : ∀ t ∈ Ioi (0 : ℝ), t ^ (s - 1) * K0r t = ∫ x in Ioi 0, kerK0 s (x, t) := by
  intro t ht
  have ht : (0 : ℝ) < t := ht
  rw [K0r_eq_half_integral ht, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [kerK0]
  rw [show (t : ℝ) ^ (2 : ℝ) = t ^ 2 by norm_cast, show -x - t ^ 2 / (4 * x) =
    -x + -(1 / (4 * x)) * t ^ 2 by ring, Real.exp_add]
  ring

theorem measurable_kerK0 (s : ℝ) : Measurable (kerK0 s) := by
  unfold kerK0; fun_prop

theorem integrable_kerK0 {s : ℝ} (hs : 0 < s) :
    Integrable (kerK0 s) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff (measurable_kerK0 s).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : (0 : ℝ) < x := hx
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s - 1) (p := 2) (b := 1 / (4 * x))
      (by linarith) (by norm_num) (by positivity))
    simp only [kerK0]
    exact this.const_mul _
  · have hG : IntegrableOn (fun x : ℝ => x ^ (s / 2 - 1) * Real.exp (-x)) (Ioi 0) := by
      have := Real.GammaIntegral_convergent (s := s / 2) (by positivity)
      refine this.congr_fun (fun x _ => by ring) measurableSet_Ioi
    refine (hG.const_mul (1 / 4 * 4 ^ (s / 2) * Real.Gamma (s / 2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← kerK0_val hs x hx]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have hx' : (0 : ℝ) < x := hx
    have ht : (0 : ℝ) < t := ht
    simp only [kerK0]
    rw [Real.norm_of_nonneg (by positivity)]

/-- `t^{s-1} K₀(t)` is integrable on `(0, ∞)` for `s > 0`. -/
theorem integrableOn_rpow_mul_K0r {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * K0r t) (Ioi 0) := by
  refine ((integrable_kerK0 hs).integral_prod_right).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (rpow_mul_K0r_eq t ht).symm

/-- **`∫₀^∞ t^{s-1} K₀(t) dt = 2^{s-2} Γ(s/2)²`** for `s > 0`. -/
theorem integral_rpow_mul_K0r {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi 0, t ^ (s - 1) * K0r t = 2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2 := by
  calc ∫ t in Ioi 0, t ^ (s - 1) * K0r t
      = ∫ t in Ioi 0, ∫ x in Ioi 0, kerK0 s (x, t) :=
        setIntegral_congr_fun measurableSet_Ioi rpow_mul_K0r_eq
    _ = ∫ x in Ioi 0, ∫ t in Ioi 0, kerK0 s (x, t) := (integral_integral_swap (f := fun x t => kerK0 s (x, t)) (integrable_kerK0 hs)).symm
    _ = ∫ x in Ioi 0, (1 / 4 * 4 ^ (s / 2) * Real.Gamma (s / 2)) *
          (x ^ (s / 2 - 1) * Real.exp (-x)) := setIntegral_congr_fun measurableSet_Ioi (kerK0_val hs)
    _ = 2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2 := by
        rw [integral_const_mul, Real.Gamma_eq_integral (by positivity)]
        have h4 : (4 : ℝ) ^ (s / 2) = 2 ^ s := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; ring_nf
        have h2 : (2 : ℝ) ^ (s - 2) = 2 ^ s / 4 := by
          rw [Real.rpow_sub (by norm_num)]; norm_num
        rw [h4, h2]
        have : ∫ x in Ioi 0, x ^ (s / 2 - 1) * Real.exp (-x) =
            ∫ x in Ioi 0, Real.exp (-x) * x ^ (s / 2 - 1) :=
          setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring)
        rw [this]; ring

end Artin1951
