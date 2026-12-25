/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.ConverseTarget
import Artin1951.K0Mellin

/-!
# Hecke's correspondence on the imaginary axis

For the Maass series `W(z) = ∑_{n ≠ 0} a(|n|) √y K₀(2π|n|y) e(nx)` attached to `ρ`, the Mellin
transform along the imaginary axis is the completed `L`-function:

`∫₀^∞ W(iy) y^{s - 1/2} dy/y = 2 (2π)^{-s} 2^{s-2} Γ(s/2)² L(ρ, s) = ½ π^{-s} Γ(s/2)² L(ρ, s)`

for real `s > 3/2` (`mellin_maassW_axis`). This is the identity that links the functional equation
of `L(ρ, s)` to the Fricke involution in Hecke's argument (step C6 of `BLUEPRINT.md`).

The proof: on the axis `e(nx) = 1`; each term has Mellin transform `(2π|n|)^{-s} 2^{s-2} Γ(s/2)²`
(`K0Mellin`); the sum and the integral are exchanged with `|a(n)| ≤ 2√n`; the terms `n` and `−n`
each give `L(ρ, s)`. No `sorry`.
-/

namespace Artin1951

open Real MeasureTheory Set UpperHalfPlane

theorem axis_integrand_eq {s c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    y ^ (s - 3 / 2) * (√y * K0r (c * y)) = c ^ (1 - s) * ((c * y) ^ (s - 1) * K0r (c * y)) := by
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hc.le hy.le]
  have h1 : y ^ (s - 3 / 2) * y ^ (1 / 2 : ℝ) = y ^ (s - 1) := by
    rw [← Real.rpow_add hy]; ring_nf
  have h2 : c ^ (1 - s) * c ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hc]; simp
  calc y ^ (s - 3 / 2) * (y ^ (1 / 2 : ℝ) * K0r (c * y))
      = (y ^ (s - 3 / 2) * y ^ (1 / 2 : ℝ)) * K0r (c * y) := by ring
    _ = (c ^ (1 - s) * c ^ (s - 1)) * (y ^ (s - 1) * K0r (c * y)) := by rw [h1, h2, one_mul]
    _ = c ^ (1 - s) * (c ^ (s - 1) * y ^ (s - 1) * K0r (c * y)) := by ring

theorem integrableOn_axis {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => y ^ (s - 3 / 2) * (√y * K0r (c * y))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => t ^ (s - 1) * K0r t) 0 hc).mpr
    (by rw [mul_zero]; exact integrableOn_rpow_mul_K0r hs)
  refine (h.const_mul (c ^ (1 - s))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (axis_integrand_eq hc hy).symm

/-- `∫₀^∞ y^{s-3/2} √y K₀(cy) dy = c^{-s} 2^{s-2} Γ(s/2)²`. -/
theorem integral_axis {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∫ y in Ioi 0, y ^ (s - 3 / 2) * (√y * K0r (c * y)) =
      c ^ (-s) * (2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => axis_integrand_eq hc hy),
    integral_const_mul, integral_comp_mul_left_Ioi (fun t => t ^ (s - 1) * K0r t) 0 hc, mul_zero,
    integral_rpow_mul_K0r hs, smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one c,
    ← Real.rpow_add hc]
  congr 2; ring

namespace ArtinRep2

variable (A : ArtinRep2)

/-- The terms of `W(iy)`: `a(|n|) √y K₀(2π|n|y)` for `n ≠ 0`. -/
noncomputable def axisTerm (y : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else A.LFunction n.natAbs * ((√y * K0r (2 * π * |(n : ℝ)| * y) : ℝ) : ℂ)

/-- `W(iy)` as a function of `y`. -/
noncomputable def Waxis (y : ℝ) : ℂ := ∑' n : ℤ, A.axisTerm y n

theorem maassTerm_eq_axisTerm (z : ℍ) (hz : z.re = 0) (n : ℤ) :
    A.maassTerm z n = A.axisTerm z.im n := by
  unfold maassTerm axisTerm
  split_ifs
  · rfl
  · rw [hz, mul_zero, eAdd, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    push_cast; ring

/-- On the imaginary axis `W` is `Waxis`. -/
theorem maassW_eq_Waxis (z : ℍ) (hz : z.re = 0) : A.maassW z = A.Waxis z.im := by
  simp only [maassW, Waxis, A.maassTerm_eq_axisTerm z hz]

/-- The Mellin constant `M(s) = 2^{s-2} Γ(s/2)²`. -/
noncomputable def melK (s : ℝ) : ℝ := 2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2

/-- The Mellin transform of one term. -/
noncomputable def axisMel (s : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else A.LFunction n.natAbs * (((2 * π * |(n : ℝ)|) ^ (-s) * melK s : ℝ) : ℂ)

theorem axisTerm_mul_eq (s y : ℝ) (n : ℤ) (hn : n ≠ 0) :
    ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.axisTerm y n =
      A.LFunction n.natAbs * ((y ^ (s - 3 / 2) * (√y * K0r (2 * π * |(n : ℝ)| * y)) : ℝ) : ℂ) := by
  rw [axisTerm, if_neg hn]; push_cast; ring

theorem integrableOn_axisTerm {s : ℝ} (hs : 0 < s) (n : ℤ) :
    IntegrableOn (fun y : ℝ => ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.axisTerm y n) (Ioi 0) := by
  by_cases hn : n = 0
  · simp [axisTerm, hn]
  have hc : 0 < 2 * π * |(n : ℝ)| := by
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    positivity
  have h := (integrableOn_axis hs hc).ofReal (𝕜 := ℂ)
  have h' := h.const_mul (A.LFunction n.natAbs)
  refine h'.congr ?_
  filter_upwards with y
  rw [A.axisTerm_mul_eq s y n hn]
  first | rfl | simp

theorem integral_axisTerm {s : ℝ} (hs : 0 < s) (n : ℤ) :
    ∫ y in Ioi 0, ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.axisTerm y n = A.axisMel s n := by
  by_cases hn : n = 0
  · simp [axisTerm, axisMel, hn]
  have hc : 0 < 2 * π * |(n : ℝ)| := by
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => A.axisTerm_mul_eq s y n hn),
    integral_const_mul, integral_complex_ofReal, integral_axis hs hc, axisMel, if_neg hn, melK]

theorem integral_norm_axisTerm {s : ℝ} (hs : 0 < s) (n : ℤ) :
    ∫ y in Ioi 0, ‖((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.axisTerm y n‖ = ‖A.axisMel s n‖ := by
  by_cases hn : n = 0
  · simp [axisTerm, axisMel, hn]
  have hc : 0 < 2 * π * |(n : ℝ)| := by
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    positivity
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y ^ (s - 3 / 2) * (√y * K0r (2 * π * |(n : ℝ)| * y)) :=
    fun y hy => mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _)
      (mul_nonneg (Real.sqrt_nonneg _) (K0r_nonneg _))
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
      rw [A.axisTerm_mul_eq s y n hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos y hy)]),
    integral_const_mul, integral_axis hs hc, axisMel, if_neg hn, norm_mul, Complex.norm_real,
    melK, Real.norm_of_nonneg (by positivity)]

/-- `‖axisMel s n‖ ≤ 2 (2π)^{-s} M(s) |n|^{1/2 - s}`. -/
theorem norm_axisMel_le {s : ℝ} (hs : 1 / 2 < s) (n : ℤ) :
    ‖A.axisMel s n‖ ≤ 2 * (2 * π) ^ (-s) * melK s * ((|(n : ℝ)|) ^ (s - 1 / 2))⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    have hM : 0 ≤ melK s := by unfold melK; positivity
    simp only [axisMel, if_true, norm_zero, Int.cast_zero, abs_zero]
    rw [Real.zero_rpow (by linarith), inv_zero, mul_zero]
  have hm : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hM : 0 ≤ melK s := by unfold melK; positivity
  have ha := A.norm_LFunction_le_two_sqrt n.natAbs
  have hnat : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hnat] at ha
  rw [axisMel, if_neg hn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) hm.le]
  have key : √|(n : ℝ)| * |(n : ℝ)| ^ (-s) = (|(n : ℝ)| ^ (s - 1 / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm, ← Real.rpow_neg hm.le]; ring_nf
  calc ‖A.LFunction n.natAbs‖ * ((2 * π) ^ (-s) * |(n : ℝ)| ^ (-s) * melK s)
      ≤ (2 * √|(n : ℝ)|) * ((2 * π) ^ (-s) * |(n : ℝ)| ^ (-s) * melK s) := by gcongr
    _ = 2 * (2 * π) ^ (-s) * melK s * (√|(n : ℝ)| * |(n : ℝ)| ^ (-s)) := by ring
    _ = _ := by rw [key]

theorem summable_abs_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℤ => ((|(n : ℝ)|) ^ p)⁻¹ := by
  have h := Real.summable_nat_rpow_inv.mpr hp
  apply Summable.of_nat_of_neg
  · refine h.congr fun k => ?_
    simp
  · refine h.congr fun k => ?_
    simp

theorem summable_norm_axisMel {s : ℝ} (hs : 3 / 2 < s) :
    Summable fun n : ℤ => ‖A.axisMel s n‖ :=
  ((summable_abs_rpow_inv (p := s - 1 / 2) (by linarith)).mul_left
    (2 * (2 * π) ^ (-s) * melK s)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (A.norm_axisMel_le (by linarith))

/-- `∫₀^∞ y^{s-3/2} W(iy) dy = ∑_{n ≠ 0} a(|n|) (2π|n|)^{-s} M(s)`. -/
theorem integral_Waxis_eq_tsum {s : ℝ} (hs : 3 / 2 < s) :
    ∫ y in Ioi 0, ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.Waxis y = ∑' n : ℤ, A.axisMel s n := by
  have hs0 : 0 < s := by linarith
  have hsum : Summable fun n : ℤ =>
      ∫ y in Ioi 0, ‖((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.axisTerm y n‖ := by
    simp only [A.integral_norm_axisTerm hs0]; exact A.summable_norm_axisMel hs
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun n => A.integrableOn_axisTerm hs0 n) hsum
  simp only [A.integral_axisTerm hs0] at h
  rw [h.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  rw [Waxis, tsum_mul_left]

theorem axisMel_eq {s : ℝ} (n : ℤ) :
    A.axisMel s n = (((2 * π) ^ (-s) * melK s : ℝ) : ℂ) *
      LSeries.term (fun m => A.LFunction m) s n.natAbs := by
  by_cases hn : n = 0
  · simp [axisMel, hn]
  have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hnat : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [axisMel, if_neg hn, LSeries.term_of_ne_zero hm, ← hnat,
    Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  have hc : ((((n.natAbs : ℕ) : ℝ) ^ s : ℝ) : ℂ) = ((n.natAbs : ℕ) : ℂ) ^ (s : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]; norm_cast
  have hne : ((n.natAbs : ℕ) : ℂ) ^ (s : ℂ) ≠ 0 := by
    rw [← hc]; exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) s).ne'
  push_cast
  rw [← hc] at hne ⊢
  field_simp

theorem lseriesSummable {s : ℝ} (hs : 3 / 2 < s) :
    LSeriesSummable (fun m => A.LFunction m) (s : ℂ) := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2) (by simpa using hs) ⟨2, fun n _ => ?_⟩
  have := A.norm_LFunction_le_two_sqrt n
  rw [Real.sqrt_eq_rpow] at this
  convert this using 2; norm_num

/-- `∑_{n ≠ 0} a(|n|) (2π|n|)^{-s} M(s) = 2 (2π)^{-s} M(s) L(ρ, s)`. -/
theorem tsum_axisMel {s : ℝ} (hs : 3 / 2 < s) :
    ∑' n : ℤ, A.axisMel s n =
      ((2 * ((2 * π) ^ (-s) * melK s) : ℝ) : ℂ) * _root_.LSeries (fun m => A.LFunction m) s := by
  set G : ℕ → ℂ := LSeries.term (fun m => A.LFunction m) s with hG
  have hL : HasSum G (_root_.LSeries (fun m => A.LFunction m) s) := (A.lseriesSummable hs).LSeriesHasSum
  have hL1 : HasSum (fun n => G (n + 1)) (_root_.LSeries (fun m => A.LFunction m) s) := by
    have := (hasSum_nat_add_iff' (f := G) 1).mpr hL
    simpa [hG] using this
  have hZ : HasSum (fun n : ℤ => G n.natAbs) (_root_.LSeries (fun m => A.LFunction m) s +
      _root_.LSeries (fun m => A.LFunction m) s) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa using hL
    · refine hL1.congr_fun fun n => ?_
      simp only [Int.natAbs_neg]; norm_cast
  have h := (hZ.mul_left (((2 * π) ^ (-s) * melK s : ℝ) : ℂ)).tsum_eq
  have hfun : (fun n : ℤ => (((2 * π) ^ (-s) * melK s : ℝ) : ℂ) * G n.natAbs) =
      fun n => A.axisMel s n := funext fun n => by rw [A.axisMel_eq, hG]
  rw [hfun] at h
  rw [h]; push_cast; ring

/-- **Hecke's correspondence on the imaginary axis.** For real `s > 3/2`,
`∫₀^∞ y^{s - 3/2} W(iy) dy = 2 (2π)^{-s} 2^{s-2} Γ(s/2)² L(ρ, s)`. -/
theorem mellin_Waxis {s : ℝ} (hs : 3 / 2 < s) :
    ∫ y in Ioi 0, ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.Waxis y =
      ((2 * ((2 * π) ^ (-s) * (2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2))) : ℝ) *
        _root_.LSeries (fun m => A.LFunction m) s := by
  rw [A.integral_Waxis_eq_tsum hs, A.tsum_axisMel hs, melK]

theorem two_mul_const (s : ℝ) :
    2 * ((2 * π) ^ (-s) * (2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2)) =
      (1 / 2) * (π ^ (-s) * Real.Gamma (s / 2) ^ 2) := by
  rw [Real.mul_rpow (by norm_num) Real.pi_pos.le]
  have h : (2 : ℝ) * 2 ^ (-s) * 2 ^ (s - 2) = 1 / 2 := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num), show -s + (s - 2) = (-2 : ℝ) by ring,
      Real.rpow_neg (by norm_num)]; norm_num
  calc 2 * (2 ^ (-s) * π ^ (-s) * (2 ^ (s - 2) * Real.Gamma (s / 2) ^ 2))
      = (2 * 2 ^ (-s) * 2 ^ (s - 2)) * (π ^ (-s) * Real.Gamma (s / 2) ^ 2) := by ring
    _ = _ := by rw [h]

/-- **The same, in terms of `W`.** For real `s > 3/2`,
`∫₀^∞ W(iy) y^{s - 1/2} dy/y = ½ π^{-s} Γ(s/2)² L(ρ, s)`, where `W(iy)` is `maassW` at `iy`. -/
theorem mellin_maassW_axis {s : ℝ} (hs : 3 / 2 < s) :
    ∫ y in Ioi 0, ((y ^ (s - 3 / 2) : ℝ) : ℂ) * A.Waxis y =
      (((1 / 2) * (π ^ (-s) * Real.Gamma (s / 2) ^ 2) : ℝ) : ℂ) *
        _root_.LSeries (fun m => A.LFunction m) s := by
  rw [A.mellin_Waxis hs, two_mul_const]

end ArtinRep2

end Artin1951
