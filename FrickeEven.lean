/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.FrickeAxis

/-!
# Evenness, and the Fricke difference (steps C6b.5 and C6b.6 set-up)

**C6b.5 for even forms.** `W(-x + iy) = W(x + iy)` (`maassW_refl`): the coefficient of `e(nx)` is
`a(|n|)√y K₀(2π|n|y)`, the same for `n` and `-n`. So the `x`-derivative of `W` vanishes on the
imaginary axis, and the second functional equation (with `Γ_ℝ(s+1)²`) that Hecke's argument needs
for odd forms is not needed here: `ρ` is even.

**C6b.6 set-up.** The Fricke map `z ↦ -1/(1951 z)` commutes with the reflection
`z ↦ -conj z` (`fricke_refl`), so `z ↦ W(-1/(1951 z))` is even too, and so is
`F(z) = W(z) - ε conj W(-1/(1951 z))` (`frickeDiff_refl`). Under the hypotheses of `fricke_axis`,
`F` vanishes on the imaginary axis (`frickeDiff_axis`). The remaining step of C6b.6 is that an even
eigenfunction of the hyperbolic Laplacian (eigenvalue `1/4`) vanishing on the imaginary axis vanishes
identically; that statement is recorded as `EvenEigenfunctionVanishes` and is not proved here.
No `sorry`.
-/

namespace Artin1951

open Complex UpperHalfPlane

/-- The reflection `z ↦ -conj z` of `ℍ`. -/
def refl (z : ℍ) : ℍ := ⟨-(starRingEnd ℂ) (z : ℂ), by simpa using z.im_pos⟩

@[simp] theorem refl_re (z : ℍ) : (refl z).re = -z.re := by
  change (-(starRingEnd ℂ) (z : ℂ)).re = -(z : ℂ).re
  simp
@[simp] theorem refl_im (z : ℍ) : (refl z).im = z.im := by
  change (-(starRingEnd ℂ) (z : ℂ)).im = (z : ℂ).im
  simp

/-- The Fricke map `z ↦ -1/(N z)` of `ℍ`, `N > 0`. -/
noncomputable def fricke (N : ℝ) (hN : 0 < N) (z : ℍ) : ℍ :=
  ⟨-1 / ((N : ℂ) * z), by
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    have hn : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr hz
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
    have : 0 < N * (z : ℂ).im := mul_pos hN z.im_pos
    rw [neg_div, neg_neg]; positivity⟩

theorem fricke_coe (N : ℝ) (hN : 0 < N) (z : ℍ) : ((fricke N hN z : ℍ) : ℂ) = -1 / ((N : ℂ) * z) :=
  rfl

/-- Reflection commutes with the Fricke map. -/
theorem fricke_refl (N : ℝ) (hN : 0 < N) (z : ℍ) :
    fricke N hN (refl z) = refl (fricke N hN z) := by
  apply UpperHalfPlane.ext
  simp only [fricke_coe, refl, UpperHalfPlane.coe_mk, map_div₀, map_neg, map_one, map_mul,
    Complex.conj_ofReal]
  ring

namespace ArtinRep2

variable (A : ArtinRep2)

theorem maassTerm_refl (z : ℍ) (n : ℤ) : A.maassTerm (refl z) n = A.maassTerm z (-n) := by
  unfold maassTerm
  simp only [neg_eq_zero, Int.natAbs_neg, Int.cast_neg, abs_neg, refl_re, refl_im]
  split_ifs
  · rfl
  · congr 1; congr 1; ring

/-- **C6b.5 (even case).** `W(-x + iy) = W(x + iy)`. -/
theorem maassW_refl (z : ℍ) : A.maassW (refl z) = A.maassW z := by
  unfold maassW
  simp only [A.maassTerm_refl]
  exact (Equiv.neg ℤ).tsum_eq (fun n => A.maassTerm z n)

/-- `F(z) = W(z) - ε conj W(-1/(1951 z))`. -/
noncomputable def frickeDiff (ε : ℂ) (z : ℍ) : ℂ :=
  A.maassW z - ε * (starRingEnd ℂ) (A.maassW (fricke 1951 (by norm_num) z))

/-- `F` is even. -/
theorem frickeDiff_refl (ε : ℂ) (z : ℍ) : A.frickeDiff ε (refl z) = A.frickeDiff ε z := by
  simp only [frickeDiff, fricke_refl, maassW_refl]

theorem fricke_ipt {y : ℝ} (hy : 0 < y) :
    fricke 1951 (by norm_num) (ipt y hy) = ipt (1 / (1951 * y)) (by positivity) := by
  apply UpperHalfPlane.ext
  simp only [fricke_coe, ipt, UpperHalfPlane.coe_mk]
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  rw [Complex.I_sq]

/-- Under the hypotheses of `fricke_axis`, `F` vanishes on the imaginary axis. -/
theorem frickeDiff_axis {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : MeasureTheory.Integrable fun t : ℝ => Λ ((2 : ℝ) + t * Complex.I))
    (hi' : MeasureTheory.Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * Complex.I))
    (hdec : DecaysInStrip Λ (-1) 2) {y : ℝ} (hy : 0 < y) :
    A.frickeDiff ε (ipt y hy) = 0 := by
  have h := A.fricke_axis ε hΛ hΛc hΛ'c hFE hi hi' hdec hy
  have h1 : A.maassW (ipt y hy) = A.Waxis y := by
    rw [A.maassW_eq_Waxis _ (ipt_re y hy), ipt_im]
  have h2 : A.maassW (ipt (1 / (1951 * y)) (by positivity)) = A.Waxis (1 / (1951 * y)) := by
    rw [A.maassW_eq_Waxis _ (ipt_re _ _), ipt_im]
  rw [frickeDiff, fricke_ipt hy, h1, h2, h, sub_self]

end ArtinRep2

/-- **The remaining analytic input of C6b.6** (not proved here): an even function on `ℍ` that is a
smooth eigenfunction of the hyperbolic Laplacian `y²(∂ₓ² + ∂ᵧ²)` and vanishes on the imaginary axis
vanishes identically. Stated for real and imaginary parts separately, with the Laplacian written
through `iteratedDeriv` in each variable. -/
def EvenEigenfunctionVanishes : Prop :=
  ∀ (F : ℝ → ℝ → ℝ) (lam : ℝ),
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => F p.1 p.2) →
    (∀ x y, 0 < y → F (-x) y = F x y) →
    (∀ x y, 0 < y → y ^ 2 * (iteratedDeriv 2 (fun t => F t y) x +
      iteratedDeriv 2 (fun t => F x t) y) = lam * F x y) →
    (∀ y, 0 < y → F 0 y = 0) →
    ∀ x y, 0 < y → F x y = 0

end Artin1951
