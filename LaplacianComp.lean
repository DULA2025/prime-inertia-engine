/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The Laplacian of a function composed with a holomorphic map (for step C6b.6c)

For `f : ℂ → F` of class `C²` at `g z` and `g` holomorphic at `z`,

`Δ (f ∘ g) z = |g'(z)|² · (Δ f)(g z)` (`laplacian_comp_analyticAt`),

with `Δ = ∂ₓ² + ∂ᵧ²` Mathlib's Laplacian on `ℂ`. The second-order chain rule gives
`D²(f∘g)(z)[v, v] = D²f(g z)[g'v, g'v] + Df(g z)[g'' v²]`; summing over `v = 1, i`, the second terms
cancel (`1 + i² = 0`) and the first sum is `|g'|²(D²f[1,1] + D²f[i,i])` (`bilin_rot_sum`).

Consequence for the hyperbolic Laplacian `y²Δ`: since `Im g(z) = Im z · |g'(z)|` for `g` a real
Möbius map such as the Fricke map, `y²Δ` commutes with `g`. No `sorry`.
-/

namespace Artin1951

open Complex InnerProductSpace Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `B(w, w) + B(wi, wi) = |w|² (B(1, 1) + B(i, i))` for any real bilinear map on `ℂ`. -/
theorem bilin_rot_sum (B : ℂ →L[ℝ] ℂ →L[ℝ] F) (w : ℂ) :
    B w w + B (w * I) (w * I) = (‖w‖ ^ 2) • (B 1 1 + B I I) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, w = a • (1 : ℂ) + b • I :=
    ⟨w.re, w.im, by apply Complex.ext <;> simp⟩
  have hwI : (a • (1 : ℂ) + b • I) * I = (-b) • (1 : ℂ) + a • I := by
    apply Complex.ext <;> simp
  have hn : ‖a • (1 : ℂ) + b • I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hwI, hn]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  module

/-- The real derivative of a holomorphic map is multiplication by `g'`. -/
theorem fderiv_real_of_differentiableAt {g : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ g w) :
    fderiv ℝ g w = deriv g w • ContinuousLinearMap.id ℝ ℂ := by
  have := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [this.fderiv]
  ext v
  simp [mul_comm]

/-- **`Δ (f ∘ g) = |g'|² (Δ f) ∘ g`** for `g` holomorphic. -/
theorem laplacian_comp_analyticAt {f : ℂ → F} {g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z) :
    Laplacian.laplacian (f ∘ g) z = (‖deriv g z‖ ^ 2) • Laplacian.laplacian f (g z) := by
  have hgR : ContDiffAt ℝ 2 g z := (hg.contDiffAt (n := 2)).restrict_scalars ℝ
  have hgA : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w := hg.eventually_analyticAt
  -- `f` is differentiable near `g z`, hence along `g` near `z`
  have hfd : ∀ᶠ u in 𝓝 (g z), DifferentiableAt ℝ f u := by
    filter_upwards [hf.eventually (by norm_num)] with u hu
    exact hu.differentiableAt (by norm_num)
  have hfd' : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (g w) := hg.continuousAt.eventually hfd
  -- the first derivative of `f ∘ g` near `z`
  have key : fderiv ℝ (f ∘ g) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ f (g w)).comp (deriv g w • ContinuousLinearMap.id ℝ ℂ) := by
    filter_upwards [hfd', hgA] with w h1 h2
    rw [fderiv_comp w h1 (h2.differentiableAt.restrictScalars ℝ),
      fderiv_real_of_differentiableAt h2.differentiableAt]
  -- derivatives of the two factors
  have hA : HasFDerivAt (fun w => fderiv ℝ f (g w))
      ((fderiv ℝ (fderiv ℝ f) (g z)).comp (fderiv ℝ g z)) z := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g z) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp z (hgR.differentiableAt (by norm_num)).hasFDerivAt
  have hD : DifferentiableAt ℂ (deriv g) z := hg.deriv.differentiableAt
  have hB : HasFDerivAt (fun w => deriv g w • ContinuousLinearMap.id ℝ ℂ)
      (((fderiv ℂ (deriv g) z).restrictScalars ℝ).smulRight (ContinuousLinearMap.id ℝ ℂ)) z :=
    HasFDerivAt.smul_const (F := ℂ →L[ℝ] ℂ) (hD.hasFDerivAt.restrictScalars ℝ)
      (ContinuousLinearMap.id ℝ ℂ)
  have hC := hA.clm_comp hB
  have h2 : fderiv ℝ (fderiv ℝ (f ∘ g)) z = _ := (hC.congr_of_eventuallyEq key).fderiv
  have hdg : fderiv ℝ g z = deriv g z • ContinuousLinearMap.id ℝ ℂ :=
    fderiv_real_of_differentiableAt hg.differentiableAt
  have hD2 : ∀ v : ℂ, fderiv ℂ (deriv g) z v = v * deriv (deriv g) z := by
    intro v; rw [hD.hasDerivAt.hasFDerivAt.fderiv]; simp
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hdg,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars', hD2]
  have hrot := bilin_rot_sum (fderiv ℝ (fderiv ℝ f) (g z)) (deriv g z)
  have e1 : (1 : ℂ) * deriv (deriv g) z * 1 = -(I * deriv (deriv g) z * I) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [e1, map_neg, mul_one, ← hrot]
  abel

end Artin1951
