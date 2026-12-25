/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.HeckeMellinC
import Artin1951.FrickeShift

/-!
# The Fricke relation for `W` on the imaginary axis, from the functional equation (step C6b.4)

`fricke_axis`: if the completed `L`-function `Λ(s) = ½ π^{-s} Γ(s/2)² L(ρ, s)` continues to an
entire function, satisfies `Λ(s) = ε · 1951^{1/2-s} Λ̃(1 - s)` with `Λ̃(s) = conj Λ(conj s)` (the
completed `L`-function of the dual, whose coefficients are `conj a(n)`), is integrable on
`Re s = 2`, and tends to `0` as `|Im s| → ∞` uniformly for `-1 ≤ Re s ≤ 2`, then

`W(iy) = ε · conj W(i/(1951 y))` for every `y > 0`.

The hypotheses are exactly the inputs C3 (functional equation) and C5 (growth) of `BLUEPRINT.md`;
nothing else is assumed. The proof applies `fricke_of_functionalEquation` to `f(y) = y^{-1/2} W(iy)`
and `g = conj f`, whose Mellin transforms are `Λ` and `Λ̃` on `Re s > 3/2` (`mellin_fAx_eq`).
No `sorry`.
-/

namespace Artin1951

open Complex MeasureTheory Set Filter Topology Asymptotics

theorem conj_cpow_ofReal_pos {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (starRingEnd ℂ) ((t : ℂ) ^ w) = (t : ℂ) ^ ((starRingEnd ℂ) w) := by
  rw [cpow_ofReal_pos ht, cpow_ofReal_pos ht, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- `mellin (conj ∘ f) s = conj (mellin f (conj s))`. -/
theorem mellin_conj (f : ℝ → ℂ) (s : ℂ) :
    mellin (fun t => (starRingEnd ℂ) (f t)) s = (starRingEnd ℂ) (mellin f ((starRingEnd ℂ) s)) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht : (0 : ℝ) < t := ht
  simp only [smul_eq_mul, map_mul, conj_cpow_ofReal_pos ht, map_sub, Complex.conj_conj, map_one]

namespace ArtinRep2

variable (A : ArtinRep2)

theorem mellinConvergent_fAx {s : ℂ} (hs : 3 / 2 < s.re) : MellinConvergent A.fAx s :=
  mellinConvergent_of_isBigO_rpow_exp (a := 2 * Real.pi) (b := 3 / 2) (by positivity)
    (A.continuousOn_fAx.locallyIntegrableOn measurableSet_Ioi) A.fAx_isBigO_top A.fAx_isBigO_bot hs

theorem mellinConvergent_conj_fAx {s : ℂ} (hs : 3 / 2 < s.re) :
    MellinConvergent (fun t => (starRingEnd ℂ) (A.fAx t)) s := by
  refine mellinConvergent_of_isBigO_rpow_exp (a := 2 * Real.pi) (b := 3 / 2) (by positivity)
    ((Complex.continuous_conj.comp_continuousOn A.continuousOn_fAx).locallyIntegrableOn
      measurableSet_Ioi) ?_ ?_ hs
  · refine isBigO_norm_left.mp ?_
    simpa only [Complex.norm_conj] using A.fAx_isBigO_top.norm_left
  · refine isBigO_norm_left.mp ?_
    simpa only [Complex.norm_conj] using A.fAx_isBigO_bot.norm_left

theorem continuousAt_fAx {y : ℝ} (hy : 0 < y) : ContinuousAt A.fAx y :=
  A.continuousOn_fAx.continuousAt (Ioi_mem_nhds hy)

/-- **Step C6b.4: the Fricke relation on the imaginary axis.** Under the functional equation and
the growth hypotheses (C3, C5), `W(iy) = ε · conj W(i/(1951 y))`. -/
theorem fricke_axis {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : Integrable fun t : ℝ => Λ ((2 : ℝ) + t * I))
    (hi' : Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * I))
    (hdec : DecaysInStrip Λ (-1) 2) {y : ℝ} (hy : 0 < y) :
    A.Waxis y = ε * (starRingEnd ℂ) (A.Waxis (1 / (1951 * y))) := by
  have h2 : ∀ t : ℝ, 3 / 2 < (((2 : ℝ) : ℂ) + t * I).re := by intro t; simp; norm_num
  have h := fricke_of_functionalEquation A.fAx (fun t => (starRingEnd ℂ) (A.fAx t)) Λ Λ' ε
    (N := 1951) (by norm_num) hΛ (A.mellinConvergent_fAx (by norm_num))
    (A.mellinConvergent_conj_fAx (by norm_num))
    (fun t => by rw [A.mellin_fAx_eq (h2 t), hΛc _ (h2 t)])
    (fun t => by
      rw [mellin_conj, A.mellin_fAx_eq (by simpa using h2 t), hΛ'c _ (h2 t)])
    hFE hi hi' hdec (fun y hy => A.continuousAt_fAx hy)
    (fun y hy => (Complex.continuous_conj.continuousAt).comp (A.continuousAt_fAx hy)) hy
  have hx : (0 : ℝ) < 1 / (1951 * y) := by positivity
  simp only [fAx, map_mul, Complex.conj_ofReal] at h
  -- `y^{-1/2} W(iy) = ε 1951^{-1/2} y^{-1} (1951 y)^{1/2} conj W(i/(1951 y))`
  have hpow : ((1951 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (y : ℂ) ^ (-1 : ℂ) *
      (((1 / (1951 * y)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [cpow_ofReal_pos (by norm_num), cpow_ofReal_pos hy, Real.rpow_def_of_pos hx,
      Real.rpow_def_of_pos hy, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    rw [show Real.log (1 / (1951 * y)) = -(Real.log 1951 + Real.log y) by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hy.ne']]
    push_cast; ring
  have hne : ((y ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hy _).ne'
  apply mul_left_cancel₀ hne
  rw [h, ← hpow]
  push_cast
  ring

end ArtinRep2

end Artin1951
