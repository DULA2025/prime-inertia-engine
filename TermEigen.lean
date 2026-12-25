/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.BesselODE
import Artin1951.ResidualCert3
import Artin1951.ConverseTarget

/-!
# Each Fourier term of `W` is a Laplace eigenfunction (step C6b.6b, term level)

For `c > 0` the profile `ψ(y) = √y K₀(cy)` satisfies `ψ''(y) = (c² - 1/(4y²)) ψ(y)`
(`prof_second_deriv`), from the Bessel equation `z K₀'' + K₀' - z K₀ = 0` (`bessel_ode_integrals`).
With `e(nx)'' = -(2πn)² e(nx)` this gives, for `u_n(x, y) = a(|n|) √y K₀(2π|n|y) e(nx)`,

`y² (∂ₓ² u_n + ∂ᵧ² u_n) = -¼ u_n` for `y > 0` (`termXY_eigen`),

i.e. every term of `W` is an eigenfunction of the hyperbolic Laplacian `Δ = -y²(∂ₓ² + ∂ᵧ²)` with
eigenvalue `1/4`. Summing over `n` (differentiation of the series term by term) is the next step.
No `sorry`.
-/

namespace Artin1951

open Real Complex Filter Topology

/-- `ψ(t) = √t K₀(ct)`. -/
noncomputable def prof (c t : ℝ) : ℂ := (Real.sqrt t : ℂ) * K0 ((c * t : ℝ) : ℂ)

/-- `ψ'(t)`. -/
noncomputable def prof1 (c t : ℝ) : ℂ :=
  ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) * K0 ((c * t : ℝ) : ℂ) +
    (Real.sqrt t : ℂ) * ((c : ℂ) * K0d ((c * t : ℝ) : ℂ))

theorem hasDerivAt_K0_comp {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => K0 ((c * s : ℝ) : ℂ)) ((c : ℂ) * K0d ((c * t : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun u : ℝ => K0 (u : ℂ)) (K0d ((c * t : ℝ) : ℂ)) (c * t) :=
    (hasDerivAt_K0 (by simp; positivity)).comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have := h1.scomp t h2
  simpa [Function.comp_def, smul_eq_mul] using this

theorem hasDerivAt_K0d_comp {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => K0d ((c * s : ℝ) : ℂ)) ((c : ℂ) * K0dd ((c * t : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun u : ℝ => K0d (u : ℂ)) (K0dd ((c * t : ℝ) : ℂ)) (c * t) :=
    (hasDerivAt_K0d (by simp; positivity)).comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have := h1.scomp t h2
  simpa [Function.comp_def, smul_eq_mul] using this

theorem hasDerivAt_sqrt_c {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (Real.sqrt s : ℂ)) ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) t :=
  (Real.hasDerivAt_sqrt ht.ne').ofReal_comp

theorem hasDerivAt_inv_two_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ((1 / (2 * Real.sqrt s) : ℝ) : ℂ))
      ((-(1 / (4 * t * Real.sqrt t)) : ℝ) : ℂ) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h := ((Real.hasDerivAt_sqrt ht.ne').const_mul 2).inv (by positivity)
  have h' : HasDerivAt (fun s : ℝ => 1 / (2 * Real.sqrt s)) (-(1 / (4 * t * Real.sqrt t))) t := by
    convert h using 1
    · funext s; simp [one_div]
    · have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      field_simp
      rw [hst]; ring
  exact h'.ofReal_comp

theorem hasDerivAt_prof {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (prof c) (prof1 c t) t := by
  have := (hasDerivAt_sqrt_c ht).mul (hasDerivAt_K0_comp hc ht)
  exact this

/-- `ψ''(t)`. -/
noncomputable def prof2 (c t : ℝ) : ℂ :=
  ((-(1 / (4 * t * Real.sqrt t)) : ℝ) : ℂ) * K0 ((c * t : ℝ) : ℂ) +
    ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) * ((c : ℂ) * K0d ((c * t : ℝ) : ℂ)) +
    (((1 / (2 * Real.sqrt t) : ℝ) : ℂ) * ((c : ℂ) * K0d ((c * t : ℝ) : ℂ)) +
      (Real.sqrt t : ℂ) * ((c : ℂ) * ((c : ℂ) * K0dd ((c * t : ℝ) : ℂ))))

theorem hasDerivAt_prof1 {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (prof1 c) (prof2 c t) t := by
  have h1 := (hasDerivAt_inv_two_sqrt ht).mul (hasDerivAt_K0_comp hc ht)
  have h2 := (hasDerivAt_sqrt_c ht).mul ((hasDerivAt_K0d_comp hc ht).const_mul (c : ℂ))
  exact h1.add h2

/-- **`ψ'' = (c² - 1/(4t²)) ψ`.** -/
theorem prof2_eq {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    prof2 c t = ((c : ℂ) ^ 2 - 1 / (4 * (t : ℂ) ^ 2)) * prof c t := by
  have hB := bessel_ode_integrals (z := ((c * t : ℝ) : ℂ)) (by simp; positivity)
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  unfold prof2 prof
  generalize K0 ((c * t : ℝ) : ℂ) = k0 at hB ⊢
  generalize K0d ((c * t : ℝ) : ℂ) = k1 at hB ⊢
  generalize K0dd ((c * t : ℝ) : ℂ) = k2 at hB ⊢
  set r := Real.sqrt t with hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : (t : ℂ) = (r : ℂ) ^ 2 := by rw [← hst]; push_cast; ring
  push_cast at hB ⊢
  rw [ht'] at hB ⊢
  field_simp
  linear_combination (8 * (r : ℂ) ^ 2 * (c : ℂ)) * hB

theorem iteratedDeriv_two_prof {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    iteratedDeriv 2 (prof c) t = ((c : ℂ) ^ 2 - 1 / (4 * (t : ℂ) ^ 2)) * prof c t := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hev : deriv (prof c) =ᶠ[𝓝 t] prof1 c := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_prof hc hs).deriv
  rw [hev.deriv_eq, (hasDerivAt_prof1 hc ht).deriv, prof2_eq hc ht]

theorem hasDerivAt_eAdd (n x : ℝ) :
    HasDerivAt (fun s : ℝ => eAdd (n * s)) (2 * π * Complex.I * n * eAdd (n * x)) x := by
  unfold eAdd
  have h : HasDerivAt (fun s : ℝ => (2 * (π : ℂ) * Complex.I * ((n * s : ℝ) : ℂ)))
      (2 * π * Complex.I * n) x := by
    have := ((hasDerivAt_id x).ofReal_comp.const_mul (2 * (π : ℂ) * Complex.I * n))
    convert this using 1
    · funext s; simp; ring
    · simp
  convert h.cexp using 1; ring

theorem iteratedDeriv_two_eAdd (n x : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => eAdd (n * s)) x = -(2 * π * n) ^ 2 * eAdd (n * x) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  have h1 : deriv (fun s : ℝ => eAdd (n * s)) = fun s => 2 * π * Complex.I * n * eAdd (n * s) :=
    funext fun s => (hasDerivAt_eAdd n s).deriv
  rw [h1, ((hasDerivAt_eAdd n x).const_mul (2 * π * Complex.I * (n : ℂ))).deriv]
  push_cast
  rw [show (2 * (π : ℂ) * Complex.I * n) * (2 * π * Complex.I * n * eAdd (n * x)) =
    (2 * π * n) ^ 2 * Complex.I ^ 2 * eAdd (n * x) by ring, Complex.I_sq]
  ring

namespace ArtinRep2

variable (A : ArtinRep2)

/-- The `n`-th Fourier term of `W` as a function of `(x, y) ∈ ℝ²`. -/
noncomputable def termXY (n : ℤ) (x y : ℝ) : ℂ :=
  if n = 0 then 0 else
    A.LFunction n.natAbs * (Real.sqrt y : ℂ) * (K0r (2 * π * |(n : ℝ)| * y) : ℂ) * eAdd (n * x)

theorem termXY_eq (n : ℤ) (hn : n ≠ 0) (x y : ℝ) :
    A.termXY n x y = A.LFunction n.natAbs * eAdd (n * x) * prof (2 * π * |(n : ℝ)|) y := by
  rw [termXY, if_neg hn, prof, ← Residual.K0_ofReal]; ring

/-- **Each term of `W` is a Laplace eigenfunction:** `y² (∂ₓ² + ∂ᵧ²) u_n = -¼ u_n`. -/
theorem termXY_eigen (n : ℤ) {x y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ 2 * (iteratedDeriv 2 (fun s => A.termXY n s y) x +
      iteratedDeriv 2 (fun s => A.termXY n x s) y) = -(1 / 4) * A.termXY n x y := by
  by_cases hn : n = 0
  · simp [termXY, hn]
  have hc : 0 < 2 * π * |(n : ℝ)| := by
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    positivity
  have hx : (fun s => A.termXY n s y) =
      fun s => (A.LFunction n.natAbs * prof (2 * π * |(n : ℝ)|) y) * eAdd (n * s) := by
    funext s; rw [A.termXY_eq n hn]; ring
  have hyf : (fun s => A.termXY n x s) =
      fun s => (A.LFunction n.natAbs * eAdd (n * x)) * prof (2 * π * |(n : ℝ)|) s := by
    funext s; rw [A.termXY_eq n hn]
  rw [hx, hyf, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_eAdd, iteratedDeriv_two_prof hc hy, A.termXY_eq n hn]
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have habs : ((|(n : ℝ)| : ℝ) : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  push_cast at habs ⊢
  field_simp
  rw [habs]
  ring

end ArtinRep2

end Artin1951
