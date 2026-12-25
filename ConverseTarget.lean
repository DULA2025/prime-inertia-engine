/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.AAC
import Artin1951.BesselK0
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The converse-theorem target

If `ρ` is automorphic, it corresponds to an even Maass cusp form of level `1951`, character `χ`
and Laplace eigenvalue `1/4`, with Fourier expansion
`W(x + iy) = ∑_{n ≠ 0} a(|n|) √y K₀(2π|n|y) e(nx)`, `a(n)` the coefficients of `L(ρ, s)`.
This file states that conclusion and the converse theorem that would give it:

* `maassW A z`: the series above, for the coefficients `A.LFunction n`;
* `IsMaassForm1951 A`: `W(γz) = χ(d) W(z)` for every `γ = [[a, b], [c, d]] ∈ Γ₀(1951)`;
* `WeilConverse1951`: Artin's conjecture (`Statements.artin_holomorphy`, which also covers the
  twists by Dirichlet characters, `artin_twist_dirichlet`) implies `IsMaassForm1951 A` for every
  `A` with `IsRho1951`. A statement only.

Proved here: `maassW_T_smul`, invariance under `T = [[1, 1], [0, 1]]`, which holds term by term.
The rest of `Γ₀(1951)` needs Hecke's argument (the functional equation of `L(ρ, s)` gives the
Fricke involution) and Weil's (the twisted functional equations give the remaining generators).

A Lean converse theorem for `GL₂` over number fields, in adelic form, exists in the Lean proof of
Fermat's Last Theorem (`LanglandsTunnell.Converse.exists_isArithGenuineCuspRealizable_of_isJLNice`,
github.com/anthropics/fermats-last-theorem, Lean 4.33.1); see `BLUEPRINT.md` for how it would be
used here. No `sorry`.
-/

namespace Artin1951

open UpperHalfPlane Complex

/-- `e(t) = exp(2πit)`. -/
noncomputable def eAdd (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem eAdd_add_int (t : ℝ) (n : ℤ) : eAdd (n * (t + 1)) = eAdd (n * t) := by
  unfold eAdd
  have : (2 * (Real.pi : ℂ) * Complex.I * ((n * (t + 1) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * ((n * t : ℝ) : ℂ) + n * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

namespace ArtinRep2

variable (A : ArtinRep2)

/-- The `n`-th term of the Fourier expansion of the Maass form attached to `ρ`. -/
noncomputable def maassTerm (z : ℍ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else
    A.LFunction n.natAbs * (Real.sqrt z.im : ℂ) * (K0r (2 * Real.pi * |(n : ℝ)| * z.im) : ℂ) *
      eAdd (n * z.re)

/-- `W(z) = ∑_{n ≠ 0} a(|n|) √y K₀(2π|n|y) e(nx)`. -/
noncomputable def maassW (z : ℍ) : ℂ := ∑' n : ℤ, A.maassTerm z n

/-- The modularity that the converse theorem would give: `W(γz) = χ(d) W(z)` on `Γ₀(1951)`. -/
def IsMaassForm1951 : Prop :=
  ∀ γ ∈ CongruenceSubgroup.Gamma0 1951, ∀ z : ℍ,
    A.maassW (γ • z) = chi ((γ 1 1 : ℤ) : ZMod 1951) * A.maassW z

theorem maassTerm_T_smul (z : ℍ) (n : ℤ) :
    A.maassTerm (ModularGroup.T • z) n = A.maassTerm z n := by
  simp only [maassTerm, modular_T_smul, vadd_re, vadd_im]
  split_ifs
  · rfl
  · rw [add_comm (1 : ℝ) z.re, eAdd_add_int]

/-- `W(z + 1) = W(z)`. -/
theorem maassW_T_smul (z : ℍ) : A.maassW (ModularGroup.T • z) = A.maassW z := by
  simp only [maassW, maassTerm_T_smul]

end ArtinRep2

/-- **Converse-theorem target.** Artin's conjecture implies that `ρ` is the Galois
representation of an even Maass form of level `1951` and character `χ`. A statement only; not
proved here. -/
def WeilConverse1951 : Prop :=
  Statements.artin_holomorphy →
    ∀ A : ArtinRep2, A.IsRho1951 → A.IsMaassForm1951

end Artin1951
