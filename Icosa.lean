/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.TableReduce
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The two-dimensional representation of `SL₂(𝔽₅)`

The binary icosahedral group `SL₂(𝔽₅)` has a faithful representation `ρ₀ : SL₂(𝔽₅) → SL₂(ℂ)` with
entries in `ℤ[ζ₅, 1/√5]`. This is the group-theoretic half of the lift of the projective
representation of `Gal(f₅)` ≅ `A₅` = `PSL₂(𝔽₅)`: every lift of conductor `1951` is `ρ₀ ∘ π` twisted
by a character, for a surjection `π` of a Galois group onto `SL₂(𝔽₅)`.

The table gives `√5·ρ₀(g)` for each of the `120` elements, in `ℤ[ζ₅]` (`Z4`). The kernel checks
`(√5ρ₀(g))(√5ρ₀(h)) = √5·(√5ρ₀(gh))` for all `14400` pairs, `det(√5ρ₀(g)) = 5`, and that distinct
elements have distinct matrices.

Main results:
* `rho0 : SL(2, ZMod 5) →* SL(2, ℂ)`;
* `rho0_injective`;
* `rho0_negOne : ρ₀(−1) = −1`.

No `sorry`; no `native_decide`.
-/

namespace Artin1951.Icosa

open Matrix Artin1951.TableReduce Artin1951.Residual

/-! ## Computable part -/

/-- Sum in `ℤ[ζ₅]`. -/
def addZ4 (x y : Z4) : Z4 := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

theorem ev_addZ4 (x y : Z4) : (addZ4 x y).ev = x.ev + y.ev := by
  simp only [addZ4, Z4.ev]; push_cast; ring

/-- A `2 × 2` matrix over `ℤ[ζ₅]`. -/
structure M2 where
  e00 : Z4
  e01 : Z4
  e10 : Z4
  e11 : Z4
deriving DecidableEq

/-- Matrix product. -/
def M2.mul (A B : M2) : M2 :=
  ⟨addZ4 (mulZ4 A.e00 B.e00) (mulZ4 A.e01 B.e10), addZ4 (mulZ4 A.e00 B.e01) (mulZ4 A.e01 B.e11),
   addZ4 (mulZ4 A.e10 B.e00) (mulZ4 A.e11 B.e10), addZ4 (mulZ4 A.e10 B.e01) (mulZ4 A.e11 B.e11)⟩

/-- Scalar multiple. -/
def M2.sc (c : Z4) (A : M2) : M2 := ⟨mulZ4 c A.e00, mulZ4 c A.e01, mulZ4 c A.e10, mulZ4 c A.e11⟩

/-- Determinant. -/
def M2.det (A : M2) : Z4 := subZ4 (mulZ4 A.e00 A.e11) (mulZ4 A.e01 A.e10)

/-- `√5 = 1 + 2(ζ + ζ⁴) = −1 − 2ζ² − 2ζ³`. -/
def s5 : Z4 := ⟨-1, 0, -2, -2⟩

/-- Entries `(a, b, c, d)` of a matrix over `𝔽₅`. -/
abbrev E := ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5

/-- Product of entry quadruples. -/
def mulE : E → E → E
  | (a, b, c, d), (e, f, g, h) => (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

/-- Determinant of an entry quadruple. -/
def detE : E → ZMod 5
  | (a, b, c, d) => a * d - b * c

def tab : List (E × M2) := [
  ((1, 0, 0, 1), ⟨⟨-1, 0, -2, -2⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -2, -2⟩⟩),
  ((0, 4, 1, 0), ⟨⟨0, 0, -1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨0, 0, 1, -1⟩⟩),
  ((1, 1, 0, 1), ⟨⟨2, 1, 2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, -1, -1, 1⟩⟩),
  ((4, 0, 0, 4), ⟨⟨1, 0, 2, 2⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 2, 2⟩⟩),
  ((0, 4, 1, 1), ⟨⟨-1, -1, -1, -2⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨0, 1, -1, 0⟩⟩),
  ((1, 4, 1, 0), ⟨⟨-1, -1, -1, -2⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩⟩),
  ((1, 2, 0, 1), ⟨⟨0, 2, 1, 2⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-2, -2, 0, -1⟩⟩),
  ((0, 1, 4, 0), ⟨⟨0, 0, 1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨0, 0, -1, 1⟩⟩),
  ((4, 4, 0, 4), ⟨⟨-2, -1, -2, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 1, 1, -1⟩⟩),
  ((4, 0, 1, 4), ⟨⟨-1, 1, 0, 0⟩, ⟨1, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨-2, -1, -1, -1⟩⟩),
  ((0, 4, 1, 2), ⟨⟨2, 1, 1, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨0, -1, 0, 1⟩, ⟨1, -1, 0, 0⟩⟩),
  ((1, 0, 1, 1), ⟨⟨2, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨1, -1, 0, 0⟩⟩),
  ((2, 4, 1, 0), ⟨⟨2, 1, 1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨1, -1, 0, 0⟩⟩),
  ((1, 3, 0, 1), ⟨⟨-2, -2, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 2, 1, 2⟩⟩),
  ((0, 1, 4, 4), ⟨⟨1, 1, 1, 2⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨0, -1, 1, 0⟩⟩),
  ((4, 1, 4, 0), ⟨⟨1, 1, 1, 2⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, 1, 0⟩⟩),
  ((4, 3, 0, 4), ⟨⟨0, -2, -1, -2⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 2, 0, 1⟩⟩),
  ((4, 4, 1, 0), ⟨⟨0, -1, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 1, 1, 2⟩⟩),
  ((4, 0, 2, 4), ⟨⟨1, 0, 0, -1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, -1⟩, ⟨1, 0, -1, 0⟩⟩),
  ((0, 4, 1, 3), ⟨⟨-1, 1, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨-2, -1, -1, -1⟩⟩),
  ((0, 4, 1, 4), ⟨⟨0, -1, 1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, 1, 2⟩⟩),
  ((1, 1, 1, 2), ⟨⟨-1, 1, 0, 0⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨-2, -1, -1, -1⟩⟩),
  ((2, 1, 1, 1), ⟨⟨-1, 1, 0, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨-2, -1, -1, -1⟩⟩),
  ((3, 4, 1, 0), ⟨⟨-1, 1, 0, 0⟩, ⟨-1, -1, -2, -1⟩, ⟨0, -1, 0, 1⟩, ⟨-2, -1, -1, -1⟩⟩),
  ((1, 4, 0, 1), ⟨⟨1, -1, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 1, 2, 0⟩⟩),
  ((1, 0, 4, 1), ⟨⟨1, -1, 0, 0⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨2, 1, 1, 1⟩⟩),
  ((0, 1, 4, 3), ⟨⟨-2, -1, -1, -1⟩, ⟨1, 1, 2, 1⟩, ⟨0, 1, 0, -1⟩, ⟨-1, 1, 0, 0⟩⟩),
  ((4, 0, 4, 4), ⟨⟨-2, -1, -1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, 1, 0, 0⟩⟩),
  ((3, 1, 4, 0), ⟨⟨-2, -1, -1, -1⟩, ⟨0, 1, 0, -1⟩, ⟨1, 1, 2, 1⟩, ⟨-1, 1, 0, 0⟩⟩),
  ((4, 2, 0, 4), ⟨⟨2, 2, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -2, -1, -2⟩⟩),
  ((4, 1, 0, 4), ⟨⟨-1, 1, 1, -1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-2, -1, -2, 0⟩⟩),
  ((4, 3, 1, 1), ⟨⟨0, 0, -1, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, -1⟩⟩),
  ((4, 4, 2, 1), ⟨⟨1, 2, 1, 1⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 1, 2⟩, ⟨-1, -2, -1, -1⟩⟩),
  ((4, 0, 3, 4), ⟨⟨1, 0, -1, 0⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨1, 0, 0, -1⟩⟩),
  ((1, 4, 2, 4), ⟨⟨1, 2, 1, 1⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, -1, 0⟩, ⟨-1, -2, -1, -1⟩⟩),
  ((1, 2, 1, 3), ⟨⟨0, -1, 1, 0⟩, ⟨-1, -1, -2, -1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 1, 1, 2⟩⟩),
  ((1, 3, 1, 4), ⟨⟨0, 0, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨0, 0, 1, -1⟩⟩),
  ((2, 3, 1, 2), ⟨⟨0, -1, 1, 0⟩, ⟨1, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨1, 1, 1, 2⟩⟩),
  ((3, 2, 1, 1), ⟨⟨0, -1, 1, 0⟩, ⟨0, -1, 0, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨1, 1, 1, 2⟩⟩),
  ((1, 1, 4, 0), ⟨⟨0, 1, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, -1, -1, -2⟩⟩),
  ((1, 0, 3, 1), ⟨⟨-1, 0, 0, 1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨-1, 0, 1, 0⟩⟩),
  ((0, 1, 4, 2), ⟨⟨1, -1, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨1, 1, 2, 1⟩, ⟨2, 1, 1, 1⟩⟩),
  ((0, 1, 4, 1), ⟨⟨0, 1, -1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨-1, -1, -1, -2⟩⟩),
  ((4, 4, 4, 3), ⟨⟨1, -1, 0, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨2, 1, 1, 1⟩⟩),
  ((3, 4, 4, 4), ⟨⟨1, -1, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨2, 1, 1, 1⟩⟩),
  ((2, 1, 4, 0), ⟨⟨1, -1, 0, 0⟩, ⟨1, 1, 2, 1⟩, ⟨0, 1, 0, -1⟩, ⟨2, 1, 1, 1⟩⟩),
  ((3, 1, 1, 4), ⟨⟨2, 1, 1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨1, -1, 0, 0⟩⟩),
  ((4, 2, 1, 2), ⟨⟨-1, -1, -1, -2⟩, ⟨0, -1, 0, 1⟩, ⟨-1, -1, -2, -1⟩, ⟨0, 1, -1, 0⟩⟩),
  ((4, 1, 1, 3), ⟨⟨2, 1, 1, 1⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨1, -1, 0, 0⟩⟩),
  ((4, 3, 2, 3), ⟨⟨-1, 0, 1, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-2, -1, -1, -1⟩, ⟨-1, 0, 0, 1⟩⟩),
  ((4, 4, 3, 2), ⟨⟨0, 1, 0, -1⟩, ⟨0, -1, 1, 0⟩, ⟨-1, -1, -1, -2⟩, ⟨-1, -1, -2, -1⟩⟩),
  ((1, 0, 2, 1), ⟨⟨-1, 0, 1, 0⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, -1⟩, ⟨-1, 0, 0, 1⟩⟩),
  ((2, 4, 3, 4), ⟨⟨0, 1, 0, -1⟩, ⟨-1, -1, -1, -2⟩, ⟨0, -1, 1, 0⟩, ⟨-1, -1, -2, -1⟩⟩),
  ((3, 3, 2, 4), ⟨⟨-1, 0, 1, 0⟩, ⟨-2, -1, -1, -1⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 0, 0, 1⟩⟩),
  ((2, 0, 1, 3), ⟨⟨0, 0, -1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 1, 0⟩, ⟨0, 0, 1, -1⟩⟩),
  ((2, 2, 1, 4), ⟨⟨-1, -1, -1, -2⟩, ⟨-1, -1, -2, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, -1, 0⟩⟩),
  ((3, 0, 1, 2), ⟨⟨0, 0, -1, 1⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨0, 0, 1, -1⟩⟩),
  ((1, 2, 4, 4), ⟨⟨0, 0, 1, -1⟩, ⟨1, 1, 2, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, -1, 1⟩⟩),
  ((1, 1, 3, 4), ⟨⟨-1, -2, -1, -1⟩, ⟨0, -1, 1, 0⟩, ⟨-1, -1, -1, -2⟩, ⟨1, 2, 1, 1⟩⟩),
  ((4, 1, 3, 1), ⟨⟨-1, -2, -1, -1⟩, ⟨-1, -1, -1, -2⟩, ⟨0, -1, 1, 0⟩, ⟨1, 2, 1, 1⟩⟩),
  ((4, 3, 4, 2), ⟨⟨0, 1, -1, 0⟩, ⟨1, 1, 2, 1⟩, ⟨0, 1, 0, -1⟩, ⟨-1, -1, -1, -2⟩⟩),
  ((4, 2, 4, 1), ⟨⟨0, 0, 1, -1⟩, ⟨0, 1, 0, -1⟩, ⟨1, 1, 2, 1⟩, ⟨0, 0, -1, 1⟩⟩),
  ((3, 2, 4, 3), ⟨⟨0, 1, -1, 0⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, -1, -1, -2⟩⟩),
  ((2, 3, 4, 4), ⟨⟨0, 1, -1, 0⟩, ⟨0, 1, 0, -1⟩, ⟨1, 1, 2, 1⟩, ⟨-1, -1, -1, -2⟩⟩),
  ((2, 1, 2, 4), ⟨⟨-1, -1, -2, -1⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, 0, -1⟩⟩),
  ((3, 1, 3, 3), ⟨⟨0, 1, 0, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨-1, -1, -2, -1⟩⟩),
  ((4, 2, 2, 0), ⟨⟨0, -1, 0, 1⟩, ⟨-2, -1, -1, -1⟩, ⟨1, -1, 0, 0⟩, ⟨1, 1, 2, 1⟩⟩),
  ((4, 1, 2, 2), ⟨⟨-1, -1, -2, -1⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, -1, 0⟩, ⟨0, 1, 0, -1⟩⟩),
  ((4, 3, 3, 0), ⟨⟨1, 1, 2, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨2, 1, 1, 1⟩, ⟨0, -1, 0, 1⟩⟩),
  ((1, 1, 2, 3), ⟨⟨0, -1, 0, 1⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 1, 2⟩, ⟨1, 1, 2, 1⟩⟩),
  ((2, 1, 3, 2), ⟨⟨1, 1, 2, 1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨0, -1, 0, 1⟩⟩),
  ((3, 1, 2, 1), ⟨⟨0, -1, 0, 1⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 2, 1⟩⟩),
  ((0, 3, 3, 4), ⟨⟨1, 1, 2, 1⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨0, -1, 0, 1⟩⟩),
  ((0, 2, 2, 4), ⟨⟨0, -1, 0, 1⟩, ⟨1, -1, 0, 0⟩, ⟨-2, -1, -1, -1⟩, ⟨1, 1, 2, 1⟩⟩),
  ((3, 3, 1, 3), ⟨⟨-1, -1, -1, -2⟩, ⟨1, 2, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨0, 1, -1, 0⟩⟩),
  ((2, 4, 4, 1), ⟨⟨-2, -1, -1, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 1, 0, 0⟩⟩),
  ((1, 3, 4, 3), ⟨⟨1, 1, 1, 2⟩, ⟨0, 1, 0, -1⟩, ⟨1, 1, 2, 1⟩, ⟨0, -1, 1, 0⟩⟩),
  ((1, 4, 4, 2), ⟨⟨-2, -1, -1, -1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨-1, 1, 0, 0⟩⟩),
  ((1, 2, 3, 2), ⟨⟨1, 0, -1, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨2, 1, 1, 1⟩, ⟨1, 0, 0, -1⟩⟩),
  ((2, 2, 3, 1), ⟨⟨1, 0, -1, 0⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨1, 0, 0, -1⟩⟩),
  ((3, 0, 4, 2), ⟨⟨0, 0, 1, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, -1, 1⟩⟩),
  ((3, 3, 4, 1), ⟨⟨1, 1, 1, 2⟩, ⟨1, 1, 2, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 1, 0⟩⟩),
  ((2, 0, 4, 3), ⟨⟨0, 0, 1, -1⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨0, 0, -1, 1⟩⟩),
  ((2, 3, 2, 1), ⟨⟨1, 0, 0, -1⟩, ⟨1, -1, 0, 0⟩, ⟨-2, -1, -1, -1⟩, ⟨1, 0, -1, 0⟩⟩),
  ((3, 4, 3, 1), ⟨⟨1, 1, 2, 1⟩, ⟨0, -1, 1, 0⟩, ⟨-1, -1, -1, -2⟩, ⟨0, -1, 0, 1⟩⟩),
  ((2, 1, 0, 3), ⟨⟨0, 0, 0, 0⟩, ⟨0, -2, -1, -2⟩, ⟨-2, -2, 0, -1⟩, ⟨0, 0, 0, 0⟩⟩),
  ((3, 1, 0, 2), ⟨⟨0, 0, 0, 0⟩, ⟨-2, -2, 0, -1⟩, ⟨0, -2, -1, -2⟩, ⟨0, 0, 0, 0⟩⟩),
  ((4, 2, 3, 3), ⟨⟨-1, 0, 0, 1⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨-1, 0, 1, 0⟩⟩),
  ((1, 4, 3, 3), ⟨⟨1, 1, 2, 1⟩, ⟨-1, -1, -1, -2⟩, ⟨0, -1, 1, 0⟩, ⟨0, -1, 0, 1⟩⟩),
  ((1, 2, 2, 0), ⟨⟨-1, -1, -2, -1⟩, ⟨1, -1, 0, 0⟩, ⟨-2, -1, -1, -1⟩, ⟨0, 1, 0, -1⟩⟩),
  ((1, 3, 2, 2), ⟨⟨1, 0, 0, -1⟩, ⟨-2, -1, -1, -1⟩, ⟨1, -1, 0, 0⟩, ⟨1, 0, -1, 0⟩⟩),
  ((2, 3, 3, 0), ⟨⟨-1, 0, 0, 1⟩, ⟨0, -1, 1, 0⟩, ⟨-1, -1, -1, -2⟩, ⟨-1, 0, 1, 0⟩⟩),
  ((3, 4, 2, 3), ⟨⟨-1, -1, -2, -1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 1, 0, -1⟩⟩),
  ((0, 3, 3, 2), ⟨⟨-1, 0, 0, 1⟩, ⟨-1, -1, -1, -2⟩, ⟨0, -1, 1, 0⟩, ⟨-1, 0, 1, 0⟩⟩),
  ((0, 2, 2, 1), ⟨⟨-1, -1, -2, -1⟩, ⟨-2, -1, -1, -1⟩, ⟨1, -1, 0, 0⟩, ⟨0, 1, 0, -1⟩⟩),
  ((3, 2, 3, 4), ⟨⟨-1, 0, 0, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 0, 1, 0⟩⟩),
  ((2, 4, 2, 2), ⟨⟨0, -1, 0, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, -1⟩, ⟨1, 1, 2, 1⟩⟩),
  ((1, 3, 3, 0), ⟨⟨0, 1, 0, -1⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨-1, -1, -2, -1⟩⟩),
  ((0, 3, 3, 1), ⟨⟨0, 1, 0, -1⟩, ⟨-1, 1, 0, 0⟩, ⟨2, 1, 1, 1⟩, ⟨-1, -1, -2, -1⟩⟩),
  ((2, 2, 4, 2), ⟨⟨1, 1, 1, 2⟩, ⟨-1, -2, -1, -1⟩, ⟨-1, -2, -1, -1⟩, ⟨0, -1, 1, 0⟩⟩),
  ((2, 0, 2, 3), ⟨⟨1, 2, 1, 1⟩, ⟨-2, -1, -1, -1⟩, ⟨1, -1, 0, 0⟩, ⟨-1, -2, -1, -1⟩⟩),
  ((2, 3, 0, 3), ⟨⟨0, 0, 0, 0⟩, ⟨-2, -1, -2, 0⟩, ⟨1, -1, -1, 1⟩, ⟨0, 0, 0, 0⟩⟩),
  ((3, 4, 0, 2), ⟨⟨0, 0, 0, 0⟩, ⟨0, 2, 1, 2⟩, ⟨2, 2, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩),
  ((2, 4, 0, 3), ⟨⟨0, 0, 0, 0⟩, ⟨2, 2, 0, 1⟩, ⟨0, 2, 1, 2⟩, ⟨0, 0, 0, 0⟩⟩),
  ((3, 3, 0, 2), ⟨⟨0, 0, 0, 0⟩, ⟨1, -1, -1, 1⟩, ⟨-2, -1, -2, 0⟩, ⟨0, 0, 0, 0⟩⟩),
  ((2, 0, 3, 3), ⟨⟨-1, -2, -1, -1⟩, ⟨-1, 1, 0, 0⟩, ⟨2, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩⟩),
  ((3, 2, 2, 0), ⟨⟨1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 1, 2⟩, ⟨1, 0, -1, 0⟩⟩),
  ((3, 0, 2, 2), ⟨⟨1, 2, 1, 1⟩, ⟨1, -1, 0, 0⟩, ⟨-2, -1, -1, -1⟩, ⟨-1, -2, -1, -1⟩⟩),
  ((0, 3, 3, 0), ⟨⟨-1, -2, -1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨1, 2, 1, 1⟩⟩),
  ((0, 2, 2, 3), ⟨⟨1, 0, 0, -1⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, -1, 0⟩, ⟨1, 0, -1, 0⟩⟩),
  ((3, 0, 3, 2), ⟨⟨-1, -2, -1, -1⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 1, 0, 0⟩, ⟨1, 2, 1, 1⟩⟩),
  ((0, 3, 3, 3), ⟨⟨1, 0, -1, 0⟩, ⟨0, -1, 1, 0⟩, ⟨-1, -1, -1, -2⟩, ⟨1, 0, 0, -1⟩⟩),
  ((2, 2, 2, 0), ⟨⟨-1, 0, 1, 0⟩, ⟨1, 1, 1, 2⟩, ⟨0, 1, -1, 0⟩, ⟨-1, 0, 0, 1⟩⟩),
  ((3, 3, 3, 0), ⟨⟨1, 0, -1, 0⟩, ⟨-1, -1, -1, -2⟩, ⟨0, -1, 1, 0⟩, ⟨1, 0, 0, -1⟩⟩),
  ((2, 0, 0, 3), ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 2, 2⟩, ⟨-1, 0, -2, -2⟩, ⟨0, 0, 0, 0⟩⟩),
  ((3, 2, 0, 2), ⟨⟨0, 0, 0, 0⟩, ⟨2, 1, 2, 0⟩, ⟨-1, 1, 1, -1⟩, ⟨0, 0, 0, 0⟩⟩),
  ((2, 2, 0, 3), ⟨⟨0, 0, 0, 0⟩, ⟨-1, 1, 1, -1⟩, ⟨2, 1, 2, 0⟩, ⟨0, 0, 0, 0⟩⟩),
  ((3, 0, 0, 2), ⟨⟨0, 0, 0, 0⟩, ⟨-1, 0, -2, -2⟩, ⟨1, 0, 2, 2⟩, ⟨0, 0, 0, 0⟩⟩),
  ((0, 2, 2, 0), ⟨⟨1, 2, 1, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 1, -1⟩, ⟨-1, -2, -1, -1⟩⟩),
  ((0, 2, 2, 2), ⟨⟨-1, 0, 1, 0⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 1, 2⟩, ⟨-1, 0, 0, 1⟩⟩)]

/-- A word in `S`, `T` for each element. -/
def wtab : List (E × List Bool) := [
  ((1, 0, 0, 1), []),
  ((0, 4, 1, 0), [true]),
  ((1, 1, 0, 1), [false]),
  ((4, 0, 0, 4), [true, true]),
  ((0, 4, 1, 1), [true, false]),
  ((1, 4, 1, 0), [false, true]),
  ((1, 2, 0, 1), [false, false]),
  ((0, 1, 4, 0), [true, true, true]),
  ((4, 4, 0, 4), [true, true, false]),
  ((4, 0, 1, 4), [true, false, true]),
  ((0, 4, 1, 2), [true, false, false]),
  ((1, 0, 1, 1), [false, true, false]),
  ((2, 4, 1, 0), [false, false, true]),
  ((1, 3, 0, 1), [false, false, false]),
  ((0, 1, 4, 4), [true, true, true, false]),
  ((4, 1, 4, 0), [true, true, false, true]),
  ((4, 3, 0, 4), [true, true, false, false]),
  ((4, 4, 1, 0), [true, false, true, false]),
  ((4, 0, 2, 4), [true, false, false, true]),
  ((0, 4, 1, 3), [true, false, false, false]),
  ((0, 4, 1, 4), [false, true, false, true]),
  ((1, 1, 1, 2), [false, true, false, false]),
  ((2, 1, 1, 1), [false, false, true, false]),
  ((3, 4, 1, 0), [false, false, false, true]),
  ((1, 4, 0, 1), [false, false, false, false]),
  ((1, 0, 4, 1), [true, true, true, false, true]),
  ((0, 1, 4, 3), [true, true, true, false, false]),
  ((4, 0, 4, 4), [true, true, false, true, false]),
  ((3, 1, 4, 0), [true, true, false, false, true]),
  ((4, 2, 0, 4), [true, true, false, false, false]),
  ((4, 1, 0, 4), [true, false, true, false, true]),
  ((4, 3, 1, 1), [true, false, true, false, false]),
  ((4, 4, 2, 1), [true, false, false, true, false]),
  ((4, 0, 3, 4), [true, false, false, false, true]),
  ((1, 4, 2, 4), [false, true, false, false, true]),
  ((1, 2, 1, 3), [false, true, false, false, false]),
  ((1, 3, 1, 4), [false, false, true, false, true]),
  ((2, 3, 1, 2), [false, false, true, false, false]),
  ((3, 2, 1, 1), [false, false, false, true, false]),
  ((1, 1, 4, 0), [true, true, true, false, true, false]),
  ((1, 0, 3, 1), [true, true, true, false, false, true]),
  ((0, 1, 4, 2), [true, true, true, false, false, false]),
  ((0, 1, 4, 1), [true, true, false, true, false, true]),
  ((4, 4, 4, 3), [true, true, false, true, false, false]),
  ((3, 4, 4, 4), [true, true, false, false, true, false]),
  ((2, 1, 4, 0), [true, true, false, false, false, true]),
  ((3, 1, 1, 4), [true, false, true, false, false, true]),
  ((4, 2, 1, 2), [true, false, true, false, false, false]),
  ((4, 1, 1, 3), [true, false, false, true, false, true]),
  ((4, 3, 2, 3), [true, false, false, true, false, false]),
  ((4, 4, 3, 2), [true, false, false, false, true, false]),
  ((1, 0, 2, 1), [false, true, false, false, true, false]),
  ((2, 4, 3, 4), [false, true, false, false, false, true]),
  ((3, 3, 2, 4), [false, false, true, false, false, true]),
  ((2, 0, 1, 3), [false, false, true, false, false, false]),
  ((2, 2, 1, 4), [false, false, false, true, false, true]),
  ((3, 0, 1, 2), [false, false, false, true, false, false]),
  ((1, 2, 4, 4), [true, true, true, false, true, false, false]),
  ((1, 1, 3, 4), [true, true, true, false, false, true, false]),
  ((4, 1, 3, 1), [true, true, false, true, false, false, true]),
  ((4, 3, 4, 2), [true, true, false, true, false, false, false]),
  ((4, 2, 4, 1), [true, true, false, false, true, false, true]),
  ((3, 2, 4, 3), [true, true, false, false, true, false, false]),
  ((2, 3, 4, 4), [true, true, false, false, false, true, false]),
  ((2, 1, 2, 4), [true, false, true, false, false, false, true]),
  ((3, 1, 3, 3), [true, false, false, true, false, false, true]),
  ((4, 2, 2, 0), [true, false, false, true, false, false, false]),
  ((4, 1, 2, 2), [true, false, false, false, true, false, true]),
  ((4, 3, 3, 0), [true, false, false, false, true, false, false]),
  ((1, 1, 2, 3), [false, true, false, false, true, false, false]),
  ((2, 1, 3, 2), [false, true, false, false, false, true, false]),
  ((3, 1, 2, 1), [false, false, true, false, false, true, false]),
  ((0, 3, 3, 4), [false, false, true, false, false, false, true]),
  ((0, 2, 2, 4), [false, false, false, true, false, false, true]),
  ((3, 3, 1, 3), [false, false, false, true, false, false, false]),
  ((2, 4, 4, 1), [true, true, true, false, true, false, false, true]),
  ((1, 3, 4, 3), [true, true, true, false, true, false, false, false]),
  ((1, 4, 4, 2), [true, true, true, false, false, true, false, true]),
  ((1, 2, 3, 2), [true, true, true, false, false, true, false, false]),
  ((2, 2, 3, 1), [true, true, false, false, true, false, false, true]),
  ((3, 0, 4, 2), [true, true, false, false, true, false, false, false]),
  ((3, 3, 4, 1), [true, true, false, false, false, true, false, true]),
  ((2, 0, 4, 3), [true, true, false, false, false, true, false, false]),
  ((2, 3, 2, 1), [true, false, true, false, false, false, true, false]),
  ((3, 4, 3, 1), [true, false, false, true, false, false, true, false]),
  ((2, 1, 0, 3), [true, false, false, true, false, false, false, true]),
  ((3, 1, 0, 2), [true, false, false, false, true, false, false, true]),
  ((4, 2, 3, 3), [true, false, false, false, true, false, false, false]),
  ((1, 4, 3, 3), [false, true, false, false, true, false, false, true]),
  ((1, 2, 2, 0), [false, true, false, false, true, false, false, false]),
  ((1, 3, 2, 2), [false, true, false, false, false, true, false, true]),
  ((2, 3, 3, 0), [false, true, false, false, false, true, false, false]),
  ((3, 4, 2, 3), [false, false, true, false, false, true, false, false]),
  ((0, 3, 3, 2), [false, false, true, false, false, false, true, false]),
  ((0, 2, 2, 1), [false, false, false, true, false, false, true, false]),
  ((3, 2, 3, 4), [false, false, false, true, false, false, false, true]),
  ((2, 4, 2, 2), [true, true, true, false, false, true, false, false, true]),
  ((1, 3, 3, 0), [true, true, true, false, false, true, false, false, false]),
  ((0, 3, 3, 1), [true, true, false, false, false, true, false, false, true]),
  ((2, 2, 4, 2), [true, true, false, false, false, true, false, false, false]),
  ((2, 0, 2, 3), [true, false, true, false, false, false, true, false, false]),
  ((2, 3, 0, 3), [true, false, false, true, false, false, false, true, false]),
  ((3, 4, 0, 2), [true, false, false, false, true, false, false, true, false]),
  ((2, 4, 0, 3), [false, true, false, false, true, false, false, false, true]),
  ((3, 3, 0, 2), [false, true, false, false, false, true, false, false, true]),
  ((2, 0, 3, 3), [false, true, false, false, false, true, false, false, false]),
  ((3, 2, 2, 0), [false, false, true, false, false, true, false, false, false]),
  ((3, 0, 2, 2), [false, false, true, false, false, false, true, false, true]),
  ((0, 3, 3, 0), [false, false, true, false, false, false, true, false, false]),
  ((0, 2, 2, 3), [false, false, false, true, false, false, true, false, false]),
  ((3, 0, 3, 2), [false, false, false, true, false, false, false, true, false]),
  ((0, 3, 3, 3), [true, false, true, false, false, false, true, false, false, true]),
  ((2, 2, 2, 0), [true, false, true, false, false, false, true, false, false, false]),
  ((3, 3, 3, 0), [true, false, false, true, false, false, false, true, false, true]),
  ((2, 0, 0, 3), [true, false, false, true, false, false, false, true, false, false]),
  ((3, 2, 0, 2), [true, false, false, false, true, false, false, true, false, false]),
  ((2, 2, 0, 3), [false, false, true, false, false, true, false, false, false, true]),
  ((3, 0, 0, 2), [false, false, true, false, false, false, true, false, false, true]),
  ((0, 2, 2, 0), [false, false, false, true, false, false, true, false, false, false]),
  ((0, 2, 2, 2), [false, false, false, true, false, false, false, true, false, true])]

/-- The `120` elements of `SL₂(𝔽₅)`. -/
def keys : List E := tab.map Prod.fst

/-- `√5·ρ₀` on entry quadruples (zero off `SL₂(𝔽₅)`). -/
def look (x : E) : M2 := (tab.lookup x).getD ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- The generators `S = [[0, −1], [1, 0]]` and `T = [[1, 1], [0, 1]]`. -/
def gS : E := (0, 4, 1, 0)
/-- `T`. -/
def gT : E := (1, 1, 0, 1)
/-- The identity. -/
def eOne : E := (1, 0, 0, 1)

/-- Generator for a letter. -/
def gen (b : Bool) : E := if b then gS else gT

/-- Value of a word. -/
def evalW (w : List Bool) : E := w.foldl (fun e b => mulE e (gen b)) eOne

/-- The word for an element. -/
def wordOf (x : E) : List Bool := (wtab.lookup x).getD []

theorem mem_keys : ∀ x : E, detE x = 1 → x ∈ keys := by decide +kernel

theorem gen_check : (keys.all fun x =>
    ((look x).mul (look gS) == (look (mulE x gS)).sc s5) &&
    ((look x).mul (look gT) == (look (mulE x gT)).sc s5)) = true := by decide +kernel

theorem word_check : (keys.all fun x => evalW (wordOf x) == x) = true := by decide +kernel

theorem det_check : (keys.all fun x => (look x).det == ⟨5, 0, 0, 0⟩) = true := by decide +kernel

theorem one_check : (keys.all fun x =>
    !(look x == ⟨s5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, s5⟩) || x == eOne) = true := by decide +kernel

theorem look_one : look eOne = ⟨s5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, s5⟩ := by decide +kernel

theorem look_neg_one : look (4, 0, 0, 4) =
    ⟨subZ4 ⟨0, 0, 0, 0⟩ s5, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, subZ4 ⟨0, 0, 0, 0⟩ s5⟩ := by decide +kernel

theorem gS_mem : gS ∈ keys := mem_keys _ (by decide)
theorem gT_mem : gT ∈ keys := mem_keys _ (by decide)

/-! ## Algebra of entry quadruples -/

theorem mulE_assoc (x y z : E) : mulE (mulE x y) z = mulE x (mulE y z) := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨e, f, g, h⟩ := y; obtain ⟨i, j, k, l⟩ := z
  simp only [mulE, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem mulE_one (x : E) : mulE x eOne = x := by
  obtain ⟨a, b, c, d⟩ := x; simp [mulE, eOne]

theorem detE_mulE (x y : E) : detE (mulE x y) = detE x * detE y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨e, f, g, h⟩ := y; simp only [mulE, detE]; ring

theorem mem_keys_iff (x : E) : x ∈ keys ↔ detE x = 1 := by
  refine ⟨fun hx => ?_, mem_keys x⟩
  have : ∀ y ∈ keys, detE y = 1 := by decide +kernel
  exact this x hx

theorem mulE_mem {x y : E} (hx : x ∈ keys) (hy : y ∈ keys) : mulE x y ∈ keys := by
  rw [mem_keys_iff] at *; rw [detE_mulE, hx, hy, one_mul]

theorem evalW_append (w : List Bool) (b : Bool) : evalW (w ++ [b]) = mulE (evalW w) (gen b) := by
  simp [evalW, List.foldl_append]

theorem gen_mem (b : Bool) : gen b ∈ keys := by cases b <;> simp [gen, gS_mem, gT_mem]

theorem evalW_mem (w : List Bool) : evalW w ∈ keys := by
  induction w using List.reverseRecOn with
  | nil => exact mem_keys _ (by decide)
  | append_singleton w b ih => rw [evalW_append]; exact mulE_mem ih (gen_mem b)

/-! ## Evaluation in `ℂ` -/

open Complex in
theorem ζ_add_ζ4 : ζ + ζ ^ 4 = ((Real.sqrt 5 - 1) / 2 : ℝ) := by
  have hre : ζ.re = Real.cos (2 * Real.pi / 5) := by
    unfold ζ; rw [Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [h5]
  rw [← conj_ζ, Complex.add_conj, hre, hcos]; push_cast; ring

theorem ev_s5 : s5.ev = (Real.sqrt 5 : ℂ) := by
  have h := ζ_add_ζ4
  have hc := ζ_cyc
  simp only [s5, Z4.ev]; push_cast at h ⊢
  linear_combination (-2 : ℂ) * hc + 2 * h

theorem sqrt5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast this.ne'

theorem Z4.ev_injective {x y : Z4} (h : x.ev = y.ev) : x = y := by
  have hz : (subZ4 x y).ev = 0 := by rw [ev_subZ4, h, sub_self]
  generalize hd : subZ4 x y = d at hz
  obtain ⟨d0, d1, d2, d3⟩ := d
  let P : Polynomial ℚ := Polynomial.C (d3 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (d2 : ℚ) *
    Polynomial.X ^ 2 + Polynomial.C (d1 : ℚ) * Polynomial.X + Polynomial.C (d0 : ℚ)
  have hP : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      eq_ratCast, Rat.cast_intCast]
    rw [← hz]; simp only [Z4.ev]; ring
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic 5 ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat (ζ_eq ▸ zeta5_isPrimitiveRoot) (by norm_num)).symm
  have h4 : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime Nat.prime_five]
  have hdeg : P.natDegree < (minpoly ℚ ζ).natDegree := by
    rw [hmin, h4]; exact lt_of_le_of_lt (Polynomial.natDegree_cubic_le) (by norm_num)
  have hP0 : P = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt (minpoly.dvd ℚ ζ hP) hdeg
  have c0 := congrArg (Polynomial.coeff · 0) hP0
  have c1 := congrArg (Polynomial.coeff · 1) hP0
  have c2 := congrArg (Polynomial.coeff · 2) hP0
  have c3 := congrArg (Polynomial.coeff · 3) hP0
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at c0 c1 c2 c3
  norm_num at c0 c1 c2 c3
  have e0 : d0 = 0 := by exact_mod_cast c0
  have e1 : d1 = 0 := by exact_mod_cast c1
  have e2 : d2 = 0 := by exact_mod_cast c2
  have e3 : d3 = 0 := by exact_mod_cast c3
  obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [subZ4, Z4.mk.injEq] at hd
  simp only [Z4.mk.injEq]; omega

/-- Evaluation of a matrix over `ℤ[ζ₅]`. -/
noncomputable def M2.ev (A : M2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A.e00.ev, A.e01.ev; A.e10.ev, A.e11.ev]

theorem M2.ev_mul (A B : M2) : (A.mul B).ev = A.ev * B.ev := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [M2.mul, M2.ev, ev_addZ4, ev_mulZ4, Matrix.mul_apply, Fin.sum_univ_two]

theorem M2.ev_sc (c : Z4) (A : M2) : (A.sc c).ev = c.ev • A.ev := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M2.sc, M2.ev, ev_mulZ4]

theorem M2.det_ev (A : M2) : A.ev.det = A.det.ev := by
  simp [M2.ev, M2.det, Matrix.det_fin_two, ev_subZ4, ev_mulZ4]

theorem M2.ev_injective {A B : M2} (h : A.ev = B.ev) : A = B := by
  have h00 := congrFun (congrFun h 0) 0; have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0; have h11 := congrFun (congrFun h 1) 1
  simp [M2.ev] at h00 h01 h10 h11
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, k⟩ := B
  simp only [M2.mk.injEq]
  exact ⟨Z4.ev_injective h00, Z4.ev_injective h01, Z4.ev_injective h10, Z4.ev_injective h11⟩

theorem ev_zero : (⟨0, 0, 0, 0⟩ : Z4).ev = 0 := by simp [Z4.ev]

/-- `ρ₀` on entry quadruples. -/
noncomputable def fE (x : E) : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 5 : ℂ)⁻¹) • (look x).ev

theorem fE_one : fE eOne = 1 := by
  have : (look eOne).ev = (Real.sqrt 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [look_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [M2.ev, ev_s5, ev_zero]
  rw [fE, this, smul_smul, inv_mul_cancel₀ sqrt5_ne, one_smul]

theorem fE_mul_of_rel {x y : E} (h : (look x).mul (look y) = (look (mulE x y)).sc s5) :
    fE (mulE x y) = fE x * fE y := by
  have h' := congrArg M2.ev h
  rw [M2.ev_mul, M2.ev_sc, ev_s5] at h'
  rw [fE, fE, fE, smul_mul_smul_comm, h', smul_smul]
  congr 1; field_simp [sqrt5_ne]

theorem fE_mul_gen {x : E} (hx : x ∈ keys) (b : Bool) : fE (mulE x (gen b)) = fE x * fE (gen b) := by
  have h := List.all_eq_true.mp gen_check x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases b
  · exact fE_mul_of_rel h.2
  · exact fE_mul_of_rel h.1

theorem fE_mul_evalW (w : List Bool) : ∀ x ∈ keys, fE (mulE x (evalW w)) = fE x * fE (evalW w) := by
  induction w using List.reverseRecOn with
  | nil => intro x _; simp [evalW, mulE_one, fE_one]
  | append_singleton w b ih =>
    intro x hx
    rw [evalW_append, ← mulE_assoc, fE_mul_gen (mulE_mem hx (evalW_mem w)), ih x hx,
      fE_mul_gen (evalW_mem w), mul_assoc]

theorem fE_mul {x y : E} (hx : x ∈ keys) (hy : y ∈ keys) : fE (mulE x y) = fE x * fE y := by
  have hw : evalW (wordOf y) = y := by
    have := List.all_eq_true.mp word_check y hy; simpa using this
  rw [← hw]; exact fE_mul_evalW _ x hx

theorem det_fE {x : E} (hx : x ∈ keys) : (fE x).det = 1 := by
  have h := List.all_eq_true.mp det_check x hx
  simp only [beq_iff_eq] at h
  rw [fE, Matrix.det_smul, M2.det_ev, h, Fintype.card_fin]
  simp only [Z4.ev]; push_cast
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ## The representation -/

/-- Entries of an element of `SL₂(𝔽₅)`. -/
def entOf (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) : E := (g 0 0, g 0 1, g 1 0, g 1 1)

theorem entOf_mem (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) : entOf g ∈ keys := by
  apply mem_keys; have := g.prop; rw [Matrix.det_fin_two] at this; exact this

theorem entOf_mul (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) :
    entOf (g * h) = mulE (entOf g) (entOf h) := by
  simp [entOf, mulE, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem entOf_injective : Function.Injective entOf := by
  intro g h e
  simp only [entOf, Prod.mk.injEq] at e
  ext i j; fin_cases i <;> fin_cases j <;> simp [e.1, e.2.1, e.2.2.1, e.2.2.2]

theorem entOf_one : entOf 1 = eOne := by decide

/-- **The faithful representation `ρ₀ : SL₂(𝔽₅) → SL₂(ℂ)`.** -/
noncomputable def rho0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) →*
    Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := ⟨fE (entOf g), det_fE (entOf_mem g)⟩
  map_one' := Subtype.ext (by
    show fE (entOf 1) = 1
    rw [entOf_one, fE_one])
  map_mul' g h := Subtype.ext (by
    show fE (entOf (g * h)) = fE (entOf g) * fE (entOf h)
    rw [entOf_mul]; exact fE_mul (entOf_mem g) (entOf_mem h))

theorem rho0_apply (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) :
    (rho0 g : Matrix (Fin 2) (Fin 2) ℂ) = fE (entOf g) := rfl

theorem rho0_injective : Function.Injective rho0 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : fE (entOf g) = 1 := by
    have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ)) hg
    simpa [rho0_apply] using this
  have h2 : (look (entOf g)).ev = (look eOne).ev := by
    have e1 : (look (entOf g)).ev = (Real.sqrt 5 : ℂ) • fE (entOf g) := by
      rw [fE, smul_smul, mul_inv_cancel₀ sqrt5_ne, one_smul]
    have e2 : (look eOne).ev = (Real.sqrt 5 : ℂ) • fE eOne := by
      rw [fE, smul_smul, mul_inv_cancel₀ sqrt5_ne, one_smul]
    rw [e1, e2, h1, fE_one]
  have h3 := M2.ev_injective h2
  rw [look_one] at h3
  have h4 := List.all_eq_true.mp one_check (entOf g) (entOf_mem g)
  simp only [h3, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h4
  exact entOf_injective (h4.trans entOf_one.symm)

/-- The central element `−1 = diag(4, 4)` of `SL₂(𝔽₅)`. -/
def negOne : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![4, 0; 0, 4], by decide⟩

theorem rho0_negOne : (rho0 negOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have he : entOf negOne = (4, 0, 0, 4) := by decide
  rw [rho0_apply, he, fE, look_neg_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [M2.ev, ev_subZ4, ev_s5, ev_zero]

end Artin1951.Icosa
