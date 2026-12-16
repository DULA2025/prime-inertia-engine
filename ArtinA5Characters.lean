/-
ArtinA5Characters.lean  (author: Dula; written with Claude, 2026-12-15)

Track B, round M1: the finite half of the A₅ case.

Round L1 (ArtinHalfPrincipal.lean) showed that a pole of L(s, ρ₃) at s ≠ 1 forces a zero of order
at least 2 of L(s, λ'). It took three A₅ character decompositions as hypotheses:

  Ind λ = φ₃ + φ₄ + φ₅,   Ind λ' = φ₃' + φ₄ + φ₅,   Ind sgn = φ₃ + φ₃'.

This file proves them inside A₅ ⊂ S₅ = Perm (Fin 5) (`ind_lam`, `ind_lam'`, `ind_sgn`), and the
one combination the pole argument uses, Ind λ' + 2 φ₃ = Ind λ + Ind sgn (`char_identity`). The data:

* c = (0 1 2 3 4) and C₅ = ⟨c⟩; s = (1 4)(2 3) (s i = -i) and D₁₀ = ⟨c, s⟩;
* λ = ψ_ω and λ' = ψ_{ω²}, where ψ_ζ (c^j) = ζ^j on C₅ (`psi`);
* sgn: 1 on the rotations of D₁₀ and -1 on its reflections (`sgnD`);
* φ₃, the icosahedral character of A₅ (`phi3`): 3 at 1, -1 on double transpositions, 0 on
  3-cycles, 1 + ω + ω⁴ = (1+√5)/2 on the A₅-class of c, and 1 + ω² + ω³ on the class of c²;
  φ₃' (`phi3'`) exchanges the last two values;
* φ₄ = (number of fixed points) - 1 (`phi4`), and φ₅ = 5, 1, -1, 0 on 1, double transpositions,
  3-cycles, 5-cycles (`phi5`);
* ω, any root of 1 + x + x² + x³ + x⁴ in any commutative ring.

Each induced character is written as a sum over explicit coset representatives (`r` for C₅,
`t` for D₁₀). That is the form OpenAI's library uses (`Artin.character_coind_of_reps`), so round
M2 can carry the identity to Galois groups. The coset facts M2 needs are proved here too.

Every finite check is done by `decide +kernel`: the Lean kernel evaluates it, so the proofs use
the standard axioms only (no `native_decide`).
-/
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

namespace ArtinHolomorphy.A5

open Equiv Equiv.Perm Finset

/-- The symmetric group on `Fin 5 = {0, 1, 2, 3, 4}`. -/
abbrev S5 := Perm (Fin 5)

/-- The 5-cycle `c = (0 1 2 3 4)`: `c i = i + 1`. -/
def c : S5 where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

/-- The reflection `s = (1 4)(2 3)`: `s i = -i`. It inverts `c`. -/
def s : S5 where
  toFun i := -i
  invFun i := -i
  left_inv i := neg_neg i
  right_inv i := neg_neg i

/-- `C₅ = ⟨c⟩`, listed. -/
def C5 : List S5 := [1, c, c ^ 2, c ^ 3, c ^ 4]

/-- `D₁₀ = ⟨c, s⟩`, listed: the five rotations, then the five reflections. -/
def D10 : List S5 := C5 ++ C5.map (s * ·)

/-- Representatives of the twelve left cosets of `C₅` in `A₅`. -/
def r : Fin 12 → S5 :=
  ![1, swap 0 1 * swap 0 2, swap 0 1 * swap 0 3, swap 0 1 * swap 0 4,
    swap 0 1 * swap 1 2, swap 0 1 * swap 1 3, swap 0 1 * swap 1 4, swap 0 1 * swap 2 3,
    swap 0 1 * swap 2 4, swap 0 1 * swap 3 4, swap 0 2 * swap 1 4, swap 0 2 * swap 2 3]

/-- Representatives of the six left cosets of `D₁₀` in `A₅`. -/
def t : Fin 6 → S5 :=
  ![1, swap 0 1 * swap 0 2, swap 0 1 * swap 0 3, swap 0 1 * swap 0 4,
    swap 0 1 * swap 1 4, swap 0 2 * swap 1 4]

/-- Every permutation of `Fin 5` lies in Mathlib's explicit list `permsOfFinset univ`. The finite
checks below run over that list. -/
theorem mem_permsOfFinset (g : S5) : g ∈ permsOfFinset (univ : Finset (Fin 5)) :=
  mem_perms_of_finset_iff.mpr fun _ => mem_univ _

/-! ### The coset representatives -/

/-- The representatives are even. -/
theorem sign_r : ∀ i, sign (r i) = 1 := by decide +kernel

theorem sign_t : ∀ j, sign (t j) = 1 := by decide +kernel

/-- They lie in distinct cosets. -/
theorem r_inj : ∀ i j, (r i)⁻¹ * r j ∈ C5 → i = j := by decide +kernel

theorem t_inj : ∀ i j, (t i)⁻¹ * t j ∈ D10 → i = j := by decide +kernel

theorem r_surj' : ∀ g ∈ permsOfFinset (univ : Finset (Fin 5)), sign g = 1 →
    ∃ i, (r i)⁻¹ * g ∈ C5 := by decide +kernel

theorem t_surj' : ∀ g ∈ permsOfFinset (univ : Finset (Fin 5)), sign g = 1 →
    ∃ j, (t j)⁻¹ * g ∈ D10 := by decide +kernel

/-- They cover `A₅`. -/
theorem r_surj (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) : ∃ i, (r i)⁻¹ * g ∈ C5 :=
  r_surj' g (mem_permsOfFinset g) (mem_alternatingGroup.mp hg)

theorem t_surj (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) : ∃ j, (t j)⁻¹ * g ∈ D10 :=
  t_surj' g (mem_permsOfFinset g) (mem_alternatingGroup.mp hg)

theorem r_mem (i : Fin 12) : r i ∈ alternatingGroup (Fin 5) := mem_alternatingGroup.mpr (sign_r i)

theorem t_mem (j : Fin 6) : t j ∈ alternatingGroup (Fin 5) := mem_alternatingGroup.mpr (sign_t j)

/-! ### The characters -/

section Characters

variable {R : Type*} [CommRing R]

/-- `ψ_ζ (c^j) = ζ^j` on `C₅`, and `ψ_ζ = 0` off `C₅`. -/
def psi (ζ : R) (g : S5) : R :=
  if g = 1 then 1 else if g = c then ζ else if g = c ^ 2 then ζ ^ 2
  else if g = c ^ 3 then ζ ^ 3 else if g = c ^ 4 then ζ ^ 4 else 0

/-- The sign character of `D₁₀`: `1` on rotations, `-1` on reflections, and `0` off `D₁₀`. -/
def sgnD (g : S5) : R := if g ∈ C5 then 1 else if g ∈ D10 then -1 else 0

theorem psi_zero (ζ : R) (g : S5) (hg : g ∉ C5) : psi ζ g = 0 := by
  simp only [C5, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  simp [psi, h1, h2, h3, h4, h5]

theorem sgnD_zero (g : S5) (hg : g ∉ D10) : (sgnD g : R) = 0 := by
  have hC : g ∉ C5 := fun h => hg (List.mem_append_left _ h)
  simp [sgnD, hC, hg]

/-- The number of fixed points of `g`. -/
def fixCount (g : S5) : ℕ := (univ.filter fun i => g i = i).card

/-- `g` and `h` are conjugate in `A₅`. -/
abbrev IsA5Conj (g h : S5) : Prop := ∃ x : S5, x * h * x⁻¹ = g ∧ sign x = 1

/-- `ev ω v = v₀ + v₁ ω + v₂ ω² + v₃ ω³ + v₄ ω⁴`: integer vectors stand for elements of `ℤ[ω]`. -/
def ev (ω : R) : (Fin 5 → ℤ) →+ R where
  toFun v := (v 0 : R) + v 1 * ω + v 2 * ω ^ 2 + v 3 * ω ^ 3 + v 4 * ω ^ 4
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply, Int.cast_add]; ring

/-- The coefficients of the icosahedral character `φ₃`. -/
def phi3C (g : S5) : Fin 5 → ℤ :=
  if g = 1 then ![3, 0, 0, 0, 0]
  else if fixCount g = 1 then ![-1, 0, 0, 0, 0]
  else if fixCount g = 2 then 0
  else if IsA5Conj g c then ![1, 1, 0, 0, 1]
  else if IsA5Conj g (c ^ 2) then ![1, 0, 1, 1, 0]
  else 0

/-- The icosahedral character `φ₃` of `A₅`: `3` at `1`, `-1` on double transpositions, `0` on
3-cycles, `1 + ω + ω⁴` on the `A₅`-class of `c`, and `1 + ω² + ω³` on the class of `c²`. (Off `A₅`
its values are not used.) -/
def phi3 (ω : R) (g : S5) : R := ev ω (phi3C g)

/-- The coefficients of the other icosahedral character `φ₃'`. -/
def phi3'C (g : S5) : Fin 5 → ℤ :=
  if g = 1 then ![3, 0, 0, 0, 0]
  else if fixCount g = 1 then ![-1, 0, 0, 0, 0]
  else if fixCount g = 2 then 0
  else if IsA5Conj g c then ![1, 0, 1, 1, 0]
  else if IsA5Conj g (c ^ 2) then ![1, 1, 0, 0, 1]
  else 0

/-- The other icosahedral character `φ₃'`: as `φ₃`, with the values on the classes of `c` and `c²`
exchanged. -/
def phi3' (ω : R) (g : S5) : R := ev ω (phi3'C g)

/-- `φ₄ = (number of fixed points) - 1`: the permutation character on five points, minus `1`. -/
def phi4 (g : S5) : R := (fixCount g : R) - 1

/-- `φ₅`: `5` at `1`, `1` on double transpositions, `-1` on 3-cycles, `0` on 5-cycles. -/
def phi5 (g : S5) : R :=
  if g = 1 then 5 else if fixCount g = 1 then 1 else if fixCount g = 2 then -1 else 0

/-- The coefficients of `φ₄`. -/
def phi4C (g : S5) : Fin 5 → ℤ := ![(fixCount g : ℤ) - 1, 0, 0, 0, 0]

/-- The coefficients of `φ₅`. -/
def phi5C (g : S5) : Fin 5 → ℤ :=
  if g = 1 then ![5, 0, 0, 0, 0] else if fixCount g = 1 then ![1, 0, 0, 0, 0]
  else if fixCount g = 2 then ![-1, 0, 0, 0, 0] else 0

/-- The coefficients of `ψ_ω`. -/
def psiC (g : S5) : Fin 5 → ℤ :=
  if g = 1 then ![1, 0, 0, 0, 0] else if g = c then ![0, 1, 0, 0, 0]
  else if g = c ^ 2 then ![0, 0, 1, 0, 0] else if g = c ^ 3 then ![0, 0, 0, 1, 0]
  else if g = c ^ 4 then ![0, 0, 0, 0, 1] else 0

/-- The coefficients of `ψ_{ω²}`. -/
def psi2C (g : S5) : Fin 5 → ℤ :=
  if g = 1 then ![1, 0, 0, 0, 0] else if g = c then ![0, 0, 1, 0, 0]
  else if g = c ^ 2 then ![0, 0, 0, 0, 1] else if g = c ^ 3 then ![0, 1, 0, 0, 0]
  else if g = c ^ 4 then ![0, 0, 0, 1, 0] else 0

/-- The coefficients of `sgn`. -/
def sgnC (g : S5) : Fin 5 → ℤ :=
  if g ∈ C5 then ![1, 0, 0, 0, 0] else if g ∈ D10 then ![-1, 0, 0, 0, 0] else 0

/-- The coefficients of `Ind λ - φ₃ - φ₄ - φ₅` at `g`. -/
def D1 (g : S5) : Fin 5 → ℤ :=
  ∑ i, psiC ((r i)⁻¹ * g * r i) - phi3C g - phi4C g - phi5C g

/-- The coefficients of `Ind λ' - φ₃' - φ₄ - φ₅` at `g`. -/
def D2 (g : S5) : Fin 5 → ℤ :=
  ∑ i, psi2C ((r i)⁻¹ * g * r i) - phi3'C g - phi4C g - phi5C g

/-- The coefficients of `Ind sgn - φ₃ - φ₃'` at `g`. -/
def D3 (g : S5) : Fin 5 → ℤ :=
  ∑ j, sgnC ((t j)⁻¹ * g * t j) - phi3C g - phi3'C g

/-- **The finite check.** At every `g ∈ A₅` the five coefficients of each of `D1`, `D2`, `D3`
agree, so each is a multiple of `1 + ω + ω² + ω³ + ω⁴`. -/
theorem D_const' : ∀ g ∈ permsOfFinset (univ : Finset (Fin 5)), sign g = 1 →
    (∀ a, D1 g a = D1 g 0) ∧ (∀ a, D2 g a = D2 g 0) ∧ (∀ a, D3 g a = D3 g 0) := by
  decide +kernel

theorem D_const (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) :
    (∀ a, D1 g a = D1 g 0) ∧ (∀ a, D2 g a = D2 g 0) ∧ (∀ a, D3 g a = D3 g 0) :=
  D_const' g (mem_permsOfFinset g) (mem_alternatingGroup.mp hg)

variable (ω : R)

theorem ev_apply (v : Fin 5 → ℤ) :
    ev ω v = (v 0 : R) + v 1 * ω + v 2 * ω ^ 2 + v 3 * ω ^ 3 + v 4 * ω ^ 4 := rfl

/-- A vector with equal coefficients evaluates to `0` at a root of `1 + x + x² + x³ + x⁴`. -/
theorem ev_eq_zero (hω : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0) (v : Fin 5 → ℤ)
    (h : ∀ a, v a = v 0) : ev ω v = 0 := by
  rw [ev_apply, h 1, h 2, h 3, h 4]
  linear_combination (v 0 : R) * hω

theorem phi4_eq (g : S5) : (phi4 g : R) = ev ω (phi4C g) := by
  simp [phi4, phi4C, ev_apply]

theorem phi5_eq (g : S5) : (phi5 g : R) = ev ω (phi5C g) := by
  unfold phi5 phi5C
  split_ifs <;> simp [ev_apply]

theorem psi_eq (g : S5) : psi ω g = ev ω (psiC g) := by
  unfold psi psiC
  split_ifs <;> simp [ev_apply]

theorem psi_sq_eq (hω5 : ω ^ 5 = 1) (g : S5) : psi (ω ^ 2) g = ev ω (psi2C g) := by
  unfold psi psi2C
  split_ifs <;> simp [ev_apply, ← pow_mul] <;>
    first | linear_combination ω * hω5 | linear_combination ω ^ 3 * hω5

theorem sgnD_eq (g : S5) : (sgnD g : R) = ev ω (sgnC g) := by
  unfold sgnD sgnC
  split_ifs <;> simp [ev_apply]

/-! ### The three decompositions

Each induced character is written over the coset representatives `r` (for `C₅`) or `t` (for
`D₁₀`), as in `Artin.character_coind_of_reps`. The identities hold at every `g ∈ A₅`. -/

variable (hω : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0)
include hω

/-- **`Ind λ = φ₃ + φ₄ + φ₅`.** -/
theorem ind_lam (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) :
    ∑ i, psi ω ((r i)⁻¹ * g * r i) = phi3 ω g + phi4 g + phi5 g := by
  have hD := ev_eq_zero ω hω _ (D_const g hg).1
  simp only [D1, map_sub, map_sum] at hD
  simp only [psi_eq ω, phi3, phi4_eq ω, phi5_eq ω]
  linear_combination hD

/-- **`Ind λ' = φ₃' + φ₄ + φ₅`.** -/
theorem ind_lam' (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) :
    ∑ i, psi (ω ^ 2) ((r i)⁻¹ * g * r i) = phi3' ω g + phi4 g + phi5 g := by
  have hω5 : ω ^ 5 = 1 := by linear_combination (ω - 1) * hω
  have hD := ev_eq_zero ω hω _ (D_const g hg).2.1
  simp only [D2, map_sub, map_sum] at hD
  simp only [psi_sq_eq ω hω5, phi3', phi4_eq ω, phi5_eq ω]
  linear_combination hD

/-- **`Ind sgn = φ₃ + φ₃'`.** -/
theorem ind_sgn (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) :
    ∑ j, (sgnD ((t j)⁻¹ * g * t j) : R) = phi3 ω g + phi3' ω g := by
  have hD := ev_eq_zero ω hω _ (D_const g hg).2.2
  simp only [D3, map_sub, map_sum] at hD
  simp only [sgnD_eq ω, phi3, phi3']
  linear_combination hD

/-- **The combination used by the pole argument**: `Ind λ' + 2 φ₃ = Ind λ + Ind sgn` on `A₅`. -/
theorem char_identity (g : S5) (hg : g ∈ alternatingGroup (Fin 5)) :
    ∑ i, psi (ω ^ 2) ((r i)⁻¹ * g * r i) + 2 * phi3 ω g =
      ∑ i, psi ω ((r i)⁻¹ * g * r i) + ∑ j, (sgnD ((t j)⁻¹ * g * t j) : R) := by
  linear_combination ind_lam' ω hω g hg - ind_lam ω hω g hg - ind_sgn ω hω g hg

omit hω

/-! ### Sanity checks: the values of `φ₃` on the five classes of `A₅` -/

theorem phi3C_c : phi3C c = ![1, 1, 0, 0, 1] := by decide +kernel

theorem phi3C_c2 : phi3C (c ^ 2) = ![1, 0, 1, 1, 0] := by decide +kernel

theorem phi3C_dt : phi3C (swap 0 1 * swap 2 3) = ![-1, 0, 0, 0, 0] := by decide +kernel

theorem phi3C_tc : phi3C (swap 0 1 * swap 1 2) = 0 := by decide +kernel

theorem phi3_one : phi3 ω 1 = 3 := by simp [phi3, phi3C, ev_apply]

/-- On the class of `c`, `φ₃ = 1 + ω + ω⁴`, which is `(1 + √5)/2` for `ω = e^{2πi/5}`. -/
theorem phi3_c : phi3 ω c = 1 + ω + ω ^ 4 := by
  rw [phi3, phi3C_c, ev_apply]
  simp

/-- On the class of `c²`, `φ₃ = 1 + ω² + ω³`, which is `(1 - √5)/2` for `ω = e^{2πi/5}`. -/
theorem phi3_c2 : phi3 ω (c ^ 2) = 1 + ω ^ 2 + ω ^ 3 := by
  rw [phi3, phi3C_c2, ev_apply]
  simp

/-- On double transpositions, `φ₃ = -1`. -/
theorem phi3_dt : phi3 ω (swap 0 1 * swap 2 3) = -1 := by
  rw [phi3, phi3C_dt, ev_apply]
  simp

/-- On 3-cycles, `φ₃ = 0`. -/
theorem phi3_tc : phi3 ω (swap 0 1 * swap 1 2) = 0 := by
  rw [phi3, phi3C_tc, ev_apply]
  simp

/-! ### Sanity checks: `ψ_ζ` and `sgn` are characters of `C₅` and `D₁₀`

So the Galois characters that round M2 assumes exist whenever `π` does. -/

theorem c_pow_five : c ^ 5 = 1 := by decide +kernel

/-- `ψ_ζ (c^a) = ζ^a` when `ζ⁵ = 1`. -/
theorem psi_c_pow (ζ : R) (hζ : ζ ^ 5 = 1) (a : ℕ) : psi ζ (c ^ a) = ζ ^ a := by
  rw [pow_eq_pow_mod a c_pow_five, pow_eq_pow_mod a hζ]
  have h5 : a % 5 < 5 := Nat.mod_lt a (by norm_num)
  generalize a % 5 = k at h5 ⊢
  interval_cases k <;> simp +decide [psi]

/-- `ψ_ζ` is multiplicative on `C₅` when `ζ⁵ = 1`. -/
theorem psi_mul (ζ : R) (hζ : ζ ^ 5 = 1) (a b : ℕ) :
    psi ζ (c ^ a * c ^ b) = psi ζ (c ^ a) * psi ζ (c ^ b) := by
  rw [← pow_add, psi_c_pow ζ hζ, psi_c_pow ζ hζ, psi_c_pow ζ hζ, pow_add]

theorem sgnD_mul_int : ∀ g ∈ D10, ∀ h ∈ D10, (sgnD (g * h) : ℤ) = sgnD g * sgnD h := by
  decide +kernel

theorem sgnD_cast (g : S5) : ((sgnD g : ℤ) : R) = sgnD g := by
  unfold sgnD
  split_ifs <;> simp

/-- `sgn` is multiplicative on `D₁₀`. -/
theorem sgnD_mul (g h : S5) (hg : g ∈ D10) (hh : h ∈ D10) :
    (sgnD (g * h) : R) = sgnD g * sgnD h := by
  rw [← sgnD_cast (g * h), ← sgnD_cast g, ← sgnD_cast h, sgnD_mul_int g hg h hh, Int.cast_mul]

end Characters

end ArtinHolomorphy.A5

#print axioms ArtinHolomorphy.A5.ind_lam
#print axioms ArtinHolomorphy.A5.ind_lam'
#print axioms ArtinHolomorphy.A5.ind_sgn
#print axioms ArtinHolomorphy.A5.char_identity
#print axioms ArtinHolomorphy.A5.r_surj
#print axioms ArtinHolomorphy.A5.t_surj////////////////********
