/-
  Digital-root map over ℤ/9ℤ
  Pure Lean 4 · zero sorry · no Mathlib
  Full iterated digital root + exact unit/nilradical/torus claims
-/

namespace DigitalRootZ9

abbrev Z9 := Fin 9

def toZ9 (n : Nat) : Z9 := ⟨n % 9, Nat.mod_lt _ (by decide)⟩

def dr (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 9 = 0 then 9 else n % 9

def digitSum (n : Nat) : Nat :=
  if _ : n < 10 then n else n % 10 + digitSum (n / 10)
termination_by n

theorem digitSum_mod9 (n : Nat) : digitSum n % 9 = n % 9 := by
  rw [digitSum]
  split
  · rfl
  · have ih := digitSum_mod9 (n / 10)
    omega
termination_by n

theorem dr_range (n : Nat) (hn : n > 0) : 1 ≤ dr n ∧ dr n ≤ 9 := by
  dsimp only [dr]
  split
  · omega
  · split <;> omega

theorem dr_mod9 (n : Nat) : dr n % 9 = n % 9 := by
  dsimp only [dr]
  split
  · omega
  · split <;> omega

theorem toZ9_dr (n : Nat) : toZ9 (dr n) = toZ9 n :=
  Fin.ext (dr_mod9 n)

theorem toZ9_digitSum (n : Nat) : toZ9 (digitSum n) = toZ9 n :=
  Fin.ext (digitSum_mod9 n)

theorem digitSum_lt (n : Nat) (h : n ≥ 10) : digitSum n < n := by
  rw [digitSum]
  split
  · omega
  · by_cases h10 : n / 10 < 10
    · rw [digitSum]
      split <;> omega
    · have ih := digitSum_lt (n / 10) (by omega)
      omega
termination_by n

theorem digitSum_pos (n : Nat) (hn : n > 0) : digitSum n > 0 := by
  rw [digitSum]
  split
  · omega
  · have ih := digitSum_pos (n / 10) (by omega)
    omega
termination_by n

def iterDR (n : Nat) : Nat :=
  if _ : n < 10 then n else iterDR (digitSum n)
termination_by n
decreasing_by exact digitSum_lt n (by omega)

theorem iterDR_eq_dr (n : Nat) : iterDR n = dr n := by
  rw [iterDR]
  split
  · dsimp only [dr]
    split
    · omega
    · split <;> omega
  · have ih := iterDR_eq_dr (digitSum n)
    have hmod := digitSum_mod9 n
    have hpos : digitSum n ≠ 0 := Nat.ne_of_gt (digitSum_pos n (by omega))
    have hn : n ≠ 0 := by omega
    rw [ih]
    dsimp only [dr]
    rw [ite_eq_right hpos, ite_eq_right hn, hmod]
termination_by n
decreasing_by exact digitSum_lt n (by omega)

def add (x y : Z9) : Z9 := ⟨(x.1 + y.1) % 9, Nat.mod_lt _ (by decide)⟩
def mul (x y : Z9) : Z9 := ⟨(x.1 * y.1) % 9, Nat.mod_lt _ (by decide)⟩

def pow (x : Z9) : Nat → Z9
  | 0     => ⟨1, by decide⟩
  | k + 1 => mul x (pow x k)

abbrev isUnit (x : Z9) : Prop :=
  ∃ y : Z9, mul x y = ⟨1, by decide⟩

abbrev hasExactOrder (x : Z9) (d : Nat) : Prop :=
  d > 0 ∧ pow x d = ⟨1, by decide⟩ ∧
    ∀ k : Fin d, k.1 > 0 → pow x k.1 ≠ ⟨1, by decide⟩

theorem units_classification :
    ∀ x : Z9, isUnit x ↔
      (x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 4 ∨ x.1 = 5 ∨ x.1 = 7 ∨ x.1 = 8) := by
  decide

theorem exact_orders_all_units :
    hasExactOrder ⟨1, by decide⟩ 1 ∧
    hasExactOrder ⟨8, by decide⟩ 2 ∧
    hasExactOrder ⟨4, by decide⟩ 3 ∧
    hasExactOrder ⟨7, by decide⟩ 3 ∧
    hasExactOrder ⟨2, by decide⟩ 6 ∧
    hasExactOrder ⟨5, by decide⟩ 6 := by
  decide

theorem primitive_roots_exact :
    ∀ x : Z9, hasExactOrder x 6 ↔ (x.1 = 2 ∨ x.1 = 5) := by
  decide

theorem nilradical_square :
    ∀ x : Z9, mul x x = ⟨0, by decide⟩ ↔ (x.1 = 0 ∨ x.1 = 3 ∨ x.1 = 6) := by
  decide

def cell (i j : Z9) : Z9 := ⟨(i.1 + 4 * j.1) % 9, Nat.mod_lt _ (by decide)⟩
def double (x : Z9) : Z9 := mul x ⟨2, by decide⟩

theorem no_constant_doubling_on_units :
    ∀ di dj : Z9, ¬ ∀ i j : Z9,
        isUnit (cell i j) → cell (add i di) (add j dj) = double (cell i j) := by
  decide

theorem linear_scaling :
    ∀ k i j : Z9,
      cell (mul i k) (mul j k) = mul (cell i j) k := by
  decide

end DigitalRootZ9
