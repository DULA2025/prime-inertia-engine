/-
Grothendieck's additive envelope without unit generation: an infinite-rank kernel.
Author: Dula

Model: A = ℤ[τ] with τ² = s τ + r, elements are pairs (x, y) = x + y τ.
For an imaginary quadratic ring of integers, (s, r) = (1, -(d+1)/4) or (0, -d), and
D := -(s² + 4 r) is |disc|.  Everything below is integer arithmetic.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace DulaGroth

structure Params where
  s : ℤ
  r : ℤ

namespace Params
variable (P : Params)

def D : ℤ := -(P.s ^ 2 + 4 * P.r)
def mul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 + P.r * a.2 * b.2, a.1 * b.2 + a.2 * b.1 + P.s * a.2 * b.2)
def cj (a : ℤ × ℤ) : ℤ × ℤ := (a.1 + P.s * a.2, -a.2)
def N (a : ℤ × ℤ) : ℤ := a.1 * a.1 + P.s * a.1 * a.2 - P.r * a.2 * a.2
def tr (a : ℤ × ℤ) : ℤ := 2 * a.1 + P.s * a.2

variable {P}

theorem four_N (a : ℤ × ℤ) : 4 * P.N a = P.tr a ^ 2 + P.D * a.2 ^ 2 := by
  simp only [N, tr, D]; ring

theorem N_mul (a b : ℤ × ℤ) : P.N (P.mul a b) = P.N a * P.N b := by
  simp only [N, mul]; ring

theorem N_cj (a : ℤ × ℤ) : P.N (P.cj a) = P.N a := by
  simp only [N, cj]; ring

theorem N_neg (a : ℤ × ℤ) : P.N (-a) = P.N a := by
  simp only [N, Prod.fst_neg, Prod.snd_neg]; ring

theorem mul_cj_self (a : ℤ × ℤ) : P.mul a (P.cj a) = (P.N a, 0) := by
  simp only [mul, cj, N, Prod.mk.injEq]; constructor <;> ring

theorem N_nonneg (hD : 0 ≤ P.D) (a : ℤ × ℤ) : 0 ≤ P.N a := by
  have h := four_N (P := P) a
  nlinarith [sq_nonneg (P.tr a), mul_nonneg hD (sq_nonneg a.2)]

theorem N_pos (hD : 0 < P.D) {a : ℤ × ℤ} (ha : a ≠ 0) : 0 < P.N a := by
  have h := four_N (P := P) a
  rcases eq_or_ne a.2 0 with h2 | h2
  · have h1 : a.1 ≠ 0 := by
      intro h1; apply ha; exact Prod.ext h1 h2
    have htr : P.tr a = 2 * a.1 := by simp [tr, h2]
    rw [htr, h2] at h
    have : 0 < (2 * a.1) ^ 2 := by positivity
    nlinarith
  · have : 0 < a.2 ^ 2 := by positivity
    nlinarith [sq_nonneg (P.tr a), mul_pos hD this]

/-! ### Units are ±1 once D ≥ 5 -/

def isPM (z : ℤ × ℤ) : Prop := z = (1, 0) ∨ z = (-1, 0)
/-- nonzero non-unit -/
def NU (a : ℤ × ℤ) : Prop := a ≠ 0 ∧ a ≠ (1, 0) ∧ a ≠ (-1, 0)

theorem N_one : P.N (1, 0) = 1 := by simp [N]

theorem units_pm (hD : 5 ≤ P.D) {u w : ℤ × ℤ} (h : P.mul u w = (1, 0)) : isPM u := by
  have hN : P.N u * P.N w = 1 := by rw [← N_mul, h, N_one]
  have hu0 : 0 ≤ P.N u := N_nonneg (by linarith) u
  have hw0 : 0 ≤ P.N w := N_nonneg (by linarith) w
  have hNu : P.N u = 1 := by
    exact Int.eq_one_of_mul_eq_one_right hu0 hN
  have h4 := four_N (P := P) u
  rw [hNu] at h4
  have hy : u.2 = 0 := by
    by_contra hy
    have : 1 ≤ u.2 ^ 2 := by
      have := sq_pos_of_ne_zero hy; omega
    nlinarith [sq_nonneg (P.tr u)]
  have htr : P.tr u = 2 * u.1 := by simp [tr, hy]
  rw [htr, hy] at h4
  have hx : u.1 = 1 ∨ u.1 = -1 := by
    have : (u.1 - 1) * (u.1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hx with hx | hx
  · left; exact Prod.ext hx hy
  · right; exact Prod.ext hx hy

/-! ### Vectors, determinant, the move E(a) -/

abbrev V := (ℤ × ℤ) × (ℤ × ℤ)

variable (P)
def det (v w : V) : ℤ × ℤ := P.mul v.1 w.2 - P.mul v.2 w.1
def E (a : ℤ × ℤ) (v : V) : V := (P.mul a v.1 + v.2, -v.1)
/-- the invariant region (ratio z.2/z.1 has norm ≤ 1 and τ-coordinate within 1/3 of 0) -/
def InD (z : V) : Prop :=
  z.1 ≠ 0 ∧ P.N z.2 ≤ P.N z.1 ∧ 3 * |(P.mul z.2 (P.cj z.1)).2| ≤ P.N z.1
variable {P}

/-- key algebraic identity behind Lemma 1 -/
theorem key_W (a : ℤ × ℤ) (z : V) :
    P.mul (P.mul a z.1 + z.2) (P.cj z.1) =
      (a.1 * P.N z.1 + (P.mul z.2 (P.cj z.1)).1, a.2 * P.N z.1 + (P.mul z.2 (P.cj z.1)).2) := by
  simp only [mul, cj, N, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]; constructor <;> ring

theorem key_t (a : ℤ × ℤ) (z : V) :
    (P.mul (-z.1) (P.cj (P.mul a z.1 + z.2))).2 = a.2 * P.N z.1 + (P.mul z.2 (P.cj z.1)).2 := by
  simp only [mul, cj, N, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring

theorem tr_W (a : ℤ × ℤ) (z : V) (ha : a.2 = 0) :
    P.tr (P.mul (P.mul a z.1 + z.2) (P.cj z.1)) = 2 * (a.1 * P.N z.1) + P.tr (P.mul z.2 (P.cj z.1)) := by
  rw [key_W]; simp only [tr, ha]; ring

/-- **Lemma 1** (integer form): the region `InD` is preserved by `E a` for every non-unit `a ≠ 0`. -/
theorem lemma1 (hD : 19 ≤ P.D) {a : ℤ × ℤ} (ha : NU a) {z : V} (hz : P.InD z) :
    P.InD (P.E a z) := by
  obtain ⟨hz1, hzN, hzt⟩ := hz
  have hDpos : 0 < P.D := by linarith
  set n := P.N z.1 with hn
  have npos : 0 < n := N_pos hDpos hz1
  set Q := P.mul z.2 (P.cj z.1) with hQ
  set u := P.mul a z.1 + z.2 with hu
  set W := P.mul u (P.cj z.1) with hW
  have hNW : P.N W = P.N u * n := by rw [hW, N_mul, N_cj]
  have hNQ : P.N Q ≤ n * n := by
    rw [hQ, N_mul, N_cj]; exact mul_le_mul_of_nonneg_right hzN npos.le
  have hW2 : W.2 = a.2 * n + Q.2 := by rw [hW, hu, key_W]
  have h4W := four_N (P := P) W
  have h4Q := four_N (P := P) Q
  have hQ0 : 0 ≤ P.N Q := N_nonneg hDpos.le Q
  -- the two goals, in the form `n*n ≤ N W` and `3*|W.2|*n ≤ N W`
  have goals : n * n ≤ P.N W ∧ 3 * |W.2| * n ≤ P.N W := by
    rcases eq_or_ne a.2 0 with ha2 | ha2
    · -- a ∈ ℤ, |a| ≥ 2
      have ha1 : 2 ≤ |a.1| := by
        obtain ⟨h0, h1, h2⟩ := ha
        have : a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ a.1 ≠ -1 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
            [exact h0 (Prod.ext h ha2); exact h1 (Prod.ext h ha2); exact h2 (Prod.ext h ha2)]
        rcases le_or_gt 0 a.1 with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      have htrW : P.tr W = 2 * (a.1 * n) + P.tr Q := by rw [hW, hu, tr_W a z ha2]
      have hW2' : W.2 = Q.2 := by rw [hW2, ha2]; ring
      -- |tr Q| ≤ 2n
      have htrQ : P.tr Q ^ 2 ≤ (2 * n) ^ 2 := by
        nlinarith [mul_nonneg hDpos.le (sq_nonneg Q.2)]
      have htrQa : |P.tr Q| ≤ 2 * n := abs_le_of_sq_le_sq' htrQ (by linarith) |> fun h => abs_le.mpr h
      have hm : 2 * n ≤ |a.1 * n| := by rw [abs_mul, abs_of_pos npos]; nlinarith
      have hbig : 2 * n ≤ |2 * (a.1 * n) + P.tr Q| := by
        have := abs_sub_abs_le_abs_sub (2 * (a.1 * n)) (-(P.tr Q))
        rw [abs_neg, sub_neg_eq_add] at this
        rw [abs_mul, abs_two] at this; linarith
      have hsq : (2 * n) ^ 2 ≤ (2 * (a.1 * n) + P.tr Q) ^ 2 := by
        have h0 : 0 ≤ 2 * n := by linarith
        calc (2 * n) ^ 2 ≤ |2 * (a.1 * n) + P.tr Q| ^ 2 := pow_le_pow_left₀ h0 hbig 2
          _ = _ := sq_abs _
      have hNWbig : n * n ≤ P.N W := by
        rw [htrW] at h4W; nlinarith [mul_nonneg hDpos.le (sq_nonneg W.2)]
      refine ⟨hNWbig, ?_⟩
      rw [hW2']
      have : 3 * |Q.2| * n ≤ n * n := by nlinarith
      linarith
    · -- a has nonzero τ-coordinate
      have ha2' : 1 ≤ |a.2| := Int.one_le_abs ha2
      have hbig : 2 * n ≤ 3 * |W.2| := by
        rw [hW2]
        have h1 : |a.2 * n| ≥ n := by rw [abs_mul, abs_of_pos npos]; nlinarith
        have := abs_sub_abs_le_abs_sub (a.2 * n) (-(Q.2))
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      have hW2sq : 19 * W.2 ^ 2 ≤ 4 * P.N W := by
        nlinarith [sq_nonneg (P.tr W), sq_nonneg W.2]
      have habs : W.2 ^ 2 = |W.2| * |W.2| := by rw [← sq_abs]; ring
      have hWabs : 0 ≤ |W.2| := abs_nonneg _
      constructor
      · nlinarith
      · nlinarith
  obtain ⟨g1, g2⟩ := goals
  refine ⟨?_, ?_, ?_⟩
  · -- (E a z).1 = u ≠ 0
    intro h0
    show False
    have : P.N u = 0 := by
      simp only [E] at h0; rw [hu, h0]; simp [N]
    rw [this] at hNW; nlinarith
  · -- N (E a z).2 ≤ N (E a z).1
    show P.N (-z.1) ≤ P.N u
    rw [N_neg]
    rw [hNW] at g1
    exact le_of_mul_le_mul_right (by linarith) npos
  · show 3 * |(P.mul (-z.1) (P.cj u)).2| ≤ P.N u
    rw [hu, key_t, ← hu, ← hQ, ← hW2]
    rw [hNW] at g2
    exact le_of_mul_le_mul_right (by linarith) npos


/-! ### Words and the standard component -/

variable (P)
def e1 : V := ((1, 0), (0, 0))
def e2 : V := ((0, 0), (1, 0))
/-- `applyR [a_k, …, a_1] z = E a_1 (… (E a_k z))`: the head is the innermost factor. -/
def applyR : List (ℤ × ℤ) → V → V
  | [], z => z
  | a :: rest, z => applyR rest (P.E a z)
def eval (l : List (ℤ × ℤ)) : V := P.applyR l e1

/-- the standard component `c₀`: the connected component of `e₁` in the basis graph -/
inductive Reach : V → Prop
  | base : Reach e1
  | step {v w : V} : Reach v → isPM (P.det v w) → Reach w

/-- all entries except the last are nonzero non-units -/
def TGr : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => NU a ∧ TGr (b :: t)
/-- Cohn-reduced word (head = innermost): every interior entry is a nonzero non-unit -/
def Red : List (ℤ × ℤ) → Prop
  | [] => True
  | _ :: rest => TGr rest
def smulA (c : ℤ × ℤ) (v : V) : V := (P.mul c v.1, P.mul c v.2)
variable {P}

theorem TGr_tail {b : ℤ × ℤ} {t : List (ℤ × ℤ)} (h : TGr (b :: t)) : TGr t := by
  match t, h with
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => exact h.2

theorem E_neg (a : ℤ × ℤ) (z : V) : P.E a (-z) = -P.E a z := by
  ext <;> simp [E, mul] <;> ring

theorem applyR_neg (l : List (ℤ × ℤ)) (z : V) : P.applyR l (-z) = -P.applyR l z := by
  induction l generalizing z with
  | nil => rfl
  | cons a rest ih => simp only [applyR, E_neg, ih]

theorem cohn_zero (b x : ℤ × ℤ) (z : V) : P.E b (P.E 0 (P.E x z)) = -P.E (b + x) z := by
  ext <;> simp [E, mul] <;> ring

theorem cohn_one (b x : ℤ × ℤ) (z : V) :
    P.E b (P.E (1, 0) (P.E x z)) = P.E (b - (1, 0)) (P.E (x - (1, 0)) z) := by
  ext <;> simp [E, mul] <;> ring

theorem cohn_mone (b x : ℤ × ℤ) (z : V) :
    P.E b (P.E (-1, 0) (P.E x z)) = -P.E (b - (-1, 0)) (P.E (x - (-1, 0)) z) := by
  ext <;> simp [E, mul] <;> ring

/-- Cohn reduction at the innermost end. -/
theorem reduce : ∀ (n : ℕ) (rl : List (ℤ × ℤ)), rl.length ≤ n → Red rl → ∀ x : ℤ × ℤ,
    ∃ rl', Red rl' ∧ (P.eval (x :: rl) = P.eval rl' ∨ P.eval (x :: rl) = -P.eval rl') := by
  intro n
  induction n with
  | zero =>
    intro rl hl _ x
    have : rl = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[x], trivial, Or.inl rfl⟩
  | succ n ih =>
    intro rl hl hred x
    match rl, hl, hred with
    | [], _, _ => exact ⟨[x], trivial, Or.inl rfl⟩
    | [a], _, _ => exact ⟨[x, a], trivial, Or.inl rfl⟩
    | a :: b :: t, hl, hred =>
      by_cases hNU : NU a
      · exact ⟨x :: a :: b :: t, ⟨hNU, hred⟩, Or.inl rfl⟩
      · have hTt : TGr t := TGr_tail hred
        simp only [NU, not_and_or, not_not] at hNU
        rcases hNU with h0 | h1 | h2
        · subst h0
          refine ⟨(b + x) :: t, hTt, Or.inr ?_⟩
          simp only [eval, applyR, cohn_zero, applyR_neg]
        · subst h1
          obtain ⟨rl', hr', he⟩ := ih ((b - (1, 0)) :: t) (by simp at hl ⊢; omega) hTt (x - (1, 0))
          refine ⟨rl', hr', ?_⟩
          have : P.eval (x :: (1, 0) :: b :: t) = P.eval ((x - (1, 0)) :: (b - (1, 0)) :: t) := by
            simp only [eval, applyR, cohn_one]
          rw [this]; exact he
        · subst h2
          obtain ⟨rl', hr', he⟩ := ih ((b - (-1, 0)) :: t) (by simp at hl ⊢; omega) hTt (x - (-1, 0))
          refine ⟨rl', hr', ?_⟩
          have : P.eval (x :: (-1, 0) :: b :: t) = -P.eval ((x - (-1, 0)) :: (b - (-1, 0)) :: t) := by
            simp only [eval, applyR, cohn_mone, applyR_neg]
          rw [this]
          rcases he with he | he
          · right; rw [he]
          · left; rw [he, neg_neg]

/-! linearity, determinant invariance, Cramer -/

theorem E_lin (a c c' : ℤ × ℤ) (v v' : V) :
    P.E a (P.smulA c v + P.smulA c' v') = P.smulA c (P.E a v) + P.smulA c' (P.E a v') := by
  ext <;> simp [E, smulA, mul] <;> ring

theorem applyR_lin (l : List (ℤ × ℤ)) (c c' : ℤ × ℤ) (v v' : V) :
    P.applyR l (P.smulA c v + P.smulA c' v') =
      P.smulA c (P.applyR l v) + P.smulA c' (P.applyR l v') := by
  induction l generalizing v v' with
  | nil => rfl
  | cons a rest ih => simp only [applyR, E_lin, ih]

theorem det_E (a : ℤ × ℤ) (v w : V) : P.det (P.E a v) (P.E a w) = P.det v w := by
  ext <;> simp [det, E, mul] <;> ring

theorem det_applyR (l : List (ℤ × ℤ)) (v w : V) :
    P.det (P.applyR l v) (P.applyR l w) = P.det v w := by
  induction l generalizing v w with
  | nil => rfl
  | cons a rest ih => simp only [applyR, ih, det_E]

theorem cramer (p u w : V) :
    P.smulA (P.det w u) p + P.smulA (P.det p w) u = P.smulA (P.det p u) w := by
  ext <;> simp [smulA, det, mul] <;> ring

theorem smulA_one (w : V) : P.smulA (1, 0) w = w := by
  simp only [smulA, mul]; ext <;> simp

theorem vec_decomp (z : V) : z = P.smulA z.1 e1 + P.smulA z.2 e2 := by
  simp only [smulA, mul, e1, e2]; ext <;> simp

theorem neighbor (l : List (ℤ × ℤ)) (w : V) (h : isPM (P.det (P.eval l) w)) :
    ∃ x, w = P.eval (x :: l) ∨ w = -P.eval (x :: l) := by
  set p := P.applyR l e1 with hp
  set u := P.applyR l e2 with hu
  have hdet : P.det p u = (1, 0) := by
    rw [hp, hu, det_applyR]; simp [det, e1, e2, mul]
  have hw : w = P.smulA (P.det w u) p + P.smulA (P.det p w) u := by
    rw [cramer, hdet, smulA_one]
  have hlin : P.applyR l ((P.det w u), (P.det p w)) = w := by
    rw [vec_decomp ((P.det w u), (P.det p w)), applyR_lin]; exact hw.symm
  rcases h with h | h
  · -- det p w = 1: (β, 1) = -E(-β) e1
    refine ⟨-(P.det w u), Or.inr ?_⟩
    have : ((P.det w u), (P.det p w)) = -P.E (-(P.det w u)) e1 := by
      have h' : P.det p w = (1, 0) := h
      rw [h']; simp only [E, e1, mul]; ext <;> simp
    rw [this, applyR_neg] at hlin
    simp only [eval, applyR]; exact hlin.symm
  · refine ⟨P.det w u, Or.inl ?_⟩
    have : ((P.det w u), (P.det p w)) = P.E (P.det w u) e1 := by
      have h' : P.det p w = (-1, 0) := h
      rw [h']; simp only [E, e1, mul]; ext <;> simp
    rw [this] at hlin
    simp only [eval, applyR]; exact hlin.symm

theorem isPM_neg_left {v w : V} (h : isPM (P.det (-v) w)) : isPM (P.det v w) := by
  have : P.det (-v) w = -P.det v w := by
    simp only [det, mul, Prod.fst_neg, Prod.snd_neg]; ext <;> simp <;> ring
  rw [this] at h
  rcases h with h | h
  · right; rw [← neg_neg (P.det v w), h]; rfl
  · left; rw [← neg_neg (P.det v w), h]; rfl

/-- every vector of the standard component is `±` a Cohn-reduced word applied to `e₁` -/
theorem reach_word {v : V} (hv : P.Reach v) :
    ∃ rl, Red rl ∧ (v = P.eval rl ∨ v = -P.eval rl) := by
  induction hv with
  | base => exact ⟨[], trivial, Or.inl rfl⟩
  | @step v w _ hdet ih =>
    obtain ⟨rl, hred, hv⟩ := ih
    have h' : isPM (P.det (P.eval rl) w) := by
      rcases hv with hv | hv
      · rw [← hv]; exact hdet
      · rw [hv] at hdet; exact isPM_neg_left hdet
    obtain ⟨x, hx⟩ := neighbor rl w h'
    obtain ⟨rl', hr', he⟩ := reduce (rl.length) rl le_rfl hred x
    refine ⟨rl', hr', ?_⟩
    rcases hx with hx | hx <;> rcases he with he | he
    · left; rw [hx, he]
    · right; rw [hx, he]
    · right; rw [hx, he]
    · left; rw [hx, he, neg_neg]


/-! ### Bands (Lemma 2) -/

variable (P)
/-- `T v = N(v₂) · t(v₁/v₂)`, the τ-coordinate of `v₁ · conj v₂` -/
def T (v : V) : ℤ := (P.mul v.1 (P.cj v.2)).2
/-- `m` is a band of `v`: `|t(v₁/v₂) - m| ≤ 1/3` -/
def Good (v : V) (m : ℤ) : Prop := 3 * |P.T v - m * P.N v.2| ≤ P.N v.2
def BandOK (v : V) : Prop := v.2 ≠ 0 → ∃ m, P.Good v m
variable {P}

theorem T_neg (v : V) : P.T (-v) = P.T v := by
  simp only [T, mul, cj, Prod.fst_neg, Prod.snd_neg]; ring

theorem Good_neg (v : V) : P.Good (-v) = P.Good v := by
  funext m; simp only [Good, T_neg, Prod.snd_neg, N_neg]

theorem BandOK_neg {v : V} (h : P.BandOK v) : P.BandOK (-v) := by
  intro h2
  have : v.2 ≠ 0 := by intro h0; apply h2; simp [h0]
  rw [Good_neg]; exact h this

theorem InD_Ex (hD : 19 ≤ P.D) {x : ℤ × ℤ} (hx : x ≠ 0) : P.InD (P.E x e1) := by
  have hE : P.E x e1 = (x, (-1, 0)) := by ext <;> simp [E, e1, mul]
  rw [hE]
  have hDpos : 0 < P.D := by linarith
  refine ⟨hx, ?_, ?_⟩
  · have hN1 : P.N (-1, 0) = 1 := by simp [N]
    have := N_pos hDpos hx
    show P.N (-1, 0) ≤ P.N x
    rw [hN1]; omega
  · have h1 : (P.mul (-1, 0) (P.cj x)).2 = x.2 := by simp [mul, cj]
    show 3 * |(P.mul (-1, 0) (P.cj x)).2| ≤ P.N x
    rw [h1]
    have h4 := four_N (P := P) x
    rcases eq_or_ne x.2 0 with h | h
    · rw [h]; simp; exact N_nonneg hDpos.le x
    · have h1' : 1 ≤ |x.2| := Int.one_le_abs h
      have hsq : |x.2| ≤ x.2 ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg (P.tr x)]

theorem band_E {a : ℤ × ℤ} {z : V} (hz : P.InD z) : P.BandOK (P.E a z) := by
  intro _
  refine ⟨-a.2, ?_⟩
  have hT : P.T (P.E a z) = -(a.2 * P.N z.1 + (P.mul z.2 (P.cj z.1)).2) := by
    simp only [T, E, mul, cj, N, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring
  have hN : P.N (P.E a z).2 = P.N z.1 := by simp only [E]; exact N_neg _
  unfold Good; rw [hT, hN]
  have e : -(a.2 * P.N z.1 + (P.mul z.2 (P.cj z.1)).2) - -a.2 * P.N z.1 =
      -(P.mul z.2 (P.cj z.1)).2 := by ring
  rw [e, abs_neg]; exact hz.2.2

theorem band_tail (hD : 19 ≤ P.D) : ∀ (rest : List (ℤ × ℤ)) (z : V), P.InD z → TGr rest →
    rest ≠ [] → P.BandOK (P.applyR rest z)
  | [], _, _, _, h => absurd rfl h
  | [a], z, hz, _, _ => by
      show P.BandOK (P.E a z)
      exact band_E hz
  | a :: b :: t, z, hz, ht, _ => by
      show P.BandOK (P.applyR (b :: t) (P.E a z))
      exact band_tail hD (b :: t) (P.E a z) (lemma1 hD ht.1 hz) ht.2 (List.cons_ne_nil _ _)

theorem red_of_TGr_cons {a : ℤ × ℤ} {t : List (ℤ × ℤ)} (h : TGr (a :: t)) : Red t := by
  match t, h with
  | [], _ => trivial
  | _ :: _, h => exact TGr_tail h.2

theorem E_E0_e1 (a : ℤ × ℤ) : P.E a (P.E 0 e1) = -e1 := by
  ext <;> simp [E, e1, mul]

/-- **Lemma 2**: every Cohn-reduced word vector lies in a band. -/
theorem band_eval (hD : 19 ≤ P.D) : ∀ (n : ℕ) (rl : List (ℤ × ℤ)), rl.length ≤ n → Red rl →
    P.BandOK (P.eval rl) := by
  intro n
  induction n with
  | zero =>
    intro rl hl _
    have : rl = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    intro h; exact absurd rfl h
  | succ n ih =>
    intro rl hl hred
    match rl, hl, hred with
    | [], _, _ => intro h; exact absurd rfl h
    | [x], _, _ =>
      intro _
      refine ⟨-x.2, ?_⟩
      have hE : P.eval [x] = (x, (-1, 0)) := by
        show P.E x e1 = _
        ext <;> simp [E, e1, mul]
      rw [hE]
      have hT : P.T (x, (-1, 0)) = -x.2 := by simp [T, mul, cj]
      have hN : P.N ((x, ((-1 : ℤ), (0 : ℤ))) : V).2 = 1 := by simp [N]
      unfold Good; rw [hT, hN]; simp
    | x :: a :: t, hl, hred =>
      have hTG : TGr (a :: t) := hred
      by_cases hx : x = 0
      · subst hx
        have he : P.eval ((0 : ℤ × ℤ) :: a :: t) = -P.eval t := by
          show P.applyR t (P.E a (P.E 0 e1)) = _
          rw [E_E0_e1, applyR_neg]; rfl
        rw [he]
        exact BandOK_neg (ih t (by simp at hl; omega) (red_of_TGr_cons hTG))
      · show P.BandOK (P.applyR (a :: t) (P.E x e1))
        exact band_tail hD (a :: t) _ (InD_Ex hD hx) hTG (List.cons_ne_nil _ _)

theorem band_reach (hD : 19 ≤ P.D) {v : V} (hv : P.Reach v) : P.BandOK v := by
  obtain ⟨rl, hred, h⟩ := reach_word hv
  have := band_eval hD rl.length rl le_rfl hred
  rcases h with h | h
  · rw [h]; exact this
  · rw [h]; exact BandOK_neg this

/-! ### Bands are constant along edges (Lemma 3) -/

theorem good_unique (hD : 19 ≤ P.D) {v : V} (h2 : v.2 ≠ 0) {m m' : ℤ}
    (h : P.Good v m) (h' : P.Good v m') : m = m' := by
  have npos : 0 < P.N v.2 := N_pos (by linarith) h2
  unfold Good at h h'
  obtain ⟨h1, h2'⟩ := abs_le.mp (le_trans (by linarith [abs_nonneg (P.T v - m * P.N v.2)]) h :
    |P.T v - m * P.N v.2| ≤ P.N v.2)
  have a1 := abs_le.mp (show |3 * (P.T v - m * P.N v.2)| ≤ P.N v.2 by
    rw [abs_mul]; simpa using h)
  have a2 := abs_le.mp (show |3 * (P.T v - m' * P.N v.2)| ≤ P.N v.2 by
    rw [abs_mul]; simpa using h')
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have : 1 ≤ m' - m := by omega
    nlinarith
  · have : 1 ≤ m - m' := by omega
    nlinarith

theorem jump_id (v w : V) :
    P.T v * P.N w.2 - P.T w * P.N v.2 = (P.mul (P.det v w) (P.cj (P.mul v.2 w.2))).2 := by
  simp only [T, N, mul, cj, det, Prod.fst_sub, Prod.snd_sub]; ring

theorem band_eq (hD : 19 ≤ P.D) {v w : V} (hdet : isPM (P.det v w)) (hv2 : v.2 ≠ 0)
    (hw2 : w.2 ≠ 0) {m m' : ℤ} (hm : P.Good v m) (hm' : P.Good w m') : m = m' := by
  have hDpos : 0 < P.D := by linarith
  have nv := N_pos hDpos hv2
  have nw := N_pos hDpos hw2
  have hJ0 := jump_id (P := P) v w
  set α := P.mul v.2 w.2 with hα
  clear_value α
  have hJ : |P.T v * P.N w.2 - P.T w * P.N v.2| = |α.2| := by
    rw [hJ0]
    rcases hdet with h | h <;> rw [h] <;> simp [mul, cj]
  have h4 := four_N (P := P) α
  have hNa : P.N α = P.N v.2 * P.N w.2 := by rw [hα, N_mul]
  have hsmall : 19 * |α.2| ≤ 4 * (P.N v.2 * P.N w.2) := by
    rcases eq_or_ne α.2 0 with h0 | h0
    · rw [h0]; simp; positivity
    · have : 1 ≤ |α.2| := Int.one_le_abs h0
      have hsq : |α.2| ≤ α.2 ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg (P.tr α)]
  rw [← hJ] at hsmall
  unfold Good at hm hm'
  have b1 := abs_le.mp (show |3 * (P.T v - m * P.N v.2)| ≤ P.N v.2 by rw [abs_mul]; simpa using hm)
  have b2 := abs_le.mp (show |3 * (P.T w - m' * P.N w.2)| ≤ P.N w.2 by rw [abs_mul]; simpa using hm')
  have b3 := abs_le.mp (show |19 * (P.T v * P.N w.2 - P.T w * P.N v.2)| ≤
      4 * (P.N v.2 * P.N w.2) by rw [abs_mul]; simpa using hsmall)
  set nV := P.N v.2
  set nW := P.N w.2
  -- multiply the band bounds by the other norm
  have c1 : -(nV * nW) ≤ 3 * (P.T v * nW - m * (nV * nW)) := by nlinarith [b1.1]
  have c2 : 3 * (P.T v * nW - m * (nV * nW)) ≤ nV * nW := by nlinarith [b1.2]
  have c3 : -(nV * nW) ≤ 3 * (P.T w * nV - m' * (nV * nW)) := by nlinarith [b2.1]
  have c4 : 3 * (P.T w * nV - m' * (nV * nW)) ≤ nV * nW := by nlinarith [b2.2]
  have pp : 0 < nV * nW := mul_pos nv nw
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hk : 1 ≤ m' - m := by omega
    have : nV * nW ≤ (m' - m) * (nV * nW) := by nlinarith
    nlinarith [b3.1, b3.2]
  · have hk : 1 ≤ m - m' := by omega
    have : nV * nW ≤ (m - m') * (nV * nW) := by nlinarith
    nlinarith [b3.1, b3.2]


/-! ### The ℤ-valued invariants `h_n` -/

variable (P)
open Classical in
noncomputable def band (v : V) : ℤ := if h : ∃ m, P.Good v m then Classical.choose h else 0
open Classical in
/-- `h_n(v) = ℓ(v₂) · [band v = n]` with `ℓ` = the ℤ-coordinate; `0` if `v₂ = 0` -/
noncomputable def hval (n : ℤ) (v : V) : ℤ :=
  if v.2 = 0 then 0 else if P.band v = n then v.2.1 else 0
variable {P}

theorem band_of_good (hD : 19 ≤ P.D) {v : V} (h2 : v.2 ≠ 0) {m : ℤ} (h : P.Good v m) :
    P.band v = m := by
  have hex : ∃ m, P.Good v m := ⟨m, h⟩
  unfold band
  split_ifs
  exact good_unique hD h2 (Classical.choose_spec hex) h

theorem band_neg (v : V) : P.band (-v) = P.band v := by
  unfold band; rw [Good_neg]

theorem det_add_right (a b : V) : P.det a (a + b) = P.det a b := by
  ext <;> simp [det, mul] <;> ring

theorem det_swap (a b : V) : P.det b a = -P.det a b := by
  ext <;> simp [det, mul] <;> ring

theorem isPM_neg {z : ℤ × ℤ} (h : isPM z) : isPM (-z) := by
  rcases h with h | h <;> rw [h]
  · right; rfl
  · left; rfl

theorem band_edge (hD : 19 ≤ P.D) {v w : V} (hv : P.Reach v) (hw : P.Reach w)
    (hdet : isPM (P.det v w)) (hv2 : v.2 ≠ 0) (hw2 : w.2 ≠ 0) : P.band v = P.band w := by
  obtain ⟨m, hm⟩ := band_reach hD hv hv2
  obtain ⟨m', hm'⟩ := band_reach hD hw hw2
  rw [band_of_good hD hv2 hm, band_of_good hD hw2 hm']
  exact band_eq hD hdet hv2 hw2 hm hm'

/-- `h_n` respects the basis-addition relations on the standard component. -/
theorem hval_add (hD : 19 ≤ P.D) (n : ℤ) {a b : V} (ha : P.Reach a) (hb : P.Reach b)
    (hdet : isPM (P.det a b)) : P.hval n (a + b) = P.hval n a + P.hval n b := by
  have hab : P.Reach (a + b) := Reach.step ha (by rw [det_add_right]; exact hdet)
  have hdet' : isPM (P.det b (a + b)) := by
    have : P.det b (a + b) = P.det b a := by
      rw [show a + b = b + a from add_comm a b, det_add_right]
    rw [this, det_swap]; exact isPM_neg hdet
  have hdet'' : isPM (P.det a (a + b)) := by rw [det_add_right]; exact hdet
  have hs : (a + b).2 = a.2 + b.2 := rfl
  unfold hval
  by_cases ha2 : a.2 = 0
  · by_cases hb2 : b.2 = 0
    · simp [hs, ha2, hb2]
    · have hab2 : (a + b).2 ≠ 0 := by rw [hs, ha2, zero_add]; exact hb2
      have := band_edge hD hb hab hdet' hb2 hab2
      simp only [ha2, hb2, ite_false, ite_true, zero_add, ← this, hs]
  · by_cases hb2 : b.2 = 0
    · have hab2 : (a + b).2 ≠ 0 := by rw [hs, hb2, add_zero]; exact ha2
      have := band_edge hD ha hab hdet'' ha2 hab2
      simp only [ha2, hb2, ite_false, ite_true, add_zero, ← this, hs]
    · have e1' := band_edge hD ha hb hdet ha2 hb2
      by_cases hab2 : (a + b).2 = 0
      · have hneg : a.2 = -b.2 := by rw [hs] at hab2; exact eq_neg_of_add_eq_zero_left hab2
        simp only [hab2, ha2, hb2, ite_true, ite_false, e1']
        split_ifs
        all_goals simp_all
      · have e2' := band_edge hD ha hab hdet'' ha2 hab2
        simp only [ha2, hb2, ite_false, ← e2', ← e1', hs]
        split_ifs
        all_goals simp_all

theorem hval_neg (n : ℤ) (a : V) : P.hval n (-a) = -P.hval n a := by
  unfold hval
  rw [band_neg]
  by_cases ha2 : a.2 = 0
  · simp [ha2]
  · have h' : -a.2 ≠ 0 := neg_ne_zero.mpr ha2
    simp only [Prod.snd_neg, Prod.fst_neg, h', ha2, ite_false]
    split_ifs <;> simp

/-! ### The universal additive presentation on the standard component -/

variable (P)
/-- generators: the primitive vectors of the standard component `c₀` -/
abbrev Gen := {v : V // P.Reach v}

/-- relations (1.1) of the preprint: `[-a] = -[a]`, and `[a+b] = [a]+[b]` for bases `(a, b)`
(by `units_pm`, `isPM` is exactly "is a unit" once `D ≥ 5`) -/
def relSet : Set (P.Gen →₀ ℤ) :=
  {f | (∃ a b : P.Gen, b.1 = -a.1 ∧ f = Finsupp.single a 1 + Finsupp.single b 1) ∨
       (∃ a b c : P.Gen, isPM (P.det a.1 b.1) ∧ c.1 = a.1 + b.1 ∧
          f = Finsupp.single c 1 - Finsupp.single a 1 - Finsupp.single b 1)}

/-- `U_{c₀}` is the quotient of `ℤ[c₀]` by this subgroup -/
noncomputable def relSub : AddSubgroup (P.Gen →₀ ℤ) := AddSubgroup.closure P.relSet

/-- the map `q : U → A²`, `[v] ↦ v` -/
noncomputable def qmap : (P.Gen →₀ ℤ) →+ V := Finsupp.liftAddHom (fun g => zmultiplesHom V g.1)

noncomputable def Phi (n : ℤ) : (P.Gen →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun g => AddMonoidHom.mulRight (P.hval n g.1))
variable {P}

theorem Phi_single (n : ℤ) (g : P.Gen) (k : ℤ) :
    P.Phi n (Finsupp.single g k) = k * P.hval n g.1 := by
  simp [Phi]

/-- each `h_n` descends to `U_{c₀}`: it kills every relation -/
theorem relSub_le_ker (hD : 19 ≤ P.D) (n : ℤ) : P.relSub ≤ (P.Phi n).ker := by
  unfold relSub
  rw [AddSubgroup.closure_le]
  rintro f (⟨a, b, hb, rfl⟩ | ⟨a, b, c, hdet, hc, rfl⟩)
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, Phi_single, one_mul, hb,
      hval_neg]; ring
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Phi_single, one_mul, hc]
    rw [hval_add hD n a.2 b.2 hdet]; ring

/-! ### The explicit kernel elements `X_j = g^j ([a] + [b] - [a+b])`, `g = E₁₂(τ)` -/

variable (P)
def Av (j : ℤ) : V := ((1, 1 - j), (-1, 0))
def Bv (j : ℤ) : V := ((-1 + j * P.r, j * P.s), (0, 1))
def ABv (j : ℤ) : V := ((j * P.r, 1 - j + j * P.s), (-1, 1))
variable {P}

theorem reach_A (j : ℤ) : P.Reach (Av j) :=
  Reach.step Reach.base (by right; ext <;> simp [det, e1, Av, mul])

theorem reach_B (j : ℤ) : P.Reach (P.Bv j) := by
  have h1 : P.Reach ((0, j), (1, 0)) := Reach.step Reach.base (by left; ext <;> simp [det, e1, mul])
  exact Reach.step h1 (by left; ext <;> simp [det, Bv, mul] <;> ring)

theorem reach_AB (j : ℤ) : P.Reach (P.ABv j) := by
  have h1 : P.Reach ((1, j), (1, 0)) := Reach.step Reach.base (by left; ext <;> simp [det, e1, mul])
  exact Reach.step h1 (by right; ext <;> simp [det, ABv, mul] <;> ring)

variable (P)
noncomputable def X (j : ℤ) : P.Gen →₀ ℤ :=
  Finsupp.single ⟨Av j, reach_A j⟩ 1 + Finsupp.single ⟨P.Bv j, reach_B j⟩ 1 -
    Finsupp.single ⟨P.ABv j, reach_AB j⟩ 1
variable {P}

theorem qmap_single (g : P.Gen) (k : ℤ) : P.qmap (Finsupp.single g k) = k • g.1 := by
  simp [qmap]

theorem qmap_X (j : ℤ) : P.qmap (P.X j) = 0 := by
  unfold X
  rw [map_sub, map_add, qmap_single, qmap_single, qmap_single]
  ext <;> simp [Av, Bv, ABv]

theorem hval_A (hD : 19 ≤ P.D) (n j : ℤ) : P.hval n (Av j) = if j - 1 = n then -1 else 0 := by
  have h2 : (Av j).2 ≠ 0 := by simp [Av]
  have hb : P.band (Av j) = j - 1 := by
    apply band_of_good hD h2
    unfold Good; simp [T, Av, mul, cj, N]
  unfold hval; simp only [h2, ↓reduceIte, hb]; simp [Av]

theorem hval_B (n j : ℤ) : P.hval n (P.Bv j) = 0 := by
  unfold hval; split_ifs <;> simp [Bv]

theorem N_m1_1 (hD : 19 ≤ P.D) : 5 ≤ P.N (-1, 1) := by
  have h := four_N (P := P) (-1, 1)
  have : 0 ≤ P.tr (-1, 1) ^ 2 := sq_nonneg _
  simp only at h; nlinarith

theorem hval_AB (hD : 19 ≤ P.D) (n j : ℤ) : P.hval n (P.ABv j) = if j = n then -1 else 0 := by
  have h2 : (P.ABv j).2 ≠ 0 := by simp [ABv]
  have hb : P.band (P.ABv j) = j := by
    apply band_of_good hD h2
    unfold Good
    have hT : P.T (P.ABv j) - j * P.N (P.ABv j).2 = -1 := by
      simp only [T, ABv, mul, cj, N]; ring
    rw [hT]
    have := N_m1_1 hD
    simp only [ABv] at this ⊢; simp; omega
  unfold hval; simp only [h2, ↓reduceIte, hb]; simp [ABv]

theorem Phi_X (hD : 19 ≤ P.D) (n j : ℤ) :
    P.Phi n (P.X j) = (if j = n then 1 else 0) - (if j = n + 1 then 1 else 0) := by
  unfold X
  rw [map_sub, map_add, Phi_single, Phi_single, Phi_single]
  simp only [one_mul, hval_A hD, hval_B, hval_AB hD]
  split_ifs <;> omega

/-! ### Main theorem -/

/-- **Theorem.**  Let `A = ℤ[τ]`, `τ² = sτ + r`, with `D = -(s² + 4r) ≥ 19` (every non-Euclidean
imaginary quadratic ring of integers).  Then the elements `X_0, X_1, …` of `ℤ[c₀]` lie in the
kernel of `q`, and their images in `U_{c₀} = ℤ[c₀] / relSub` are `ℤ`-linearly independent:
`ker (q : U_{c₀} → A²)` contains a free abelian group of infinite rank. -/
theorem main (hD : 19 ≤ P.D) :
    (∀ j, P.qmap (P.X j) = 0) ∧
    ∀ (N : ℕ) (c : ℕ → ℤ), (∑ j ∈ Finset.range N, c j • P.X (j : ℤ)) ∈ P.relSub →
      ∀ k < N, c k = 0 := by
  refine ⟨qmap_X, ?_⟩
  intro N c hmem
  have hPhi : ∀ n : ℤ, ∑ j ∈ Finset.range N,
      c j * ((if (j : ℤ) = n then 1 else 0) - (if (j : ℤ) = n + 1 then 1 else 0)) = 0 := by
    intro n
    have h0 := relSub_le_ker hD n hmem
    rw [AddMonoidHom.mem_ker, map_sum] at h0
    simpa [map_zsmul, Phi_X hD] using h0
  have single_sum : ∀ k < N, ∑ j ∈ Finset.range N, c j * (if (j : ℤ) = (k : ℤ) then 1 else 0)
      = c k := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Nat.cast_inj, hj]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  intro k
  induction k with
  | zero =>
    intro hk
    have h := hPhi (-1)
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [mul_sub]) , Finset.sum_sub_distrib] at h
    have e0 : ∑ j ∈ Finset.range N, c j * (if (j : ℤ) = -1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by
        have : (j : ℤ) ≠ -1 := by omega
        simp [this])
    have e1 : ∑ j ∈ Finset.range N, c j * (if (j : ℤ) = -1 + 1 then 1 else 0) = c 0 := by
      have := single_sum 0 hk; simpa using this
    rw [e0, e1] at h; linarith
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have h := hPhi (k : ℤ)
    rw [Finset.sum_congr rfl (fun j _ => by rw [mul_sub]), Finset.sum_sub_distrib] at h
    rw [single_sum k (by omega)] at h
    have e1 : ∑ j ∈ Finset.range N, c j * (if (j : ℤ) = (k : ℤ) + 1 then 1 else 0) = c (k + 1) := by
      have := single_sum (k + 1) hk; simpa using this
    rw [e1, hprev] at h; linarith

/-- fidelity check: the basis condition `isPM` is exactly "the determinant is a unit". -/
theorem isPM_iff_unit (hD : 5 ≤ P.D) (u : ℤ × ℤ) : (∃ w, P.mul u w = (1, 0)) ↔ isPM u := by
  constructor
  · rintro ⟨w, h⟩; exact units_pm hD h
  · rintro (h | h)
    · exact ⟨(1, 0), by rw [h]; simp [mul]⟩
    · exact ⟨(-1, 0), by rw [h]; simp [mul]⟩

end Params
end DulaGroth
