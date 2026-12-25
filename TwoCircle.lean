/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.WeilAssembly
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Step C6b.7e: the two-circle theorem (Neururer–Oliver, Lemma 3.10 and Theorem 3.11)

* `cay z₀ z = (z - z₀)/(z - z̄₀)` maps `ℍ` onto the unit disc with inverse `cayInv`.
* `cay_mob`: for a real Möbius map `M` of determinant `1` fixing `z₀`,
  `cay z₀ (M z) = κ · cay z₀ z` with `κ = (c z̄₀ + d)/(c z₀ + d)`, `|κ| = 1`.
* `const_on_circles`: if `κ` is not a root of unity and `H` is continuous on `ℍ` and invariant under
  `M`, then `H` is constant on each circle `|cay z₀ z| = R` (density of `{κⁿ}` in the unit circle).
* `disc_two_center`: a function on the disc that depends only on `|w|` and only on `|φ(w)|`,
  `φ(w) = (w - w₁)/(1 - w̄₁ w)`, `w₁ ≠ 0`, is constant (intermediate value theorem and a chain of
  radii that tends to `1`).
* `two_center`: `H` constant on the circles about two distinct points of `ℍ` is constant.

No `sorry`.
-/

namespace Artin1951

open Complex Filter Topology Set Metric

/-- The Cayley map centred at `z₀`. -/
noncomputable def cay (z₀ z : ℂ) : ℂ := (z - z₀) / (z - (starRingEnd ℂ) z₀)

/-- Its inverse. -/
noncomputable def cayInv (z₀ w : ℂ) : ℂ := (z₀ - (starRingEnd ℂ) z₀ * w) / (1 - w)

theorem sub_conj_ne {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    z - (starRingEnd ℂ) z₀ ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

theorem norm_cay_lt_one {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 < z.im) : ‖cay z₀ z‖ < 1 := by
  unfold cay
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_conj_ne hz₀ hz))]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; rw [← h] at hw; simp at hw

theorem cayInv_im {z₀ w : ℂ} (hw : ‖w‖ < 1) :
    (cayInv z₀ w).im = z₀.im * (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
  unfold cayInv
  rw [Complex.div_im, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  rw [div_sub_div_same]
  congr 1
  ring

theorem cayInv_im_pos {z₀ w : ℂ} (hz₀ : 0 < z₀.im) (hw : ‖w‖ < 1) : 0 < (cayInv z₀ w).im := by
  rw [cayInv_im hw]
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr (one_sub_ne hw)
  positivity

theorem conj_ne_self {z₀ : ℂ} (hz₀ : 0 < z₀.im) : z₀ - (starRingEnd ℂ) z₀ ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

theorem cay_cayInv {z₀ w : ℂ} (hz₀ : 0 < z₀.im) (hw : ‖w‖ < 1) : cay z₀ (cayInv z₀ w) = w := by
  have h1 := one_sub_ne hw
  have h2 := conj_ne_self hz₀
  unfold cay cayInv
  have h3 : (z₀ - (starRingEnd ℂ) z₀ * w) / (1 - w) - (starRingEnd ℂ) z₀ =
      (z₀ - (starRingEnd ℂ) z₀) / (1 - w) := by field_simp; ring
  have h4 : (z₀ - (starRingEnd ℂ) z₀ * w) / (1 - w) - z₀ =
      w * (z₀ - (starRingEnd ℂ) z₀) / (1 - w) := by field_simp; ring
  rw [h3, h4]
  field_simp

theorem cayInv_cay {z₀ z : ℂ} (hz₀ : 0 < z₀.im) (hz : 0 < z.im) : cayInv z₀ (cay z₀ z) = z := by
  have h1 := sub_conj_ne hz₀ hz
  have h2 := conj_ne_self hz₀
  unfold cay cayInv
  have h3 : 1 - (z - z₀) / (z - (starRingEnd ℂ) z₀) =
      (z₀ - (starRingEnd ℂ) z₀) / (z - (starRingEnd ℂ) z₀) := by field_simp; ring
  rw [h3]
  field_simp
  ring

theorem continuousOn_cayInv (z₀ : ℂ) : ContinuousOn (cayInv z₀) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  apply ContinuousAt.continuousWithinAt
  unfold cayInv
  exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (one_sub_ne hw)

/-! ## Möbius maps fixing `z₀` act as rotations -/

theorem den_ne_of_im_ne {c d : ℝ} {z : ℂ} (hz : z.im ≠ 0) (h : c ≠ 0 ∨ d ≠ 0) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  rcases him with hc | hz'
  · subst hc; simp at hre; rcases h with h | h <;> simp_all
  · exact hz hz'

theorem mob_sub_mob {a b c d : ℝ} (hdet : a * d - b * c = 1) {z w : ℂ}
    (hz : (c : ℂ) * z + d ≠ 0) (hw : (c : ℂ) * w + d ≠ 0) :
    mob a b c d z - mob a b c d w = (z - w) / (((c : ℂ) * z + d) * ((c : ℂ) * w + d)) := by
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  unfold mob
  rw [div_sub_div _ _ hz hw]
  congr 1
  linear_combination (z - w) * hdetC

theorem conj_mob (a b c d : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (mob a b c d z) = mob a b c d ((starRingEnd ℂ) z) := by
  unfold mob; simp [map_div₀, Complex.conj_ofReal]

/-- **`cay z₀ ∘ M = κ · cay z₀`** for `M` fixing `z₀`. -/
theorem cay_mob {a b c d : ℝ} (hdet : a * d - b * c = 1) {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hfix : mob a b c d z₀ = z₀) {z : ℂ} (hz : 0 < z.im) :
    cay z₀ (mob a b c d z) =
      (((c : ℂ) * (starRingEnd ℂ) z₀ + d) / ((c : ℂ) * z₀ + d)) * cay z₀ z := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  have hz₀' : z₀.im ≠ 0 := hz₀.ne'
  have hc₀ : ((starRingEnd ℂ) z₀).im ≠ 0 := by simp; exact hz₀.ne'
  have hdz : (c : ℂ) * z + d ≠ 0 := den_ne_of_im_ne hz.ne' hcd
  have hd₀ : (c : ℂ) * z₀ + d ≠ 0 := den_ne_of_im_ne hz₀' hcd
  have hdc : (c : ℂ) * (starRingEnd ℂ) z₀ + d ≠ 0 := den_ne_of_im_ne hc₀ hcd
  have hfixc : mob a b c d ((starRingEnd ℂ) z₀) = (starRingEnd ℂ) z₀ := by
    rw [← conj_mob, hfix]
  have hmz : 0 < (mob a b c d z).im := mob_im_pos (by linarith) hz
  have e1 : mob a b c d z - z₀ = (z - z₀) / (((c : ℂ) * z + d) * ((c : ℂ) * z₀ + d)) := by
    conv_lhs => rw [← hfix]
    exact mob_sub_mob hdet hdz hd₀
  have e2 : mob a b c d z - (starRingEnd ℂ) z₀ =
      (z - (starRingEnd ℂ) z₀) / (((c : ℂ) * z + d) * ((c : ℂ) * (starRingEnd ℂ) z₀ + d)) := by
    conv_lhs => rw [← hfixc]
    exact mob_sub_mob hdet hdz hdc
  have h1 := sub_conj_ne hz₀ hz
  have hdz' : z * (c : ℂ) + d ≠ 0 := by rw [mul_comm]; exact hdz
  have hd₀' : z₀ * (c : ℂ) + d ≠ 0 := by rw [mul_comm]; exact hd₀
  have hdc' : (starRingEnd ℂ) z₀ * (c : ℂ) + d ≠ 0 := by rw [mul_comm]; exact hdc
  unfold cay
  rw [e1, e2]
  field_simp

theorem norm_kappa {c d : ℝ} (z₀ : ℂ) (h : (c : ℂ) * z₀ + d ≠ 0) :
    ‖((c : ℂ) * (starRingEnd ℂ) z₀ + d) / ((c : ℂ) * z₀ + d)‖ = 1 := by
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr h)]
  rw [show (c : ℂ) * (starRingEnd ℂ) z₀ + d = (starRingEnd ℂ) ((c : ℂ) * z₀ + d) by simp,
    Complex.norm_conj]

/-! ## Density of the powers of `κ` -/

/-- A unit complex number that is not a root of unity has powers dense in the unit circle:
every `λ` with `|λ| = 1` lies in the closure of `{κⁿ : n ∈ ℤ}`. -/
theorem mem_closure_zpowers {κ : ℂ} (hκ1 : ‖κ‖ = 1) (hκ : ∀ n : ℕ, 0 < n → κ ^ n ≠ 1)
    {lam : ℂ} (hlam : ‖lam‖ = 1) : lam ∈ closure (Set.range fun n : ℤ => κ ^ n) := by
  set α := κ.arg
  have hκe : Complex.exp ((α : ℂ) * Complex.I) = κ := by
    have := Complex.norm_mul_exp_arg_mul_I κ; rw [hκ1] at this; simpa using this
  have hlame : Complex.exp ((lam.arg : ℂ) * Complex.I) = lam := by
    have := Complex.norm_mul_exp_arg_mul_I lam; rw [hlam] at this; simpa using this
  set S : AddSubgroup ℝ := AddSubgroup.closure {α, 2 * Real.pi}
  set E : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hE : Continuous E := by fun_prop
  have hES : E '' (S : Set ℝ) ⊆ Set.range fun n : ℤ => κ ^ n := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.mp ht
    refine ⟨m, ?_⟩
    simp only [E, ← hmn, zsmul_eq_mul]
    push_cast
    rw [show ((m : ℂ) * α + n * (2 * Real.pi)) * Complex.I =
        (m : ℂ) * ((α : ℂ) * Complex.I) + n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one, hκe]
  have hdense : Dense (S : Set ℝ) := by
    rcases AddSubgroup.dense_or_isCyclic S with h | h
    · exact h
    · exfalso
      obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := S)
      have hα : α ∈ S := AddSubgroup.subset_closure (by simp)
      have h2π : 2 * Real.pi ∈ S := AddSubgroup.subset_closure (by simp)
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨α, hα⟩)
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨2 * Real.pi, h2π⟩)
      have hm' : (m : ℝ) * (g : ℝ) = α := by
        have := congrArg Subtype.val hm; simpa [zsmul_eq_mul] using this
      have hn' : (n : ℝ) * (g : ℝ) = 2 * Real.pi := by
        have := congrArg Subtype.val hn; simpa [zsmul_eq_mul] using this
      have hn0 : n ≠ 0 := by
        rintro rfl; simp at hn'; try linarith [Real.pi_pos]
      have hpow : κ ^ n = 1 := by
        rw [← hκe, ← Complex.exp_int_mul]
        have : (n : ℂ) * ((α : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [← hm']
          have h2 : (2 * Real.pi : ℂ) = (n : ℂ) * (g : ℝ) := by exact_mod_cast hn'.symm
          rw [h2]; push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rcases Int.natAbs_eq n with h | h
      · apply hκ n.natAbs (Int.natAbs_pos.mpr hn0)
        rw [← zpow_natCast, ← h, hpow]
      · apply hκ n.natAbs (Int.natAbs_pos.mpr hn0)
        have : κ ^ (-(n.natAbs : ℤ)) = 1 := by rw [← h, hpow]
        rw [zpow_neg, inv_eq_one, zpow_natCast] at this
        exact this
  have hmem : lam.arg ∈ closure (S : Set ℝ) := by rw [hdense.closure_eq]; trivial
  have := image_closure_subset_closure_image hE (Set.mem_image_of_mem E hmem)
  rw [← hlame]
  exact closure_mono hES this

/-- **Lemma 3.10.** A continuous function on `ℍ` invariant under an elliptic Möbius map whose
rotation factor is not a root of unity is constant on the circles about its fixed point. -/
theorem const_on_circles {H : ℂ → ℂ} (hH : ContinuousOn H {z : ℂ | 0 < z.im}) {a b c d : ℝ}
    (hdet : a * d - b * c = 1) {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hfix : mob a b c d z₀ = z₀)
    (hκ : ∀ n : ℕ, 0 < n →
      (((c : ℂ) * (starRingEnd ℂ) z₀ + d) / ((c : ℂ) * z₀ + d)) ^ n ≠ 1)
    (hinv : ∀ z : ℂ, 0 < z.im → H (mob a b c d z) = H z) :
    ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → ‖cay z₀ z‖ = ‖cay z₀ z'‖ → H z = H z' := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  set κ := ((c : ℂ) * (starRingEnd ℂ) z₀ + d) / ((c : ℂ) * z₀ + d) with hκdef
  have hκ1 : ‖κ‖ = 1 := norm_kappa z₀ (den_ne_of_im_ne hz₀.ne' hcd)
  set G : ℂ → ℂ := fun w => H (cayInv z₀ w) with hG
  have hGc : ContinuousOn G (ball 0 1) := by
    refine hH.comp (continuousOn_cayInv z₀) (fun w hw => ?_)
    rw [mem_ball_zero_iff] at hw
    exact cayInv_im_pos hz₀ hw
  have hrot : ∀ w : ℂ, ‖w‖ < 1 → G (κ * w) = G w := by
    intro w hw
    have hzi := cayInv_im_pos hz₀ hw
    have h1 := cay_mob hdet hz₀ hfix hzi
    rw [cay_cayInv hz₀ hw, ← hκdef] at h1
    have h2 : mob a b c d (cayInv z₀ w) = cayInv z₀ (κ * w) := by
      rw [← h1, cayInv_cay hz₀ (mob_im_pos (by linarith) hzi)]
    simp only [hG]
    rw [← h2, hinv _ hzi]
  have hnorm : ∀ (n : ℤ) (w : ℂ), ‖κ ^ n * w‖ = ‖w‖ := by
    intro n w; rw [norm_mul, norm_zpow, hκ1, one_zpow, one_mul]
  have hnat : ∀ (n : ℕ) (w : ℂ), ‖w‖ < 1 → G (κ ^ n * w) = G w := by
    intro n
    induction n with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have : κ ^ (n + 1) * w = κ * (κ ^ n * w) := by ring
      rw [this, hrot _ (by rw [← zpow_natCast, hnorm]; exact hw), ih w hw]
  have hzpow : ∀ (n : ℤ) (w : ℂ), ‖w‖ < 1 → G (κ ^ n * w) = G w := by
    intro n w hw
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact hnat m w hw
    · have hw' : ‖κ ^ (-(m : ℤ)) * w‖ < 1 := by rw [hnorm]; exact hw
      have := hnat m _ hw'
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (norm_ne_zero_iff.mp (by rw [hκ1]; norm_num)),
        add_neg_cancel, zpow_zero, one_mul] at this
      exact this.symm
  have hall : ∀ lam : ℂ, ‖lam‖ = 1 → ∀ w : ℂ, ‖w‖ < 1 → G (lam * w) = G w := by
    intro lam hlam w hw
    set s := Set.range fun n : ℤ => κ ^ n
    have hcl := mem_closure_zpowers hκ1 hκ hlam
    have hsph : ∀ μ ∈ insert lam s, ‖μ‖ = 1 := by
      intro μ hμ
      rcases hμ with rfl | ⟨n, rfl⟩
      · exact hlam
      · simp [norm_zpow, hκ1]
    have heq := Set.EqOn.of_subset_closure (f := fun μ => G (μ * w)) (g := fun _ => G w)
      (s := s) (t := insert lam s)
      (by rintro _ ⟨n, rfl⟩; exact hzpow n w hw)
      (by
        refine hGc.comp (continuous_id.mul continuous_const).continuousOn (fun μ hμ => ?_)
        rw [mem_ball_zero_iff, norm_mul, hsph μ hμ, one_mul]; exact hw)
      continuousOn_const (Set.subset_insert _ _)
      (Set.insert_subset hcl subset_closure)
    exact heq (Set.mem_insert _ _)
  intro z z' hz hz' hR
  have hw := norm_cay_lt_one hz₀ hz
  have hw' := norm_cay_lt_one hz₀ hz'
  by_cases h0 : cay z₀ z = 0
  · have h0' : cay z₀ z' = 0 := by
      rw [← norm_eq_zero, ← hR, h0, norm_zero]
    rw [← cayInv_cay hz₀ hz, ← cayInv_cay hz₀ hz', h0, h0']
  · set lam := cay z₀ z' / cay z₀ z
    have hlam : ‖lam‖ = 1 := by
      rw [norm_div, ← hR, div_self (norm_ne_zero_iff.mpr h0)]
    have := hall lam hlam _ hw
    rw [div_mul_cancel₀ _ h0] at this
    simp only [hG] at this
    rw [cayInv_cay hz₀ hz', cayInv_cay hz₀ hz] at this
    exact this.symm

/-! ## Two centres in the disc -/

/-- `φ_{w₁}(w) = (w - w₁)/(1 - w̄₁ w)`. -/
noncomputable def dphi (w₁ w : ℂ) : ℂ := (w - w₁) / (1 - (starRingEnd ℂ) w₁ * w)

/-- The radial profile along a diameter: `‖(R e^{iθ} - a)/(1 - aR e^{iθ})‖`. -/
noncomputable def kprof (a R θ : ℝ) : ℝ :=
  ‖((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - a) /
    (1 - (a : ℂ) * R * Complex.exp ((θ : ℂ) * Complex.I))‖

theorem kprof_den_ne {a R : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hR : 0 ≤ R) (hR1 : R < 1) (θ : ℝ) :
    1 - (a : ℂ) * R * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 : (a : ℂ) * R * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hR, norm_one] at h2
  nlinarith

theorem continuous_kprof {a R : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hR : 0 ≤ R) (hR1 : R < 1) :
    Continuous (kprof a R) := by
  unfold kprof
  apply Continuous.norm
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact fun θ => kprof_den_ne ha ha1 hR hR1 θ

theorem kprof_zero {a R : ℝ} (ha1 : a < 1) (hR : 0 ≤ R) (hR1 : R < 1) (ha : 0 ≤ a) :
    kprof a R 0 = |R - a| / (1 - a * R) := by
  unfold kprof
  have hpos : 0 < 1 - a * R := by nlinarith
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [norm_div]
  rw [show (R : ℂ) - a = ((R - a : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - a * R = ((1 - a * R : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]

theorem kprof_pi {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    kprof a R Real.pi = (R + a) / (1 + a * R) := by
  unfold kprof
  have hpos : 0 < 1 + a * R := by positivity
  rw [Complex.exp_pi_mul_I, norm_div]
  rw [show (R : ℂ) * -1 - a = ((-(R + a) : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - a * R * -1 = ((1 + a * R : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos,
    abs_neg, abs_of_nonneg (by positivity)]

set_option maxHeartbeats 1600000 in
/-- **Two centres in the disc.** -/
theorem disc_two_center {G : ℂ → ℂ} {w₁ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₁0 : w₁ ≠ 0)
    (h0 : ∀ w w' : ℂ, ‖w‖ < 1 → ‖w'‖ < 1 → ‖w‖ = ‖w'‖ → G w = G w')
    (h1 : ∀ w w' : ℂ, ‖w‖ < 1 → ‖w'‖ < 1 → ‖dphi w₁ w‖ = ‖dphi w₁ w'‖ → G w = G w') :
    ∀ w : ℂ, ‖w‖ < 1 → G w = G 0 := by
  set a := ‖w₁‖ with ha_def
  have ha0 : 0 < a := norm_pos_iff.mpr hw₁0
  have ha1 : a < 1 := hw₁
  set u : ℂ := w₁ / a with hu
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha0, div_self ha0.ne']
  have hw₁u : w₁ = a * u := by rw [hu]; field_simp
  have hcu : (starRingEnd ℂ) u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; simp
  have hcw : (starRingEnd ℂ) w₁ = a * (starRingEnd ℂ) u := by
    rw [hw₁u, map_mul, Complex.conj_ofReal]
  -- radial profile
  set f : ℝ → ℂ := fun R => G (R : ℂ) with hf
  have hrad : ∀ w : ℂ, ‖w‖ < 1 → G w = f ‖w‖ := by
    intro w hw
    apply h0 w _ hw (by simpa using hw)
    simp
  -- φ along rotated points
  have hdphi_rot : ∀ R θ : ℝ, ‖dphi w₁ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * u)‖ =
      kprof a R θ := by
    intro R θ
    unfold dphi kprof
    rw [hcw, hw₁u]
    have e1 : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * u - a * u =
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - a) * u := by ring
    have e2 : 1 - (a : ℂ) * (starRingEnd ℂ) u * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * u) =
        1 - (a : ℂ) * R * Complex.exp ((θ : ℂ) * Complex.I) * ((starRingEnd ℂ) u * u) := by ring
    rw [e1, e2, hcu, mul_one, mul_div_right_comm, norm_mul, hu1, mul_one]
  -- the diameter points `P y` with `‖P y‖ = |a - y|/(1 - a y)` and `|φ(P y)| = y`
  set tP : ℝ → ℝ := fun y => (a - y) / (1 - a * y) with htP
  have hdphiP : ∀ y : ℝ, 0 ≤ y → y < 1 → ‖dphi w₁ ((tP y : ℂ) * u)‖ = y := by
    intro y hy hy1
    have hpos : 0 < 1 - a * y := by nlinarith
    have hpos2 : 0 < 1 - a ^ 2 := by nlinarith
    unfold dphi
    rw [hcw, hw₁u]
    have e : ((tP y : ℂ) * u - a * u) / (1 - a * (starRingEnd ℂ) u * ((tP y : ℂ) * u)) =
        ((-y : ℝ) : ℂ) * u := by
      have e2 : 1 - (a : ℂ) * (starRingEnd ℂ) u * ((tP y : ℂ) * u) = 1 - a * tP y := by
        rw [show (a : ℂ) * (starRingEnd ℂ) u * ((tP y : ℂ) * u) =
          a * tP y * ((starRingEnd ℂ) u * u) by ring, hcu, mul_one]
      have hd : (1 : ℂ) - a * tP y ≠ 0 := by
        have : (1 : ℝ) - a * tP y = (1 - a ^ 2) / (1 - a * y) := by
          simp only [htP]; field_simp; ring
        rw [show (1 : ℂ) - a * tP y = ((1 - a * tP y : ℝ) : ℂ) by push_cast; ring, this]
        exact_mod_cast (div_pos hpos2 hpos).ne'
      rw [e2]
      have hnum : tP y - a = -y * (1 - a * tP y) := by
        simp only [htP]; field_simp; ring
      rw [show (tP y : ℂ) * u - a * u = ((tP y - a : ℝ) : ℂ) * u by push_cast; ring, hnum]
      push_cast
      field_simp
    rw [e, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hy]
  have hnormP : ∀ y : ℝ, 0 ≤ y → y < 1 → ‖(tP y : ℂ) * u‖ = |a - y| / (1 - a * y) := by
    intro y hy hy1
    have hpos : 0 < 1 - a * y := by nlinarith
    rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_eq_abs, htP, abs_div,
      abs_of_pos hpos]
  have hnormP1 : ∀ y : ℝ, 0 ≤ y → y < 1 → ‖(tP y : ℂ) * u‖ < 1 := by
    intro y hy hy1
    have hpos : 0 < 1 - a * y := by nlinarith
    rw [hnormP y hy hy1, div_lt_one hpos]
    rcases le_total a y with h | h
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith
  set g : ℝ → ℂ := fun y => G ((tP y : ℂ) * u) with hg
  -- the key relation
  have hrel : ∀ R y : ℝ, 0 ≤ R → R < 1 → |R - a| / (1 - a * R) ≤ y →
      y ≤ (R + a) / (1 + a * R) → f R = g y := by
    intro R y hR hR1 hlo hhi
    have hy0 : 0 ≤ y := le_trans (div_nonneg (abs_nonneg _) (by nlinarith)) hlo
    have hy1 : y < 1 := by
      have : (R + a) / (1 + a * R) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      linarith
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc Real.pi_pos.le
      (continuous_kprof ha0.le ha1 hR hR1).continuousOn
      (show y ∈ Set.Icc (kprof a R 0) (kprof a R Real.pi) by
        rw [kprof_zero ha1 hR hR1 ha0.le, kprof_pi ha0.le hR]; exact ⟨hlo, hhi⟩)
    set w := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * u
    have hwn : ‖w‖ = R := by
      rw [norm_mul, norm_mul, hu1, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hR]; ring
    have hw1 : ‖w‖ < 1 := by rw [hwn]; exact hR1
    have e1 : G w = f R := by rw [hrad w hw1, hwn]
    have e2 : G w = g y := by
      apply h1 w _ hw1 (hnormP1 y hy0 hy1)
      rw [hdphi_rot, hθ, hdphiP y hy0 hy1]
    rw [← e1, e2]
  -- the chain of radii
  set c₀ := G 0
  have hf0 : f 0 = c₀ := by simp [hf, c₀]
  have hgP : ∀ y, 0 ≤ y → y < 1 → g y = f (|a - y| / (1 - a * y)) := by
    intro y hy hy1
    change G ((tP y : ℂ) * u) = _
    rw [hrad _ (hnormP1 y hy hy1), hnormP y hy hy1]
  have hga : g a = c₀ := by
    rw [hgP a ha0.le ha1, sub_self, abs_zero, zero_div, hf0]
  have h1a2 : (0 : ℝ) ≤ 1 - a ^ 2 := by nlinarith
  have h1a2' : (1 : ℝ) - a ^ 2 ≠ 0 := by nlinarith
  have hbase : ∀ R, 0 ≤ R → R ≤ a → f R = c₀ := by
    intro R hR hRa
    have hR1 : R < 1 := by linarith
    have hpos : 0 < 1 - a * R := by nlinarith
    rw [hrel R a hR hR1 _ _, hga]
    · rw [abs_of_nonpos (by linarith), div_le_iff₀ hpos]; nlinarith [mul_nonneg hR h1a2]
    · rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hR h1a2]
  set U : ℝ → ℝ := fun x => (x + a) / (1 + a * x) with hU
  have hU1 : ∀ x, 0 ≤ x → x < 1 → U x < 1 := by
    intro x hx hx1; simp only [hU]; rw [div_lt_one (by positivity)]; nlinarith
  have hUa : ∀ x, 0 ≤ x → a ≤ U x := by
    intro x hx; simp only [hU]; rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hx h1a2]
  have stepQ : ∀ X, a ≤ X → X < 1 → (∀ R, 0 ≤ R → R ≤ X → f R = c₀) →
      ∀ y, 0 ≤ y → y ≤ U X → g y = c₀ := by
    intro X haX hX1 hP y hy hyU
    have hy1 : y < 1 := lt_of_le_of_lt hyU (hU1 X (by linarith) hX1)
    have hpos : 0 < 1 - a * y := by nlinarith
    have hpos'' : (1 : ℝ) - y * a ≠ 0 := by nlinarith
    rcases le_total y a with hya | hya
    · set R := (a - y) / (1 - a * y)
      have hR0 : 0 ≤ R := div_nonneg (by linarith) hpos.le
      have hRa : R ≤ a := by rw [div_le_iff₀ hpos]; nlinarith [mul_nonneg hy h1a2]
      have hpR : 0 < 1 - a * R := by nlinarith
      have hR1' : 1 - a * R = (1 - a ^ 2) / (1 - a * y) := by
        simp only [R]; field_simp; ring
      have hR2 : a - R = y * (1 - a ^ 2) / (1 - a * y) := by
        simp only [R]; field_simp; ring
      have hlo : |R - a| / (1 - a * R) = y := by
        rw [abs_of_nonpos (by linarith), neg_sub, hR2, hR1']
        field_simp
      have hpR' : 0 < 1 + a * R := by nlinarith [mul_nonneg ha0.le hR0]
      rw [← hrel R y hR0 (by linarith) hlo.le _]
      · exact hP R hR0 (by linarith)
      · rw [← hlo, abs_of_nonpos (by linarith), div_le_div_iff₀ hpR hpR']
        nlinarith [mul_nonneg hR0 h1a2]
    · set R := (y - a) / (1 - a * y)
      have hR0 : 0 ≤ R := div_nonneg (by linarith) hpos.le
      have hRX : R ≤ X := by
        simp only [hU] at hyU
        rw [le_div_iff₀ (by nlinarith [mul_pos ha0 (lt_of_lt_of_le ha0 haX)])] at hyU
        rw [div_le_iff₀ hpos]; nlinarith
      have hR1 : R < 1 := by linarith
      have hR1' : 1 + a * R = (1 - a ^ 2) / (1 - a * y) := by
        simp only [R]; field_simp; ring
      have hR2 : R + a = y * (1 - a ^ 2) / (1 - a * y) := by
        simp only [R]; field_simp; ring
      have hhi : (R + a) / (1 + a * R) = y := by
        rw [hR2, hR1']; field_simp
      have hpR : 0 < 1 - a * R := by nlinarith
      have hpR' : 0 < 1 + a * R := by nlinarith [mul_nonneg ha0.le hR0]
      have h1R : (0 : ℝ) ≤ 1 - R ^ 2 := by nlinarith
      rw [← hrel R y hR0 hR1 _ hhi.ge]
      · exact hP R hR0 hRX
      · rw [← hhi, div_le_div_iff₀ hpR hpR']
        rcases le_total R a with h | h
        · rw [abs_of_nonpos (by linarith)]; nlinarith [mul_nonneg hR0 h1a2]
        · rw [abs_of_nonneg (by linarith)]; nlinarith [mul_nonneg ha0.le h1R]
  have stepP : ∀ Y, a ≤ Y → Y < 1 → (∀ y, 0 ≤ y → y ≤ Y → g y = c₀) →
      ∀ R, 0 ≤ R → R ≤ U Y → f R = c₀ := by
    intro Y haY hY1 hQ R hR hRU
    have hR1 : R < 1 := lt_of_le_of_lt hRU (hU1 Y (by linarith) hY1)
    have hpos : 0 < 1 - a * R := by nlinarith
    have hlo0 : 0 ≤ |R - a| / (1 - a * R) := div_nonneg (abs_nonneg _) hpos.le
    have hloY : |R - a| / (1 - a * R) ≤ Y := by
      rw [div_le_iff₀ hpos]
      rcases le_total R a with h | h
      · rw [abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg hR h1a2, mul_nonneg (by linarith : (0:ℝ) ≤ Y - a) hpos.le]
      · rw [abs_of_nonneg (by linarith)]
        simp only [hU] at hRU
        rw [le_div_iff₀ (by nlinarith : (0:ℝ) < 1 + a * Y)] at hRU
        nlinarith
    have hpR' : 0 < 1 + a * R := by nlinarith [mul_nonneg ha0.le hR]
    have h1R : (0 : ℝ) ≤ 1 - R ^ 2 := by nlinarith
    rw [hrel R _ hR hR1 le_rfl _]
    · exact hQ _ hlo0 hloY
    · rw [div_le_div_iff₀ hpos hpR']
      rcases le_total R a with h | h
      · rw [abs_of_nonpos (by linarith)]; nlinarith [mul_nonneg hR h1a2]
      · rw [abs_of_nonneg (by linarith)]; nlinarith [mul_nonneg ha0.le h1R]
  -- iterate
  set V : ℝ → ℝ := fun x => U (U x) with hV
  have hiter : ∀ n : ℕ, a ≤ V^[n] a ∧ V^[n] a < 1 ∧ ∀ R, 0 ≤ R → R ≤ V^[n] a → f R = c₀ := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, ha1, hbase⟩
    | succ n ih =>
      obtain ⟨h1', h2', h3'⟩ := ih
      rw [Function.iterate_succ_apply']
      have hUX1 := hU1 (V^[n] a) (by linarith) h2'
      have hUXa := hUa (V^[n] a) (by linarith)
      refine ⟨hUa (U (V^[n] a)) (by linarith), hU1 (U (V^[n] a)) (by linarith) hUX1, ?_⟩
      exact stepP _ hUXa hUX1 (stepQ _ h1' h2' h3')
  have hgap : ∀ x, 0 ≤ x → x < 1 → 1 - U x ≤ (1 - a) * (1 - x) := by
    intro x hx hx1
    have hpx : 0 < 1 + a * x := by positivity
    have e : 1 - U x = (1 - a) * (1 - x) / (1 + a * x) := by
      simp only [hU]; field_simp; ring
    rw [e]
    apply div_le_self (mul_nonneg (by linarith) (by linarith))
    nlinarith [mul_nonneg ha0.le hx]
  have hdecay : ∀ n : ℕ, 1 - V^[n] a ≤ (1 - a) ^ n := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero, id, pow_zero]; linarith
    | succ n ih =>
      obtain ⟨h1', h2', -⟩ := hiter n
      rw [Function.iterate_succ_apply']
      have hUx := hUa (V^[n] a) (by linarith)
      have hUx1 := hU1 (V^[n] a) (by linarith) h2'
      have e1 := hgap (U (V^[n] a)) (by linarith) hUx1
      have e2 := hgap (V^[n] a) (by linarith) h2'
      have h1a : 0 ≤ 1 - a := by linarith
      calc 1 - V (V^[n] a) = 1 - U (U (V^[n] a)) := rfl
        _ ≤ (1 - a) * (1 - U (V^[n] a)) := e1
        _ ≤ (1 - a) * ((1 - a) * (1 - V^[n] a)) := by gcongr
        _ ≤ 1 * ((1 - a) * (1 - V^[n] a)) := by
            have := mul_nonneg h1a (show (0 : ℝ) ≤ 1 - V^[n] a by linarith)
            nlinarith
        _ ≤ (1 - a) ^ (n + 1) := by
            rw [one_mul, pow_succ, mul_comm]; gcongr
  intro w hw
  rw [hrad w hw]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - ‖w‖ by linarith) (show 1 - a < 1 by linarith)
  have := hdecay n
  exact (hiter n).2.2 ‖w‖ (norm_nonneg _) (by linarith)

theorem conj_sub_ne {z₀ z₁ : ℂ} (hz₀ : 0 < z₀.im) (hz₁ : 0 < z₁.im) :
    (starRingEnd ℂ) z₁ - z₀ ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

/-- `φ_{cay z₀ z₁}(cay z₀ z) = -cay z₁ z · (z̄₁ - z₀)/(z₁ - z̄₀)`. -/
theorem dphi_cay {z₀ z₁ z : ℂ} (hz₀ : 0 < z₀.im) (hz₁ : 0 < z₁.im) (hz : 0 < z.im) :
    dphi (cay z₀ z₁) (cay z₀ z) =
      -cay z₁ z * (((starRingEnd ℂ) z₁ - z₀) / (z₁ - (starRingEnd ℂ) z₀)) := by
  have h1 := sub_conj_ne hz₀ hz
  have h2 := sub_conj_ne hz₀ hz₁
  have h3 := sub_conj_ne hz₁ hz
  have h4 := conj_sub_ne hz₀ hz₁
  have h5 := conj_ne_self hz₀
  have h5' : (starRingEnd ℂ) z₀ - z₀ ≠ 0 := by
    intro h; apply h5; linear_combination -h
  have hnum : cay z₀ z - cay z₀ z₁ = (z - z₁) * (z₀ - (starRingEnd ℂ) z₀) /
      ((z - (starRingEnd ℂ) z₀) * (z₁ - (starRingEnd ℂ) z₀)) := by
    unfold cay; field_simp; ring
  have hden : 1 - (starRingEnd ℂ) (cay z₀ z₁) * cay z₀ z =
      (z - (starRingEnd ℂ) z₁) * ((starRingEnd ℂ) z₀ - z₀) /
      (((starRingEnd ℂ) z₁ - z₀) * (z - (starRingEnd ℂ) z₀)) := by
    unfold cay
    rw [map_div₀, map_sub, map_sub, Complex.conj_conj]
    field_simp; ring
  unfold dphi
  rw [hnum, hden]
  unfold cay
  field_simp
  ring

theorem norm_dphi_cay {z₀ z₁ z : ℂ} (hz₀ : 0 < z₀.im) (hz₁ : 0 < z₁.im) (hz : 0 < z.im) :
    ‖dphi (cay z₀ z₁) (cay z₀ z)‖ = ‖cay z₁ z‖ := by
  rw [dphi_cay hz₀ hz₁ hz, norm_mul, norm_neg, norm_div]
  have : ‖z₁ - (starRingEnd ℂ) z₀‖ = ‖(starRingEnd ℂ) z₁ - z₀‖ := by
    rw [← Complex.norm_conj]; simp
  rw [this, div_self (norm_ne_zero_iff.mpr (conj_sub_ne hz₀ hz₁)), mul_one]

theorem cayInv_zero (z₀ : ℂ) : cayInv z₀ 0 = z₀ := by simp [cayInv]

/-- **Theorem 3.11.** A function on `ℍ` constant on the circles about two distinct points is
constant. -/
theorem two_center {H : ℂ → ℂ} {z₀ z₁ : ℂ} (hz₀ : 0 < z₀.im) (hz₁ : 0 < z₁.im) (hne : z₀ ≠ z₁)
    (hc₀ : ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → ‖cay z₀ z‖ = ‖cay z₀ z'‖ → H z = H z')
    (hc₁ : ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → ‖cay z₁ z‖ = ‖cay z₁ z'‖ → H z = H z') :
    ∀ z w : ℂ, 0 < z.im → 0 < w.im → H z = H w := by
  set G : ℂ → ℂ := fun w => H (cayInv z₀ w) with hG
  set w₁ := cay z₀ z₁
  have hw₁ : ‖w₁‖ < 1 := norm_cay_lt_one hz₀ hz₁
  have hw₁0 : w₁ ≠ 0 := by
    intro h; apply hne
    have := cayInv_cay hz₀ hz₁
    rw [show cay z₀ z₁ = w₁ from rfl, h, cayInv_zero] at this
    exact this
  have hG0 := disc_two_center (G := G) hw₁ hw₁0
    (fun w w' hw hw' hn => by
      apply hc₀ _ _ (cayInv_im_pos hz₀ hw) (cayInv_im_pos hz₀ hw')
      rw [cay_cayInv hz₀ hw, cay_cayInv hz₀ hw', hn])
    (fun w w' hw hw' hn => by
      apply hc₁ _ _ (cayInv_im_pos hz₀ hw) (cayInv_im_pos hz₀ hw')
      rw [← norm_dphi_cay hz₀ hz₁ (cayInv_im_pos hz₀ hw),
        ← norm_dphi_cay hz₀ hz₁ (cayInv_im_pos hz₀ hw'), cay_cayInv hz₀ hw,
        cay_cayInv hz₀ hw']
      exact hn)
  have key : ∀ z : ℂ, 0 < z.im → H z = G 0 := by
    intro z hz
    have := hG0 (cay z₀ z) (norm_cay_lt_one hz₀ hz)
    simp only [hG] at this ⊢
    rw [cayInv_cay hz₀ hz] at this
    exact this
  intro z w hz hw
  rw [key z hz, key w hw]

/-! ## The matrices `M(q, s, r)` -/

section Mmat

variable {q s : ℕ} {r c : ℤ}

/-- The fixed point `-r/q + i √(r/(1951 c q²))` of `M(q, s, r)`. -/
noncomputable def fixPt (q s : ℕ) (r c : ℤ) : ℂ :=
  ((-(r : ℝ) / q : ℝ) : ℂ) + ((Real.sqrt ((r : ℝ) / (1951 * c * (q : ℝ) ^ 2)) : ℝ) : ℂ) * I

theorem rc_pos (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hqs : (q : ℤ) * s = 1 + 1951 * r * c) :
    0 < (r : ℝ) * c := by
  have h : (q : ℝ) * s = 1 + 1951 * r * c := by exact_mod_cast hqs
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hs : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  nlinarith

theorem ratio_pos (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hc : c ≠ 0)
    (hqs : (q : ℤ) * s = 1 + 1951 * r * c) : 0 < (r : ℝ) / (1951 * c * (q : ℝ) ^ 2) := by
  have hrc := rc_pos hq3 hs3 hqs
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have : (r : ℝ) / (1951 * c * (q : ℝ) ^ 2) = (r * c) / (1951 * c ^ 2 * (q : ℝ) ^ 2) := by
    field_simp
  rw [this]
  have : 0 < (c : ℝ) ^ 2 := by positivity
  positivity

theorem fixPt_im (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hc : c ≠ 0)
    (hqs : (q : ℤ) * s = 1 + 1951 * r * c) : 0 < (fixPt q s r c).im := by
  unfold fixPt
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
  exact Real.sqrt_pos.mpr (ratio_pos hq3 hs3 hc hqs)

theorem Mmat_det (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hqs : (q : ℤ) * s = 1 + 1951 * r * c) :
    1 * (-3 + 4 / ((q : ℝ) * s)) - 2 * (r : ℝ) / q * (-(2 * 1951 * c) / s) = 1 := by
  have h : (q : ℝ) * s = 1 + 1951 * r * c := by exact_mod_cast hqs
  have hq : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hs : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp
  linear_combination (-4 : ℝ) * h

/-- The fixed-point equation `C z² + (D - A) z - B = 0`. -/
theorem fixPt_quad (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hc : c ≠ 0)
    (hqs : (q : ℤ) * s = 1 + 1951 * r * c) :
    ((-(2 * 1951 * c) / s : ℝ) : ℂ) * (fixPt q s r c) ^ 2 +
      (((-3 + 4 / ((q : ℝ) * s)) : ℝ) - ((1 : ℝ) : ℂ)) * fixPt q s r c -
      ((2 * r / q : ℝ) : ℂ) = 0 := by
  have h : (q : ℝ) * s = 1 + 1951 * r * c := by exact_mod_cast hqs
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  set y := Real.sqrt ((r : ℝ) / (1951 * c * (q : ℝ) ^ 2)) with hy
  have hy2 : y ^ 2 = (r : ℝ) / (1951 * c * (q : ℝ) ^ 2) :=
    Real.sq_sqrt (ratio_pos hq3 hs3 hc hqs).le
  set x : ℝ := -(r : ℝ) / q with hx
  set C : ℝ := -(2 * 1951 * c) / s
  set D : ℝ := -3 + 4 / ((q : ℝ) * s)
  set B : ℝ := 2 * r / q
  have him : 2 * C * x + (D - 1) = 0 := by
    simp only [C, D, x]; field_simp; linear_combination (-4 : ℝ) * h
  have hre : C * (x ^ 2 - y ^ 2) + (D - 1) * x - B = 0 := by
    rw [hy2]; simp only [C, D, x, B]; field_simp; linear_combination (2 * (r : ℝ)) * h
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold fixPt
  rw [← hx, ← hy]
  have hre' : ((C * (x ^ 2 - y ^ 2) + (D - 1) * x - B : ℝ) : ℂ) = 0 := by rw [hre]; simp
  have him' : ((y * (2 * C * x + (D - 1)) : ℝ) : ℂ) = 0 := by rw [him]; simp
  push_cast at hre' him' ⊢
  linear_combination hre' + Complex.I * him' + (C : ℂ) * (y : ℂ) ^ 2 * hI

theorem Mmat_C_ne (hs3 : 3 ≤ s) (hc : c ≠ 0) : (-(2 * 1951 * c) / s : ℝ) ≠ 0 := by
  have hs : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc')) hs

theorem fixPt_fixed (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hc : c ≠ 0)
    (hqs : (q : ℤ) * s = 1 + 1951 * r * c) :
    ArtinRep2.Mmat q s r c (fixPt q s r c) = fixPt q s r c := by
  have hden : ((-(2 * 1951 * c) / s : ℝ) : ℂ) * fixPt q s r c + ((-3 + 4 / ((q : ℝ) * s)) : ℝ) ≠ 0 :=
    den_ne_of_im_ne (fixPt_im hq3 hs3 hc hqs).ne' (Or.inl (Mmat_C_ne hs3 hc))
  have hquad := fixPt_quad hq3 hs3 hc hqs
  unfold ArtinRep2.Mmat mob
  rw [div_eq_iff hden]
  push_cast at hquad ⊢
  linear_combination -hquad

/-- **`κ` is not a root of unity**: otherwise the trace `-2 + 4/(qs)` would be an algebraic
integer, hence an integer. -/
theorem kappa_not_root (hq3 : 3 ≤ q) (hs3 : 3 ≤ s) (hc : c ≠ 0)
    (hqs : (q : ℤ) * s = 1 + 1951 * r * c) (n : ℕ) (hn : 0 < n) :
    (((((-(2 * 1951 * c) / s : ℝ)) : ℂ) * (starRingEnd ℂ) (fixPt q s r c) +
        ((-3 + 4 / ((q : ℝ) * s) : ℝ) : ℂ)) /
      ((((-(2 * 1951 * c) / s : ℝ)) : ℂ) * fixPt q s r c + ((-3 + 4 / ((q : ℝ) * s) : ℝ) : ℂ)))
      ^ n ≠ 1 := by
  have hquad0 := fixPt_quad hq3 hs3 hc hqs
  have hdet := Mmat_det hq3 hs3 hqs
  have him := fixPt_im hq3 hs3 hc hqs
  set C : ℝ := -(2 * 1951 * c) / s
  set D : ℝ := -3 + 4 / ((q : ℝ) * s)
  set B : ℝ := 2 * r / q
  set z₀ := fixPt q s r c
  set μ : ℂ := (C : ℂ) * z₀ + D with hμ
  have hμc : (starRingEnd ℂ) μ = (C : ℂ) * (starRingEnd ℂ) z₀ + D := by simp [hμ]
  have hquad : (C : ℂ) * z₀ ^ 2 + ((D : ℂ) - 1) * z₀ - B = 0 := by
    simpa using hquad0
  have hquadc : (C : ℂ) * (starRingEnd ℂ) z₀ ^ 2 + ((D : ℂ) - 1) * (starRingEnd ℂ) z₀ - B = 0 := by
    have := congrArg (starRingEnd ℂ) hquad
    simpa [map_sub, map_add, map_mul, Complex.conj_ofReal] using this
  have hne : z₀ - (starRingEnd ℂ) z₀ ≠ 0 := conj_ne_self him
  have hsum : (C : ℂ) * (z₀ + (starRingEnd ℂ) z₀) = 1 - D := by
    have h1 : (z₀ - (starRingEnd ℂ) z₀) * ((C : ℂ) * (z₀ + (starRingEnd ℂ) z₀) + (D - 1)) = 0 := by
      linear_combination hquad - hquadc
    have := (mul_eq_zero.mp h1).resolve_left hne
    linear_combination this
  have hprod : (C : ℂ) * (z₀ * (starRingEnd ℂ) z₀) = -B := by
    linear_combination -hquad + z₀ * hsum
  have hdetC : (1 : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  have hμμ : μ * (starRingEnd ℂ) μ = 1 := by
    rw [hμc, hμ]
    linear_combination (C : ℂ) * hprod + (D : ℂ) * hsum + hdetC
  have hμ0 : μ ≠ 0 := by intro h; rw [h, zero_mul] at hμμ; exact zero_ne_one hμμ
  intro hpow
  rw [← hμc] at hpow
  -- `μ̄^{2n} = 1`
  have h2n : (starRingEnd ℂ) μ ^ (2 * n) = 1 := by
    have e : (starRingEnd ℂ) μ / μ = (starRingEnd ℂ) μ ^ 2 := by
      field_simp; linear_combination -(starRingEnd ℂ) μ * hμμ
    rw [e, ← pow_mul] at hpow; exact hpow
  have h2n' : μ ^ (2 * n) = 1 := by
    have := congrArg (starRingEnd ℂ) h2n; simpa [map_pow] using this
  have hn2 : 0 < 2 * n := by omega
  have hint1 : IsIntegral ℤ μ := IsIntegral.of_pow hn2 (by rw [h2n']; exact isIntegral_one)
  have hint2 : IsIntegral ℤ ((starRingEnd ℂ) μ) :=
    IsIntegral.of_pow hn2 (by rw [h2n]; exact isIntegral_one)
  have htr : μ + (starRingEnd ℂ) μ = (((-2 + 4 / ((q : ℚ) * s) : ℚ)) : ℂ) := by
    have e : μ + (starRingEnd ℂ) μ = 1 + D := by
      rw [hμc, hμ]; linear_combination hsum
    rw [e]; simp only [D]; push_cast; ring
  have hintq : IsIntegral ℤ ((-2 + 4 / ((q : ℚ) * s) : ℚ)) := by
    have h := htr ▸ hint1.add hint2
    have hf : Function.Injective ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) :=
      (algebraMap ℚ ℂ).injective
    rw [← isIntegral_algHom_iff _ hf]
    convert h using 1
    simp
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintq
  have hk' : (k : ℚ) = -2 + 4 / ((q : ℚ) * s) := by simpa using hk
  have hqs9 : (9 : ℚ) ≤ (q : ℚ) * s := by
    have : (9 : ℕ) ≤ q * s := by nlinarith
    exact_mod_cast this
  have h1 : (0 : ℚ) < 4 / ((q : ℚ) * s) := by positivity
  have h2 : 4 / ((q : ℚ) * s) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h3 : (-2 : ℚ) < k := by linarith
  have h4 : (k : ℚ) < -1 := by linarith
  have h3' : (-2 : ℤ) < k := by exact_mod_cast h3
  have h4' : k < -1 := by exact_mod_cast h4
  omega

/-- Distinct primes `q ≠ q'` give distinct fixed points. -/
theorem fixPt_ne {q q' s : ℕ} {r r' c : ℤ} (hq3 : 3 ≤ q) (hq'3 : 3 ≤ q') (hs3 : 3 ≤ s)
    (hc : c ≠ 0) (hne : q ≠ q') (hqs : (q : ℤ) * s = 1 + 1951 * r * c)
    (hq's : (q' : ℤ) * s = 1 + 1951 * r' * c) : fixPt q s r c ≠ fixPt q' s r' c := by
  intro h
  have him := congrArg Complex.im h
  simp only [fixPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at him
  have h2 := (Real.sqrt_inj (ratio_pos hq3 hs3 hc hqs).le (ratio_pos hq'3 hs3 hc hq's).le).mp him
  have hR : (q : ℝ) * s = 1 + 1951 * r * c := by exact_mod_cast hqs
  have hR' : (q' : ℝ) * s = 1 + 1951 * r' * c := by exact_mod_cast hq's
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq'p : (0 : ℝ) < q' := Nat.cast_pos.mpr (by omega)
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h3 : (r : ℝ) * (q' : ℝ) ^ 2 = r' * (q : ℝ) ^ 2 := by
    field_simp at h2; linear_combination h2
  have h4 : ((q : ℝ) * s - 1) * (q' : ℝ) ^ 2 = ((q' : ℝ) * s - 1) * (q : ℝ) ^ 2 := by
    rw [hR, hR']; linear_combination 1951 * (c : ℝ) * h3
  have h5 : ((q' : ℝ) - q) * ((s : ℝ) * q * q' - q - q') = 0 := by linear_combination h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact hne (by exact_mod_cast (sub_eq_zero.mp h6).symm)
  · have hs : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    have hq : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have hq' : (3 : ℝ) ≤ q' := by exact_mod_cast hq'3
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ q * q')]

end Mmat

/-- **C6b.7e: the two-circle theorem holds.** -/
theorem twoCircle : TwoCircle := by
  intro H hH q q' s r r' c hq hq' hs hq2 hq'2 hs2 hqq' hc hqs hq's hinv hinv'
  have hq3 : 3 ≤ q := hq2
  have hq'3 : 3 ≤ q' := hq'2
  have hs3 : 3 ≤ s := hs2
  apply two_center (fixPt_im hq3 hs3 hc hqs) (fixPt_im hq'3 hs3 hc hq's)
    (fixPt_ne hq3 hq'3 hs3 hc hqq' hqs hq's)
  · exact const_on_circles hH (Mmat_det hq3 hs3 hqs) (fixPt_im hq3 hs3 hc hqs)
      (fixPt_fixed hq3 hs3 hc hqs) (kappa_not_root hq3 hs3 hc hqs) hinv
  · exact const_on_circles hH (Mmat_det hq'3 hs3 hq's) (fixPt_im hq'3 hs3 hc hq's)
      (fixPt_fixed hq'3 hs3 hc hq's) (kappa_not_root hq'3 hs3 hc hq's) hinv'

namespace ArtinRep2

variable (A : ArtinRep2)

/-- **The converse theorem for `ρ`, from the functional equations (C6b complete).** The
functional-equation data for `L(ρ, s)` (C3/C5) and the twisted Fricke relations for all primes
`q > 1951` (from C4) imply that `W` is a Maass form on `Γ₀(1951)` with character `χ`. -/
theorem isMaassForm1951_of_FE_twists {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : MeasureTheory.Integrable fun t : ℝ => Λ ((2 : ℝ) + t * Complex.I))
    (hi' : MeasureTheory.Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * Complex.I))
    (hdec : DecaysInStrip Λ (-1) 2)
    (hT : ∀ (q : ℕ) [Fact q.Prime], 1951 < q →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → A.TwistedFricke q ψ ε) :
    A.IsMaassForm1951 :=
  A.isMaassForm1951_of_FE ε hΛ hΛc hΛ'c hFE hi hi' hdec hT twoCircle

end ArtinRep2

end Artin1951
