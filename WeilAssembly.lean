/-
Copyright (c) 2026 Dula. All rights reserved.
Released under Apache 2.0 license.
-/
import Artin1951.WeilTwist

/-!
# Step C6b.7, part 2: from invariance under `M(q, s, r)` to `Γ₀(1951)`

* `hypLap_mob`, `Hfun_eigen`: `H = W - χ(q) W ∘ A₊` satisfies `(Im z)² ΔH = -¼ H` on `ℍ`.
* `Hfun_eq_zero_of_const`: if `H` is constant on `ℍ` then `H = 0` (constants have eigenvalue 0).
* `gamma0_decomp`: Dirichlet's theorem on primes in progressions writes
  `γ = (a b; C d)` with `C ≠ 0` as `Tᵘ (q r; C s) Tᵛ` with `q, s` primes as large as wanted, and
  gives a second prime `q' ≡ a` with `q' ≠ q`.
* `TwoCircle` (stated, open): a continuous function on `ℍ` invariant under `M(q, s, r)` and
  `M(q', s, r')` (two elliptic elements of infinite order with distinct fixed points) is constant
  (Neururer–Oliver, Theorem 3.11).
* `isMaassForm1951_of_twists`: the twisted Fricke relations for all primes `q > 1951`, the Fricke
  relation of `W` and `TwoCircle` give `W(γz) = χ(d) W(z)` on `Γ₀(1951)`.

No `sorry`.
-/

open scoped ContDiff

namespace Artin1951

open Complex Filter Topology Set

theorem mob_hasDerivAt {a b c d : ℝ} (hdet : a * d - b * c = 1) {z : ℂ}
    (hz : (c : ℂ) * z + d ≠ 0) :
    HasDerivAt (mob a b c d) (1 / ((c : ℂ) * z + d) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have h := h1.div h2 hz
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  convert h using 1
  · funext w; simp [mob]
  rw [show (a : ℂ) * ((c : ℂ) * z + d) - ((a : ℂ) * z + b) * c = 1 by linear_combination hdetC]

theorem mob_analyticAt {a b c d : ℝ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    AnalyticAt ℂ (mob a b c d) z := by
  unfold mob
  exact (analyticAt_const.mul analyticAt_id |>.add analyticAt_const).div
    (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) hz

theorem mob_factor {a b c d : ℝ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    z.im ^ 2 * ‖deriv (mob a b c d) z‖ ^ 2 = (mob a b c d z).im ^ 2 := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  have hden := mob_den_ne hz hcd
  rw [(mob_hasDerivAt hdet hden).deriv, mob_im, hdet, one_mul]
  have hn : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hden
  rw [norm_div, norm_one, norm_pow, Complex.sq_norm]
  field_simp

namespace ArtinRep2

variable (A : ArtinRep2)

theorem Wc_comp_mob_eigen {a b c d : ℝ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    ((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian (A.Wc ∘ mob a b c d) z =
      -(1 / 4) * A.Wc (mob a b c d z) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  have hden := mob_den_ne hz hcd
  have hg := mob_analyticAt (a := a) (b := b) hden
  have himg : 0 < (mob a b c d z).im := mob_im_pos (by linarith) hz
  have hC := (A.Wc_contDiffAt himg).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hF := hypLap_comp hC hg (mob_factor hdet hz)
  rw [Complex.real_smul, Complex.real_smul] at hF
  rw [hF]
  exact A.Wc_eigen himg hC

theorem contDiffAt_Wc_mob {a b c d : ℝ} (hdet : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (A.Wc ∘ mob a b c d) z := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h'; push_neg at h'; rw [h'.1, h'.2] at hdet; simp at hdet
  have hden := mob_den_ne hz hcd
  have himg : 0 < (mob a b c d z).im := mob_im_pos (by linarith) hz
  exact (A.Wc_contDiffAt himg).comp z
    ((mob_analyticAt (a := a) (b := b) hden).contDiffAt.restrict_scalars ℝ)

/-- **If `H = W - χ(q) W ∘ A₊` is constant on `ℍ`, it vanishes.** -/
theorem Hfun_eq_zero_of_const {q : ℕ} {r c s : ℤ} (hdet : (q : ℤ) * s - r * (1951 * c) = 1)
    (hconst : ∀ z w : ℂ, 0 < z.im → 0 < w.im → A.Hfun q r c s z = A.Hfun q r c s w) {z : ℂ}
    (hz : 0 < z.im) : A.Hfun q r c s z = 0 := by
  have hdetR : (q : ℝ) * (s : ℝ) - (r : ℝ) * ((1951 * c : ℤ) : ℝ) = 1 := by
    exact_mod_cast hdet
  have hsplit : A.Hfun q r c s =
      A.Wc - (chi (q : ZMod 1951)) • (A.Wc ∘ mob q r ((1951 * c : ℤ) : ℝ) s) := by
    funext w; simp [Hfun]
  have h1 := (A.Wc_contDiffAt hz).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have h2 := (A.contDiffAt_Wc_mob hdetR hz).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hlap : Laplacian.laplacian (A.Hfun q r c s) z =
      Laplacian.laplacian A.Wc z - chi (q : ZMod 1951) *
        Laplacian.laplacian (A.Wc ∘ mob q r ((1951 * c : ℤ) : ℝ) s) z := by
    have h3 : ContDiffAt ℝ 2
        ((chi (q : ZMod 1951)) • (A.Wc ∘ mob q r ((1951 * c : ℤ) : ℝ) s)) z := by
      have := h2.const_smul (chi (q : ZMod 1951)); exact this
    rw [hsplit, h1.laplacian_sub h3, InnerProductSpace.laplacian_smul _ h2, smul_eq_mul]
  have heig : ((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian (A.Hfun q r c s) z =
      -(1 / 4) * A.Hfun q r c s z := by
    rw [hlap, mul_sub, A.Wc_eigen hz h1, ← mul_assoc, mul_comm _ (chi _), mul_assoc,
      A.Wc_comp_mob_eigen hdetR hz]
    simp [Hfun]; ring
  have hzero : Laplacian.laplacian (A.Hfun q r c s) z = 0 := by
    have hev : A.Hfun q r c s =ᶠ[𝓝 z] fun _ => A.Hfun q r c s z := by
      filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
      exact hconst w z hw hz
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    simp
  rw [hzero, mul_zero] at heig
  have : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have h := heig.symm
  rw [neg_mul, neg_eq_zero, mul_eq_zero] at h
  exact h.resolve_left this

end ArtinRep2

/-- **Decomposition of `Γ₀` elements by Dirichlet's theorem.** For `a d - b C = 1`, `C ≠ 0` and
any bound `n₀`, there are primes `q, s > n₀` and integers `u, v` with `a = q + uC`, `d = s + vC`. -/
theorem exists_prime_congr (a b C d : ℤ) (hdet : a * d - b * C = 1) (hC : C ≠ 0) (x : ℤ)
    (hx : x = a ∨ x = d) (n₀ : ℕ) :
    ∃ p : ℕ, p > n₀ ∧ p.Prime ∧ ∃ u : ℤ, x = p + u * C := by
  set M := C.natAbs with hM
  have hM0 : M ≠ 0 := Int.natAbs_ne_zero.mpr hC
  have : NeZero M := ⟨hM0⟩
  have hCz : (C : ZMod M) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.natAbs_dvd.mpr dvd_rfl
  have hunit : IsUnit (x : ZMod M) := by
    have h := congrArg (fun t : ℤ => (t : ZMod M)) hdet
    push_cast at h
    rw [hCz, mul_zero, sub_zero] at h
    rcases hx with rfl | rfl
    · exact IsUnit.of_mul_eq_one _ h
    · exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)
  obtain ⟨p, hp, hprime, hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit n₀
  refine ⟨p, hp, hprime, ?_⟩
  have h1 : ((p : ℤ) : ZMod M) = (x : ZMod M) := by push_cast; exact hpx
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 : C ∣ x - p := Int.natAbs_dvd.mp (by rw [← hM]; exact h1)
  obtain ⟨u, hu⟩ := h2
  exact ⟨u, by linarith [hu]⟩

/-- **The two-circle theorem for `M(q, s, r)` (step C6b.7e, open).** -/
def TwoCircle : Prop :=
  ∀ (H : ℂ → ℂ), ContinuousOn H {z : ℂ | 0 < z.im} →
    ∀ (q q' s : ℕ) (r r' c : ℤ), q.Prime → q'.Prime → s.Prime → 2 < q → 2 < q' → 2 < s →
      q ≠ q' → c ≠ 0 → (q : ℤ) * s = 1 + 1951 * r * c → (q' : ℤ) * s = 1 + 1951 * r' * c →
      (∀ ζ : ℂ, 0 < ζ.im → H (ArtinRep2.Mmat q s r c ζ) = H ζ) →
      (∀ ζ : ℂ, 0 < ζ.im → H (ArtinRep2.Mmat q' s r' c ζ) = H ζ) →
      ∀ z w : ℂ, 0 < z.im → 0 < w.im → H z = H w

namespace ArtinRep2

variable (A : ArtinRep2)

theorem continuousOn_Hfun {q : ℕ} {r c s : ℤ} (hdet : (q : ℤ) * s - r * (1951 * c) = 1) :
    ContinuousOn (A.Hfun q r c s) {z : ℂ | 0 < z.im} := by
  have hdetR : (q : ℝ) * (s : ℝ) - (r : ℝ) * ((1951 * c : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
  intro w hw
  have hw' : 0 < w.im := hw
  have h1 := (A.Wc_contDiffAt hw').continuousAt
  have h2 := (A.contDiffAt_Wc_mob hdetR hw').continuousAt
  have : ContinuousAt (A.Hfun q r c s) w := by
    have h3 : ContinuousAt (fun z => A.Wc z - chi (q : ZMod 1951) *
        (A.Wc ∘ mob q r ((1951 * c : ℤ) : ℝ) s) z) w := h1.sub (continuousAt_const.mul h2)
    convert h3 using 1
    funext z; simp [Hfun]
  exact this.continuousWithinAt

/-- **C6b.7 (conditional on `TwoCircle`).** The twisted Fricke relations for all primes
`q > 1951` and the Fricke relation of `W` give `W(γz) = χ(d) W(z)` on `Γ₀(1951)`. -/
theorem isMaassForm1951_of_twists {ε : ℂ} (hF : A.FrickeRel ε)
    (hT : ∀ (q : ℕ) [Fact q.Prime], 1951 < q →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → A.TwistedFricke q ψ ε)
    (h2c : TwoCircle) : A.IsMaassForm1951 := by
  intro γ hγ z
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  set a : ℤ := γ 0 0 with ha
  set b : ℤ := γ 0 1 with hb
  set C : ℤ := γ 1 0 with hC
  set d : ℤ := γ 1 1 with hd
  have hdet : a * d - b * C = 1 := by
    have h := γ.2
    rw [Matrix.det_fin_two] at h
    simpa [ha, hb, hC, hd] using h
  have hcoe : ((γ • z : UpperHalfPlane) : ℂ) = ((a : ℂ) * z + b) / ((C : ℂ) * z + d) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [ha, hb, hC, hd]
  have hmW : ∀ w : UpperHalfPlane, A.maassW w = A.Wc w := fun w => rfl
  rw [hmW, hmW, hcoe]
  have hz : 0 < (z : ℂ).im := z.im_pos
  by_cases hC0 : C = 0
  · -- `γ = ±(1 b; 0 1)`
    rw [hC0, mul_zero, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
    · rw [hC0, ha1, hd1]
      have : ((((1 : ℤ) : ℂ)) * z + b) / ((((0 : ℤ) : ℂ)) * z + ((1 : ℤ) : ℂ)) =
          (z : ℂ) + ((b : ℝ) : ℂ) := by push_cast; ring
      rw [this, A.Wc_add_int]; simp
    · rw [hC0, ha1, hd1]
      have : ((((-1 : ℤ) : ℂ)) * z + b) / ((((0 : ℤ) : ℂ)) * z + ((-1 : ℤ) : ℂ)) =
          (z : ℂ) + (((-b : ℤ) : ℝ) : ℂ) := by push_cast; field_simp; ring
      rw [this, A.Wc_add_int]
      have : ((-1 : ℤ) : ZMod 1951) = -1 := by push_cast; ring
      rw [this, chi_neg_one, one_mul]
  -- `C ≠ 0`: write `C = 1951 c`
  obtain ⟨c, hc⟩ : (1951 : ℤ) ∣ C := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd C 1951).mp (by simpa [hC] using hγ)
    exact_mod_cast this
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hC0 hc
  obtain ⟨q, hq1951, hqp, u, hu⟩ := exists_prime_congr a b C d hdet hC0 a (Or.inl rfl) 1951
  obtain ⟨s, hs1951, hsp, v, hv⟩ := exists_prime_congr a b C d hdet hC0 d (Or.inr rfl) 1951
  obtain ⟨q', hq'q, hq'p, u', hu'⟩ := exists_prime_congr a b C d hdet hC0 a (Or.inl rfl) q
  have : Fact q.Prime := ⟨hqp⟩
  have : Fact s.Prime := ⟨hsp⟩
  have : Fact q'.Prime := ⟨hq'p⟩
  set r : ℤ := b - a * v - u * s with hr
  set r' : ℤ := b - a * v - u' * s with hr'
  have hqs : (q : ℤ) * s = 1 + 1951 * r * c := by
    rw [hr]; rw [hc] at hu hv hdet
    linear_combination hdet - (s : ℤ) * hu - a * hv
  have hq's : (q' : ℤ) * s = 1 + 1951 * r' * c := by
    rw [hr']; rw [hc] at hu' hv hdet
    linear_combination hdet - (s : ℤ) * hu' - a * hv
  have hq2 : 2 < q := by omega
  have hq'2 : 2 < q' := by omega
  have hs2 : 2 < s := by omega
  have hqq' : q ≠ q' := by omega
  have hmod : ∀ p : ℕ, 1951 < p → p.Prime → (1951 : ZMod p) ≠ 0 := by
    intro p hp hpp h0
    have : p ∣ 1951 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 1951 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hdetq : (q : ℤ) * s - r * (1951 * c) = 1 := by linear_combination hqs
  have hdetq' : (q' : ℤ) * s - r' * (1951 * c) = 1 := by linear_combination hq's
  -- `H` for `q` and for `q'` agree
  have hHH : ∀ ζ : ℂ, 0 < ζ.im → A.Hfun q' r' c s ζ = A.Hfun q r c s ζ := by
    intro ζ hζ
    have hchi : chi (q' : ZMod 1951) = chi (q : ZMod 1951) := by
      congr 1
      have h1 : ((q' : ℤ) : ZMod 1951) = ((q : ℤ) : ZMod 1951) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨(u' - u) * c, by rw [hc] at hu hu'; linear_combination hu' - hu⟩
      exact_mod_cast h1
    have hm : mob q' r' (1951 * c) s ζ = mob q r (1951 * c) s ζ + ((u - u' : ℤ) : ℝ) := by
      have hden : (((1951 * c : ℤ) : ℝ) : ℂ) * ζ + ((s : ℤ) : ℝ) ≠ 0 := by
        apply mob_den_ne hζ; left; exact_mod_cast mul_ne_zero (by norm_num) hc0
      have hnum : (q' : ℂ) * ζ + (r' : ℂ) = ((q : ℂ) * ζ + r) +
          ((u - u' : ℤ) : ℂ) * ((((1951 * c : ℤ) : ℝ) : ℂ) * ζ + ((s : ℤ) : ℝ)) := by
        have hu2 : (a : ℂ) = q + u * (1951 * c) := by rw [hc] at hu; exact_mod_cast hu
        have hu2' : (a : ℂ) = q' + u' * (1951 * c) := by rw [hc] at hu'; exact_mod_cast hu'
        simp only [hr, hr']
        push_cast
        linear_combination (ζ : ℂ) * (hu2 - hu2')
      unfold mob
      push_cast at hden hnum ⊢
      rw [hnum, add_div, mul_div_cancel_right₀ _ hden]
    unfold Hfun
    simp only [Int.cast_natCast]
    rw [hchi, hm, A.Wc_add_int]
  -- invariance and the two-circle theorem
  have hinv1 := fun (ζ : ℂ) (hζ : 0 < ζ.im) => A.Hfun_invariant (q := q) (s := s) (by omega) (by omega)
    (hmod q hq1951 hqp) (hmod s hs1951 hsp) hqs hF
    (fun ψ hψ => hT q hq1951 ψ hψ) (fun ψ hψ => hT s hs1951 ψ hψ) hζ
  have hinv2 : ∀ ζ : ℂ, 0 < ζ.im → A.Hfun q r c s (Mmat q' s r' c ζ) = A.Hfun q r c s ζ := by
    intro ζ hζ
    have hM : 0 < (Mmat q' s r' c ζ).im := by
      unfold Mmat
      apply mob_im_pos _ hζ
      have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'p.pos
      have hspos : (0 : ℝ) < s := by exact_mod_cast hsp.pos
      have hR : (q' : ℝ) * s = 1 + 1951 * r' * c := by exact_mod_cast hq's
      have : 1 * (-3 + 4 / ((q' : ℝ) * s)) - 2 * (r' : ℝ) / q' * (-(2 * 1951 * c) / s) = 1 := by
        field_simp; linear_combination (-4 : ℝ) * hR
      linarith
    rw [← hHH _ hM, ← hHH _ hζ]
    exact A.Hfun_invariant (q := q') (s := s) (by omega) (by omega)
      (hmod q' (by omega) hq'p) (hmod s hs1951 hsp) hq's hF
      (fun ψ hψ => hT q' (by omega) ψ hψ) (fun ψ hψ => hT s hs1951 ψ hψ) hζ
  have hconst := h2c (A.Hfun q r c s) (A.continuousOn_Hfun hdetq) q q' s r r' c hqp hq'p hsp hq2
    hq'2 hs2 hqq' hc0 hqs hq's (fun ζ hζ => hinv1 ζ hζ) hinv2
  have hzero := fun (w : ℂ) (hw : 0 < w.im) => A.Hfun_eq_zero_of_const hdetq hconst hw
  -- conclusion
  have hzv : 0 < ((z : ℂ) + ((v : ℝ) : ℂ)).im := by simpa using hz
  have h0 := hzero _ hzv
  unfold Hfun at h0
  have hWz : A.Wc ((z : ℂ) + ((v : ℝ) : ℂ)) = A.Wc z := A.Wc_add_int z v
  have hχ := chi_mul_eq_one hqs
  have hγz : ((a : ℂ) * z + b) / ((C : ℂ) * z + d) =
      mob q r (1951 * c) s ((z : ℂ) + ((v : ℝ) : ℂ)) + ((u : ℝ) : ℂ) := by
    have hden : (C : ℂ) * z + d ≠ 0 := by
      have := mob_den_ne (c := (C : ℝ)) (d := (d : ℝ)) hz (Or.inl (by exact_mod_cast hC0))
      exact_mod_cast this
    have hden2 : (((1951 * (c : ℝ) : ℝ)) : ℂ) * ((z : ℂ) + ((v : ℝ) : ℂ)) + ((s : ℝ) : ℂ) ≠ 0 := by
      apply mob_den_ne hzv; left
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
      positivity
    have hu2 : (a : ℂ) = q + u * (1951 * c) := by rw [hc] at hu; exact_mod_cast hu
    have hv2 : (d : ℂ) = s + v * (1951 * c) := by rw [hc] at hv; exact_mod_cast hv
    have hD : (C : ℂ) * z + d =
        (((1951 * (c : ℝ) : ℝ)) : ℂ) * ((z : ℂ) + ((v : ℝ) : ℂ)) + ((s : ℝ) : ℂ) := by
      rw [hv2, hc]; push_cast; ring
    unfold mob
    rw [hD, div_add' _ _ _ hden2]
    congr 1
    simp only [hr]
    push_cast
    rw [hu2]
    ring
  rw [hγz, A.Wc_add_int]
  have hds : chi (d : ZMod 1951) = chi (s : ZMod 1951) := by
    congr 1
    have h1 : ((d : ℤ) : ZMod 1951) = (((s : ℤ)) : ZMod 1951) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-(v * c), by rw [hc] at hv; linear_combination -hv⟩
    exact_mod_cast h1
  rw [hds]
  rw [hWz] at h0
  simp only [Int.cast_natCast] at h0
  linear_combination (-(chi (s : ZMod 1951))) * h0 -
    A.Wc (mob q r (1951 * c) s ((z : ℂ) + ((v : ℝ) : ℂ))) * hχ

/-- **C6b.4–C6b.7 combined.** From the functional-equation data for `L(ρ, s)` (C3/C5), the twisted
Fricke relations for all primes `q > 1951` (from C4) and `TwoCircle`: `W` is a Maass form on
`Γ₀(1951)` with character `χ`. -/
theorem isMaassForm1951_of_FE {Λ Λ' : ℂ → ℂ} (ε : ℂ) (hΛ : Differentiable ℂ Λ)
    (hΛc : ∀ s : ℂ, 3 / 2 < s.re → Λ s = A.compL s)
    (hΛ'c : ∀ s : ℂ, 3 / 2 < s.re → Λ' s = (starRingEnd ℂ) (A.compL ((starRingEnd ℂ) s)))
    (hFE : ∀ s : ℂ, Λ s = ε * ((1951 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * Λ' (1 - s))
    (hi : MeasureTheory.Integrable fun t : ℝ => Λ ((2 : ℝ) + t * Complex.I))
    (hi' : MeasureTheory.Integrable fun t : ℝ => Λ' ((2 : ℝ) + t * Complex.I))
    (hdec : DecaysInStrip Λ (-1) 2)
    (hT : ∀ (q : ℕ) [Fact q.Prime], 1951 < q →
      ∀ ψ : DirichletCharacter ℂ q, ψ ≠ 1 → A.TwistedFricke q ψ ε)
    (h2c : TwoCircle) : A.IsMaassForm1951 := by
  refine A.isMaassForm1951_of_twists (fun z hz => ?_) hT h2c
  have h := A.fricke_everywhere ε hΛ hΛc hΛ'c hFE hi hi' hdec ⟨z, hz⟩
  exact h

end ArtinRep2

end Artin1951
