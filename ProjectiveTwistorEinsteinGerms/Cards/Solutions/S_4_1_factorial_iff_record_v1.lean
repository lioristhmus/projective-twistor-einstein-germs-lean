module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_iff_record
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open NormalizedQGroupedInput FullTensorHermitianNorm
open scoped BigOperators

/-- The full Hermitian norm is at most `2^(n+m)` times a bound on all components. -/
theorem S_4_1_factorial_iff_record_v1.full_le (n m : ℕ) (U : Spinor.MixedInput ℂ n m) (K : ℝ)
    (hc : ∀ (a : Fin (n + 1)) (b : Fin (m + 1)), ‖Spinor.mixedComponent ℂ n m a b U‖ ≤ K) :
    fullNorm n m U ≤ 2 ^ (n + m) * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc 0 0)
  have hsq : fullNorm n m U ^ 2 ≤ (2 ^ (n + m) * K) ^ 2 := by
    rw [fullNorm_sq_eq]
    have h1 : (∑ s : FullIndex n m,
        ‖Spinor.mixedComponent ℂ n m (Spinor.onesCount s.1) (Spinor.onesCount s.2) U‖ ^ 2) ≤
        ∑ _s : FullIndex n m, K ^ 2 :=
      Finset.sum_le_sum (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hc _ _) 2)
    have hcard : (∑ _s : FullIndex n m, K ^ 2) = (2 : ℝ) ^ (n + m) * K ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      simp [pow_add]
    have h2 : (1 : ℝ) ≤ 2 ^ (n + m) := one_le_pow₀ (by norm_num)
    have h3 : (2 : ℝ) ^ (n + m) * K ^ 2 ≤ (2 ^ (n + m) * K) ^ 2 := by
      rw [mul_pow]
      have h4 : (2 : ℝ) ^ (n + m) ≤ (2 ^ (n + m)) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg K)
    linarith
  exact (pow_le_pow_iff_left₀ (fullNorm_nonneg n m U) (mul_nonneg (by positivity) hK)
    two_ne_zero).mp hsq

theorem S_4_1_factorial_iff_record_v1.grouped_le (j : ℕ) (X : GroupedInput j) (L : ℝ)
    (hL : 0 ≤ L) (hX : ∀ k, ‖X.2 k‖ ≤ L) :
    groupedNorm j X ≤ fullNorm (j + 4) j X.1.1 + fullNorm j (j + 4) X.1.2 + L := by
  have he := groupedNorm_sq j X
  have hs : (∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2) ≤ L ^ 2 := by
    have h1 : (∑ k : ScalarIndex j, ‖X.2 k‖ ^ 2) ≤ ∑ _k : ScalarIndex j, L ^ 2 :=
      Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hX k) 2)
    have hc : Fintype.card (ScalarIndex j) ≤ 1 := by
      rw [Fintype.card_fin]
      split_ifs <;> norm_num
    have h2 : (∑ _k : ScalarIndex j, L ^ 2) ≤ L ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc' : (Fintype.card (ScalarIndex j) : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith [sq_nonneg L]
    exact h1.trans h2
  have ha := fullNorm_nonneg (j + 4) j X.1.1
  have hb := fullNorm_nonneg j (j + 4) X.1.2
  have hsq : groupedNorm j X ^ 2 ≤
      (fullNorm (j + 4) j X.1.1 + fullNorm j (j + 4) X.1.2 + L) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hL, mul_nonneg hb hL]
  exact (pow_le_pow_iff_left₀ (groupedNorm_nonneg j X) (by linarith) two_ne_zero).mp hsq

theorem S_4_1_factorial_iff_record_v1.plus_full (hT : T_3_1_residue_component_ev_bounds)
    (r : ℕ) (U : Spinor.FreePlus ℂ r) :
    fullNorm (r + 4) r U ≤ 2 ^ ((r + 4) + r) * (2 ^ (r + 2) * residueEvNormPlus r U) := by
  apply S_4_1_factorial_iff_record_v1.full_le
  intro a b
  have hT' := hT
  unfold T_3_1_residue_component_ev_bounds at hT'
  have h := (hT'.1 r U).1 a.val b.val
  have ha := a.isLt
  have hb := b.isLt
  unfold residuePlusComp at h
  split_ifs at h with hab
  · exact h
  · exact (hab ⟨by omega, by omega⟩).elim

theorem S_4_1_factorial_iff_record_v1.minus_full (hT : T_3_1_residue_component_ev_bounds)
    (r : ℕ) (U : Spinor.FreeMinus ℂ r) :
    fullNorm r (r + 4) U ≤ 2 ^ ((r + 4) + r) * (2 ^ (r + 2) * residueEvNormMinus r U) := by
  rw [show (r + 4) + r = r + (r + 4) by omega]
  apply S_4_1_factorial_iff_record_v1.full_le
  intro a b
  have hT' := hT
  unfold T_3_1_residue_component_ev_bounds at hT'
  have h := (hT'.2 r U).1 a.val b.val
  have ha := a.isLt
  have hb := b.isLt
  unfold residueMinusComp at h
  split_ifs at h with hab
  · exact h
  · exact (hab ⟨by omega, by omega⟩).elim

/-- The weighted full norm of one factorially bounded list term is geometric. -/
theorem S_4_1_factorial_iff_record_v1.weighted (R x C : ℝ) (hR : 0 < R) (hx : 0 < x)
    (hC : 0 ≤ C) (hRx : 16 * R ≤ x) (j : ℕ) (f : ℝ)
    (hf : f ≤ 2 ^ ((j + 4) + j) * (2 ^ (j + 2) * (C * (j.factorial : ℝ) * (x ^ j)⁻¹))) :
    weight R j * f ≤ 64 * C * ((1 : ℝ) / 2) ^ j := by
  have hw := weight_nonneg R hR.le j
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hq : 0 ≤ R / x := div_nonneg hR.le hx.le
  have hq16 : R / x ≤ 1 / 16 := by
    rw [div_le_iff₀ hx]
    linarith
  have hq8 : 2 * 2 * 2 * (R / x) ≤ 1 / 2 := by linarith
  have e1 : (2 * 2 * 2 * (R / x)) ^ j = 2 ^ j * 2 ^ j * 2 ^ j * (R ^ j * (x ^ j)⁻¹) := by
    rw [mul_pow, mul_pow, mul_pow, div_pow, div_eq_mul_inv]
  have e2 : weight R j = R ^ j * (j.factorial : ℝ)⁻¹ := by
    unfold weight
    rw [div_eq_mul_inv]
  have heq : weight R j * (2 ^ ((j + 4) + j) * (2 ^ (j + 2) * (C * (j.factorial : ℝ) *
      (x ^ j)⁻¹))) = 64 * C * (2 * 2 * 2 * (R / x)) ^ j := by
    rw [e1, e2]
    have e3 : R ^ j * (j.factorial : ℝ)⁻¹ * (2 ^ ((j + 4) + j) * (2 ^ (j + 2) *
        (C * (j.factorial : ℝ) * (x ^ j)⁻¹))) =
        64 * C * (2 ^ j * 2 ^ j * 2 ^ j * (R ^ j * (x ^ j)⁻¹)) *
          ((j.factorial : ℝ) * (j.factorial : ℝ)⁻¹) := by ring
    rw [e3, mul_inv_cancel₀ hfac, mul_one]
  calc
    weight R j * f ≤ weight R j * (2 ^ ((j + 4) + j) * (2 ^ (j + 2) *
        (C * (j.factorial : ℝ) * (x ^ j)⁻¹))) := mul_le_mul_of_nonneg_left hf hw
    _ = 64 * C * (2 * 2 * 2 * (R / x)) ^ j := heq
    _ ≤ 64 * C * ((1 : ℝ) / 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) hq) hq8 j)
        (mul_nonneg (by norm_num) hC)

theorem S_4_1_factorial_iff_record_v1.forward (hT : T_3_1_residue_component_ev_bounds)
    (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) (Λ : ℂ)
    (hp : ResidueFactorialPlus Up) (hm : ResidueFactorialMinus Um) :
    ∃ R : ℝ, 0 < R ∧ ∃ X : Record R,
      (∀ r : ℕ, freeFields (toFamily R X) r = (Up r, Um r)) ∧
      scalarField (toFamily R X) = Λ := by
  obtain ⟨Cp, Rp, hCp, hRp, hbp⟩ := hp
  obtain ⟨Cm, Rm, hCm, hRm, hbm⟩ := hm
  obtain ⟨R, hR, hRp', hRm', hR1⟩ : ∃ R : ℝ, 0 < R ∧ 16 * R ≤ Rp ∧ 16 * R ≤ Rm ∧
      R ≤ 1 / 16 :=
    ⟨min (min Rp Rm) 1 / 16, div_pos (lt_min (lt_min hRp hRm) one_pos) (by norm_num),
      by linarith [min_le_left (min Rp Rm) 1, min_le_left Rp Rm],
      by linarith [min_le_left (min Rp Rm) 1, min_le_right Rp Rm],
      by linarith [min_le_right (min Rp Rm) 1]⟩
  have hbound : ∀ j : ℕ, weight R j * groupedNorm j ((Up j, Um j), fun _ => Λ) ≤
      64 * Cp * ((1 : ℝ) / 2) ^ j + 64 * Cm * ((1 : ℝ) / 2) ^ j +
        ((1 : ℝ) / 2) ^ j * ‖Λ‖ := by
    intro j
    have hw := weight_nonneg R hR.le j
    have hg : groupedNorm j ((Up j, Um j), fun _ => Λ) ≤
        fullNorm (j + 4) j (Up j) + fullNorm j (j + 4) (Um j) + ‖Λ‖ :=
      S_4_1_factorial_iff_record_v1.grouped_le j ((Up j, Um j), fun _ => Λ) ‖Λ‖
        (norm_nonneg _) (fun _ => le_rfl)
    have hfp : fullNorm (j + 4) j (Up j) ≤
        2 ^ ((j + 4) + j) * (2 ^ (j + 2) * (Cp * (j.factorial : ℝ) * (Rp ^ j)⁻¹)) :=
      (S_4_1_factorial_iff_record_v1.plus_full hT j (Up j)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbp j) (by positivity))
          (by positivity))
    have hfm : fullNorm j (j + 4) (Um j) ≤
        2 ^ ((j + 4) + j) * (2 ^ (j + 2) * (Cm * (j.factorial : ℝ) * (Rm ^ j)⁻¹)) :=
      (S_4_1_factorial_iff_record_v1.minus_full hT j (Um j)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbm j) (by positivity))
          (by positivity))
    have a1 := S_4_1_factorial_iff_record_v1.weighted R Rp Cp hR hRp hCp.le hRp' j _ hfp
    have a2 := S_4_1_factorial_iff_record_v1.weighted R Rm Cm hR hRm hCm.le hRm' j _ hfm
    have hwle : weight R j ≤ ((1 : ℝ) / 2) ^ j := by
      have h1 : weight R j ≤ R ^ j :=
        div_le_self (pow_nonneg hR.le j) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j))
      exact h1.trans (pow_le_pow_left₀ hR.le (by linarith) j)
    have a3 := mul_le_mul_of_nonneg_right hwle (norm_nonneg Λ)
    have h := mul_le_mul_of_nonneg_left hg hw
    rw [mul_add, mul_add] at h
    linarith
  have hsum : SummableFamily R (fun j => ((Up j, Um j), fun _ => Λ)) := by
    unfold SummableFamily
    exact Summable.of_nonneg_of_le
      (fun j => mul_nonneg (weight_nonneg R hR.le j) (groupedNorm_nonneg j _)) hbound
      (((summable_geometric_two.mul_left (64 * Cp)).add
        (summable_geometric_two.mul_left (64 * Cm))).add (summable_geometric_two.mul_right ‖Λ‖))
  refine ⟨R, hR, ofFamily R hR.le (fun j => ((Up j, Um j), fun _ => Λ)) hsum, ?_, ?_⟩
  · intro r
    rw [toFamily_ofFamily R hR _ hsum]
    rfl
  · rw [toFamily_ofFamily R hR _ hsum]
    rfl

theorem S_4_1_factorial_iff_record_v1.coord_bound (R : ℝ) (hR : 0 < R) (X : Record R) (r : ℕ) :
    groupedNorm r (toFamily R X r) ≤ ‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
  have h := coordinate_norm_le R hR X r
  have hw := weight_pos R hR r
  have e : ‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹ = ‖X‖ / weight R r := by
    unfold weight
    rw [div_div_eq_mul_div, div_eq_mul_inv]
  rw [e]
  exact (le_div_iff₀ hw).mpr (by rw [mul_comm]; exact h)

theorem S_4_1_factorial_iff_record_v1.backward (hT : T_3_1_residue_component_ev_bounds)
    (R : ℝ) (hR : 0 < R) (X : Record R) :
    ResidueFactorialPlus (fun r => (freeFields (toFamily R X) r).1) ∧
    ResidueFactorialMinus (fun r => (freeFields (toFamily R X) r).2) := by
  have hT' := hT
  unfold T_3_1_residue_component_ev_bounds at hT'
  have hK : ∀ r : ℕ, 0 ≤ ‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹ := fun r =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (inv_nonneg.mpr (pow_nonneg hR.le r))
  have key : ∀ r : ℕ, 2 ^ (r + 2) * (‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹) ≤
      (4 * ‖X‖ + 1) * (r.factorial : ℝ) * ((R / 2) ^ r)⁻¹ := by
    intro r
    have ht : 0 ≤ (r.factorial : ℝ) * (R ^ r)⁻¹ * 2 ^ r :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (pow_nonneg hR.le r)))
        (pow_nonneg (by norm_num) r)
    have e1 : 2 ^ (r + 2) * (‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹) =
        4 * ‖X‖ * ((r.factorial : ℝ) * (R ^ r)⁻¹ * 2 ^ r) := by ring
    have e2 : (4 * ‖X‖ + 1) * (r.factorial : ℝ) * ((R / 2) ^ r)⁻¹ =
        (4 * ‖X‖ + 1) * ((r.factorial : ℝ) * (R ^ r)⁻¹ * 2 ^ r) := by
      rw [div_pow, inv_div, div_eq_mul_inv]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) ht
  refine ⟨⟨4 * ‖X‖ + 1, R / 2, by positivity, half_pos hR, fun r => ?_⟩,
    ⟨4 * ‖X‖ + 1, R / 2, by positivity, half_pos hR, fun r => ?_⟩⟩
  · refine ((hT'.1 r _).2 (‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹) (fun a j => ?_)).trans (key r)
    unfold residuePlusComp
    split_ifs
    · exact (component_norm_le_fullNorm _ _ _ _ _).trans
        ((plus_norm_le r (toFamily R X r)).trans (S_4_1_factorial_iff_record_v1.coord_bound R hR X r))
    · rw [norm_zero]
      exact hK r
  · refine ((hT'.2 r _).2 (‖X‖ * (r.factorial : ℝ) * (R ^ r)⁻¹) (fun a j => ?_)).trans (key r)
    unfold residueMinusComp
    split_ifs
    · exact (component_norm_le_fullNorm _ _ _ _ _).trans
        ((minus_norm_le r (toFamily R X r)).trans (S_4_1_factorial_iff_record_v1.coord_bound R hR X r))
    · rw [norm_zero]
      exact hK r

theorem S_4_1_factorial_iff_record_v1 (hT : T_3_1_residue_component_ev_bounds) :
    T_4_1_factorial_iff_record := by
  unfold T_4_1_factorial_iff_record
  exact ⟨S_4_1_factorial_iff_record_v1.forward hT, S_4_1_factorial_iff_record_v1.backward hT⟩

end ProjectiveTwistorEinsteinGerms.Cards
