module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_smooth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_massless
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_array_coeff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_realize
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_normal_series

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A radius `0 < s < δ` with `B s < 1`. -/
theorem S_3_1_residue_flat_contour_records_v1.radius (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ s : ℝ, 0 < s ∧ s < δ ∧ B * s < 1 := by
  refine ⟨min (δ / 2) (B⁻¹ / 2), lt_min (by linarith) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have h1 : B * min (δ / 2) (B⁻¹ / 2) ≤ B * (B⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
  have h2 : B * (B⁻¹ / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_inv_cancel₀ hB.ne']
  linarith

theorem S_3_1_residue_flat_contour_records_v1.factorial_ne_zero (n a : ℕ) :
    (((Nat.factorial n * Nat.factorial a : ℕ)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))

theorem S_3_1_residue_flat_contour_records_v1 (h₁ : T_3_1_residue_flat_contour_smooth)
    (h₂ : T_3_1_residue_flat_contour_symm) (h₃ : T_3_1_residue_flat_contour_massless)
    (h₄ : T_3_1_residue_flat_array_coeff) (h₅ : T_3_1_cech_normal_realize)
    (h₆ : T_3_1_residue_encoder_supported) (h₇ : T_3_1_residue_factorial_iff_exp)
    (h₈ : T_3_1_residue_encoder_formula) (h₉ : T_3_1_cech_coeff_normal_series) :
    T_3_1_residue_flat_contour_records := by
  unfold T_3_1_residue_flat_contour_records
  unfold T_3_1_residue_flat_contour_smooth at h₁
  unfold T_3_1_residue_flat_contour_symm at h₂
  unfold T_3_1_residue_flat_contour_massless at h₃
  unfold T_3_1_residue_flat_array_coeff at h₄
  unfold T_3_1_cech_normal_realize at h₅
  unfold T_3_1_residue_encoder_supported at h₆
  unfold T_3_1_residue_factorial_iff_exp at h₇
  unfold T_3_1_residue_encoder_formula at h₈
  unfold T_3_1_cech_coeff_normal_series at h₉
  refine ⟨?_, ?_⟩
  · intro U hU
    have hc : CechNormalArray 2 (residuePlusArray U) := ⟨h₆.1 U, (h₇.1 U).1 hU⟩
    obtain ⟨δ, ρ, hrep, _⟩ := h₅ 2 _ hc
    have hrep' : IsCechRep δ ρ (residueEncoderPlus U) := hrep
    obtain ⟨hsupp, A₀, B₀, _, hB, hbd⟩ := hc
    obtain ⟨hδ, _, _⟩ := hrep
    obtain ⟨s, hs0, hsδ, hBs⟩ := S_3_1_residue_flat_contour_records_v1.radius δ B₀ hδ hB
    refine ⟨δ / 2, by linarith, (h₁ δ ρ _ hrep').1, (h₂ δ ρ _ hrep').1,
      (h₃ δ ρ _ hrep').1, fun r => ?_⟩
    have harr : residueFlatArrayPlus (residueFlatContourPlus (residueEncoderPlus U)) r =
        HighestSpinor.ofInput (U r) := by
      funext u p
      have hco : cechCoeff s 1 (r + 4) (HighestSpinor.count u : ℕ)
            (-((Spinor.onesCount p : ℕ) : ℤ) - 1) (residueEncoderPlus U) =
          residuePlusArray U (r + 4) (HighestSpinor.count u : ℕ) (Spinor.onesCount p : ℕ) :=
        h₉ 2 (residuePlusArray U) A₀ B₀ s hsupp hB hbd hs0 hBs _ _ _
          (Nat.le_of_lt_succ (HighestSpinor.count u).isLt)
      have hle : (HighestSpinor.count u : ℕ) ≤ r + 4 ∧ (Spinor.onesCount p : ℕ) ≤ r :=
        ⟨Nat.le_of_lt_succ (HighestSpinor.count u).isLt,
          Nat.le_of_lt_succ (Spinor.onesCount p).isLt⟩
      rw [(h₄ δ ρ _ hrep' s hs0 hsδ).1 r u p, hco, h₈.1 U r _ _, mul_div_assoc',
        mul_div_cancel_left₀ _ (S_3_1_residue_flat_contour_records_v1.factorial_ne_zero _ _)]
      unfold residuePlusComp
      rw [dite_eq_left_of_eq_true (eq_true hle)]
      rfl
    unfold residueFlatRecordPlus
    rw [harr, HighestSpinor.plusProjection_ofInput]
  · intro U hU
    have hc : CechNormalArray (-6) (residueMinusArray U) := ⟨h₆.2 U, (h₇.2 U).1 hU⟩
    obtain ⟨δ, ρ, hrep, _⟩ := h₅ (-6) _ hc
    have hrep' : IsCechRep δ ρ (residueEncoderMinus U) := hrep
    obtain ⟨hsupp, A₀, B₀, _, hB, hbd⟩ := hc
    obtain ⟨hδ, _, _⟩ := hrep
    obtain ⟨s, hs0, hsδ, hBs⟩ := S_3_1_residue_flat_contour_records_v1.radius δ B₀ hδ hB
    refine ⟨δ / 2, by linarith, (h₁ δ ρ _ hrep').2, (h₂ δ ρ _ hrep').2,
      (h₃ δ ρ _ hrep').2, fun r => ?_⟩
    have harr : residueFlatArrayMinus (residueFlatContourMinus (residueEncoderMinus U)) r =
        HighestSpinor.ofNegative (U r) := by
      funext u p
      have hco : cechCoeff s 1 r (Spinor.onesCount p : ℕ)
            (-((HighestSpinor.count u : ℕ) : ℤ) - 1) (residueEncoderMinus U) =
          residueMinusArray U r (Spinor.onesCount p : ℕ) (HighestSpinor.count u : ℕ) :=
        h₉ (-6) (residueMinusArray U) A₀ B₀ s hsupp hB hbd hs0 hBs _ _ _
          (Nat.le_of_lt_succ (Spinor.onesCount p).isLt)
      have hle : (Spinor.onesCount p : ℕ) ≤ r ∧ (HighestSpinor.count u : ℕ) ≤ r + 4 :=
        ⟨Nat.le_of_lt_succ (Spinor.onesCount p).isLt,
          Nat.le_of_lt_succ (HighestSpinor.count u).isLt⟩
      rw [(h₄ δ ρ _ hrep' s hs0 hsδ).2 r u p, hco, h₈.2.2 U r _ _, mul_div_assoc',
        mul_div_cancel_left₀ _ (S_3_1_residue_flat_contour_records_v1.factorial_ne_zero _ _),
        HighestSpinor.ofNegative_component]
      unfold residueMinusComp
      rw [dite_eq_left_of_eq_true (eq_true hle)]
    unfold residueFlatRecordMinus
    rw [harr, HighestSpinor.minusProjection_ofNegative]

end ProjectiveTwistorEinsteinGerms.Cards
