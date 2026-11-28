module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_smooth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_contour_family_radius_v1.slice {k : ℕ} {T : Set (Fin k → ℂ)}
    {S : Set CechPt} {F : (Fin k → ℂ) → CechPt → ℂ}
    (hF : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => F q.1 q.2) (T ×ˢ S))
    {t : Fin k → ℂ} (ht : t ∈ T) : DifferentiableOn ℂ (F t) S :=
  hF.comp ((differentiable_const t).prodMk differentiable_id).differentiableOn
    (fun _ hp => ⟨ht, hp⟩)

theorem S_3_1_residue_contour_family_radius_v1.fac_plus {k : ℕ} {T : Set (Fin k → ℂ)}
    {U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r} (hU : IsResidueHoloPlusFamily k T U)
    {t : Fin k → ℂ} (ht : t ∈ T) : ResidueFactorialPlus (U t) := by
  obtain ⟨-, ⟨C, R₀, hC, hR₀, hb⟩, -⟩ := hU
  exact ⟨C, R₀, hC, hR₀, hb t ht⟩

theorem S_3_1_residue_contour_family_radius_v1.fac_minus {k : ℕ} {T : Set (Fin k → ℂ)}
    {U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r} (hU : IsResidueHoloMinusFamily k T U)
    {t : Fin k → ℂ} (ht : t ∈ T) : ResidueFactorialMinus (U t) := by
  obtain ⟨-, ⟨C, R₀, hC, hR₀, hb⟩, -⟩ := hU
  exact ⟨C, R₀, hC, hR₀, hb t ht⟩

theorem S_3_1_residue_contour_family_radius_v1.cech (h₁ : T_3_1_residue_family)
    (h₂ : T_3_1_residue_contour_rep_independent) (h₃ : T_3_1_residue_flat_contour_smooth)
    (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ) (F : (Fin k → ℂ) → CechPt → ℂ)
    (hF : IsCechBoundedFamily k T δ ρ F) :
    (∃ U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r, IsResidueHoloPlusFamily k T U ∧
        ∀ t ∈ T,
          (∀ (A : Fin 4 → Fin 2) (n : ℕ),
            ContDiffOn ℂ n (fun x => residueFlatContourPlus (F t) x A)
              (Metric.ball (0 : ResidueFlatPoint) (δ / 2))) ∧
          ∀ r : ℕ, residueFlatRecordPlus (residueFlatContourPlus (F t)) r = U t r) ∧
      (∃ U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r, IsResidueHoloMinusFamily k T U ∧
        ∀ t ∈ T,
          (∀ (B : Fin 4 → Fin 2) (n : ℕ),
            ContDiffOn ℂ n (fun x => residueFlatContourMinus (F t) x B)
              (Metric.ball (0 : ResidueFlatPoint) (δ / 2))) ∧
          ∀ r : ℕ, residueFlatRecordMinus (residueFlatContourMinus (F t)) r = U t r) := by
  unfold T_3_1_residue_family at h₁
  unfold T_3_1_residue_contour_rep_independent at h₂
  unfold T_3_1_residue_flat_contour_smooth at h₃
  have hF' := hF
  obtain ⟨-, hδ, hρ, hFd, -⟩ := hF'
  have hrep : ∀ t ∈ T, IsCechRep δ ρ (F t) := fun t ht =>
    ⟨hδ, hρ, S_3_1_residue_contour_family_radius_v1.slice hFd ht⟩
  constructor
  · obtain ⟨δ', ρ', hδ', hρ', hδδ, hρρ, U, aN, aS, hU, hN, hS, -, hsum⟩ := h₁.1.1 k T δ ρ F hF
    refine ⟨U, hU, fun t ht => ⟨fun A n => (h₃ δ ρ (F t) (hrep t ht)).1 A n, fun r => ?_⟩⟩
    have hcoh : CechCohomologous 2 δ ρ (F t) δ' ρ' (residueEncoderPlus (U t)) := by
      refine ⟨δ', ρ', hδ', hρ', hδδ, le_rfl, hρρ, le_rfl, aN t, aS t,
        S_3_1_residue_contour_family_radius_v1.slice hN ht,
        S_3_1_residue_contour_family_radius_v1.slice hS ht, fun p hp => ?_⟩
      have h := (hsum t ht p hp).tsum_eq
      change residueEncoderPlus (U t) p = _ at h
      show F t p - residueEncoderPlus (U t) p = cechDiff 2 (aN t) (aS t) p
      rw [h, sub_sub_cancel]
    obtain ⟨-, -, -, hrec⟩ := h₂.1.2 (U t)
      (S_3_1_residue_contour_family_radius_v1.fac_plus hU ht) δ ρ (F t) δ' ρ' (hrep t ht) hcoh
    exact hrec r
  · obtain ⟨δ', ρ', hδ', hρ', hδδ, hρρ, U, aN, aS, hU, hN, hS, -, hsum⟩ := h₁.2.1 k T δ ρ F hF
    refine ⟨U, hU, fun t ht => ⟨fun B n => (h₃ δ ρ (F t) (hrep t ht)).2 B n, fun r => ?_⟩⟩
    have hcoh : CechCohomologous (-6) δ ρ (F t) δ' ρ' (residueEncoderMinus (U t)) := by
      refine ⟨δ', ρ', hδ', hρ', hδδ, le_rfl, hρρ, le_rfl, aN t, aS t,
        S_3_1_residue_contour_family_radius_v1.slice hN ht,
        S_3_1_residue_contour_family_radius_v1.slice hS ht, fun p hp => ?_⟩
      have h := (hsum t ht p hp).tsum_eq
      change residueEncoderMinus (U t) p = _ at h
      show F t p - residueEncoderMinus (U t) p = cechDiff (-6) (aN t) (aS t) p
      rw [h, sub_sub_cancel]
    obtain ⟨-, -, -, hrec⟩ := h₂.2.2 (U t)
      (S_3_1_residue_contour_family_radius_v1.fac_minus hU ht) δ ρ (F t) δ' ρ' (hrep t ht) hcoh
    exact hrec r

theorem S_3_1_residue_contour_family_radius_v1.lists (h₁ : T_3_1_residue_family)
    (h₃ : T_3_1_residue_flat_contour_smooth) (h₄ : T_3_1_residue_flat_contour_records)
    (k : ℕ) (T : Set (Fin k → ℂ)) (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r)
    (V : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r)
    (hU : IsResidueHoloPlusFamily k T U) (hV : IsResidueHoloMinusFamily k T V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ T,
      ((∀ (A : Fin 4 → Fin 2) (n : ℕ),
          ContDiffOn ℂ n (fun x => residueFlatContourPlus (residueEncoderPlus (U t)) x A)
            (Metric.ball (0 : ResidueFlatPoint) ε)) ∧
        ∀ r : ℕ, residueFlatRecordPlus
          (residueFlatContourPlus (residueEncoderPlus (U t))) r = U t r) ∧
      ((∀ (B : Fin 4 → Fin 2) (n : ℕ),
          ContDiffOn ℂ n (fun x => residueFlatContourMinus (residueEncoderMinus (V t)) x B)
            (Metric.ball (0 : ResidueFlatPoint) ε)) ∧
        ∀ r : ℕ, residueFlatRecordMinus
          (residueFlatContourMinus (residueEncoderMinus (V t))) r = V t r) := by
  unfold T_3_1_residue_family at h₁
  unfold T_3_1_residue_flat_contour_smooth at h₃
  unfold T_3_1_residue_flat_contour_records at h₄
  obtain ⟨δ₁, ρ₁, hb₁, -⟩ := h₁.1.2 k T U hU
  obtain ⟨δ₂, ρ₂, hb₂, -⟩ := h₁.2.2 k T V hV
  obtain ⟨-, hδ₁, hρ₁, hd₁, -⟩ := hb₁
  obtain ⟨-, hδ₂, hρ₂, hd₂, -⟩ := hb₂
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), fun t ht =>
    ⟨⟨fun A n => ?_, fun r => ?_⟩, ⟨fun B n => ?_, fun r => ?_⟩⟩⟩
  · exact ((h₃ δ₁ ρ₁ _ ⟨hδ₁, hρ₁, S_3_1_residue_contour_family_radius_v1.slice
      (F := fun t => residueEncoderPlus (U t)) hd₁ ht⟩).1 A n).mono
      (Metric.ball_subset_ball (min_le_left _ _))
  · obtain ⟨-, -, -, -, -, h⟩ := h₄.1 (U t)
      (S_3_1_residue_contour_family_radius_v1.fac_plus hU ht)
    exact h r
  · exact ((h₃ δ₂ ρ₂ _ ⟨hδ₂, hρ₂, S_3_1_residue_contour_family_radius_v1.slice
      (F := fun t => residueEncoderMinus (V t)) hd₂ ht⟩).2 B n).mono
      (Metric.ball_subset_ball (min_le_right _ _))
  · obtain ⟨-, -, -, -, -, h⟩ := h₄.2 (V t)
      (S_3_1_residue_contour_family_radius_v1.fac_minus hV ht)
    exact h r

theorem S_3_1_residue_contour_family_radius_v1 (h₁ : T_3_1_residue_family)
    (h₂ : T_3_1_residue_contour_rep_independent) (h₃ : T_3_1_residue_flat_contour_smooth)
    (h₄ : T_3_1_residue_flat_contour_records) : T_3_1_residue_contour_family_radius := by
  unfold T_3_1_residue_contour_family_radius
  exact ⟨S_3_1_residue_contour_family_radius_v1.cech h₁ h₂ h₃,
    S_3_1_residue_contour_family_radius_v1.lists h₁ h₃ h₄⟩

end ProjectiveTwistorEinsteinGerms.Cards
