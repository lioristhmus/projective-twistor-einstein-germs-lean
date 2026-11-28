module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_overlap_description

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_overlap_description_v1.raw_iff (δ ρ : ℝ) (p : CechPt) :
    p ∈ cechOverlapDomain δ ρ ↔
      (‖p.1‖ < δ ∧ ‖p.2‖ < ρ) ∧ p.2 ≠ 0 ∧
        (‖(cechSouthCoord p).1‖ < δ ∧ ‖(cechSouthCoord p).2‖ < ρ) :=
  Iff.rfl

theorem S_3_1_cech_overlap_description_v1.south_fst_norm (p : CechPt) :
    ‖(cechSouthCoord p).1‖ = ‖p.2‖⁻¹ * ‖p.1‖ := by
  have h : (cechSouthCoord p).1 = p.2⁻¹ • p.1 := by
    funext i
    show p.1 i / p.2 = p.2⁻¹ * p.1 i
    rw [div_eq_inv_mul]
  rw [h, norm_smul, norm_inv]

theorem S_3_1_cech_overlap_description_v1.south_snd_norm (p : CechPt) :
    ‖(cechSouthCoord p).2‖ = ‖p.2‖⁻¹ := by
  show ‖p.2⁻¹‖ = ‖p.2‖⁻¹
  exact norm_inv p.2

theorem S_3_1_cech_overlap_description_v1 : T_3_1_cech_overlap_description := by
  unfold T_3_1_cech_overlap_description
  intro δ ρ p
  rw [S_3_1_cech_overlap_description_v1.raw_iff,
    S_3_1_cech_overlap_description_v1.south_fst_norm,
    S_3_1_cech_overlap_description_v1.south_snd_norm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h0, h3, h4⟩
    have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
    exact ⟨h0, h2, h4, h1, (inv_mul_lt_iff₀' hpos).1 h3⟩
  · rintro ⟨h0, h2, h4, h1, h3⟩
    have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
    exact ⟨⟨h1, h2⟩, h0, (inv_mul_lt_iff₀' hpos).2 h3, h4⟩

end ProjectiveTwistorEinsteinGerms.Cards
