module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_domain_geometry_v1.chart_iff (δ ρ : ℝ) (p : CechPt) :
    p ∈ cechChartDomain δ ρ ↔ (‖p.1‖ < δ ∧ ‖p.2‖ < ρ) :=
  Iff.rfl

theorem S_3_1_cech_domain_geometry_v1.raw_iff (δ ρ : ℝ) (p : CechPt) :
    p ∈ cechOverlapDomain δ ρ ↔
      (p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ) :=
  Iff.rfl

theorem S_3_1_cech_domain_geometry_v1.south_fst_norm (p : CechPt) :
    ‖(cechSouthCoord p).1‖ = ‖p.2‖⁻¹ * ‖p.1‖ := by
  have h : (cechSouthCoord p).1 = p.2⁻¹ • p.1 := by
    funext i
    show p.1 i / p.2 = p.2⁻¹ * p.1 i
    rw [div_eq_inv_mul]
  rw [h, norm_smul, norm_inv]

theorem S_3_1_cech_domain_geometry_v1.south_snd_norm (p : CechPt) :
    ‖(cechSouthCoord p).2‖ = ‖p.2‖⁻¹ := by
  show ‖p.2⁻¹‖ = ‖p.2‖⁻¹
  exact norm_inv p.2

/-- The overlap as an intersection of open conditions. -/
theorem S_3_1_cech_domain_geometry_v1.overlap_eq (δ ρ : ℝ) :
    cechOverlapDomain δ ρ =
      {p : CechPt | p.2 ≠ 0} ∩ ({p : CechPt | ‖p.2‖ < ρ} ∩
        ({p : CechPt | 1 < ρ * ‖p.2‖} ∩
          ({p : CechPt | ‖p.1‖ < δ} ∩ {p : CechPt | ‖p.1‖ < δ * ‖p.2‖}))) := by
  ext p
  rw [S_3_1_cech_domain_geometry_v1.raw_iff, S_3_1_cech_domain_geometry_v1.chart_iff,
    S_3_1_cech_domain_geometry_v1.chart_iff, S_3_1_cech_domain_geometry_v1.south_fst_norm,
    S_3_1_cech_domain_geometry_v1.south_snd_norm]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h0, h3, h4⟩
    have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
    exact ⟨h0, h2, (inv_lt_iff_one_lt_mul₀ hpos).1 h4, h1, (inv_mul_lt_iff₀' hpos).1 h3⟩
  · rintro ⟨h0, h2, h4, h1, h3⟩
    have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
    exact ⟨⟨h1, h2⟩, h0, (inv_mul_lt_iff₀' hpos).2 h3, (inv_lt_iff_one_lt_mul₀ hpos).2 h4⟩

theorem S_3_1_cech_domain_geometry_v1 : T_3_1_cech_domain_geometry := by
  unfold T_3_1_cech_domain_geometry
  intro δ ρ
  have o1 : IsOpen {p : CechPt | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have o2 : IsOpen {p : CechPt | ‖p.2‖ < ρ} := isOpen_lt continuous_snd.norm continuous_const
  have o3 : IsOpen {p : CechPt | 1 < ρ * ‖p.2‖} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_snd.norm)
  have o4 : IsOpen {p : CechPt | ‖p.1‖ < δ} := isOpen_lt continuous_fst.norm continuous_const
  have o5 : IsOpen {p : CechPt | ‖p.1‖ < δ * ‖p.2‖} :=
    isOpen_lt continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  have hmono : ∀ δ' ρ' : ℝ, δ' ≤ δ → ρ' ≤ ρ →
      cechChartDomain δ' ρ' ⊆ cechChartDomain δ ρ ∧
        cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ := by
    intro δ' ρ' hδ hρ
    have hc : cechChartDomain δ' ρ' ⊆ cechChartDomain δ ρ := by
      intro p hp
      obtain ⟨h1, h2⟩ := (S_3_1_cech_domain_geometry_v1.chart_iff δ' ρ' p).1 hp
      exact (S_3_1_cech_domain_geometry_v1.chart_iff δ ρ p).2
        ⟨lt_of_lt_of_le h1 hδ, lt_of_lt_of_le h2 hρ⟩
    refine ⟨hc, ?_⟩
    intro p hp
    obtain ⟨hp1, h0, hs⟩ := (S_3_1_cech_domain_geometry_v1.raw_iff δ' ρ' p).1 hp
    exact (S_3_1_cech_domain_geometry_v1.raw_iff δ ρ p).2 ⟨hc hp1, h0, hc hs⟩
  refine ⟨?_, ?_, ?_, hmono, ?_⟩
  · show IsOpen ({p : CechPt | ‖p.1‖ < δ} ∩ {p : CechPt | ‖p.2‖ < ρ})
    exact o4.inter o2
  · rw [S_3_1_cech_domain_geometry_v1.overlap_eq]
    exact o1.inter (o2.inter (o3.inter (o4.inter o5)))
  · intro p hp
    obtain ⟨hc, h0, hs⟩ := (S_3_1_cech_domain_geometry_v1.raw_iff δ ρ p).1 hp
    have hinv : cechSouthCoord (cechSouthCoord p) = p := by
      refine Prod.ext ?_ ?_
      · funext i
        show p.1 i / p.2 / p.2⁻¹ = p.1 i
        rw [div_inv_eq_mul, div_mul_cancel₀ _ h0]
      · show (p.2⁻¹)⁻¹ = p.2
        exact inv_inv p.2
    refine ⟨(S_3_1_cech_domain_geometry_v1.raw_iff δ ρ _).2 ⟨hs, (inv_ne_zero h0 : p.2⁻¹ ≠ 0), ?_⟩, hinv⟩
    rw [hinv]
    exact hc
  · intro hδ hρ z
    by_cases hz : ‖z‖ < ρ
    · left
      refine (S_3_1_cech_domain_geometry_v1.chart_iff δ ρ _).2 ⟨?_, hz⟩
      show ‖(0 : CechFiber)‖ < δ
      rw [norm_zero]
      exact hδ
    · right
      have hz1 : 1 < ‖z‖ := lt_of_lt_of_le hρ (not_lt.1 hz)
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans zero_lt_one hz1)
      refine ⟨hz0, (S_3_1_cech_domain_geometry_v1.chart_iff δ ρ _).2 ⟨?_, ?_⟩⟩
      · have h0 : (fun i : Fin 2 => (0 : CechFiber) i / z) = (0 : CechFiber) := by
          funext i
          show (0 : ℂ) / z = 0
          exact zero_div z
        show ‖(fun i : Fin 2 => (0 : CechFiber) i / z)‖ < δ
        rw [h0, norm_zero]
        exact hδ
      · show ‖z⁻¹‖ < ρ
        rw [norm_inv]
        exact lt_trans (inv_lt_one_of_one_lt₀ hz1) hρ

end ProjectiveTwistorEinsteinGerms.Cards
