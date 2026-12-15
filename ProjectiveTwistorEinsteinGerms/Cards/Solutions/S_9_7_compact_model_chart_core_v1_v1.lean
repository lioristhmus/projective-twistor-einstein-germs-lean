module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

private theorem isCompact_compactModelSky : IsCompact {z : P9Pt | CompactModelSky z} := by
  have hClosed : IsClosed {z : P9Pt | CompactModelSky z} := by
    have h0 : IsClosed {z : P9Pt | z 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {z : P9Pt | z 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
    have h3 : IsClosed {z : P9Pt | z 3 = 0} := isClosed_eq (continuous_apply 3) continuous_const
    have h2 : IsClosed {z : P9Pt | ‖z 2‖ ≤ 1} :=
      isClosed_le (continuous_apply 2).norm continuous_const
    have h4 : IsClosed {z : P9Pt | ‖z 4‖ ≤ 1} :=
      isClosed_le (continuous_apply 4).norm continuous_const
    have heq : {z : P9Pt | CompactModelSky z} =
        ({z : P9Pt | z 0 = 0} ∩ {z : P9Pt | z 1 = 0} ∩ {z : P9Pt | z 3 = 0}) ∩
          ({z : P9Pt | ‖z 2‖ ≤ 1} ∩ {z : P9Pt | ‖z 4‖ ≤ 1}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CompactModelSky, k5Sky, and_assoc]
    rw [heq]
    exact ((h0.inter h1).inter h3).inter (h2.inter h4)
  refine (isCompact_closedBall (0 : P9Pt) 1).of_isClosed_subset hClosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro q
  fin_cases q
  · simp [hz.1.1]
  · simp [hz.1.2.1]
  · exact hz.2.1
  · simp [hz.1.2.2]
  · exact hz.2.2

private theorem compactModelSkyOverlap_eq_set (i j : K5Chart) :
    {z : P9Pt | CompactModelSkyOverlap i j z} =
      {z : P9Pt | CompactModelSky z} ∩
        {z : P9Pt | (i.1 ≠ j.1 → ‖z 4‖ = 1) ∧ (i.2 ≠ j.2 → ‖z 2‖ = 1)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CompactModelSkyOverlap, CompactModelSky,
    k5Overlap, k5Sky, k5Transition, k5FlipKappa, k5FlipPi]
  constructor
  · rintro ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, ⟨hpi, hka⟩, ⟨_, ht2, ht4⟩⟩
    refine ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, ?_, ?_⟩
    · intro hne
      have hne4 : z 4 ≠ 0 := hpi hne
      have hinv4 : ‖(z 4)⁻¹‖ ≤ 1 := by
        by_cases hk : i.2 = j.2
        · simpa [hk, hne] using ht4
        · simpa [hk, hne] using ht4
      rw [norm_inv] at hinv4
      have hpos : 0 < ‖z 4‖ := norm_pos_iff.mpr hne4
      have hge1 : (1 : ℝ) ≤ ‖z 4‖ := (inv_le_one_iff₀.mp hinv4).resolve_left (not_le.mpr hpos)
      exact le_antisymm hz4 hge1
    · intro hne
      have hne2 : z 2 ≠ 0 := hka hne
      have hinv2 : ‖(z 2)⁻¹‖ ≤ 1 := by
        by_cases hp : i.1 = j.1
        · simpa [hp, hne] using ht2
        · simpa [hp, hne] using ht2
      rw [norm_inv] at hinv2
      have hpos : 0 < ‖z 2‖ := norm_pos_iff.mpr hne2
      have hge1 : (1 : ℝ) ≤ ‖z 2‖ := (inv_le_one_iff₀.mp hinv2).resolve_left (not_le.mpr hpos)
      exact le_antisymm hz2 hge1
  · rintro ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, h4eq, h2eq⟩
    have hne4 : i.1 ≠ j.1 → z 4 ≠ 0 := fun hne => by
      intro h0
      have := h4eq hne
      simp [h0] at this
    have hne2 : i.2 ≠ j.2 → z 2 ≠ 0 := fun hne => by
      intro h0
      have := h2eq hne
      simp [h0] at this
    refine ⟨⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩, ⟨hne4, hne2⟩, ?_⟩
    by_cases hk : i.2 = j.2 <;> by_cases hp : i.1 = j.1
    · simp [hk, hp, hz0, hz1, hz3, hz2, hz4]
    · simp [hk, hp, hz0, hz1, hz3, hz2, h4eq hp]
    · simp [hk, hp, hz0, hz1, hz3, hz4, h2eq hk]
    · simp [hk, hp, hz0, hz1, hz3, h2eq hk, h4eq hp]

private theorem isCompact_compactModelSkyOverlap (i j : K5Chart) :
    IsCompact {z : P9Pt | CompactModelSkyOverlap i j z} := by
  rw [compactModelSkyOverlap_eq_set]
  have hClosed : IsClosed {z : P9Pt | (i.1 ≠ j.1 → ‖z 4‖ = 1) ∧ (i.2 ≠ j.2 → ‖z 2‖ = 1)} := by
    have h1 : IsClosed {z : P9Pt | i.1 ≠ j.1 → ‖z 4‖ = 1} := by
      by_cases h : i.1 ≠ j.1
      · simpa [h] using isClosed_eq (continuous_apply 4).norm continuous_const
      · simp [h]
    have h2 : IsClosed {z : P9Pt | i.2 ≠ j.2 → ‖z 2‖ = 1} := by
      by_cases h : i.2 ≠ j.2
      · simpa [h] using isClosed_eq (continuous_apply 2).norm continuous_const
      · simp [h]
    exact h1.inter h2
  exact isCompact_compactModelSky.inter_right hClosed

private theorem compactModel_norm_pi (i j : K5Chart) (z : P9Pt) :
    ‖k5Transition i j z 4‖ = if i.1 = j.1 then ‖z 4‖ else ‖z 4‖⁻¹ := by
  by_cases hp : i.1 = j.1 <;> by_cases hk : i.2 = j.2 <;>
    simp [k5Transition, k5FlipKappa, k5FlipPi, hp, hk]

private theorem compactModel_norm_kappa (i j : K5Chart) (z : P9Pt) :
    ‖k5Transition i j z 2‖ = if i.2 = j.2 then ‖z 2‖ else ‖z 2‖⁻¹ := by
  by_cases hp : i.1 = j.1 <;> by_cases hk : i.2 = j.2 <;>
    simp [k5Transition, k5FlipKappa, k5FlipPi, hp, hk]

theorem S_9_7_compact_model_chart_core_v1_v1
    (hFlat : T_5_flat_charts_cocycle) : T_9_7_compact_model_chart_core_v1 := by
  refine ⟨isCompact_compactModelSkyOverlap, ?_⟩
  intro ι i chart K
  have hK : K = {z : P9Pt | CompactModelSky z} ∩ ⋂ u : ι,
      {z : P9Pt | CompactModelSkyOverlap i (chart u) z} := by
    ext z
    simp [K]
  refine ⟨?_, ?_⟩
  · rw [hK]
    exact isCompact_compactModelSky.inter_right (isClosed_iInter fun u =>
      (isCompact_compactModelSkyOverlap i (chart u)).isClosed)
  intro z hz u v w
  have hu : CompactModelSkyOverlap i (chart u) z := hz.2 u
  have hv : CompactModelSkyOverlap i (chart v) z := hz.2 v
  have hu' : z ∈ {z : P9Pt | CompactModelSky z} ∩
      {z : P9Pt | (i.1 ≠ (chart u).1 → ‖z 4‖ = 1) ∧ (i.2 ≠ (chart u).2 → ‖z 2‖ = 1)} :=
    compactModelSkyOverlap_eq_set i (chart u) ▸ hu
  have hv' : z ∈ {z : P9Pt | CompactModelSky z} ∩
      {z : P9Pt | (i.1 ≠ (chart v).1 → ‖z 4‖ = 1) ∧ (i.2 ≠ (chart v).2 → ‖z 2‖ = 1)} :=
    compactModelSkyOverlap_eq_set i (chart v) ▸ hv
  have hπ (hne : (chart u).1 ≠ (chart v).1) : ‖w 4‖ = 1 := by
    change ‖k5Transition i (chart u) z 4‖ = 1
    rw [compactModel_norm_pi]
    by_cases h : i.1 = (chart u).1
    · simp [h, hv'.2.1 (fun h' => hne (h.symm.trans h'))]
    · simp [h, hu'.2.1 h]
  have hκ (hne : (chart u).2 ≠ (chart v).2) : ‖w 2‖ = 1 := by
    change ‖k5Transition i (chart u) z 2‖ = 1
    rw [compactModel_norm_kappa]
    by_cases h : i.2 = (chart u).2
    · simp [h, hv'.2.2 (fun h' => hne (h.symm.trans h'))]
    · simp [h, hu'.2.2 h]
  have hPair : CompactModelSkyOverlap (chart u) (chart v) w := by
    change w ∈ {z : P9Pt | CompactModelSkyOverlap (chart u) (chart v) z}
    rw [compactModelSkyOverlap_eq_set]
    exact ⟨hu.2.2, hπ, hκ⟩
  exact ⟨hPair, (hFlat.2.2.1 i (chart u) (chart v) z hu.2.1 hPair.2.1).2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
