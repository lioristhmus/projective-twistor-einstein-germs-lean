module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_normal_spin_domains
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_family_normal_spin

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open scoped Topology BigOperators

/-- The pointwise statement is the family statement for the constant family on `{0} ⊆ ℂ`. -/
theorem S_4_1_uniform_normal_spin_domains_v1 (h₁ : T_4_1_uniform_family_normal_spin) :
    T_4_1_uniform_normal_spin_domains := by
  unfold T_4_1_uniform_normal_spin_domains
  intro R M hR hM
  have h := h₁
  unfold T_4_1_uniform_family_normal_spin at h
  obtain ⟨ρ, hρ, hfam⟩ := h R M hR hM
  refine ⟨ρ, hρ, ?_, hfam⟩
  intro X hX
  obtain ⟨G, F, _hG, _hF, hpt⟩ := hfam ℂ ({0} : Set ℂ) (fun _ => X)
    (fun _ _ => analyticAt_const) (fun _ _ => hX)
  exact ⟨fun x => G (0, x), fun x => F (0, x), hpt 0 (Set.mem_singleton 0)⟩

end ProjectiveTwistorEinsteinGerms.Cards
