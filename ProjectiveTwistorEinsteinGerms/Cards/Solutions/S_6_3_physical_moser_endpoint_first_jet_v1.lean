module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moser_endpoint_first_jet
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology

local notation "moserInterval" => Set.Icc (0 : ℝ) 1

/-- The actual marked physical endpoint has the same central first jet as the
fixed flat chart whenever the model flow preserves its initial first jet. -/
private theorem physicalMoserEndpoint_firstJet {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z)
    (flow : P9Pt → P9Pt) (fixed : flow z = z)
    (first : HasFDerivAt flow (ContinuousLinearMap.id ℂ P9Pt) z) :
    P.toPhysical i (flow z) = generationFlatToPhysical z ∧
    fderiv ℂ (fun w => P.toPhysical i (flow w)) z = fderiv ℂ generationFlatToPhysical z := by
  obtain ⟨_, _, _, _, hto, _, δ, R, hδ, hR, hA⟩ := hP
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have ht : z ∈ k5Tube δ R :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hR, hz4.trans_lt hR⟩
  have ha := ((hA i).1 z ht).differentiableAt.hasFDerivAt
  rw [← fixed] at ha
  have h := ha.comp z first
  rw [ContinuousLinearMap.comp_id, fixed] at h
  exact ⟨by rw [fixed, hto], by simpa only [hto, Function.comp_def] using h.fderiv⟩

/-- The card `T_6_3_physical_moser_endpoint_first_jet`. -/
theorem S_6_3_physical_moser_endpoint_first_jet_v1 :
    T_6_3_physical_moser_endpoint_first_jet := by
  unfold T_6_3_physical_moser_endpoint_first_jet
  intro P hP i z hz flow fixed first
  exact @physicalMoserEndpoint_firstJet P hP i z hz flow fixed first

end ProjectiveTwistorEinsteinGerms.Cards
