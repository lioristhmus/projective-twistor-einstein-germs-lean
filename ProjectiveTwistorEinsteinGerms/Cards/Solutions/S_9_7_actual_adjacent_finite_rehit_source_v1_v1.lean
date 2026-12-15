module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_finite_rehit_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_section_rehit_analytic_witness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

theorem S_9_7_actual_adjacent_finite_rehit_source_v1_v1
    (hFinite : T_6_3_finite_section_rehit_analytic_witness_v1)
    (hCanonical : T_5_9_fixed_rule_canonical_transcript_v2) :
    T_9_7_actual_adjacent_finite_rehit_source_v1 := by
  intro P hP k a ha E₀ U hCan hV3₀ hFR₀ hNC₀ hAdjacent₀
  obtain ⟨E, F, hOn, hSupp, hFull, hSix, δ, R, hMono, hEq, hNear⟩ :=
    hFinite P hP a ha E₀ U hCan
  have hShrink := hCanonical.2 P a U E₀ δ R hV3₀ hFR₀ hNC₀ hMono
  have hFR : HasFixedRuleSec5Transcript P a E := hEq.symm ▸ hShrink.2.1
  have hNC : HasNonCircularSec5TrialStages P a E := hEq.symm ▸ hShrink.2.2.1
  refine ⟨E, F, hOn, hSupp, hFR, hNC, hFull, ?_, hSix, δ, R, hMono, hEq, hNear⟩
  rw [hEq]
  intro p hp N
  exact hAdjacent₀ p (hNear hp) N

end ProjectiveTwistorEinsteinGerms.Cards

end
