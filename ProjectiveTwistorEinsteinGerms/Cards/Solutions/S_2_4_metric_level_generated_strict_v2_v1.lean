module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level_generated_strict_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_line223_launch_assembly_from_strict_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_fnc_transcript_supply_strict_a_v2

/-!
# Proof of `T_2_4_metric_level_generated_strict_v2`

Applies `T_2_4_line223_launch_assembly_from_strict_v2` to
`T_5_fnc_transcript_supply_strict_a_v2`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_2_4_metric_level_generated_strict_v2_v1
    (hFrom : T_2_4_line223_launch_assembly_from_strict_v2)
    (hStrict : T_5_fnc_transcript_supply_strict_a_v2) :
    T_2_4_metric_level_generated_strict_v2 :=
  hFrom hStrict

end ProjectiveTwistorEinsteinGerms.Cards

end
