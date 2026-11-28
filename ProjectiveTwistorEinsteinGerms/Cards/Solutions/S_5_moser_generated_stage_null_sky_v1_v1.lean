module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_generated_stage_null_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_actual_stage_rows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_whole_sky_metric_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude Set
open scoped Topology

theorem S_5_moser_generated_stage_null_sky_v1_v1
    (construct : T_5_moser_actual_stage_rows_v1)
    (wholeSky : T_5_moser_whole_sky_metric_v1) :
    T_5_moser_generated_stage_null_sky_v1 := by
  intro N P oriented C stage R δ big pos flat logs point hol norm fits F f G
  obtain ⟨analytic, central, rows⟩ := construct P C stage R δ big pos flat logs point hol norm fits
  apply wholeSky N R δ big pos F (fun σ τ => P.independent σ.swap τ.swap) _ analytic _ rows
  · intro σ τ ne
    by_cases yes : P.independent τ.swap σ.swap
    · exact Or.inr yes
    · exact Or.inl ((oriented σ.swap τ.swap (fun he => ne (by simpa using congrArg Prod.swap he))).mpr yes)
  · intro j
    let u : ℂ × ℂ := nineDirectionGrid j
    have bd : ‖u.1‖ ≤ 1 ∧ ‖u.2‖ ≤ 1 := by fin_cases j <;> norm_num [u, nineDirectionGrid]
    exact central u ⟨⟨bd.1.trans_lt big, False.elim⟩, bd.2.trans_lt big, False.elim⟩

end ProjectiveTwistorEinsteinGerms.Cards
