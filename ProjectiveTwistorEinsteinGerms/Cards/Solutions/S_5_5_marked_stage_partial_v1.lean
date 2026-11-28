module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_stage_partial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Amplitude MvPowerSeries Set Filter MarkedTrial
open scoped BigOperators Topology

theorem S_5_5_marked_stage_partial_v1.toStage_partial
    (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) (i : Index) (F : analyticSeries) :
    stage N (seriesPartial i F) = pderiv i (stage N F) := by
  apply MvPowerSeries.ext
  intro α
  change jetTrunc (N+1) (fun e => coeff α (pderiv i (F.val e))) = _
  simp only [coeff_pderiv]
  rw [(C_6_jet_trunc_ring_hom _ _ _ (F.property _) analyticAt_const).2.1,
    (C_6_jet_trunc_ring_hom (N+1) _ _ (F.property α) (analyticAt_const (v := (0:ℂ)))).2.2]
  simp only [map_add, map_natCast, map_one]
  rfl

/-- Proof: coefficientwise, the derivative multiplies a shifted coefficient by a constant,
and amplitude truncation is multiplicative and sends constants to constants. -/
theorem S_5_5_marked_stage_partial_v1 (h₁ : T_6_jet_trunc_ring_hom) : T_5_5_marked_stage_partial := by
  unfold T_5_5_marked_stage_partial
  exact S_5_5_marked_stage_partial_v1.toStage_partial h₁

end ProjectiveTwistorEinsteinGerms.Cards
