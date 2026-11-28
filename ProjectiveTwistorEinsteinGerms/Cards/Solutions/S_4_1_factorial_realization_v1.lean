module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_iff_record

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField

theorem S_4_1_factorial_realization_v1 (hM1 : T_4_1_record_realization)
    (hB : T_4_1_factorial_iff_record) : T_4_1_factorial_realization := by
  unfold T_4_1_factorial_realization
  intro Up Um Λ hp hm
  have hM1' := hM1
  have hB' := hB
  unfold T_4_1_record_realization at hM1'
  unfold T_4_1_factorial_iff_record at hB'
  obtain ⟨R, hR, X, hX, hΛ⟩ := hB'.1 Up Um Λ hp hm
  obtain ⟨g, ρ, hg, hgn, hfd, hrec⟩ := hM1' R hR X
  rw [hΛ] at hg hgn hrec
  exact ⟨g, ρ, hg, hgn, hfd,
    funext (fun r => (hrec r).1.trans (congrArg Prod.fst (hX r))),
    funext (fun r => (hrec r).2.trans (congrArg Prod.snd (hX r)))⟩

end ProjectiveTwistorEinsteinGerms.Cards
