module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_covers_all_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_general_germ_converse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_iff_record
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField

theorem S_4_1_covers_all_germs_v1 (hR4 : T_4_1_general_germ_converse)
    (hB : T_4_1_factorial_iff_record) (hM1 : T_4_1_record_realization)
    (hU : T_4_1_marked_isometry_uniqueness) : T_4_1_covers_all_germs := by
  unfold T_4_1_covers_all_germs
  intro Λ g hg
  have hR4' := hR4
  have hB' := hB
  have hM1' := hM1
  have hU' := hU
  unfold T_4_1_general_germ_converse at hR4'
  unfold T_4_1_factorial_iff_record at hB'
  unfold T_4_1_record_realization at hM1'
  unfold T_4_1_marked_isometry_uniqueness at hU'
  obtain ⟨hfp, hfm⟩ := hR4' Λ g hg
  obtain ⟨R, hR, X, hX, hΛ⟩ := hB'.1 (germPlusRecord Λ g) (germMinusRecord Λ g) Λ hfp hfm
  obtain ⟨k, ρ, hk, hkn, _hfd, hrec⟩ := hM1' R hR X
  rw [hΛ] at hk hkn hrec
  have hkp : germPlusRecord Λ k = germPlusRecord Λ g :=
    funext (fun r => (hrec r).1.trans (congrArg Prod.fst (hX r)))
  have hkm : germMinusRecord Λ k = germMinusRecord Λ g :=
    funext (fun r => (hrec r).2.trans (congrArg Prod.snd (hX r)))
  exact ⟨R, hR, X, hΛ, hX, k, ρ, hk, hkn, hkp, hkm, hU' Λ g k hg hk hkp.symm hkm.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
