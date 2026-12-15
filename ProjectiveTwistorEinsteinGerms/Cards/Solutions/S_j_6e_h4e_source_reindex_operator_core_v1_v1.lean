module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_operator_core_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private abbrev h4eReindexOpComparison {ι κ : Type} (F : MPt → MPt)
    (c : OpPhysicalComparison ι κ) : OpPhysicalComparison ι κ :=
  { c with affHom := { c.affHom with base := fun x => c.affHom.base (F x) } }

theorem S_j_6e_h4e_source_reindex_operator_core_v1_v1
    (hAffine : T_j_6e_h4e_source_reindex_affine_v1) :
    T_j_6e_h4e_source_reindex_operator_core_v1 := by
  intro ι κ α β _ _ O P rho E phi psi F c hFan hF0 hFD rs rt C D hOld
  dsimp only
  intro rsp rtp Cp Dp hRoot
  let cp := h4eReindexOpComparison F c
  let Op := h4ReindexPointV1 O F
  change IsRootedOpPhysicalComparisonV1 Op P rho E phi psi cp Cp Dp
  have hp0 : cp.affHom.base 0 = c.affHom.base 0 := congrArg c.affHom.base hF0
  have hFnd : Tendsto F (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hF0] using hFan.continuousAt.tendsto
  rcases hOld with ⟨ha, hm, hs, ht, hk, hT, hC, hF, hOv, ⟨f, hf⟩, _⟩
  refine ⟨hAffine F c.affHom c.spin hFan hF0 hFD ha, hp0.symm ▸ hm, ?_, ?_,
    hk, hT, hC, ?_, ?_, ⟨fun x => f (F x), hFnd.eventually hf⟩, hRoot⟩
  · simpa only [Op, h4ReindexPointV1, Function.comp_apply, hF0] using hs
  · simpa only [hp0] using ht
  · delta opCompPhaseMap at hF ⊢
    simpa only [OpCompModBiPair, OpCompModPair, opCompModDtgtV2, opCompModDsrcV2,
      opCompModDtgt, opCompModDsrc, opCompDtgt, opCompPhaseMap, OpModDomLiftsInto,
      cp, h4eReindexOpComparison,
      Op, h4ReindexPointV1, Function.comp_apply, hF0] using hF
  · simpa only [opCompModDovV2, opCompModDtgtV2, opCompModDsrcV2, opCompModDtgt,
      opCompModDsrc, opCompModDov, opCompDtgt, opCompDov, opCompPhaseMap, opModDomOv,
      cp, h4eReindexOpComparison, Op, h4ReindexPointV1,
      Function.comp_apply, hF0] using hOv

end ProjectiveTwistorEinsteinGerms.Cards

end
