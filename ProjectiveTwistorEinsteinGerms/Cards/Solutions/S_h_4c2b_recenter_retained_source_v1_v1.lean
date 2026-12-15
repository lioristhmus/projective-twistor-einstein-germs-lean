module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_recenter_retained_source_v1

import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private theorem reindex_local_model {ι : Type} (O : IndependentOperatorTuple ι)
    (f : MPt → MPt) (x : MPt) :
    OpIsLocallyStandardModuleAtV2 (h4ReindexPointV1 O f) x ↔
      OpIsLocallyStandardModuleAtV2 O (f x) :=
  Iff.rfl

private theorem recenter_sky_at {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) :
    let R := h4RecenterPointV1 O x
    IsSkyAt R.OY R.phiY R.alphaY R.cY R.Q 0 ↔ IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x := by
  intro R
  have hQ : R.Q 0 = O.Q x := by simp [R, h4RecenterPointV1, h4ReindexPointV1]
  have hKod (v : MPt) (a b : Bool) (z : ℂ × ℂ) (j : ι) :
      skyKod O.phiY O.alphaY R.Q 0 v a b z j = skyKod O.phiY O.alphaY O.Q x v a b z j := by
    let f : MPt → Fin 5 → ℂ := fun u => atlasCoord O.phiY (O.Q u a b z) j
    have hD :
        fderiv ℂ (fun u : MPt => atlasCoord O.phiY (R.Q u a b z) j) 0 = fderiv ℂ f x := by
      change fderiv ℂ (fun u : MPt => f (x + u)) 0 = fderiv ℂ f x
      rw [fderiv_comp_add_left]
      simp
    simp only [skyKod, hQ, hD, f]
  have hTotal (a b : Bool) (z : ℂ × ℂ) (j : ι) :
      fderiv ℂ (fun v : MPt × (ℂ × ℂ) => atlasCoord O.phiY (R.Q v.1 a b v.2) j)
          (0, z) =
        fderiv ℂ (fun v : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q v.1 a b v.2) j)
          (x, z) := by
    let f : MPt × (ℂ × ℂ) → Fin 5 → ℂ := fun v => atlasCoord O.phiY (O.Q v.1 a b v.2) j
    have hFun : (fun v : MPt × (ℂ × ℂ) => atlasCoord O.phiY (R.Q v.1 a b v.2) j) =
        (fun v => f ((x, (0 : ℂ × ℂ)) + v)) := by
      funext v
      simp [R, h4RecenterPointV1, h4ReindexPointV1, f]
    rw [hFun, fderiv_comp_add_left]
    simp [f]
  change IsSkyAt O.OY O.phiY O.alphaY O.cY R.Q 0 ↔
    IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x
  simp only [IsSkyAt, hQ, hKod, hTotal]

theorem S_h_4c2b_recenter_retained_source_v1_v1 : T_h_4c2b_recenter_retained_source_v1 := by
  intro ι κ O1 O2 h x R g
  have hStd : OpIsLocallyStandardModuleAtV2 R 0 ↔ OpIsLocallyStandardModuleAtV2 O1 x := by
    change OpIsLocallyStandardModuleAtV2 (h4ReindexPointV1 O1 (fun u => x + u)) 0 ↔
      OpIsLocallyStandardModuleAtV2 O1 x
    have h := reindex_local_model O1 (fun u => x + u) 0
    simpa only [add_zero] using h
  refine ⟨hStd, recenter_sky_at O1 x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [R, h4RecenterPointV1, h4ReindexPointV1]
  · simp [g, h4RecenterArrowSourceV1]
  · intro i j
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [R, g, h4RecenterPointV1, h4ReindexPointV1, h4RecenterArrowSourceV1,
        opCompModDsrcV2, opCompModDsrc, opCompModDtgt, opCompDtgt, opCompPhaseMap,
        h4ModSrcAtV1, h4ModSrcPhaseAtV1, h4ModTgtPhaseAtV1]
    · simp [R, g, h4RecenterPointV1, h4ReindexPointV1, h4RecenterArrowSourceV1,
        opCompModDtgtV2, opCompModDsrc, opCompModDtgt, opCompDtgt, opCompPhaseMap,
        h4ModTgtAtV1, h4ModSrcPhaseAtV1, h4ModTgtPhaseAtV1]

end ProjectiveTwistorEinsteinGerms.Cards

end
