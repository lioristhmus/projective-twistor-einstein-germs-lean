module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private theorem factor_coord_of_same {l m : Bool} {q v : ℂ} (h : P1Same l q m v) :
    (l ≠ m → q ≠ 0) ∧ p1FactorCoord l m q = v := by
  rcases h with ⟨hEq,hq⟩ | ⟨hNe,hq,hv⟩
  · exact ⟨fun h => (h hEq).elim, by simpa [p1FactorCoord, hEq] using hq⟩
  · exact ⟨fun _ => hq, by simpa [p1FactorCoord, hNe] using hv.symm⟩

theorem S_9_10_retained_original_operator_root_input_v1_projective_v1_v1
    (hSky : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hRoot : T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1) :
    T_9_10_retained_original_operator_root_input_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites B u hu Q Λ s x
  have hs : s ∈ B.pointCore := B.pointCore_center u hu
  have hPar : u ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin :=
    (B.pointParent_subset (B.pointCore_subset hs)).1
  have hQ : IsIndependentOperatorObjectV2 Λ Q := B.fibre u hPar
  have hSkyQ : h4HasLocalSkyModuleDataV1 Q 0 := (hSky.1 Q hQ).self_of_nhds
  have hFac : h4EndpointCanonicalRootFactorsV1 Q 0 := (hRoot.1 Q hQ).self_of_nhds
  obtain ⟨K,hKeeps⟩ := hRoot.2 B s hs hSkyQ (Or.inl hFac)
  refine ⟨hs,hQ,rfl,K,hKeeps,?_,?_,K.reference⟩
  · intro c hc
    obtain ⟨hIndex,hX,hV,hStd,_,_,_,_,_⟩ := hKeeps
    obtain ⟨q₀,rZ,rTheta,phase,straight,inv,hChosen⟩ :=
      B.atlas_standard c s ((hX c 0).mp hc)
    refine ⟨q₀,K.atlas.V c,rZ,rTheta,phase,straight,inv,Subset.rfl,?_⟩
    change H1ChosenStraighteningV1 Q 0 (K.atlas.index c) q₀ (K.atlas.V c)
      rZ rTheta phase straight (K.atlas.standard c 0) inv
    rw [hIndex c,hV c,hStd c 0]
    exact hChosen
  · intro l m q
    obtain ⟨c,v,hX,hV,hCover⟩ := K.cover l m q
    let τ := Q.modPatch (K.atlas.index c)
    let w := p1p1Coord (l,m) τ q
    obtain ⟨hDenom₁,hFirst⟩ := factor_coord_of_same hCover.1
    obtain ⟨hDenom₂,hSecond⟩ := factor_coord_of_same hCover.2
    have hCoords : (![w.1,w.2] : H3ModQ) = v := by
      funext i
      fin_cases i
      · exact hFirst
      · exact hSecond
    refine ⟨c,hX,hDenom₁,hDenom₂,?_⟩
    change (![w.1,w.2] : H3ModQ) ∈ K.atlas.V c
    rwa [hCoords]

end ProjectiveTwistorEinsteinGerms.Cards

end
