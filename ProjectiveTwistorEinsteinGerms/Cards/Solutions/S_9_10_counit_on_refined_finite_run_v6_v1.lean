module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_counit_on_refined_finite_run_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_corrected_root_from_trial_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped BigOperators Topology

theorem S_9_10_counit_on_refined_finite_run_v6_v1
    (hTrial : T_h_5_corrected_root_from_trial_v1) :
    T_9_10_counit_on_refined_finite_run_v6 := by
  intro P old run pick hP units Λ ι α Q x R h
  obtain ⟨Froot,hCov,g,δ,ρ,hg,hEin,hSc,hInput,hPlus,hMinus,_,_,_,_,_,_,hRest⟩ := h
  let a := germInput Λ g δ ρ
  let a₀ := singleGenerationInput Λ a
  have hA : IsGenerationInput a₀ := sameRootedSingleInput Λ a hInput
  have hRet : (0 : GenerationParam 0) ∈ a₀.retained := Set.mem_singleton 0
  let E := (run a₀ hA).1
  let F := (run a₀ hA).2
  have hU := units a₀ hA
  obtain ⟨_,hFixed,hNC,hSix,hFull,hH5,_,hNorms⟩ := hU
  refine ⟨Froot,hCov,g,δ,ρ,hg,hEin,hSc,hInput,hPlus,hMinus,units a₀ hA,
    hFixed,hNC,hFull,hSix,hH5 0 (hFull.1.2.1 hRet),?_⟩
  intro Tc Tb Tin hTc hTcTb hTbTin Analytic
  obtain ⟨hAll,W₀,hW₀,_⟩ := hRest Tc Tb Tin hTc hTcTb hTbTin
  have keep (req : SameSourceAnalyticRequest P a₀) : Analytic req := by
    let W := req.W
    let B := old.analytic a₀ hA req
    obtain ⟨ℓ,ℓMax,K,Cc,hTcB,hNorm,hShrink,_,hGenRay,_,comparisons⟩ := hAll req
    obtain ⟨_,_,_,_,_,_,_,hSame,_⟩ := hNorms req
    have hExecuted : ∀ p ∈ F.nearby, ∀ N, HasH5ExecutedClockPreservationAt P a₀ E N p :=
      fun p hp N => (hH5 p hp N).1
    have hFinite := hTrial P a₀ E F W B hP hA hFixed req.witness.2.2.2.2.1 hFull hSix hNorm.1
      hSame hExecuted 0 ⟨hFull.1.2.1 hRet,hNorm.1.1.2.1 hRet⟩
    exact ⟨ℓ,ℓMax,K,Cc,hTcB,hNorm,hShrink,hSame,hGenRay,hFinite,comparisons⟩
  exact ⟨keep,W₀,hW₀,keep ⟨Tc,Tb,Tin,hTc,hTcTb,hTbTin,W₀,hW₀⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
