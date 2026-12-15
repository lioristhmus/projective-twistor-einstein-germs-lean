module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_d9_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_counit_on_refined_finite_run_v6

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_edge_and_comparison_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_canonical_for_prescribed_repair_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_adjacent_finite_rehit_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_universal_comparison_any_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_shared_actual_f7_anchored_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_edge_intertwining_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_fixed_source_transfer_v6

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators


private theorem commonJointReadings {k : ℕ} {a : GenerationInput k}
    {F₀ F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    (h₀ : StoredTupleAgreementStrictV2 a F₀ B) (h : StoredTupleAgreementStrictV2 a F B)
    (n : ℕ) (s : StoredRayComponent) :
    ∃ V : Set (GenerationParam k × StoredRayArgument s),
      IsOpen V ∧ a.retained ×ˢ StoredSkyCore s ⊆ V ∧
      V ⊆ storedJetComparisonDomain F₀ B n s ∩ storedJetComparisonDomain F B n s ∧
      ∀ z ∈ V, F₀.X n z.1 s z.2 = F.X n z.1 s z.2 ∧
        F.X n z.1 s z.2 = jetTrunc n (fun ε => B.Y z.1 ε s z.2) := by
  obtain ⟨X₀,o₀,r₀,e₀,_⟩ := h₀
  obtain ⟨X,o,r,e,_⟩ := h
  obtain ⟨V₀,v₀,c₀,d₀,q₀⟩ := e₀.1 n s
  obtain ⟨V,v,c,d,q⟩ := e.1 n s
  refine ⟨(V₀ ∩ V) ∩ Prod.fst ⁻¹' (storedJetComparisonBase F₀ B ∩ storedJetComparisonBase F B),
    (v₀.inter v).inter ((o₀.inter o).preimage continuous_fst),?_,?_,?_⟩
  · exact fun z hz => ⟨⟨c₀ ⟨r₀ hz.1,hz.2⟩,c ⟨r hz.1,hz.2⟩⟩,r₀ hz.1,r hz.1⟩
  · exact fun _ hz => ⟨d₀ hz.1.1,d hz.1.2⟩
  · intro z hz
    have left := (q₀ hz.1.1).symm.trans (e₀.2 n z.1 hz.2.1 s z.2 (d₀ hz.1.1).2.2)
    have right := (q hz.1.2).symm.trans (e.2 n z.1 hz.2.2 s z.2 (d hz.1.2).2.2)
    exact ⟨left.trans right.symm,right⟩

/- Select the finite run with its full local rehit data. Use the third
clause for the same tower in the edge and triple comparisons before
forgetting the additional readout conditions. Transfer the projective
comparison with the original analytic response. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem S_9_7_prescribed_edge_and_comparison_v6_v1
    (hCanonical : T_5_9_canonical_for_prescribed_repair_v6)
    (hPreserve : T_h_5_executed_clock_preservation_v1)
    (hVariation : T_h_5_trial_one_weight_d9_v1)
    (hTransfer : T_9_10_counit_on_refined_finite_run_v6)
    (hRehit : T_9_7_actual_adjacent_finite_rehit_source_v1)
    (hForget : T_5_9_to_launch_forgetful_v1)
    (hComp : T_6_3_universal_comparison_any_presentation_v1)
    (hShared : T_9_7_shared_actual_f7_anchored_v1)
    (hEdge : T_9_7_actual_edge_intertwining_v6)
    (transport : T_9_12_fixed_source_transfer_v6) :
    T_9_7_prescribed_edge_and_comparison_v6 := by
  intro P src Can β old projective Good
  have hPRep := projective.1.1
  have original : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P old a ha := projective.1.2.2.2.2.1.1.2.1
  have produce {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
      ∃ run, Good a ha run := by
    obtain ⟨E₀,U,hOpen,hRet,hCl,hCompact,hV2,hSupp,hV3,hFixed,hNC,hRestriction,hStage⟩ :=
      hCanonical P hPRep a ha
    have hRead : HasCanonicalReadoutTranscriptOn P a U E₀ :=
      ⟨hOpen,hRet,hCl,hCompact,hV2,hSupp,hStage⟩
    obtain ⟨E,F,hOn,hCore,hFixed',hNC',hFull,hRestriction',hWits,δ,R,hRadius,hShrink,hNear⟩ :=
      hRehit P hPRep a ha E₀ U hRead hV3 hFixed hNC hRestriction
    have hSix : HasFiniteSixComponentSectionProlongation P a E F := by
      intro n p hp
      obtain ⟨L,A,S,Y,hWit,hPush,_⟩ := hWits n p hp
      exact ⟨L,A,S,Y,hWit,hPush⟩
    have hV3' : HasFamilyUniformSec5TranscriptV3 P a F.nearby E :=
      ⟨hOn.2.1,hOn.2.2.1,hOn.2.2.2.1,hOn.2.2.2.2.1,hOn.1,hOn.2.2.2.2.2⟩
    have hH5 (p : GenerationParam k) (hp : p ∈ F.nearby) (N : ℕ) :
        HasH5ExecutedClockPreservationAt P a E N p ∧ HasH5ActualOneWeightResponseAt P E N p := by
      have hBase := hFull.1.2.2 hp
      refine ⟨hPreserve.1 P a E N p hBase hFixed' (hNC' p hBase N),?_⟩
      obtain ⟨_,_,_,_,_,_,_,hPrev,_⟩ := hStage N
      rw [hShrink]
      intro m v hv
      exact hVariation hPRep hFixed hPrev (hNear hp) (hNC p hBase N) m v hv
    refine ⟨(E,F),hOn,hV3',hCore,hFixed',hNC',hSix,hFull,
      ⟨E₀,U,δ,R,hRead,hRadius,hShrink,hNear⟩,hRestriction',hH5,?_⟩
    intro req Bn W
    obtain ⟨J,ℓ,ℓMax,K,Cc,hW,hJ,hBTc,hUnifB,hShrinkB,hOldSame,_⟩ :=
      tracedRootedSourceNormalizationSpec src a ha req
    have hSame := hComp P hPRep.1 k a E W F Bn ha
      (hForget.1 P k a E hFixed') hW (hForget.2 P k a E F hFull) hUnifB.1
    refine ⟨J,ℓ,ℓMax,K,Cc,hW,hJ,hBTc,hUnifB,hShrinkB,tracedRootedSourceClock src a ha req,
      hSame,commonJointReadings hOldSame hSame,?_⟩
    intro p hp
    have hpF := hFull.1.2.1 hp
    have oneStage (n : ℕ) := hWits n p hpF
    let L n := Classical.choose (oneStage n)
    let A n := Classical.choose (Classical.choose_spec (oneStage n))
    let S n := Classical.choose (Classical.choose_spec (Classical.choose_spec (oneStage n)))
    let Y n := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (oneStage n))))
    have hStage (n : ℕ) := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (oneStage n))))
    refine ⟨L,A,S,Y,fun n => ⟨(hStage n).1,(hStage n).2.1⟩,?_⟩
    intro Z c win Rs orient D
    refine ⟨tracedRootedSourceOverlapSpec src a ha req win,?_⟩
    obtain ⟨Wtab,hDiag,hTr,hGlue,hTriple⟩ := hShared P a E₀ E U δ R F W J Bn ℓ ℓMax K Cc p L A S Y ha hPRep.1 hW hJ
      hPRep hRead hFixed hFixed' hShrink hNear hFull hUnifB hSame hp (fun n => (hStage n).1)
      (fun n i z hz => by
        obtain ⟨hD,hRadius,_,hHit,hFlat,_,hHitA,hMapA,hSlopeA,hScaleA,hToA,hTo0,hMetricA,hMoser⟩ :=
          (hStage n).2.2 i z hz
        exact ⟨hD,hRadius,hHit,hFlat,hHitA,hMapA,hSlopeA,hScaleA,hToA,hTo0,hMetricA,hMoser⟩)
      (fun n => (hRestriction' p hpF n).1) (fun n => (hRestriction' p hpF n).2)
      win.Rs win.Re win.s_lt win.e_lt (by rw [show Bn.Tc = _ from hBTc]; exact win.prod_lt)
      win.isFwd win.opposite win.diagonal
    refine ⟨Wtab,hDiag,hTr,hGlue,?_,hTriple⟩
    exact hEdge P a E₀ E U δ R F W J Bn ℓ ℓMax K Cc p L A S Y ha hPRep.1 hW hJ
      hPRep hRead hFixed hFixed' hShrink hNear hFull hUnifB hSame hp (fun n => (hStage n).1)
      (fun n i z hz => by
        obtain ⟨hD,hRadius,_,hHit,hFlat,_,hHitA,hMapA,hSlopeA,hScaleA,hToA,hTo0,hMetricA,hMoser⟩ :=
          (hStage n).2.2 i z hz
        exact ⟨hD,hRadius,hHit,hFlat,hHitA,hMapA,hSlopeA,hScaleA,hToA,hTo0,hMetricA,hMoser⟩)
      (fun n => (hRestriction' p hpF n).1) (fun n => (hRestriction' p hpF n).2)
      win.Rs win.Re win.s_lt win.e_lt (by rw [show Bn.Tc = _ from hBTc]; exact win.prod_lt)
      win.isFwd win.opposite win.diagonal Wtab hGlue
  let run := fun {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) => (produce a ha).choose
  let pick : SameRootedSourceSelection P := { old with finite := @run }
  have units {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
      HasSameRootedOriginalUnit P pick a ha := by
    obtain ⟨_,hu,_,hf,hn,hs,hfull,_,_,hh,hnew⟩ := (produce a ha).choose_spec
    obtain ⟨_,_,_,_,_,_,hw,ho⟩ := original a ha
    refine ⟨hu,hf,hn,hs,hfull,hh,hw,?_⟩
    intro req Tc W Bn
    obtain ⟨ℓ,ℓMax,K,Cc,hTc,hNorm,hShrink,_,rest⟩ := ho req
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,same,_⟩ := hnew req
    exact ⟨ℓ,ℓMax,K,Cc,hTc,hNorm,hShrink,same,rest⟩
  exact ⟨@run,fun {_} a ha => ⟨(produce a ha).choose_spec,units a ha⟩,
    transport src Can β (@run) projective (@units),hTransfer old (@run) hPRep.1 (@units)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
