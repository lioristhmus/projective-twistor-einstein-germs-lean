module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_original_unit_for_same_generated_source_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_cohomologous_equivalence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_optical_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_trial_selected_section_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
import ProjectiveTwistorEinsteinGerms.Analysis.ActualTensorCoordinateNaturality
import ProjectiveTwistorEinsteinGerms.Formal.OriginalCompletedCurvature

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix



private theorem rf_riemannJet_germ_congr (g₁ g₂ : MetricField) (x : Point)
    (hg : g₁ =ᶠ[𝓝 x] g₂) (r : ℕ) :
    ActualFullRiemannJets.riemannJet g₁ r =ᶠ[𝓝 x] ActualFullRiemannJets.riemannJet g₂ r := by
  have hfirst : ∀ᶠ y in 𝓝 x, metricFirst g₁ y = metricFirst g₂ y := by
    filter_upwards [hg.eventually_nhds] with y hy
    funext a b c
    exact ActualCoordinateCalculus.coordPartial_congr
      (hy.mono fun z hz => congrArg (fun M : Matrix Index Index ℂ => M b c) hz) a
  have hconn : ∀ᶠ y in 𝓝 x,
      connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y =
      connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) y := by
    filter_upwards [hg, hfirst] with y hy hfy
    funext a b m
    unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hy, hfy]
  induction r with
  | zero =>
    filter_upwards [hg, hconn, hconn.eventually_nhds] with y hy hcy hcy_nhds
    funext v
    change curvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
        y (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) =
      curvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
        y (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
    unfold curvature raisedCurvature
    rw [hy]
    apply Finset.sum_congr rfl; intro m _
    congr 1
    have hp1 : coordPartial (v (.inr 0))
        (fun z => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
          z (v (.inr 1)) (v (.inr 2)) m) y =
        coordPartial (v (.inr 0))
        (fun z => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
          z (v (.inr 1)) (v (.inr 2)) m) y :=
      ActualCoordinateCalculus.coordPartial_congr
        (hcy_nhds.mono fun z hz => congrFun (congrFun (congrFun hz _) _) _) _
    have hp2 : coordPartial (v (.inr 1))
        (fun z => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
          z (v (.inr 0)) (v (.inr 2)) m) y =
        coordPartial (v (.inr 1))
        (fun z => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
          z (v (.inr 0)) (v (.inr 2)) m) y :=
      ActualCoordinateCalculus.coordPartial_congr
        (hcy_nhds.mono fun z hz => congrFun (congrFun (congrFun hz _) _) _) _
    rw [hp1, hp2, hcy]
  | succ r ih =>
    filter_upwards [hconn, ih, ih.eventually_nhds] with y hcy hry hry_nhds
    funext v
    change CoordinateCovariantJets.step g₁
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
        (ActualFullRiemannJets.riemannJet g₁ r) y v =
      CoordinateCovariantJets.step g₂
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
        (ActualFullRiemannJets.riemannJet g₂ r) y v
    unfold CoordinateCovariantJets.step
    have hp := ActualCoordinateCalculus.coordPartial_congr
      (hry_nhds.mono fun z hz => congrFun hz (CoordinateCovariantJets.tail v)) (v (.inl 0))
    rw [hp, hcy, hry]

private theorem rf_germRecordPair_germ_congr (Λ : ℂ) (g₁ g₂ : MetricField)
    (hg : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    germRecordPair Λ g₁ = germRecordPair Λ g₂ := by
  funext r
  have hfam : ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g₁) 0 =
      ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g₂) 0 := by
    unfold ActualPointMarkedScalarProjection.framedFamily
    congr 1
    funext k
    congr 1
    funext D a b c d
    rw [(rf_riemannJet_germ_congr g₁ g₂ 0 hg k).self_of_nhds]
  unfold germRecordPair
  rw [hfam]

private theorem cartan_at_presentation
    (h61 : T_6_1_cartan_family_uniform_geometry_v1)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (Tb Tin : ℝ) (hTb : 1 < Tb) (hTbTin : Tb < Tin) (ha : IsGenerationInput a) :
    ∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, W, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _,
    _, _, _, _,
    hWTb, hWTin, hW, hWt, _, _, hGeo, hPar, _⟩ :=
    h61 Tb Tin hTb hTbTin P k a ha
  exact ⟨W, hTb, hTbTin, hWTb, hWTin, hW, hWt, hGeo, hPar⟩

private theorem cech_comp_of_same_encoder
    (hCech : T_3_1_cech_cohomologous_equivalence) (m : ℤ)
    {a b c : CechClassRep} (ha : IsCechClassRep a) (hb : IsCechClassRep b)
    (hc : IsCechClassRep c) (hFun : a.2.2 = b.2.2) (hbc : CechClassRepEquiv m b c) :
    CechClassRepEquiv m a c := by
  have hab : CechClassRepEquiv m a b := by
    refine ⟨min a.1 b.1, min a.2.1 b.2.1, lt_min ha.1 hb.1, lt_min ha.2.1 hb.2.1,
      min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
      fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
    intro q _
    change a.2.2 q - b.2.2 q = cechDiff m (fun _ => 0) (fun _ => 0) q
    rw [hFun]
    simp [cechDiff]
  exact @Equivalence.trans _ _ (hCech m) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc

private theorem recovered_original_input
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hCech : T_3_1_cech_cohomologous_equivalence)
    {k n : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {Bn : AnalyticGenerationNormalization k}
    {p : GenerationParam k} {O : IndependentOperatorTuple (Fin n)} {g : MetricField}
    (ha : IsGenerationInput a) (hW : IsCartanGenerationWitness P a W)
    (hBn : IsLaunchAnalyticNormalization P a W Bn) (hp : p ∈ Bn.nearby)
    (hCO : IsCalibratedAffineObject (a.label p) (opToCalibratedAffine O))
    (hg : CalibratedAffineRecovers (opToCalibratedAffine O) g)
    (hPlus : germPlusRecord (a.label p) g = generationPlus (a.input p))
    (hMinus : germMinusRecord (a.label p) g = generationMinus (a.input p))
    (g' : MetricField) (hg' : CalibratedAffineRecovers (opToCalibratedAffine O) g') :
    germPlusRecord (a.label p) g' = generationPlus (a.input p) ∧
    germMinusRecord (a.label p) g' = generationMinus (a.input p) ∧
    ∀ δ' ρ' : ℝ, IsOriginalInput (germInput (a.label p) g' δ' ρ') →
      OriginalInputEquiv (germInput (a.label p) g' δ' ρ') (a.input p) := by
  let C := opToCalibratedAffine O
  have hMaster := hProj.2.2.1.2.1 (Fin n) C hCO.1 hCO.2.2.2.1 hCO.2.2.2.2.1
    hCO.2.2.2.2.2.2.2.2.1
  have hEqual : g' =ᶠ[𝓝 (0 : MPt)] g := hMaster.2.1 g' g hg' hg
  have hPair := rf_germRecordPair_germ_congr (a.label p) g' g hEqual
  have hPos : germPlusRecord (a.label p) g' = generationPlus (a.input p) :=
    (funext fun r => congrArg Prod.fst (congrFun hPair r)).trans hPlus
  have hNeg : germMinusRecord (a.label p) g' = generationMinus (a.input p) :=
    (funext fun r => congrArg Prod.snd (congrFun hPair r)).trans hMinus
  refine ⟨hPos, hNeg, ?_⟩
  obtain ⟨_, _, _, gB, _, _, _, _, _, _, _, _, hPosB, hNegB, ⟨δ, ρ, hRepB, hClassB⟩, _⟩ :=
    hBridge.1 P k a W Bn ha hW hBn p hp
  have hOrig : IsOriginalInput (a.input p) := ha.2.2.2.2.1 p (hBn.1.2.2 hp)
  intro δ' ρ' hRep
  exact ⟨cech_comp_of_same_encoder hCech 2 hRep.1 hRepB.1 hOrig.1
      (congrArg residueEncoderPlus (hPos.trans hPosB.symm)) hClassB.1,
    cech_comp_of_same_encoder hCech (-6) hRep.2 hRepB.2 hOrig.2
      (congrArg residueEncoderMinus (hNeg.trans hNegB.symm)) hClassB.2⟩

/-- Recover both records and the two Čech classes from the selected operator. -/
theorem S_9_10_original_unit_for_same_generated_source_v1_projective_v1_v1 (h61 : T_6_1_cartan_family_uniform_geometry_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hCech : T_3_1_cech_cohomologous_equivalence)
    : T_9_10_original_unit_for_same_generated_source_v1_projective_v1 := by
  intro P src k a ha
  obtain ⟨hUniform,hFixed,hNC,hSix,hFull,hClock,_⟩ := tracedRootedSourceRunSpec src a ha
  refine ⟨hUniform,hFixed,hNC,hSix,hFull,hClock,?_,?_⟩
  · intro Tc Tb Tin hTc hTb hTin
    exact cartan_at_presentation h61 P a Tb Tin (hTc.trans hTb) hTin ha
  intro req Tc W Bn
  obtain ⟨J,ℓ,ℓMax,K,Cc,hCartan,hJ,hTcB,hNorm,hShrink,hSame,_⟩ :=
    tracedRootedSourceNormalizationSpec src a ha req
  refine ⟨ℓ,ℓMax,K,Cc,hTcB,hNorm,hShrink,hSame,?_⟩
  intro windows Re isFwd Eμ A Φ Ψ H b φ G C_an U Ω
  let overlaps := tracedRootedSourceOverlaps src a ha req windows
  obtain ⟨hΩ,hRet,hΩB,_,_,_,hBound,_,_,_,hOpId,hOpLocal,hOpEq,hAt⟩ :=
    tracedRootedSourceOverlapSpec src a ha req windows
  refine ⟨overlaps.O_par,overlaps.op,hΩ,hRet,hΩB,hOpId,hOpLocal,hOpEq,?_⟩
  intro p hp
  have hSelected : (tracedRootedSourceSelection src).operator a ha req windows p hp =
      (hAt p hp).choose := rfl
  rw [hSelected]
  intro out n' O
  obtain ⟨C₀, g, hC₀, _, hg₀, hgRay, _, hPlus, hMinus, _, _, hPhase, hAffine, _, _, _, _, hFine⟩ :=
    (hAt p hp).choose_spec
  obtain ⟨n, C₁, ref, _, _, _, h_to, h_from, hC₁, _, hRef, _, _, _, _, _, _, _, _, _, _, _,
    hOverlap, _, _, _, _, _, _, ref', h_to_moving, h_from_moving, hCO, _, hRef',
    _, _, _, _, _, _, hOp, hCOp, _, _, _, hOpDomain, _, hAdmitted, hSymbol, hAtlas,
    hClockLog, hThereId, hBackId, hThere, hBack, hThereBack, hBackThere, hg⟩ := hFine
  have hPar (i j : K5Chart) : overlaps.O i j ⊆ overlaps.O_par i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ :=
      hBound.2.2.2.2.2.2.1 i j
    exact hSub
  have hOpSub (i j : Fin n') : O.OOp i j ⊆ overlaps.O_par (ref (ref' i)) (ref (ref' j)) := by
    intro q hq
    have hDomain : O.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j} :=
      hOpDomain i j
    rw [hDomain] at hq
    exact hPar _ _ (hOverlap (ref' i) (ref' j) ⟨hq.1, hRef'.2.1 i j hq.2⟩)
  refine ⟨C₀, g, n, C₁, ref, ref', hC₀, hC₁, hCO, hAdmitted, hSymbol,
    hg₀, hgRay, hg, hPhase, hAffine, hRef, hRef', hOpDomain, hOpSub, hOp, hCOp, hClockLog,
    hAtlas, ⟨h4CompAffHom C₁ h_to h_to_moving, h4CompAffHom C₁ h_from_moving h_from,
      hThereId, hBackId, hThere, hBack, hThereBack, hBackThere⟩, ?_⟩
  exact recovered_original_input hProj hBridge hCech ha hCartan hNorm.1 (hΩB hp)
    hCO hg hPlus hMinus

end ProjectiveTwistorEinsteinGerms.Cards

end
