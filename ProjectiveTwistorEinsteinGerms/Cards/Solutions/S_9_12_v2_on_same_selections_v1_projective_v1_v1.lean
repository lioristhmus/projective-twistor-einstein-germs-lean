module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_v2_on_same_selections_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_endpoint_root_same_keeper_atlas_v1
public import Mathlib.Tactic.NormNum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_geometric_root_to_angular_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_angular_calibration_root_supply_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4b_pick_and_counit_wiring_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recovered_output_alpha_at_specified_same_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_graph_path_comparison_v1_projective_v1
public import Mathlib.Topology.MetricSpace.Thickening
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_conditioned_prefix_buffer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_rooted_composition_and_coherence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_real_family_v3_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_selections_at_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_every_retained_root_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_designated_path_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_retained_paths_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_real_top_normalized_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_complex_metric_representatives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_complex_sky_charts_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_common_regeneration_v1.
section
set_option autoImplicit false
/-- The original source selection and the given natural comparison
regenerate each bounded marked metric family with one common input
and give the source comparison at every selected output. -/
private def T_9_12_common_regeneration_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P pick → J6eSharedBetaNaturalityAt Can β →
    Thm912CommonRegenerationAtV1 P pick Can β
end

-- Proof adapted from S_9_12_common_regeneration_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem regenSlice {n : ℕ} {T : Set (GenerationParam n)}
    {δ ρ : ℝ} {F : GenerationParam n → CechPt → ℂ}
    (hF : IsCechBoundedFamily n T δ ρ F) (p : GenerationParam n) (hp : p ∈ T) :
    IsCechRep δ ρ (F p) := by
  have hs : DifferentiableOn ℂ (fun z : CechPt => (p, z)) (cechOverlapDomain δ ρ) :=
    (differentiableOn_const p).prodMk differentiableOn_id
  exact ⟨hF.2.1, hF.2.2.1, hF.2.2.2.1.comp hs (fun _ hz => ⟨hp, hz⟩)⟩

private theorem regenBounded {k : ℕ}
    (e : GenerationParam (k + 1) ≃L[ℂ] H1PassiveParameterV1 k)
    (K U : Set (H1PassiveParameterV1 k)) (L : H1PassiveParameterV1 k → ℂ)
    (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ) (δ ρ : ℝ)
    (hC : IsCompact (closure U)) (hL : AnalyticOnNhd ℂ L (closure U))
    (hp : IsCechBoundedFamily (k + 1) (e ⁻¹' U) δ ρ
      (fun p => residueEncoderPlus (germPlusRecord (L (e p)) (fun x => G (e p, x)))))
    (hm : IsCechBoundedFamily (k + 1) (e ⁻¹' U) δ ρ
      (fun p => residueEncoderMinus (germMinusRecord (L (e p)) (fun x => G (e p, x))))) :
    IsBoundedGenerationInput (thm912CommonInputV1 e K U L G δ ρ) := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hL.continuousOn
  have hOne (i j : Fin 2) : ‖(1 : P57Matrix ℂ) i j‖ ≤ max M 1 := by
    apply le_trans _ (le_max_right M 1)
    by_cases h : i = j
    · simp [Matrix.one_apply, h]
    · simp [h]
  refine ⟨δ, ρ, max M 1, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, hp, hm, ?_,
    fun _ i j => ⟨differentiableOn_const ((1 : P57Matrix ℂ) i j),
      differentiableOn_const ((1 : P57Matrix ℂ) i j)⟩, ?_⟩
  · intro p h
    have he : AnalyticAt ℂ (fun z => e z) p := e.toContinuousLinearMap.analyticAt p
    exact ((hL (e p) (subset_closure h)).comp he).differentiableAt.differentiableWithinAt
  · intro p h
    exact ⟨(hM (e p) (subset_closure h)).trans (le_max_left M 1),
      fun _ => ⟨Matrix.det_one, one_mul _, one_mul _, fun i j => ⟨hOne i j, hOne i j⟩⟩⟩

/-- A fixed pair of inner radii and a lexicographic orientation work for
a single request for the entire input. -/
private theorem regenRequests {k : ℕ} {P : GenerationPresentation}
    {pick : SameRootedSourceSelection P} {a : GenerationInput k} {ha : IsGenerationInput a}
    (hU : HasSameRootedOriginalUnit P pick a ha) :
    ∃ u : SameSourceAnalyticRequest P a, Nonempty (SameSourceOverlapRequest u.Tc) := by
  have h15 : (1 : ℝ) < 5 := by norm_num
  have h56 : (5 : ℝ) < 6 := by norm_num
  have h67 : (6 : ℝ) < 7 := by norm_num
  obtain ⟨W, hW⟩ := hU.2.2.2.2.2.2.1 5 6 7 h15 h56 h67
  let dir : K5Chart → K5Chart → Bool := fun i j =>
    if i.1 = j.1 then !i.2 && j.2 else !i.1 && j.1
  have hopp (i j : K5Chart) : i ≠ j → dir i j = !dir j i := by
    rcases i with ⟨a, b⟩
    rcases j with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hdiag (i : K5Chart) : dir i i = false := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> decide
  have hv : SameSourceOverlapRequest 5 :=
    ⟨2, 2, by norm_num, by norm_num, by norm_num, dir, hopp, hdiag⟩
  exact ⟨⟨5, 6, 7, h15, h56, h67, W, hW⟩, ⟨hv⟩⟩

private theorem regenDomain {k : ℕ} {P : GenerationPresentation}
    {pick : SameRootedSourceSelection P} {a : GenerationInput k} {ha : IsGenerationInput a}
    (hU : HasSameRootedOriginalUnit P pick a ha)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc) :
    IsOpen (pick.domain a ha u v) ∧ a.retained ⊆ pick.domain a ha u v ∧
    pick.domain a ha u v ⊆ a.base := by
  obtain ⟨_, _, _, _, _, hNorm, _, _, hV⟩ := hU.2.2.2.2.2.2.2 u
  obtain ⟨_, _, hOpen, hKeep, hNear, _⟩ := hV v
  exact ⟨hOpen, hKeep, fun p hp => hNorm.1.1.2.2 (hNear hp)⟩

/-- Apply the joint compact record theorem once, before any request or
fibre is chosen. The record bridge identifies the literal inputs on the
whole base, so clause 4b.1 of the supplied naturality applies to G itself. -/
private theorem S_9_12_common_regeneration_v1_projective_v1_v1
    (hJoint : T_9_10_joint_compact_records_v1)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hSource : T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1)
    (hRoot : T_9_12_original_endpoint_root_same_keeper_atlas_v1) :
    T_9_12_common_regeneration_v1_projective_v1 := by
  intro P pick Can β hOld hNat k K Ω r L G hNe hK hΩ hKΩ hr hL hG hDet hEin
  obtain ⟨U, _, _, hOpen, hKU, hSub, hCompact, _, _, _, _, _, hCharts⟩ :=
    hJoint Ω K r L G hΩ hK hKΩ hr hL hG hDet
  let e : GenerationParam (k + 1) ≃L[ℂ] H1PassiveParameterV1 k :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [H1PassiveParameterV1, GenerationParam])
  obtain ⟨hUp, hUm, δ, ρ, hp, hm, hSum⟩ := hCharts (k + 1) e
  let a := thm912CommonInputV1 e K U L G δ ρ
  have hBound : IsBoundedGenerationInput a :=
    regenBounded e K U L G δ ρ hCompact (fun t ht => hL t (hSub ht)) hp hm
  have hRet : IsCompact a.retained := by
    change IsCompact (e.toHomeomorph ⁻¹' K)
    rw [← e.toHomeomorph.image_symm]
    exact hK.image e.symm.continuous
  have hNonempty : a.retained.Nonempty := by
    obtain ⟨p, hpK⟩ := hNe
    exact ⟨e.symm p, show e (e.symm p) ∈ K by rw [e.apply_symm_apply]; exact hpK⟩
  have ha : IsGenerationInput a :=
    ⟨hp.1, hRet, hNonempty, fun _ ht => hKU ht,
      fun t ht => ⟨regenSlice hp t ht, regenSlice hm t ht⟩, Or.inr hBound⟩
  have hOn (p) (h : p ∈ a.base) : e p ∈ Ω := hSub (subset_closure h)
  have hRecords (p) (h : p ∈ a.base) :=
    hBridge.2 (L (e p)) (fun x => G (e p, x)) (hEin _ (hOn p h)) δ ρ (ha.2.2.2.2.1 p h)
  obtain ⟨hP, hRound, hUnits, hCounit⟩ := hSource P pick hOld
  have hUnit := hUnits a ha
  refine ⟨e, U, δ, ρ, hOpen, hKU, hSub, hCompact, rfl, e.surjective.image_preimage K,
    hBound, hUp, hUm, hp, hm, fun p h => ⟨(hRecords p h).1, (hRecords p h).2, hSum p h⟩,
    ha, hUnit, regenRequests hUnit, ?_⟩
  intro u v
  obtain ⟨ho, hk, hs⟩ := regenDomain hUnit u v
  refine ⟨ho, hk, hs, ?_⟩
  intro p h
  have hg := hEin (e p) (hOn p (hs h))
  have recs := hRecords p (hs h)
  have hWire := hNat.2.2.2.2.2 P pick hP hRound hUnits hCounit
  obtain ⟨hi, root, hPin, hAlpha⟩ :=
    hWire.1 a ha u v p h (fun x => G (e p, x)) hg recs.1.symm recs.2.symm
  exact ⟨hg, hi, root, hPin, hAlpha, fun root' hPin' =>
    hRoot root' root (pick.operator a ha u v p h).root hPin' hPin⟩


end ProjectiveStep0
end

-- Local proposition from T_9_12_fixed_geometric_root_at_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The fixed H.1 object supplies a finite original root for J.6 and the
two counit squares without a bounded-family presentation of that object. -/
private def T_9_12_fixed_geometric_root_at_v1_projective_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P pick →
    J6eSharedBetaNaturalityAt Can β →
    Thm912FixedGeometricRootAtV1 P pick Can β
end

-- Proof adapted from S_9_12_fixed_geometric_root_at_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Package the finite labels supplied by the independent counit. The
standardization on a subcone is restricted from its actual parent. The
root and canonical factors are read on the original module overlaps. -/
private theorem fixedRootAtOrigin
    {P : GenerationPresentation} {pick : SameRootedSourceSelection P}
    {ι α : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    (hQ : IsIndependentOperatorObjectV2 Λ Q)
    (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt)))
    (hStd : SameSourceOldStraightening R)
    (hRef : R.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0)
    (hCnt : HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) R) :
    ∃ (F : Finset α) (K : H4OriginalRootAtEndpointV1 (α := ↥F) Q 0),
      (∃ hk : K.keep = (fun s i q => ∃ a : ↥F, R.index a = i ∧ s ∈ R.X a ∧ q ∈ R.V a),
        hk ▸ K.atlas = h1LocalSlitFiniteRestrictionV1 R F) ∧
      SameSourceOldStraightening (thm912FixedRootLocalV1 K) ∧
      SameSourceOldAngularCover (thm912FixedRootLocalV1 K) := by
  obtain ⟨F, hCov, _⟩ := hCnt
  let A := h1LocalSlitFiniteRestrictionV1 R F
  have hLM : OpIsLocallyStandardModuleV2 Q := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW0 : (0 : MPt) ∈ hLM.choose := mem_of_mem_nhds hLM.choose_spec.1
  have hMod := hLM.choose_spec.2.2.1 0 hW0
  have hRt := hLM.choose_spec.2.2.2.2.1
  have hBase := hLM.choose_spec.2.2.2.2.2.2.2.2.1
  have hBaseCoc := hLM.choose_spec.2.2.2.2.2.2.2.2.2.2.1
  let K : H4OriginalRootAtEndpointV1 (α := ↥F) Q 0 :=
    { keep := fun s i q => ∃ a : ↥F, R.index a = i ∧ s ∈ R.X a ∧ q ∈ R.V a
      atlas := A
      cover := by
        intro l m z
        obtain ⟨a, ha, hl, hm, hIn⟩ := hCov l m z
        let τ := Q.modPatch (A.index a)
        let w := p1p1Coord (l,m) τ z
        refine ⟨a, ![w.1,w.2], ha, hIn, ?_⟩
        change P1P1Same l m z τ.1 τ.2 w
        constructor
        · by_cases h : l = τ.1
          · left; exact ⟨h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
          · right; exact ⟨h, hl h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
        · by_cases h : m = τ.2
          · left; exact ⟨h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
          · right; exact ⟨h, hm h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
      standard := by
        intro a ha V hV hSub
        obtain ⟨q₀,V₀,rZ,rTheta,phase,straight,inv,hV₀,hChosen⟩ := hStd a.val ha
        obtain ⟨_,_,_,_,_,hDom,_,_,_,_,_,_,hLocal⟩ := hChosen
        have hSub' : V ⊆ V₀ := hSub.trans hV₀
        have hCone : {p ∈ Q.modDom 0 (R.index a) |
            (![p.1.1,p.1.2] : H3ModQ) ∈ V} = h1SymbolCone V := by
          ext p
          constructor
          · intro hp
            exact ⟨hp.2, ((hMod.2.1 (R.index a) p.1 p.2).1 hp.1).1⟩
          · intro hp
            have hIn := hDom _ (hSub' hp.1) p.2 hp.2
            have hp' : (((![p.1.1,p.1.2] : H3ModQ) 0, (![p.1.1,p.1.2] : H3ModQ) 1),p.2) = p := by
              rcases p with ⟨⟨u,v⟩,t⟩
              simp
            exact ⟨hp' ▸ hIn, hp.1⟩
        have hLaws := hLocal V hV hSub'
        dsimp only at hLaws
        rw [hCone] at hLaws
        exact ⟨fun v hv => (hLaws.2.2.2.1 0 v hv).1,
          fun c v hv => (hLaws.2.2.1 0 c v hv).1,
          fun v w hv hw he => (hLaws.1 0 v w hv hw he).1⟩
      rootAnalytic := fun i j q hq => by
        have hAn := (hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0,q 1)
          hq.2.2.2.1 hq.2.2.2.2.1).1
        have hEmb : AnalyticAt ℂ (fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) q :=
          analyticAt_const.prod
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt q).prod
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt q))
        exact AnalyticAt.comp
          (g := fun xp : MPt × (ℂ × ℂ) => Q.rootTrans i j xp.1 (Q.modPatch i).1 (Q.modPatch i).2 xp.2)
          (f := fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) hAn hEmb
      canonical := fun i j q hq => by
        have hR := hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0,q 1)
          hq.2.2.2.1 hq.2.2.2.2.1
        exact ⟨hR.2.2.1, (hBase i j).2 0 hW0, hR.2.2.2⟩
      canonicalBase := fun i j k _ _ => hBaseCoc i j k 0 hW0
      reference := hRef }
  exact ⟨F, K, ⟨rfl,rfl⟩, fun a ha => hStd a.val ha, hCov⟩

/-- Evaluate the square on the specified inverse frame. Pass the finite
old charts to both halves of J.6. The identity of the original calibrated
affine object compares any recovered metric to the chosen beta metric,
so both chiral records feed the same source request. -/
private theorem S_9_12_fixed_geometric_root_at_v1_projective_v1_v1
    (hGeom : T_h_1_fixed_geometric_root_to_angular_v1)
    (hSupply : T_h_1_fixed_angular_calibration_root_supply_v1)
    (hSource : T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1)
    (hWire : T_j_6e_h4b_pick_and_counit_wiring_v1)
    (hAff : T_5_7_affine_recognition_v1)
    (hMetric : T_2_4_metric_level)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hRoot : T_9_12_original_endpoint_root_same_keeper_atlas_v1)
    (hAllAlpha : T_9_12_recovered_output_alpha_at_specified_same_root_v1) :
    T_9_12_fixed_geometric_root_at_v1_projective_v1 := by
  intro P pick Can β hOld hShared ι Λ Q G
  obtain ⟨hCan, hGerm, hValid⟩ := hShared.1
  obtain ⟨hP, hRound, hUnit, hCounit⟩ := hSource P pick hOld
  obtain ⟨A, hBasis, hSquare, hBase⟩ := hGeom G
  obtain ⟨anchor, hRep, α, R, hStd, hCov, hRef, hRead, hSlit⟩ := hSupply A
  have hQ := G.original
  have hCnt := hCounit Λ ι α Q (fun _ => 0) R hQ rfl hStd hCov hRef
  refine ⟨A, anchor, α, R, hBasis, hSquare, hBase, hRep, hStd, hCov, hRef, ?_, hSlit, hCnt, ?_⟩
  · intro c s hs p hp
    obtain ⟨_, hLift⟩ := R.lift c s hs
    have hDom : (p.1, (1 : ℂ)) ∈ Q.modDom 0 (R.index c) :=
      hLift.2.2.2.2.2.1 ⟨hp.1, one_ne_zero⟩
    let e := anchor (R.index c) p hp.2
    let b := G.basis (R.index c) p.1 hDom
    have hUnitRead : A.read (R.index c) p.1 (e (e.symm b)) = 1 :=
      (congrArg (A.read (R.index c) p.1) (e.apply_symm_apply b)).trans (hBasis _ _ hDom)
    obtain ⟨hVal, hSq, hFrame⟩ := hRead c s hs p hp (e.symm b)
    refine ⟨?_, hFrame, fun v => (hRead c s hs p hp v).1⟩
    rw [hVal, h1FixedSymbolRelativeSquareV1, hUnitRead, one_pow, mul_one, mul_one] at hSq
    exact hSq.trans (hSquare _ _)
  obtain ⟨F, K, hPin, hStr, hSky⟩ := fixedRootAtOrigin hQ R hStd hRef hCnt
  let B := β Λ Q K hQ
  have hB := hValid Λ Q K hQ
  have hFinite := hCounit Λ ι ↥F Q (fun _ => 0) (thm912FixedRootLocalV1 K)
    hQ rfl hStr hSky K.reference
  refine ⟨F, K, hPin, hStr, hSky, hFinite, hB, ?_⟩
  intro g hRec hg
  have heq := hB.2.1 g hRec
  refine ⟨hB, heq, hGerm Λ g B.gE hg B.hgE heq, ?_⟩
  have h4 := hWire Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
  obtain ⟨δ, ρ, ha, u, v, hDom, hNew, rootNew, hNewPin, c, ci, leg, toCan,
    fromCan, canLeg, h0New, h0Q, hc, hci, hIso, hIsoI, hLeg, hTo, hFrom, hb, hbi,
    hG1, hG2, hCanLeg, hSqG1, hSqG2, hSq1, hSq2⟩ := h4.2 Λ Q K hQ hStr
  refine ⟨δ, ρ, ha, u, v, hDom, hNew, rootNew, hNewPin, c, ci, leg, toCan,
    fromCan, canLeg, h0New, h0Q, hc, hci, hIso, hIsoI, hLeg, hTo, hFrom, hb, hbi,
    hG1, hG2, hCanLeg, hSqG1, hSqG2, hSq1, hSq2, ?_, ?_⟩
  · let C := opToCalibratedAffine Q
    have hC : IsCalibratedAffineObject Λ C := hQ.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hId := (hAff.2.2.1 Λ ι ι C C hC hC g B.gE hRec hB.1).1
      (idCalibratedAffineHom C) (hAff.2.1.1 Λ ι C hC)
    obtain ⟨hp, hm⟩ := (hMetric Λ).2.2.2 g B.gE hg B.hgE ⟨id, hId⟩
    obtain ⟨hPlus, hMinus⟩ := hBridge.2 Λ B.gE B.hgE δ ρ ha
    let input := germInput Λ B.gE δ ρ
    let gen := singleGenerationInput Λ input
    let hgen := sameRootedSingleInput Λ input ha
    obtain ⟨_, root', hPin', hAlpha⟩ :=
      h4.1 gen hgen u v 0 hDom g hg (hp.trans hPlus.symm) (hm.trans hMinus.symm)
    have hEq := hRoot root' rootNew (pick.operator gen hgen u v 0 hDom).root hPin' hNewPin
    subst root'
    exact hAlpha
  · intro g' hg' hRec'
    let input := germInput Λ B.gE δ ρ
    exact hAllAlpha Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
      (singleGenerationInput Λ input) (sameRootedSingleInput Λ input ha)
      u v 0 hDom g' hg' hRec' hNew rootNew hNewPin


end ProjectiveStep1
end

-- Local proposition from T_9_12_conditioned_retained_paths_v1.
section
set_option autoImplicit false
/-- For the same assignment on the original roots, pass from retained
fibres to uniform physical prefix balls in every conditioned finite list. -/
private def T_9_12_conditioned_retained_paths_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    Thm912RetainedPathsAtV2Projective Can β → Thm912ConditionedRetainedPathsAtV1Projective Can β
end

-- Proof adapted from S_9_12_conditioned_retained_paths_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep3

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

variable {k : ℕ} {Z E U J : Type} {D : ConditionedDiagramData k Z E U J}

/- The first point of any admissible suffix is in its assigned parent,
including the case in which the suffix is empty. -/
private theorem traceHead {u w : Z} {path : DiagramPath D.src D.tgt u w}
    {p : GenerationParam k} {ε : ℂ} {y : Fin (D.dim u) → ℂ}
    (hy : PathAdmissibleOn D p ε path y) : y ∈ D.parent u := by
  cases path with
  | nil => exact hy
  | cons => exact hy.1

private theorem traceStep {u v : Z} (s : DiagramStep D.src D.tgt u v)
    (p : GenerationParam k) (ε : ℂ) (y : Fin (D.dim u) → ℂ) (b : ℝ) :
    stepEval { D with parent := fun v => {x | Metric.ball x b ⊆ D.parent v} } p ε s y =
      stepEval D p ε s y := by
  cases s <;> rfl

/- Peel a single oriented step of the *same* path each time. All
identifications of physical and coordinate maps are used on the
original parent, where they were supplied. -/
private theorem tracePhysical {n : ℕ} (t : Thm912DiagramTraceV1 D n)
    (f : Fin n → MPt → MPt) (p : H1PassiveParameterV1 k)
    (hf : ∀ i : Fin n, ∀ y ∈ D.parent (t.u i.castSucc),
      f i (t.read i.castSucc y) = t.read i.succ (stepEval D p.1 p.2 (t.step i) y))
    {b : ℝ} (hb : 0 < b) (z : MPt)
    (had : PathAdmissibleOn { D with parent := fun v => {x | Metric.ball x b ⊆ D.parent v} }
      p.1 p.2 (t.tail 0) ((t.read 0).symm z)) :
    ∀ i, Metric.ball (j6ePathBase f i z) b ⊆ t.read i '' D.parent (t.u i) := by
  let X := j6ePathBase f
  let y := fun i => (t.read i).symm (X i z)
  have htail : ∀ i,
      PathAdmissibleOn { D with parent := fun v => {x | Metric.ball x b ⊆ D.parent v} }
        p.1 p.2 (t.tail i) (y i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact had
    | succ i ih =>
      rw [t.peel i, PathAdmissibleOn, traceStep (D := D)] at ih
      have sub : Metric.ball (y i.castSucc) b ⊆ D.parent (t.u i.castSucc) := ih.1
      have hs := hf i (y i.castSucc) (sub (Metric.mem_ball_self hb))
      have he : y i.succ = stepEval D p.1 p.2 (t.step i) (y i.castSucc) := by
        change (t.read i.succ).symm (f i (X i.castSucc z)) = _
        dsimp only [y] at hs
        rw [LinearIsometryEquiv.apply_symm_apply] at hs
        rw [hs, LinearIsometryEquiv.symm_apply_apply]
      rw [he]
      exact ih.2
  intro i x hx
  have sub : Metric.ball (y i) b ⊆ D.parent (t.u i) := traceHead (htail i)
  refine ⟨(t.read i).symm x, sub ?_, (t.read i).apply_symm_apply x⟩
  apply Metric.mem_ball.mpr
  dsimp only [y]
  rw [(t.read i).symm.isometry.dist_eq]
  exact Metric.mem_ball.mp hx

variable [Fintype Z] [Fintype E] [Fintype U] [Fintype J]
  {a : GenerationInput k} {Tin : ℝ} {K : Set (H1PassiveParameterV1 k)}

private theorem traceOrigin (hD : IsConditionedFiniteDiagram a Tin D)
    (hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    {u w : Z} {path : DiagramPath D.src D.tgt u w}
    (h : Thm912DiagramOriginV1 D K path) :
    ∀ p ∈ K, PathAdmissibleOn D p.1 p.2 path 0 := by
  cases h with
  | direct h => exact h
  | specified c hc =>
    intro p hp
    exact ((hD.2.2.2.2 c).2.2 p.1 (hsub hp).1 p.2 (hsub hp).2 0 hc).1

/- Use the compactness theorem with the singleton mark. Its radius
controls both the input displacement and the balls at the images. -/
private theorem traceUniform (buffer : T_9_12_conditioned_prefix_buffer_v1)
    (hD : IsConditionedFiniteDiagram a Tin D) (hK : IsCompact K)
    (hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin)
    {n : ℕ} (t : Thm912DiagramTraceV1 D n) (f : K → Fin n → MPt → MPt)
    (h0 : Thm912DiagramOriginV1 D K (t.tail 0))
    (hf : ∀ (p : K) (i : Fin n), ∀ y ∈ D.parent (t.u i.castSucc),
      f p i (t.read i.castSucc y) =
        t.read i.succ (stepEval D p.1.1 p.1.2 (t.step i) y)) :
    ∃ b > 0, ∀ p : K, ∀ z ∈ Metric.ball (0 : MPt) b,
      ∀ i, Metric.ball (j6ePathBase (f p) i z) b ⊆ t.read i '' D.parent (t.u i) := by
  obtain ⟨b, hb, hr⟩ := (buffer a Tin D hD K hK hsub).1 _ _ (t.tail 0) {0}
    isCompact_singleton (by
      intro p hp z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact traceOrigin hD hsub h0 p hp)
  refine ⟨b, hb, ?_⟩
  intro p z hz
  have hy : (t.read 0).symm z ∈ Metric.ball 0 b := by
    rw [Metric.mem_ball, dist_zero_right, (t.read 0).symm.norm_map]
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz
  exact tracePhysical t (f p) p.1 (hf p) hb z
    (hr p.1 p.2 0 rfl p.1 (Metric.mem_ball_self hb) _ hy).1

/- The positive-side filter also handles an empty list. -/
private theorem traceCommon {I : Type} [Fintype I] (c : I → ℝ) (hc : ∀ j, 0 < c j) :
    ∃ b > 0, ∀ j, b ≤ c j := by
  have hall : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j, b ≤ c j := by
    apply Filter.eventually_all.mpr
    intro j
    have h : ∀ᶠ b in 𝓝 (0 : ℝ), b < c j := gt_mem_nhds (hc j)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ hb => hb.le
  have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  exact (hpos.and hall).exists

set_option maxHeartbeats 900000 in
/-- First fix all vertex data on the whole retained parameter chart.
Each path then supplies its own starting vertex as an H.1 witness for
compactness. The finite minimum is taken only over paths. Its physical
balls verify the old edge tests and normal tests at the actual mark,
so the same rooted comparisons apply without using the old final radii. -/
private theorem S_9_12_conditioned_retained_paths_v1_projective_v1_v1
    (buffer : T_9_12_conditioned_prefix_buffer_v1) : T_9_12_conditioned_retained_paths_v1_projective_v1 := by
  intro Can β retained
  constructor
  · intro k V E U C _ _ _ _ a Tin D hD K hK hsub
    exact (buffer a Tin D hD K hK hsub).2
  intro k V _ ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G sites F K Λ hL O C
  have fibres := fun p : K => retained (Λ p) (V := V) (k := fun _ => k)
    (ι := ι) (α := α) (γ := γ) (V₀ := V₀) (E := E₀) (U := U₀) (C₀ := C₀)
    (a := fun _ => a) (Tin := fun _ => Tin) (R := fun _ => R) (D := D₀)
    (L := L) (G := G) (sites := sites) F (fun _ => p.1) (fun _ => p.2) (hL p)
  let hO := fun p : K => (fibres p).choose
  let W := fun p : K => (fibres p).choose_spec.choose
  have hw := fun p : K => (fibres p).choose_spec.choose_spec
  refine ⟨hO, W, fun p => (hw p).1,
    ⟨fun p => (hw p).2.1.choose, fun p => (hw p).2.1.choose_spec⟩, ?_⟩
  intro root hroot B M r Y edge
  have rooted := fun p : K => (hw p).2.2 (root p) (hroot p)
  let δ := fun p : K => (rooted p).choose
  let old := fun p : K => (rooted p).choose_spec.choose
  have usePath := fun p : K => (rooted p).choose_spec.choose_spec
  refine ⟨δ, old, fun p => (usePath p).1, ?_⟩
  intro Z E U J _ _ _ _ D hD I _ n v t h A X Q P h0 hphys hread hver hedge hsite
  have hpath : ∀ j, ∃ c > 0, ∀ p : K, ∀ z ∈ Metric.ball (0 : MPt) c,
      ∀ i, Metric.ball (X p j i z) c ⊆ Q j i := by
    intro j
    let F₀ := F (v j 0)
    have hK : IsCompact K := F₀.parameter_compact.prod (isCompact_closedBall _ _)
    have hsub : K ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin := by
      intro p hp
      exact ⟨F₀.parameter_retained hp.1, Metric.closedBall_subset_ball F₀.amplitude_upper hp.2⟩
    exact traceUniform buffer hD hK hsub (t j) (fun p i => (h p j i).base)
      (h0 j) (fun p => hread p j)
  choose c hc hall using hpath
  obtain ⟨b, hb, hle⟩ := traceCommon c hc
  refine ⟨b, hb, ?_⟩
  intro p j
  have hball : ∀ z ∈ Metric.ball (0 : MPt) b,
      ∀ i, Metric.ball (X p j i z) b ⊆ Q j i := by
    intro z hz i
    exact (Metric.ball_subset_ball (hle j)).trans
      (hall j p z (Metric.ball_subset_ball (hle j) hz) i)
  constructor
  · intro z hz
    exact ⟨fun i x hx =>
      ⟨hball z hz i hx, hver p j i x (hball z hz i hx)⟩,
      fun i => (hball z hz i.castSucc).trans (hedge p j i)⟩
  have hmark := hball 0 (Metric.mem_ball_self hb)
  obtain ⟨H, S, hcomp, hlift, _⟩ :=
    (usePath p).2.2 (n j) (v j) (h p j) (A p j) (hphys p j)
      (fun i => ⟨b, hb, (hmark i.castSucc).trans (hedge p j i)⟩)
      (fun i => ⟨hsite p j i, (hver p j i _ (hmark i (Metric.mem_ball_self hb))).2⟩)
  exact ⟨H, S, hcomp, hlift⟩


end ProjectiveStep3
end

-- Proof adapted from S_9_12_v2_on_same_selections_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep4

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1200000 in
/-- Keep the four given choices fixed. Apply J.6 to the original
selection and every retained root. Use its designated paths for retained
fibres and conditioned diagrams, and the same comparisons for the real
upper legs. In both Lorentz branches use the lift at the descent tolerance
to identify the metric shared by all precisions. Use the same assignments
for the fixed geometric root and each graph prefix. Extract the complex
metric and normal coordinates once, deriving the hypotheses of regeneration
and the separated sky comparison from those fields and the input family. -/
private theorem S_9_12_v2_on_same_selections_v1_projective_v1_v1
    (moving : T_h_4c2c_moving_rooted_composition_and_coherence_v1)
    (lorentz : T_h_4c2d_lorentz_real_family_v3_projective_v1)
    (original : T_9_12_original_selections_at_v2_projective_v1)
    (every : T_9_12_every_retained_root_v2_projective_v1)
    (paths : T_j_6e_designated_path_naturality_v1)
    (retained : T_9_12_retained_paths_v2_projective_v1)
    (conditioned : T_9_12_conditioned_retained_paths_v1_projective_v1)
    (realTop : T_9_12_actual_real_top_normalized_v1_projective_v1)
    (fixedRoot : T_9_12_fixed_geometric_root_at_v1_projective_v1)
    (graph : T_9_12_graph_path_comparison_v1_projective_v1)
    (complexMetric : T_9_12_complex_metric_representatives_v1_projective_v1)
    (regenerate : T_9_12_common_regeneration_v1_projective_v1)
    (sky : T_9_12_complex_sky_charts_v1_projective_v1) :
    T_9_12_v2_on_same_selections_v1_projective_v1 := by
  intro P pick Can β hPayload hShared
  have hEvery : Thm912EveryRetainedRootAtV2Projective P pick Can β :=
    @every P pick Can β hPayload hShared
  have hPaths : J6eDesignatedPathNaturalityAt Can β := paths Can β hShared
  have hRetained : Thm912RetainedPathsAtV2Projective Can β := retained Can β hShared hPaths
  have hConditioned : Thm912ConditionedRetainedPathsAtV1Projective Can β := conditioned Can β hRetained
  have hRealTop : Thm912ActualRealTopNormalizedAtV1Projective Can β := realTop Can β hShared
  have hCommon : Thm912CommonRegenerationAtV1 P pick Can β :=
    @regenerate P pick Can β hPayload hShared
  have hMetric : Thm912ComplexMetricRepresentativesAtV1Projective P pick Can β :=
    @complexMetric P pick Can β hPayload hShared
  refine ⟨hPayload, moving, hShared,
    original P pick Can β hPayload hShared.1.1 hShared.1.2.1 hShared.1.2.2,
    hEvery, hPaths, hRetained, hConditioned, hRealTop,
    @fixedRoot P pick Can β hPayload hShared, @graph Can β hShared hRetained, hCommon, ?_⟩
  intro k ι V E U C α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F
  obtain ⟨hSep, hLifts⟩ := lorentz F
  refine ⟨hSep, ?_, ?_⟩
  · intro hGerm
    obtain ⟨hWhole, hPair, hReal⟩ := hLifts hGerm
    refine ⟨hWhole, ?_, ?_⟩
    · intro K Ω₀ hCompat
      obtain ⟨ε, hε, hd, hu, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N,
        φ_exp, ψ_exp, γ_N, P_LT, hRecovered, hAll, hAt⟩ := hPair K Ω₀ hCompat
      obtain ⟨M, s, Ω, n, A, W_gl, P_gl, hFine⟩ := hAt
      exact ⟨ε, hε, hd, hu, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp,
        γ_N, P_LT, hRecovered, (hEvery F).2 hCompat hFine.2.2.2,
        hAll, M, s, Ω, n, A, W_gl, P_gl, hFine⟩
    · intro realBase realRetained hSlice K_R
      obtain ⟨Ω₀, hCompat, ε, hε, hd, hu, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N,
        φ_exp, ψ_exp, γ_N, P_LT, hRecovered, hAll, hAt⟩ := hReal realBase realRetained hSlice
      obtain ⟨M, s, Ω, n, A, W_gl, P_gl, hFine, hRealCompat⟩ := hAt
      exact ⟨Ω₀, hCompat, ε, hε, hd, hu, f₁, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N,
        φ_exp, ψ_exp, γ_N, P_LT, hRecovered, (hEvery F).2 hCompat hFine.2.2.2,
        hAll, M, s, Ω, n, A, W_gl, P_gl, hFine, hRealCompat⟩
  · let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
    let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
    have hKne : K.Nonempty := by
      obtain ⟨p, hp⟩ := F.base.parameter_nonempty
      exact ⟨(p, 0), hp, Metric.mem_closedBall_self (zero_le_one.trans F.base.amplitude_lower)⟩
    have hK : IsCompact K := F.base.parameter_compact.prod (isCompact_closedBall _ _)
    obtain ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, hopen, hKΩ, hcomp, hpar, hr, hbox, hΛ, hG,
      ⟨B, hB, hBd⟩, hWindow, hRec⟩ := hMetric F
    have hAn : ∀ i j, AnalyticOnNhd ℂ (fun q => G q i j) (Ω ×ˢ Metric.ball (0 : Point) r) :=
      fun i j => (hG i j).1
    have hEin : ∀ p ∈ Ω, IsMarkedEinsteinGerm (Λ p) (fun x => G (p, x)) := by
      intro p hp
      obtain ⟨_, hg, _⟩ := (hRec p hp).2.2
      exact hg
    refine ⟨Ω, r, d, s, w, G, N, E₀, φ, ψ, hopen, hKΩ, hcomp, hpar, hr, hbox, hΛ, hG,
      ⟨B, hB, hBd⟩, hWindow, ?_, ?_, hRec⟩
    · exact hCommon K Ω r Λ G hKne hK hopen hKΩ hr hΛ.1 hAn (fun q hq => (hBd q hq).1) hEin
    · intro hGerm
      exact sky F Ω r d s w G N E₀ φ ψ hGerm hopen hKΩ hpar hr hAn
        (fun q hq => ⟨(hBd q hq).1, fun i j => ((hBd q hq).2 i j).1⟩)
        (fun p hp => (hRec p hp).1) hWindow


end ProjectiveStep4
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_v2_on_same_selections_v1_projective_v1_v1
    (arg0 : T_9_10_joint_compact_records_v1)
    (arg1 : T_2_4_generated_ray_at_one_bridge_v1)
    (arg2 : T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1)
    (arg3 : T_9_12_original_endpoint_root_same_keeper_atlas_v1)
    (arg4 : T_h_1_fixed_geometric_root_to_angular_v1)
    (arg5 : T_h_1_fixed_angular_calibration_root_supply_v1)
    (arg6 : T_j_6e_h4b_pick_and_counit_wiring_v1)
    (arg7 : T_5_7_affine_recognition_v1)
    (arg8 : T_2_4_metric_level)
    (arg9 : T_9_12_recovered_output_alpha_at_specified_same_root_v1)
    (arg10 : T_9_12_graph_path_comparison_v1_projective_v1)
    (arg11 : T_9_12_conditioned_prefix_buffer_v1)
    (arg12 : T_h_4c2c_moving_rooted_composition_and_coherence_v1)
    (arg13 : T_h_4c2d_lorentz_real_family_v3_projective_v1)
    (arg14 : T_9_12_original_selections_at_v2_projective_v1)
    (arg15 : T_9_12_every_retained_root_v2_projective_v1)
    (arg16 : T_j_6e_designated_path_naturality_v1)
    (arg17 : T_9_12_retained_paths_v2_projective_v1)
    (arg18 : T_9_12_actual_real_top_normalized_v1_projective_v1)
    (arg19 : T_9_12_complex_metric_representatives_v1_projective_v1)
    (arg20 : T_9_12_complex_sky_charts_v1_projective_v1) :
    T_9_12_v2_on_same_selections_v1_projective_v1 := by
  have aux0 : T_9_12_common_regeneration_v1_projective_v1 := @ProjectiveStep0.S_9_12_common_regeneration_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  have aux1 : T_9_12_fixed_geometric_root_at_v1_projective_v1 := @ProjectiveStep1.S_9_12_fixed_geometric_root_at_v1_projective_v1_v1 (@arg4) (@arg5) (@arg2) (@arg6) (@arg7) (@arg8) (@arg1) (@arg3) (@arg9)
  have aux3 : T_9_12_conditioned_retained_paths_v1_projective_v1 := @ProjectiveStep3.S_9_12_conditioned_retained_paths_v1_projective_v1_v1 (@arg11)
  exact @ProjectiveStep4.S_9_12_v2_on_same_selections_v1_projective_v1_v1 (@arg12) (@arg13) (@arg14) (@arg15) (@arg16) (@arg17) (@aux3) (@arg18) (@aux1) (@arg10) (@arg19) (@aux0) (@arg20)

end ProjectiveTwistorEinsteinGerms.Cards
end
