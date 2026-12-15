module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_transport_same_root_straightening_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_same_root_beta_fiber_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4b_pick_and_counit_wiring_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recovered_output_alpha_at_specified_same_root_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_retained_beta_and_straightening_same_root_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- Read both the selected beta fibre and straightening on the very same
original retained endpoint. No equality between all fields of two
local atlas records is required. -/
private def T_9_12_retained_beta_and_straightening_same_root_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites)
    (u : H1PassiveParameterV1 k), u ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
    ∀ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O u.1 u.2) 0),
    h4EndpointKeepsRootAtlasV1 B.rootAtlas (u, 0) K_ep →
    let R_ep : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O u.1 u.2)
        (fun _ => (0 : MPt)) :=
      { index := K_ep.atlas.index
        X := K_ep.atlas.X
        V := K_ep.atlas.V
        open_base := K_ep.atlas.open_base
        open_angle := K_ep.atlas.open_angle
        standard := K_ep.atlas.standard
        line := K_ep.atlas.line
        lift := K_ep.atlas.lift
        flat := K_ep.atlas.flat
        flat_iso := K_ep.atlas.flat_iso
        square := K_ep.atlas.square
        angular := K_ep.atlas.angular }
    ∀ (Can : J6eCanonicalModelAssignment) (βChosen : J6eObjectBetaAssignment Can),
      (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
      ∀ (Λ : ℂ) (hO : IsIndependentOperatorObjectV2 Λ (O u.1 u.2))
        (G : MetricField) (hG : IsMarkedEinsteinGerm Λ G),
        CalibratedAffineRecovers (opToCalibratedAffine (O u.1 u.2)) G →
        let b := βChosen Λ (O u.1 u.2) K_ep hO
        IsValidJ6eObjectBetaEntry Λ (O u.1 u.2) K_ep Can b →
        (G =ᶠ[𝓝 (0 : Point)] b.gE ∧ Can Λ G hG = Can Λ b.gE b.hgE) ∧
        SameSourceOldStraightening R_ep
end

-- Proof adapted from S_9_12_retained_beta_and_straightening_same_root_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

private theorem S_9_12_retained_beta_and_straightening_same_root_v1_projective_v1_v1
    (hSupply : T_9_10_retained_original_operator_root_input_v1_projective_v1)
    (hMove : T_9_12_transport_same_root_straightening_fields_v1)
    (hBeta : T_9_12_same_root_beta_fiber_v1) : T_9_12_retained_beta_and_straightening_same_root_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites B u hu K_ep hKeep R_ep
    Can βChosen hCan Λ hO G hG hRec b hValid
  refine ⟨hBeta Can βChosen hCan Λ (O u.1 u.2) K_ep hO G hG hRec hValid,?_⟩
  obtain ⟨_, _, _, Ksrc, hKeepSrc, hStrSrc, _, _⟩ := hSupply B u hu
  obtain ⟨hIdx,hX,hV,hStd,_⟩ := hKeep
  obtain ⟨hIdxSrc,hXSrc,hVSrc,hStdSrc,_⟩ := hKeepSrc
  let R_src : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O u.1 u.2)
      (fun _ => (0 : MPt)) :=
    { index := Ksrc.atlas.index
      X := Ksrc.atlas.X
      V := Ksrc.atlas.V
      open_base := Ksrc.atlas.open_base
      open_angle := Ksrc.atlas.open_angle
      standard := Ksrc.atlas.standard
      line := Ksrc.atlas.line
      lift := Ksrc.atlas.lift
      flat := Ksrc.atlas.flat
      flat_iso := Ksrc.atlas.flat_iso
      square := Ksrc.atlas.square
      angular := Ksrc.atlas.angular }
  have hs : SameSourceOldStraightening R_src := hStrSrc
  exact hMove R_ep R_src (fun c hc => (hXSrc c 0).mpr ((hX c 0).mp hc))
    (fun c => (hIdx c).trans (hIdxSrc c).symm)
    (fun c => (hV c).trans (hVSrc c).symm)
    (fun c => (hStd c 0).trans (hStdSrc c 0).symm) hs


end ProjectiveStep0
end

-- Local proposition from T_9_12_retained_counit_same_pick_beta_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The retained-family instance of the exact 9.10 counit square on the
same P, pick, canonical assignment, beta and original selected root.
The bounded-family straightening is derived rather than separately
required of this retained root. -/
private def T_9_12_retained_counit_same_pick_beta_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
    (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    (∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
        IsP59RepairPresentation P →
        HasSinglePRoundTrip P →
        (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
          HasSameRootedOriginalUnit P pick a ha) →
        HasSameRootedIndependentCounit P pick →
        ∀ {k : ℕ} {ι V E U C α γ : Type}
          [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
          {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
          {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
          {sites : Set (H1PassivePointV1 k)}
          (B : H1BoundedIndependentFamilyV2 (α := α) (β := γ) a Tin R D L O sites)
          (uRet : H1PassiveParameterV1 k), uRet ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
          let Q := O uRet.1 uRet.2
          ∀ (root_Q : H4OriginalRootAtEndpointV1 (α := α) Q 0),
          h4EndpointKeepsRootAtlasV1 B.rootAtlas (uRet,0) root_Q →
          ∀ (Λ : ℂ) (hQ : IsIndependentOperatorObjectV2 Λ Q)
            (G : MetricField) (_hG : IsMarkedEinsteinGerm Λ G),
          CalibratedAffineRecovers (opToCalibratedAffine Q) G →
          let B_Q := β Λ Q root_Q hQ
          let M_Q := Can Λ B_Q.gE B_Q.hgE
          ∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput Λ B_Q.gE δ ρ_in))
            (u : SameSourceAnalyticRequest P (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ_in)))
            (v : SameSourceOverlapRequest u.Tc)
            (h0_dom : (0 : GenerationParam 0) ∈
              pick.domain (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ_in))
                (sameRootedSingleInput Λ (germInput Λ B_Q.gE δ ρ_in) ha) u v),
            let out := pick.operator (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ_in))
              (sameRootedSingleInput Λ (germInput Λ B_Q.gE δ ρ_in) ha) u v 0 h0_dom
            ∃ (hNew : IsIndependentOperatorObjectV2 Λ out.tuple)
              (root_new : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
              (∃ hk : root_new.keep = sameSourceKeep out.tuple, hk ▸ root_new.atlas = out.root) ∧
              let B_new := β Λ out.tuple root_new hNew
              let M_new := Can Λ B_new.gE B_new.hgE
              ∃ (h_counit : CalibratedAffineHom (Fin out.n) ι)
                (h_counitInv : CalibratedAffineHom ι (Fin out.n))
                (counitLeg : J6eFixedMarkLegData Λ out.tuple Q)
                (h_CanTo : CalibratedAffineHom (Fin M_new.n_can) (Fin M_Q.n_can))
                (h_CanFrom : CalibratedAffineHom (Fin M_Q.n_can) (Fin M_new.n_can))
                (canToLeg : J6eFixedMarkLegData Λ M_new.Q_can M_Q.Q_can)
                (h0_new : (0 : MPt) ∈ M_new.W_can) (h0_Q : (0 : MPt) ∈ M_Q.W_can),
                IsCalibratedAffineComparison (opToCalibratedAffine out.tuple)
                  (opToCalibratedAffine Q) h_counit ∧
                IsCalibratedAffineComparison (opToCalibratedAffine Q)
                  (opToCalibratedAffine out.tuple) h_counitInv ∧
                IsFixedMarkIsometryVia h_counit.base B_new.gE B_Q.gE ∧
                IsFixedMarkIsometryVia h_counitInv.base B_Q.gE B_new.gE ∧
                IsValidJ6eFixedMarkLegData Λ out.tuple Q h_counit h_counitInv
                  root_new root_Q counitLeg ∧
                IsCalibratedAffineComparison (opToCalibratedAffine M_new.Q_can)
                  (opToCalibratedAffine M_Q.Q_can) h_CanTo ∧
                IsCalibratedAffineComparison (opToCalibratedAffine M_Q.Q_can)
                  (opToCalibratedAffine M_new.Q_can) h_CanFrom ∧
                h_CanTo.base =ᶠ[𝓝 (0 : MPt)] h_counit.base ∧
                h_CanFrom.base =ᶠ[𝓝 (0 : MPt)] h_counitInv.base ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine M_new.Q_can)
                  (opToCalibratedAffine M_new.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M_Q.Q_can) h_CanTo h_CanFrom)
                  (idCalibratedAffineHom (opToCalibratedAffine M_new.Q_can)) ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine M_Q.Q_can)
                  (opToCalibratedAffine M_Q.Q_can)
                  (h4CompAffHom (opToCalibratedAffine M_new.Q_can) h_CanFrom h_CanTo)
                  (idCalibratedAffineHom (opToCalibratedAffine M_Q.Q_can)) ∧
                IsValidJ6eFixedMarkLegData Λ M_new.Q_can M_Q.Q_can h_CanTo h_CanFrom
                  (M_new.oldQ_can 0 h0_new) (M_Q.oldQ_can 0 h0_Q) canToLeg ∧
                -- Both directions of the 9.10 counit commute with THE EXACT SAME B_new and B_Q!
                CalibratedAffineComparisonGermEq (opToCalibratedAffine out.tuple)
                  (opToCalibratedAffine M_Q.Q_can)
                  (h4CompAffHom (opToCalibratedAffine Q) h_counit B_Q.data.h_beta)
                  (h4CompAffHom (opToCalibratedAffine M_new.Q_can) B_new.data.h_beta h_CanTo) ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine Q)
                  (opToCalibratedAffine M_new.Q_can)
                  (h4CompAffHom (opToCalibratedAffine out.tuple) h_counitInv B_new.data.h_beta)
                  (h4CompAffHom (opToCalibratedAffine M_Q.Q_can) B_Q.data.h_beta h_CanFrom) ∧
                -- Full S2 actual-representative commuting squares on BOTH directions of the 9.10 counit
                -- using THE EXACT SAME B_new.data.betaLeg and B_Q.data.betaLeg!
                J6eFixedMarkLegSquare Λ out.tuple Q M_new.Q_can M_Q.Q_can
                  root_new (M_Q.oldQ_can 0 h0_Q) counitLeg canToLeg
                  B_new.data.betaLeg B_Q.data.betaLeg ∧
                J6eFixedMarkLegSquare Λ Q out.tuple M_Q.Q_can M_new.Q_can
                  root_Q (M_new.oldQ_can 0 h0_new) counitLeg.symm canToLeg.symm
                  B_Q.data.betaLeg B_new.data.betaLeg)
end

-- Proof adapted from S_9_12_retained_counit_same_pick_beta_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

private theorem S_9_12_retained_counit_same_pick_beta_v1_projective_v1_v1
    (hWire : T_j_6e_h4b_pick_and_counit_wiring_v1)
    (hBound : T_9_12_retained_beta_and_straightening_same_root_v1_projective_v1) : T_9_12_retained_counit_same_pick_beta_v1_projective_v1 := by
  intro Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
    k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites B uRet hu Q root_Q hKeep Λ hQ G hG hRec
  have hb := hBound B uRet hu root_Q hKeep Can β hGerm Λ hQ G hG hRec (hValid Λ Q root_Q hQ)
  exact (hWire Can β hCan hGerm hValid P pick hP hRound hUnit hCounit).2 Λ Q root_Q hQ hb.2


end ProjectiveStep1
end

-- Proof adapted from S_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

private theorem S_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1_v1
    (hCoun : T_9_12_retained_counit_same_pick_beta_v1_projective_v1)
    (hAlpha : T_9_12_recovered_output_alpha_at_specified_same_root_v1) :
    T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1 := by
  intro Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
    k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites B uRet hu Q root_Q hKeep Λ hQ G hG hRec
  dsimp only
  obtain ⟨δ,ρ_in,ha,u,v,hDom,hNew,root_new,hPin,h_counit,h_counitInv,counitLeg,
    h_CanTo,h_CanFrom,canToLeg,h0_new,h0_Q,hC,hCI,hIso,hIsoI,hVal,hCT,hCF,hB,hBI,
    hG1,hG2,hCanVal,hSqG1,hSqG2,hSq1,hSq2⟩ :=
    hCoun Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
      B uRet hu root_Q hKeep Λ hQ G hG hRec
  refine ⟨δ,ρ_in,ha,u,v,hDom,hNew,root_new,hPin,h_counit,h_counitInv,counitLeg,
    h_CanTo,h_CanFrom,canToLeg,h0_new,h0_Q,hC,hCI,hIso,hIsoI,hVal,hCT,hCF,hB,hBI,
    hG1,hG2,hCanVal,hSqG1,hSqG2,hSq1,hSq2,?_⟩
  intro gA hgA hRecA
  let input := germInput Λ (β Λ Q root_Q hQ).gE δ ρ_in
  let generated := singleGenerationInput Λ input
  exact hAlpha Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
    generated (sameRootedSingleInput Λ input ha) u v (0 : GenerationParam 0) hDom
    gA hgA hRecA hNew root_new hPin


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1_v1
    (arg0 : T_9_10_retained_original_operator_root_input_v1_projective_v1)
    (arg1 : T_9_12_transport_same_root_straightening_fields_v1)
    (arg2 : T_9_12_same_root_beta_fiber_v1)
    (arg3 : T_j_6e_h4b_pick_and_counit_wiring_v1)
    (arg4 : T_9_12_recovered_output_alpha_at_specified_same_root_v1) :
    T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1 := by
  have aux0 : T_9_12_retained_beta_and_straightening_same_root_v1_projective_v1 := @ProjectiveStep0.S_9_12_retained_beta_and_straightening_same_root_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2)
  have aux1 : T_9_12_retained_counit_same_pick_beta_v1_projective_v1 := @ProjectiveStep1.S_9_12_retained_counit_same_pick_beta_v1_projective_v1_v1 (@arg3) (@aux0)
  exact @ProjectiveStep2.S_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1_v1 (@aux1) (@arg4)

end ProjectiveTwistorEinsteinGerms.Cards
end
