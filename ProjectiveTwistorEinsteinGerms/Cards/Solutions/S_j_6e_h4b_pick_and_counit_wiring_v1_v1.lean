module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4a_source_alpha_factorization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4b_pick_and_counit_wiring_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Small utilities (copied from the accepted H2 solution) -/

private theorem h4b_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem h4b_recovers_germ {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₂ =ᶠ[𝓝 (0 : Point)] g₁) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hEq, hRec.2] with x hx hR
  simpa [hx] using hR

private theorem h4b_pullback_id (g : MetricField) : ActualNonlinearMetricPullback.pullback id g = g := by
  have hJ : ∀ x : Point, ActualNonlinearMetricPullback.jacobian id x = 1 := fun x => by
    ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
  funext x; simp [ActualNonlinearMetricPullback.pullback, hJ x]

private theorem h4b_recovers_of_id_comp (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C₁ C₂ h) (hb : h.base = id)
    {g : MetricField} (hRec₂ : CalibratedAffineRecovers C₂ g) :
    CalibratedAffineRecovers C₁ g := by
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hRec₁, _⟩ := h57cal.1.2.1 Λ ι C₁ hC₁
  have hIso := (h57aff.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g hRec₁ hRec₂).1 h hh
  have hEq : g =ᶠ[𝓝 (0 : Point)] g₁ := by
    have hPb := hIso.2.2.2; rw [hb, h4b_pullback_id] at hPb; exact hPb
  exact h4b_recovers_germ hRec₁ hEq

private theorem h4b_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    {h₁ h₂ : CalibratedAffineHom ι κ}
    (hh₁ : IsCalibratedAffineComparison C₁ C₂ h₁) (hh₂ : IsCalibratedAffineComparison C₁ C₂ h₂)
    (hb : h₁.base =ᶠ[𝓝 (0 : MPt)] h₂.base) :
    CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ := by
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hg₁, _⟩ := h57cal.1.2.1 Λ ι C₁ hC₁
  obtain ⟨g₂, _, _, _, _, _, _, _, _, hg₂, _⟩ := h57cal.1.2.1 Λ κ C₂ hC₂
  exact (h57aff.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g₂ hg₁ hg₂).2.2 h₁ h₂ hh₁ hh₂ hb

private theorem h4b_p1p1_of_same {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    (a ≠ c → z.1 ≠ 0) ∧ (b ≠ d → z.2 ≠ 0) ∧ p1p1Coord (a, b) (c, d) z = w := by
  refine ⟨fun hne => by rcases h.1 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz,
          fun hne => by rcases h.2 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨he, h1⟩ | ⟨hne, _, h1⟩
    · simp [p1p1Coord, p1FactorCoord, he, h1]
    · simp [p1p1Coord, p1FactorCoord, hne, h1]
  · rcases h.2 with ⟨he, h2⟩ | ⟨hne, _, h2⟩
    · simp [p1p1Coord, p1FactorCoord, he, h2]
    · simp [p1p1Coord, p1FactorCoord, hne, h2]

private theorem h4b_skyCovering_of_orig {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0) :
    J6SkyCoveringRootAtlas O (fun _ : MPt => (0 : MPt)) root.atlas := by
  refine ⟨rfl, fun a ha W hWO hW => ⟨(root.standard a ha W hWO hW).1, (root.standard a ha W hWO hW).2.1⟩,
    fun a b q => ?_, root.reference⟩
  rcases root.cover a b q with ⟨c, w, hcX, hwV, hSame⟩
  have hP := h4b_p1p1_of_same hSame
  refine ⟨c, hcX, hP.1, hP.2.1, ?_⟩
  have hEq : (![(p1p1Coord (a, b) (O.modPatch (root.atlas.index c)) q).1,
      (p1p1Coord (a, b) (O.modPatch (root.atlas.index c)) q).2] : H3ModQ) = w := by
    funext k; fin_cases k <;> simp [hP.2.2]
  dsimp only; rwa [hEq]

private theorem h4b_locMod {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def h4b_orig_of_direct_quant {Λ : ℂ} {n : ℕ} {Q : IndependentOperatorTuple (Fin n)}
    (hQ : IsIndependentOperatorObjectV2 Λ Q)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom 0 i))
    (hIdx : ∀ i, A.index i = i ∧ A.X i = univ ∧ A.V i = {q | ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom 0 i})
    (hStd : ∀ i s, A.standard i s = id)
    (hFlat : ∀ s, A.flat s ((false, false), false) f1CalibratedConePt = Q.coneFrame 0) :
    H4OriginalRootAtEndpointV1 (α := Fin n) Q 0 := by
  have hLM := h4b_locMod hQ
  have hW0 : (0 : MPt) ∈ hLM.choose := mem_of_mem_nhds hLM.choose_spec.1
  have hMod0 := hLM.choose_spec.2.2.1 0 hW0
  have hRt := hLM.choose_spec.2.2.2.2.1
  have hBase := hLM.choose_spec.2.2.2.2.2.2.2.2.1
  have hBaseCoc := hLM.choose_spec.2.2.2.2.2.2.2.2.2.2.1
  refine
    { keep := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom 0 i
      atlas := A
      cover := fun l m z => by
        rcases hMod0.2.2.2.1 l m z with ⟨j, hl, hm, hIn⟩
        let w := p1p1Coord (l, m) (Q.modPatch j) z
        have hSame : P1P1Same l m z (Q.modPatch j).1 (Q.modPatch j).2 w := by
          refine ⟨?_, ?_⟩
          · by_cases h : l = (Q.modPatch j).1
            · left; exact ⟨h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
            · right; exact ⟨h, hl h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
          · by_cases h : m = (Q.modPatch j).2
            · left; exact ⟨h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
            · right; exact ⟨h, hm h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
        have hDom : (w, (1 : ℂ)) ∈ Q.modDom 0 j := (hMod0.2.1 j w 1).mpr ⟨one_ne_zero, hIn⟩
        refine ⟨j, ![w.1, w.2], by rw [(hIdx j).2.1]; trivial, by rw [(hIdx j).2.2]; exact hDom, ?_⟩
        simpa [(hIdx j).1] using hSame
      standard := fun a _ _ _ _ => ⟨fun _ hv => by simpa [hStd] using hv,
        fun _ _ _ _ _ _ => by simp [hStd], fun _ _ _ _ h => by simpa [hStd] using h⟩
      rootAnalytic := fun i j q hq => by
        have hAn := (hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0, q 1) hq.2.2.2.1 hq.2.2.2.2.1).1
        have hEmb : AnalyticAt ℂ (fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) q :=
          analyticAt_const.prod
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt q).prod
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt q))
        exact AnalyticAt.comp
          (g := fun xp : MPt × (ℂ × ℂ) => Q.rootTrans i j xp.1 (Q.modPatch i).1 (Q.modPatch i).2 xp.2)
          (f := fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) hAn hEmb
      canonical := fun i j q hq => by
        have hR := hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0, q 1) hq.2.2.2.1 hq.2.2.2.2.1
        exact ⟨hR.2.2.1, (hBase i j).2 0 hW0, hR.2.2.2⟩
      canonicalBase := fun i j k _ _ => hBaseCoc i j k 0 hW0
      reference := hFlat 0 }

/-- Composition of germ equalities through a map fixing the mark. -/
private theorem h4b_comp_ev {f₁ f₂ g₁ g₂ : MPt → MPt} (hf : f₁ =ᶠ[𝓝 (0 : MPt)] f₂)
    (hg : g₁ =ᶠ[𝓝 (0 : MPt)] g₂) (hc : ContinuousAt f₁ 0) (h0 : f₁ 0 = 0) :
    (fun x => g₁ (f₁ x)) =ᶠ[𝓝 (0 : MPt)] (fun x => g₂ (f₂ x)) := by
  have hT : Tendsto f₁ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    have h := hc.tendsto; rwa [h0] at h
  filter_upwards [hT.eventually hg, hf] with x h1 h2
  rw [h1, h2]

/-! ### Section 2: Main theorem -/

/-- S4 Helper H4b: Clause (4b) for any valid germ-invariant `Can` and valid `β`. -/
theorem S_j_6e_h4b_pick_and_counit_wiring_v1_v1
    (h24 : T_2_4_metric_level)
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh2a2 : T_j_6e_h2a2_fixed_mark_leg_v1)
    (hh2c : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1)
    (h4a : T_j_6e_h4a_source_alpha_factorization_v1) :
    T_j_6e_h4b_pick_and_counit_wiring_v1 := by
  intro Can β hCan hGerm hβ P pick _ _ hUnit hCnt
  refine ⟨?_, ?_⟩
  -- (4b.1): reduce to (4a.1) on out.tuple with its own root
  · intro k a ha u v p hp g_A hg_A hPA hMA out
    have hU := hUnit a ha
    have h8 := hU.2.2.2.2.2.2.2 u
    rcases h8 with ⟨_, _, _, _, _, _, _, _, hV⟩
    have hv := hV v
    rcases hv with ⟨_, _, _, _, _, _, _, _, hPp⟩
    have hpp := hPp p hp
    rcases hpp with ⟨_, _, _, _, _, _, _, _, _, hInd, _, _, _, _, _, _, _, _, _, _, _, _, _, hRoot, _, hRecs⟩
    let root_out : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0 :=
      h4b_orig_of_direct_quant hInd out.root hRoot.1 hRoot.2.1 hRoot.2.2.2
    have hBv := hβ (a.label p) out.tuple root_out hInd
    have hRB := hRecs _ hBv.1
    have hP' : germPlusRecord (a.label p) (β (a.label p) out.tuple root_out hInd).gE =
        germPlusRecord (a.label p) g_A := hRB.1.trans hPA.symm
    have hM' : germMinusRecord (a.label p) (β (a.label p) out.tuple root_out hInd).gE =
        germMinusRecord (a.label p) g_A := hRB.2.1.trans hMA.symm
    have hA := h4a Can β hCan hGerm hβ (a.label p) out.tuple root_out hInd g_A hg_A hP' hM'
    rcases hA with ⟨η, hCE, hCEi, hAl, hAli, canEtaLeg, alphaLeg, h0r, h0g, hηV, hSrc, _, _, _, _, _, _, _,
      hAlEq, hAlC, hAlB, _, _, _, _, _, hCanEtaLeg, hAlphaLeg, hComp⟩
    exact ⟨hInd, root_out, ⟨rfl, rfl⟩, hP', hM', η, hCE, hCEi, hAl, hAli, canEtaLeg, alphaLeg,
      h0r, h0g, hηV, hAlEq, hAlC, hAlB, hCanEtaLeg, hAlphaLeg, hComp, hSrc⟩
  -- (4b.2): the Theorem 9.10 counit wired into β(out.tuple) and β(Q)
  · intro Λ ι α _ Q root_Q hQ R_old hStr B_Q M_Q
    have hBQ : IsValidJ6eObjectBetaEntry Λ Q root_Q Can B_Q := hβ Λ Q root_Q hQ
    have hSkyQ := h4b_skyCovering_of_orig root_Q
    have hAng : SameSourceOldAngularCover R_old := hSkyQ.2.2.1
    have hCA := hCnt Λ ι α Q (fun _ => (0 : MPt)) R_old hQ rfl hStr hAng root_Q.reference
    rcases hCA with ⟨_, _, g, δ, ρ, hRecg, hg, _, ha, _, _, _, _, _, _, _, _, hAn⟩
    let C_Q := opToCalibratedAffine Q
    have hCQ : IsCalibratedAffineObject Λ C_Q := h4b_cal hQ
    have hRecBQ : CalibratedAffineRecovers C_Q B_Q.gE := hBQ.1
    -- equal records of the counit germ g and of B_Q.gE (same recovered germ of Q)
    have hIdV := (h57aff.2.2.1 Λ ι ι C_Q C_Q hCQ hCQ g B_Q.gE hRecg hRecBQ).1
      (idCalibratedAffineHom C_Q) (h57aff.2.1.1 Λ ι C_Q hCQ)
    have hRecEq := (h24 Λ).2.2.2 g B_Q.gE hg B_Q.hgE ⟨id, hIdV⟩
    have hEqIn : germInput Λ g δ ρ = germInput Λ B_Q.gE δ ρ := by
      unfold germInput; rw [hRecEq.1, hRecEq.2]
    -- move the counit's input to the input of B_Q.gE (a variable substitution)
    generalize hX : germInput Λ g δ ρ = X at ha hAn
    have hXY : X = germInput Λ B_Q.gE δ ρ := hX.symm.trans hEqIn
    subst hXY
    have h12 : (1 : ℝ) < 2 := by norm_num
    have h23 : (2 : ℝ) < 3 := by norm_num
    have h34 : (3 : ℝ) < 4 := by norm_num
    have hAn1 := (hAn 2 3 4 h12 h23 h34).2
    rcases hAn1 with ⟨W, hW, hA⟩
    rcases hA with ⟨_, _, _, _, _, _, _, _, _, _, _, v, hCv⟩
    rcases hCv with ⟨hp, _, _, hNew, hIdx, hStd, _, hFl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, hC, _⟩
    let out := pick.operator (singleGenerationInput Λ (germInput Λ B_Q.gE δ ρ))
      (sameRootedSingleInput Λ (germInput Λ B_Q.gE δ ρ) ha)
      (SameSourceAnalyticRequest.mk 2 3 4 h12 h23 h34 W hW) v 0 hp
    have hNew' : IsIndependentOperatorObjectV2 Λ out.tuple := hNew
    let root_new : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0 :=
      h4b_orig_of_direct_quant hNew' out.root hIdx hStd hFl
    let C_out := opToCalibratedAffine out.tuple
    have hCout : IsCalibratedAffineObject Λ C_out := h4b_cal hNew'
    have hC' : IsCalibratedAffineComparison C_out C_Q h := hC
    -- β-entries of out.tuple and of Q
    have hBN : IsValidJ6eObjectBetaEntry Λ out.tuple root_new Can (β Λ out.tuple root_new hNew') :=
      hβ Λ out.tuple root_new hNew'
    let B_new := β Λ out.tuple root_new hNew'
    let M_new := Can Λ B_new.gE B_new.hgE
    have hMN : IsValidJ6eCanonicalModelData Λ B_new.gE M_new := hCan Λ B_new.gE B_new.hgE
    have hMQ : IsValidJ6eCanonicalModelData Λ B_Q.gE M_Q := hCan Λ B_Q.gE B_Q.hgE
    have hQN : IsIndependentOperatorObjectV2 Λ M_new.Q_can := hMN.2.2.1.2.2.2.2.2.2.1
    have hQQ : IsIndependentOperatorObjectV2 Λ M_Q.Q_can := hMQ.2.2.1.2.2.2.2.2.2.1
    let C_MN := opToCalibratedAffine M_new.Q_can
    let C_MQ := opToCalibratedAffine M_Q.Q_can
    have hCMN : IsCalibratedAffineObject Λ C_MN := h4b_cal hQN
    have hCMQ : IsCalibratedAffineObject Λ C_MQ := h4b_cal hQQ
    have hRecN : CalibratedAffineRecovers C_out B_new.gE := hBN.1
    have hRecMN : CalibratedAffineRecovers C_MN B_new.gE := hMN.2.2.2.2.1
    have hRecMQ : CalibratedAffineRecovers C_MQ B_Q.gE := hMQ.2.2.2.2.1
    have hBnC : IsCalibratedAffineComparison C_out C_MN B_new.data.h_beta :=
      hBN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBnB : B_new.data.h_beta.base = id := hBN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBnInvC : IsCalibratedAffineComparison C_MN C_out B_new.data.h_betaInv :=
      hBN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBqC : IsCalibratedAffineComparison C_Q C_MQ B_Q.data.h_beta := hBQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBqB : B_Q.data.h_beta.base = id := hBQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBqInvC : IsCalibratedAffineComparison C_MQ C_Q B_Q.data.h_betaInv := hBQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hExN := hBN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hExN with ⟨h0N, _, hBnLeg, _⟩
    have hExQ := hBQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hExQ with ⟨h0Q, _, hBqLeg, _⟩
    -- the counit h and an inverse, fixed-mark isometries between B_new.gE and B_Q.gE
    have hI0 := h57aff.2.1.2.2 Λ (Fin out.n) ι C_out C_Q hCout hCQ h hC'
    rcases hI0 with ⟨h21, h21C, crt1, crt2, _⟩
    have hIsoH : IsFixedMarkIsometryVia h.base B_new.gE B_Q.gE :=
      (h57aff.2.2.1 Λ (Fin out.n) ι C_out C_Q hCout hCQ B_new.gE B_Q.gE hRecN hRecBQ).1 h hC'
    have hIsoI : IsFixedMarkIsometryVia h21.base B_Q.gE B_new.gE :=
      (h57aff.2.2.1 Λ ι (Fin out.n) C_Q C_out hCQ hCout B_Q.gE B_new.gE hRecBQ hRecN).1 h21 h21C
    have hL := hh2a2.1 Λ out.tuple Q h h21 root_new root_Q hNew' hQ hC' h21C crt1 crt2
    rcases hL with ⟨counitLeg, hCntLeg, _, _⟩
    -- Can-level lifts of the counit and of its inverse
    have hTo0 := (h57aff.2.2.1 Λ (Fin M_new.n_can) (Fin M_Q.n_can) C_MN C_MQ hCMN hCMQ
      B_new.gE B_Q.gE hRecMN hRecMQ).2.1 h.base hIsoH
    rcases hTo0 with ⟨hTo, hToC, hToB⟩
    have hFr0 := (h57aff.2.2.1 Λ (Fin M_Q.n_can) (Fin M_new.n_can) C_MQ C_MN hCMQ hCMN
      B_Q.gE B_new.gE hRecMQ hRecMN).2.1 h21.base hIsoI
    rcases hFr0 with ⟨hFr, hFrC, hFrB⟩
    have trt1 : (hFr.base ∘ hTo.base) =ᶠ[𝓝 (0 : MPt)] id :=
      (h4b_comp_ev hToB hFrB hToC.1.continuousAt hToC.2.1).trans crt1
    have trt2 : (hTo.base ∘ hFr.base) =ᶠ[𝓝 (0 : MPt)] id :=
      (h4b_comp_ev hFrB hToB hFrC.1.continuousAt hFrC.2.1).trans crt2
    have gRT1 : CalibratedAffineComparisonGermEq C_MN C_MN (h4CompAffHom C_MQ hTo hFr)
        (idCalibratedAffineHom C_MN) :=
      h4b_germ_eq_of_base h57aff h57cal hCMN hCMN
        (hAffComp Λ (Fin M_new.n_can) (Fin M_Q.n_can) (Fin M_new.n_can) C_MN C_MQ C_MN hTo hFr
          hCMN hCMQ hCMN hToC hFrC)
        (h57aff.2.1.1 Λ (Fin M_new.n_can) C_MN hCMN) trt1
    have gRT2 : CalibratedAffineComparisonGermEq C_MQ C_MQ (h4CompAffHom C_MN hFr hTo)
        (idCalibratedAffineHom C_MQ) :=
      h4b_germ_eq_of_base h57aff h57cal hCMQ hCMQ
        (hAffComp Λ (Fin M_Q.n_can) (Fin M_new.n_can) (Fin M_Q.n_can) C_MQ C_MN C_MQ hFr hTo
          hCMQ hCMN hCMQ hFrC hToC)
        (h57aff.2.1.1 Λ (Fin M_Q.n_can) C_MQ hCMQ) trt2
    have hL2 := hh2a2.1 Λ M_new.Q_can M_Q.Q_can hTo hFr (M_new.oldQ_can 0 h0N) (M_Q.oldQ_can 0 h0Q)
      hQN hQQ hToC hFrC trt1 trt2
    rcases hL2 with ⟨canToLeg, hCanToLeg, _, _⟩
    -- commutation with the SAME β-entries (literal base = id of both β's)
    have hb1 : (fun x => B_Q.data.h_beta.base (h.base x)) =ᶠ[𝓝 (0 : MPt)]
        (fun x => hTo.base (B_new.data.h_beta.base x)) := by
      filter_upwards [hToB] with x hx
      rw [hBqB, hBnB]; exact hx.symm
    have hb2 : (fun x => B_new.data.h_beta.base (h21.base x)) =ᶠ[𝓝 (0 : MPt)]
        (fun x => hFr.base (B_Q.data.h_beta.base x)) := by
      filter_upwards [hFrB] with x hx
      rw [hBnB, hBqB]; exact hx.symm
    have gE1 : CalibratedAffineComparisonGermEq C_out C_MQ (h4CompAffHom C_Q h B_Q.data.h_beta)
        (h4CompAffHom C_MN B_new.data.h_beta hTo) :=
      h4b_germ_eq_of_base h57aff h57cal hCout hCMQ
        (hAffComp Λ (Fin out.n) ι (Fin M_Q.n_can) C_out C_Q C_MQ h B_Q.data.h_beta
          hCout hCQ hCMQ hC' hBqC)
        (hAffComp Λ (Fin out.n) (Fin M_new.n_can) (Fin M_Q.n_can) C_out C_MN C_MQ
          B_new.data.h_beta hTo hCout hCMN hCMQ hBnC hToC) hb1
    have gE2 : CalibratedAffineComparisonGermEq C_Q C_MN (h4CompAffHom C_out h21 B_new.data.h_beta)
        (h4CompAffHom C_MQ B_Q.data.h_beta hFr) :=
      h4b_germ_eq_of_base h57aff h57cal hCQ hCMN
        (hAffComp Λ ι (Fin out.n) (Fin M_new.n_can) C_Q C_out C_MN h21 B_new.data.h_beta
          hCQ hCout hCMN h21C hBnC)
        (hAffComp Λ ι (Fin M_Q.n_can) (Fin M_new.n_can) C_Q C_MQ C_MN B_Q.data.h_beta hFr
          hCQ hCMQ hCMN hBqC hFrC) hb2
    have sq1 := hh2c.2 Λ out.tuple Q M_new.Q_can M_Q.Q_can h h21 hTo hFr
      B_new.data.h_beta B_new.data.h_betaInv B_Q.data.h_beta B_Q.data.h_betaInv
      root_new root_Q (M_new.oldQ_can 0 h0N) (M_Q.oldQ_can 0 h0Q)
      counitLeg canToLeg B_new.data.betaLeg B_Q.data.betaLeg hNew' hQ hQN hQQ
      hC' h21C hToC hFrC hBnC hBnInvC hBqC hBqInvC hb1 hCntLeg hCanToLeg hBnLeg hBqLeg
    have sq2 := hh2c.2 Λ Q out.tuple M_Q.Q_can M_new.Q_can h21 h hFr hTo
      B_Q.data.h_beta B_Q.data.h_betaInv B_new.data.h_beta B_new.data.h_betaInv
      root_Q root_new (M_Q.oldQ_can 0 h0Q) (M_new.oldQ_can 0 h0N)
      counitLeg.symm canToLeg.symm B_Q.data.betaLeg B_new.data.betaLeg hQ hNew' hQQ hQN
      h21C hC' hFrC hToC hBqC hBqInvC hBnC hBnInvC hb2
      (hh2a2.2 Λ out.tuple Q h h21 root_new root_Q counitLeg hCntLeg)
      (hh2a2.2 Λ M_new.Q_can M_Q.Q_can hTo hFr (M_new.oldQ_can 0 h0N) (M_Q.oldQ_can 0 h0Q)
        canToLeg hCanToLeg) hBqLeg hBnLeg
    exact ⟨δ, ρ, ha, SameSourceAnalyticRequest.mk 2 3 4 h12 h23 h34 W hW, v, hp, hNew', root_new,
      ⟨rfl, rfl⟩, h, h21, counitLeg, hTo, hFr, canToLeg, h0N, h0Q, hC', h21C, hIsoH, hIsoI,
      hCntLeg, hToC, hFrC, hToB, hFrB, gRT1, gRT2, hCanToLeg, gE1, gE2, sq1, sq2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
