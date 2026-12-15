module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4a_source_alpha_factorization_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Small utilities (copied from the accepted H2 solution) -/

private theorem h4a_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem h4a_recovers_germ {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₂ =ᶠ[𝓝 (0 : Point)] g₁) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hEq, hRec.2] with x hx hR
  simpa [hx] using hR

private theorem h4a_pullback_id (g : MetricField) : ActualNonlinearMetricPullback.pullback id g = g := by
  have hJ : ∀ x : Point, ActualNonlinearMetricPullback.jacobian id x = 1 := fun x => by
    ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
  funext x; simp [ActualNonlinearMetricPullback.pullback, hJ x]

private theorem h4a_recovers_of_id_comp (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C₁ C₂ h) (hb : h.base = id)
    {g : MetricField} (hRec₂ : CalibratedAffineRecovers C₂ g) :
    CalibratedAffineRecovers C₁ g := by
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hRec₁, _⟩ := h57cal.1.2.1 Λ ι C₁ hC₁
  have hIso := (h57aff.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g hRec₁ hRec₂).1 h hh
  have hEq : g =ᶠ[𝓝 (0 : Point)] g₁ := by
    have hPb := hIso.2.2.2; rw [hb, h4a_pullback_id] at hPb; exact hPb
  exact h4a_recovers_germ hRec₁ hEq

private theorem h4a_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1)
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

private theorem h4a_p1p1_of_same {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    (a ≠ c → z.1 ≠ 0) ∧ (b ≠ d → z.2 ≠ 0) ∧ p1p1Coord (a, b) (c, d) z = w := by
  refine ⟨fun hne => by rcases h.1 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz,
          fun hne => by rcases h.2 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨he, h1⟩ | ⟨hne, _, h1⟩
    · simp [p1p1Coord, p1FactorCoord, he, h1]
    · simp [p1p1Coord, p1FactorCoord, hne, h1]
  · rcases h.2 with ⟨he, h2⟩ | ⟨hne, _, h2⟩
    · simp [p1p1Coord, p1FactorCoord, he, h2]
    · simp [p1p1Coord, p1FactorCoord, hne, h2]

private theorem h4a_skyCovering_of_orig {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0) :
    J6SkyCoveringRootAtlas O (fun _ : MPt => (0 : MPt)) root.atlas := by
  refine ⟨rfl, fun a ha W hWO hW => ⟨(root.standard a ha W hWO hW).1, (root.standard a ha W hWO hW).2.1⟩,
    fun a b q => ?_, root.reference⟩
  rcases root.cover a b q with ⟨c, w, hcX, hwV, hSame⟩
  have hP := h4a_p1p1_of_same hSame
  refine ⟨c, hcX, hP.1, hP.2.1, ?_⟩
  have hEq : (![(p1p1Coord (a, b) (O.modPatch (root.atlas.index c)) q).1,
      (p1p1Coord (a, b) (O.modPatch (root.atlas.index c)) q).2] : H3ModQ) = w := by
    funext k; fin_cases k <;> simp [hP.2.2]
  dsimp only; rwa [hEq]

/-- Reflexivity of the class relation on actual original inputs (null coboundary). -/
private theorem h4a_input_refl (a : OriginalInputRep) (ha : IsOriginalInput a) :
    OriginalInputEquiv a a := by
  have hc : ∀ (m : ℤ) (b : CechClassRep), IsCechClassRep b → CechClassRepEquiv m b b := by
    intro m b hb
    refine ⟨b.1, b.2.1, hb.1, hb.2.1, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ => (0 : ℂ), fun _ => (0 : ℂ), differentiableOn_const 0, differentiableOn_const 0,
      fun p _ => ?_⟩
    simp [cechDiff]
  exact ⟨hc 2 a.1 ha.1, hc (-6) a.2 ha.2⟩

/-! ### Section 2: The source-side comparison package from the `β`-side simultaneous comparison -/

/-- `J6SourceSideAlphaComparison` for the read germ `g_read` of a simultaneous `β`-comparison and any
marked germ `g_A` with the same records, given one fixed-mark isometry `η`. -/
private theorem h4a_source_alpha (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    {Λ : ℂ} {ι α : Type} [Fintype α] {O_A : IndependentOperatorTuple ι}
    {rs : MPt → ι → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) (fun _ : MPt => (0 : MPt)) rs}
    {g_read g_A : MetricField} {η : MPt → MPt}
    (hO_A : IsIndependentOperatorObjectV2 Λ O_A) (hg_A : IsMarkedEinsteinGerm Λ g_A)
    (hSkyCs : J6SkyCoveringRootAtlas O_A (fun _ : MPt => (0 : MPt)) Cs)
    (hP : germPlusRecord Λ g_read = germPlusRecord Λ g_A)
    (hM : germMinusRecord Λ g_read = germMinusRecord Λ g_A)
    (hη : IsFixedMarkIsometryVia η g_read g_A)
    (hSim : J6SimultaneousBetaComparison Λ O_A (fun _ : MPt => (0 : MPt)) Cs g_read) :
    J6SourceSideAlphaComparison Λ O_A (fun _ : MPt => (0 : MPt)) Cs g_read g_A := by
  have hOut := hSim.1
  have hSim2 := hSim.2
  rcases hSim2 with ⟨κR, finR, nFO, nR, SR, CR, QFO, QR, _, _, _, _, toR, fromR, _, _, hb, hbInv,
    hJR, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hbC, hbB, hbInvC, hbInvB, _, hbRT1, hbRT2, AFO, AR, _, hSkyR, _, _, hCntB⟩
  have hJB0 := hj6a.2.2.2.2.1 Λ g_A hg_A
  rcases hJB0 with ⟨κB, finB, nB, SB, CB, QB, toB, fromB, hJB, AB, hSkyB⟩
  let C_A := opToCalibratedAffine O_A
  let C_QR := opToCalibratedAffine QR
  let C_QB := opToCalibratedAffine QB
  have hCA : IsCalibratedAffineObject Λ C_A := h4a_cal hO_A
  have hQR : IsIndependentOperatorObjectV2 Λ QR := hJR.2.2.2.2.2.2.1
  have hQB : IsIndependentOperatorObjectV2 Λ QB := hJB.2.2.2.2.2.2.1
  have hCQR : IsCalibratedAffineObject Λ C_QR := h4a_cal hQR
  have hCQB : IsCalibratedAffineObject Λ C_QB := h4a_cal hQB
  have hRecR : CalibratedAffineRecovers C_QR g_read :=
    h4a_recovers_of_id_comp h57aff h57cal hCQR hJR.2.2.2.1 hJR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hJR.2.2.2.2.2.2.2.2.2.2.2.2.1 hJR.2.2.2.2.1
  have hRecB : CalibratedAffineRecovers C_QB g_A :=
    h4a_recovers_of_id_comp h57aff h57cal hCQB hJB.2.2.2.1 hJB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hJB.2.2.2.2.2.2.2.2.2.2.2.2.1 hJB.2.2.2.2.1
  have hFF := h57aff.2.2.1 Λ (Fin nR) (Fin nB) C_QR C_QB hCQR hCQB g_read g_A hRecR hRecB
  have hCE0 := hFF.2.1 η hη
  rcases hCE0 with ⟨hCE, hCEC, hCEb⟩
  have hCEi0 := h57aff.2.1.2.2 Λ (Fin nR) (Fin nB) C_QR C_QB hCQR hCQB hCE hCEC
  rcases hCEi0 with ⟨hCEi, hCEiC, hCErt1, hCErt2, _⟩
  let hAl := h4CompAffHom C_QR hb hCE
  have hAlC : IsCalibratedAffineComparison C_A C_QB hAl :=
    hAffComp Λ ι (Fin nR) (Fin nB) C_A C_QR C_QB hb hCE hCA hCQR hCQB hbC hCEC
  have hAlB : hAl.base =ᶠ[𝓝 (0 : MPt)] η := by
    filter_upwards [hbB, hCEb] with x h1 h2
    change hCE.base (hb.base x) = η x
    rw [h1]; exact h2
  have hAli0 := h57aff.2.1.2.2 Λ ι (Fin nB) C_A C_QB hCA hCQB hAl hAlC
  rcases hAli0 with ⟨hAli, hAliC, hAlrt1, hAlrt2, _⟩
  have hIdD : HasFDerivAt (id : Point → Point) (ContinuousLinearMap.id ℂ Point) 0 := hasFDerivAt_id 0
  refine ⟨hOut, hP, hM, η, hη, κR, finR, nR, SR, CR, QR, toR, fromR, κB, finB, nB, SB, CB, QB,
    toB, fromB, hb, hbInv, hCE, hCEi, hAl, hAli, hJR, hJB, hbC, hbB, hbInvC, hbInvB, hbRT1, hbRT2,
    hCEC, hCEb, hCEiC, hCErt1, hCErt2, ?_, ?_, hAlC, hAlB, hAliC, hAlrt1, hAlrt2,
    (h57aff.2.2.2 Λ ι (Fin nB) C_A C_QB hCA hCQB).1 hAl hAlC, ?_, ?_,
    AR, AB, hSkyR, hSkyB, hCntB, ?_, ?_⟩
  · exact h4a_germ_eq_of_base h57aff h57cal hCQR hCQR
      (hAffComp Λ (Fin nR) (Fin nB) (Fin nR) C_QR C_QB C_QR hCE hCEi hCQR hCQB hCQR hCEC hCEiC)
      (h57aff.2.1.1 Λ (Fin nR) C_QR hCQR) hCErt1
  · exact h4a_germ_eq_of_base h57aff h57cal hCQB hCQB
      (hAffComp Λ (Fin nB) (Fin nR) (Fin nB) C_QB C_QR C_QB hCEi hCE hCQB hCQR hCQB hCEiC hCEC)
      (h57aff.2.1.1 Λ (Fin nB) C_QB hCQB) hCErt2
  · exact h4a_germ_eq_of_base h57aff h57cal hCA hCA
      (hAffComp Λ ι (Fin nB) ι C_A C_QB C_A hAl hAli hCA hCQB hCA hAlC hAliC)
      (h57aff.2.1.1 Λ ι C_A hCA) hAlrt1
  · exact h4a_germ_eq_of_base h57aff h57cal hCQB hCQB
      (hAffComp Λ (Fin nB) ι (Fin nB) C_QB C_A C_QB hAli hAl hCQB hCA hCQB hAliC hAlC)
      (h57aff.2.1.1 Λ (Fin nB) C_QB hCQB) hAlrt2
  · exact hCounit Λ (Fin nR) (Fin nB) (Fin nR) (Fin nB) QR QB 1 (fun _ => 1) id id hCE hCEi hQR hQB
      zero_lt_one rfl rfl rfl hIdD hCEC hCEiC hCErt1 hCErt2
      (fun _ => 0) (fun _ => 0) AR AB rfl rfl hSkyR.2.1 hSkyB.2.1 hSkyR.2.2.1 hSkyB.2.2.1
      hSkyR.2.2.2 hSkyB.2.2.2
  · exact hCounit Λ ι (Fin nB) α (Fin nB) O_A QB 1 (fun _ => 1) id id hAl hAli hO_A hQB
      zero_lt_one rfl rfl rfl hIdD hAlC hAliC hAlrt1 hAlrt2
      (fun _ => 0) (fun _ => 0) Cs AB rfl rfl hSkyCs.2.1 hSkyB.2.1 hSkyCs.2.2.1 hSkyB.2.2.1
      hSkyCs.2.2.2 hSkyB.2.2.2

/-! ### Section 3: Main theorem -/

/-- S4 Helper H4a: Clause (4a.1) for any valid germ-invariant `Can` and valid `β`. -/
theorem S_j_6e_h4a_source_alpha_factorization_v1_v1
    (h24 : T_2_4_metric_level)
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh2a2 : T_j_6e_h2a2_fixed_mark_leg_v1)
    (hh2c : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1) :
    T_j_6e_h4a_source_alpha_factorization_v1 := by
  intro Can β hCan _ hβ Λ ι α _ O_A root_A hO_A g_A hg_A B_A M_read M_gA C_A C_Qread C_QgA hP hM
  have hBv : IsValidJ6eObjectBetaEntry Λ O_A root_A Can B_A := hβ Λ O_A root_A hO_A
  have hMr : IsValidJ6eCanonicalModelData Λ B_A.gE M_read := hCan Λ B_A.gE B_A.hgE
  have hMg : IsValidJ6eCanonicalModelData Λ g_A M_gA := hCan Λ g_A hg_A
  have hQr : IsIndependentOperatorObjectV2 Λ M_read.Q_can := hMr.2.2.1.2.2.2.2.2.2.1
  have hQg : IsIndependentOperatorObjectV2 Λ M_gA.Q_can := hMg.2.2.1.2.2.2.2.2.2.1
  have hCA : IsCalibratedAffineObject Λ C_A := h4a_cal hO_A
  have hCQr : IsCalibratedAffineObject Λ C_Qread := h4a_cal hQr
  have hCQg : IsCalibratedAffineObject Λ C_QgA := h4a_cal hQg
  have hRecR : CalibratedAffineRecovers C_Qread B_A.gE := hMr.2.2.2.2.1
  have hRecG : CalibratedAffineRecovers C_QgA g_A := hMg.2.2.2.2.1
  have h0g : (0 : MPt) ∈ M_gA.W_can := hMg.2.2.2.2.2.2.2.1
  -- The fixed-mark isometry η_A from equal free records (Theorem 2.4)
  have hIn0 := ((h24 Λ).2.1 B_A.gE B_A.hgE).2.2
  rcases hIn0 with ⟨δ, ρ, hIn⟩
  have hEqIn : germInput Λ B_A.gE δ ρ = germInput Λ g_A δ ρ := by
    unfold germInput; rw [hP, hM]
  have hIn' : IsOriginalInput (germInput Λ g_A δ ρ) := by rw [← hEqIn]; exact hIn
  have hEquiv : OriginalInputEquiv (germInput Λ B_A.gE δ ρ) (germInput Λ g_A δ ρ) := by
    rw [← hEqIn]; exact h4a_input_refl _ hIn
  have hIso := (h24 Λ).2.2.1 B_A.gE g_A B_A.hgE hg_A δ ρ δ ρ hIn hIn' hEquiv
  rcases hIso with ⟨η, hη⟩
  have hηV : IsFixedMarkIsometryVia η B_A.gE g_A := hη
  -- β-side data of the SAME entry B_A
  have hBetaC : IsCalibratedAffineComparison C_A C_Qread B_A.data.h_beta :=
    hBv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBetaB : B_A.data.h_beta.base = id :=
    hBv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBetaInvC : IsCalibratedAffineComparison C_Qread C_A B_A.data.h_betaInv :=
    hBv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEx0 := hBv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hEx0 with ⟨h0r, _, hBetaLeg, _⟩
  have hSim : J6SimultaneousBetaComparison Λ O_A (fun _ : MPt => (0 : MPt)) root_A.atlas B_A.gE :=
    hBv.2.2.2.1
  have hSrc : J6SourceSideAlphaComparison Λ O_A (fun _ : MPt => (0 : MPt)) root_A.atlas B_A.gE g_A :=
    h4a_source_alpha h57aff h57cal hAffComp hCounit hj6a hO_A hg_A (h4a_skyCovering_of_orig root_A)
      hP hM hηV hSim
  -- Can(η_A) : M_read.Q_can → M_gA.Q_can over η_A, and its inverse
  have hFF := h57aff.2.2.1 Λ (Fin M_read.n_can) (Fin M_gA.n_can) C_Qread C_QgA hCQr hCQg
    B_A.gE g_A hRecR hRecG
  have hCE0 := hFF.2.1 η hηV
  rcases hCE0 with ⟨hCE, hCEC, hCEb⟩
  have hCEi0 := h57aff.2.1.2.2 Λ (Fin M_read.n_can) (Fin M_gA.n_can) C_Qread C_QgA hCQr hCQg hCE hCEC
  rcases hCEi0 with ⟨hCEi, hCEiC, rt1, rt2, _⟩
  -- α_A := Can(η_A) ∘ β_{O_A} (literal h4CompAffHom) and its inverse
  let hAl := h4CompAffHom C_Qread B_A.data.h_beta hCE
  have hAlC : IsCalibratedAffineComparison C_A C_QgA hAl :=
    hAffComp Λ ι (Fin M_read.n_can) (Fin M_gA.n_can) C_A C_Qread C_QgA B_A.data.h_beta hCE
      hCA hCQr hCQg hBetaC hCEC
  have hAlB : hAl.base =ᶠ[𝓝 (0 : MPt)] η := by
    filter_upwards [hCEb] with x hx
    change hCE.base (B_A.data.h_beta.base x) = η x
    rw [hBetaB]; exact hx
  have hAli0 := h57aff.2.1.2.2 Λ ι (Fin M_gA.n_can) C_A C_QgA hCA hCQg hAl hAlC
  rcases hAli0 with ⟨hAli, hAliC, art1, art2, _⟩
  have gRT1 : CalibratedAffineComparisonGermEq C_Qread C_Qread
      (h4CompAffHom C_QgA hCE hCEi) (idCalibratedAffineHom C_Qread) :=
    h4a_germ_eq_of_base h57aff h57cal hCQr hCQr
      (hAffComp Λ (Fin M_read.n_can) (Fin M_gA.n_can) (Fin M_read.n_can) C_Qread C_QgA C_Qread
        hCE hCEi hCQr hCQg hCQr hCEC hCEiC)
      (h57aff.2.1.1 Λ (Fin M_read.n_can) C_Qread hCQr) rt1
  have gRT2 : CalibratedAffineComparisonGermEq C_QgA C_QgA
      (h4CompAffHom C_Qread hCEi hCE) (idCalibratedAffineHom C_QgA) :=
    h4a_germ_eq_of_base h57aff h57cal hCQg hCQg
      (hAffComp Λ (Fin M_gA.n_can) (Fin M_read.n_can) (Fin M_gA.n_can) C_QgA C_Qread C_QgA
        hCEi hCE hCQg hCQr hCQg hCEiC hCEC)
      (h57aff.2.1.1 Λ (Fin M_gA.n_can) C_QgA hCQg) rt2
  have agRT1 : CalibratedAffineComparisonGermEq C_A C_A
      (h4CompAffHom C_QgA hAl hAli) (idCalibratedAffineHom C_A) :=
    h4a_germ_eq_of_base h57aff h57cal hCA hCA
      (hAffComp Λ ι (Fin M_gA.n_can) ι C_A C_QgA C_A hAl hAli hCA hCQg hCA hAlC hAliC)
      (h57aff.2.1.1 Λ ι C_A hCA) art1
  have agRT2 : CalibratedAffineComparisonGermEq C_QgA C_QgA
      (h4CompAffHom C_A hAli hAl) (idCalibratedAffineHom C_QgA) :=
    h4a_germ_eq_of_base h57aff h57cal hCQg hCQg
      (hAffComp Λ (Fin M_gA.n_can) ι (Fin M_gA.n_can) C_QgA C_A C_QgA hAli hAl hCQg hCA hCQg hAliC hAlC)
      (h57aff.2.1.1 Λ (Fin M_gA.n_can) C_QgA hCQg) art2
  -- Unpacked fixed-mark legs for Can(η_A) and α_A, and the S2 composition β ; Can(η) ≃ α
  have hL1 := hh2a2.1 Λ M_read.Q_can M_gA.Q_can hCE hCEi (M_read.oldQ_can 0 h0r)
    (M_gA.oldQ_can 0 h0g) hQr hQg hCEC hCEiC rt1 rt2
  rcases hL1 with ⟨canEtaLeg, hCanEtaLeg, _, _⟩
  have hL2 := hh2a2.1 Λ O_A M_gA.Q_can hAl hAli root_A (M_gA.oldQ_can 0 h0g) hO_A hQg
    hAlC hAliC art1 art2
  rcases hL2 with ⟨alphaLeg, hAlphaLeg, _, _⟩
  have hComp : J6eFixedMarkLegComp Λ O_A M_read.Q_can M_gA.Q_can root_A (M_gA.oldQ_can 0 h0g)
      B_A.data.betaLeg canEtaLeg alphaLeg :=
    hh2c.1 Λ O_A M_read.Q_can M_gA.Q_can B_A.data.h_beta B_A.data.h_betaInv hCE hCEi hAl hAli
      root_A (M_read.oldQ_can 0 h0r) (M_gA.oldQ_can 0 h0g) B_A.data.betaLeg canEtaLeg alphaLeg
      hO_A hQr hQg hBetaC hBetaInvC hCEC hCEiC hAlC hAliC
      (Eventually.of_forall fun _ => rfl) hBetaLeg hCanEtaLeg hAlphaLeg
  exact ⟨η, hCE, hCEi, hAl, hAli, canEtaLeg, alphaLeg, h0r, h0g, hηV, hSrc,
    hCEC, hCEb, hCEiC, rt1, rt2, gRT1, gRT2, rfl, hAlC, hAlB, hAliC, art1, art2, agRT1, agRT2,
    hCanEtaLeg, hAlphaLeg, hComp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
