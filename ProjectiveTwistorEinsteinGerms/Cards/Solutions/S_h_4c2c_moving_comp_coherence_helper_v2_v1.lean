module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_coherence_helper_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_groupoid_inv_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_and_central_spin_v1

/-!
# Proof of S2 Helper H4 v2 (`T_h_4c2c_moving_comp_coherence_helper_v2`)
Slim 4-seed assembly of Clauses (4a)–(4d) from `h1b`, `rooted_faithfulness`,
`common_refinement_and_arrow_lift`, and `rooted_composition_and_central_spin`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Operator & Uniqueness Helpers -/

private lemma h4_opCal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4_loc0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    h4HasLocalSkyModuleDataV1 O 0 := by
  have hC := h4_opCal hO
  obtain ⟨Wph, hWph_mem, hWph_o, hWph⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨Wmod, hWmod_mem, hWmod_o, hWmod⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Wsky0, hWsky_mem, hWsky_hol⟩ := hC.1.2.2.1
  obtain ⟨Wsky1, hWsky1_sub, hWsky1_o, h0_sky1⟩ := mem_nhds_iff.mp hWsky_mem
  obtain ⟨Wsky2, hWsky2_sub, hWsky2_o, h0_sky2⟩ := mem_nhds_iff.mp hC.1.2.2.2
  let W := Wph ∩ Wmod ∩ Wsky1 ∩ Wsky2
  have hWo : IsOpen W := ((hWph_o.inter hWmod_o).inter hWsky1_o).inter hWsky2_o
  have h0W : (0 : MPt) ∈ W :=
    ⟨⟨⟨mem_of_mem_nhds hWph_mem, mem_of_mem_nhds hWmod_mem⟩, h0_sky1⟩, h0_sky2⟩
  exact ⟨W, hWo.mem_nhds h0W, hWo,
    fun a b y hy => hWsky_hol a b y ⟨hWsky1_sub hy.1.1.2, hy.2⟩,
    fun x hx => ⟨hWsky2_sub hx.2, hWph x hx.1.1.1, hWmod.1 x hx.1.1.2⟩⟩

private lemma h4_unique_of_equiv {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cA cB : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
      (fun _ => cA.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hcA : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cA Cs CtA)
    (hEq : OpPhysicalHomEquivV2 O1 O2 cA cB) :
    OpPhysicalHomEquivV2 O1 O2 cA cB ∧
    ∀ P P' : ι → κ → F1ZSym,
      OpNormalizedCompIsoV2 O1 O2 cA cB P →
      OpNormalizedCompIsoV2 O1 O2 cA cB P' →
      ∃ W_eq : ι → κ → Set F1PhasePt,
        (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
          W_eq i j ⊆ opCompDtgt O1 O2 cA.affHom i j ∩ opCompDtgt O1 O2 cB.affHom i j ∧
          f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
        (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
          t' ≠ 0 →
          let p := O1.Q 0 ab1 ab2 z
          let p' := O2.Q (cA.affHom.base 0) ab1' ab2' z'
          AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
          atlasCoord O1.phiY p i ∈ cA.affHom.Vsrc i →
          atlasCoord O1.phiY p i ∈ cB.affHom.Vsrc i →
          atlasCoord O2.phiY p' j ∈ cA.affHom.Vtgt j →
          atlasCoord O2.phiY p' j ∈ cB.affHom.Vtgt j →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY cA.affHom.Vsrc cA.affHom.f p p' →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY cB.affHom.Vsrc cB.affHom.f p p' →
          f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j) :=
  ⟨hEq, fun _ _ hP hP' => hFaith.2.1 Cs CtA hO1 hO2 hcA hP hP'⟩

/-! ### 2. Clause (4b) Inverse Lift & Round-Trip Uniqueness Helpers -/

private lemma h4_inv_lift_at {Lam : ℂ} {ι₂ ι₁ α₂₀ β₁₀ : Type}
    [Fintype α₂₀] [Fintype β₁₀]
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (O2 : IndependentOperatorTuple ι₂) (O1 : IndependentOperatorTuple ι₁)
    (rho1 : ℝ) (E1 : Point → Matrix Index Index ℂ) (phi1 psi1 : Point → Point)
    (hInv : CalibratedAffineHom ι₂ ι₁) (A : FullSpinGroup.Spin)
    {x1_inv : MPt} (hx : hInv.base 0 = x1_inv)
    (oldS2 : H4OriginalRootAtEndpointV1 (α := α₂₀) O2 0)
    (oldT1_inv : H4OriginalRootAtEndpointV1 (α := β₁₀) O1 x1_inv)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hArrInv : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O2) (opToCalibratedAffine O1) rho1 E1 phi1 psi1 hInv A⁻¹)
    (hLoc1 : h4HasLocalSkyModuleDataV1 O1 x1_inv)
    (hClock1 : ∀ᶠ u in 𝓝 x1_inv, h4MovingAffineClockAtV1 O1 u)
    (hCone1 : ∃ (W1 : Set MPt) (f₁ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
      W1 ∈ 𝓝 x1_inv ∧ IsOpen W1 ∧
      (∀ x ∈ W1, f1IsConeLocalSystemIso (O1.coneLocSys x) f1TrivialConeLocalSystem (f₁ x) ∧
        f₁ x ((false, false), false) f1CalibratedConePt = O1.coneFrame x ∧
        O1.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₁ x I z) W1) :
    ∃ (m n : ℕ)
      (O2' : IndependentOperatorTuple (Fin m)) (O1' : IndependentOperatorTuple (Fin n))
      (ref2 : Fin m → ι₂) (ref1 : Fin n → ι₁)
      (h_from2 : CalibratedAffineHom (Fin m) ι₂) (h_to1 : CalibratedAffineHom ι₁ (Fin n))
      (cInv : OpPhysicalComparison (Fin m) (Fin n))
      (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
      letI := fγ
      letI := fδ
      let keepS2 : MPt → ι₂ → H3ModQ → Prop := fun _ j q =>
        (∃ a, ref2 a = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j
      let keepT1 : MPt → ι₁ → H3ModQ → Prop := fun _ i q =>
        (∃ b, ref1 b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom x1_inv i
      let keep2 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
        ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 a
      let keep1 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
        ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom x1_inv b
      ∃ (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₂₀) (fun _ => O2)
          (fun _ => (0 : MPt)) keepS2)
        (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₁₀) (fun _ => O1)
          (fun _ => x1_inv) keepT1)
        (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2')
          (fun _ => (0 : MPt)) keep2)
        (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O1')
          (fun _ => x1_inv) keep1)
        (old2 : γ → Fin m × α₂₀) (old1 : δ → Fin n × β₁₀)
        (hinv0 : cInv.affHom.base 0 = x1_inv),
        IsIndependentOperatorObjectV2 Lam O2' ∧ IsIndependentOperatorObjectV2 Lam O1' ∧
        IsOpFiniteRefinementV2 O2 O2' ref2 ∧ IsOpFiniteRefinementV2 O1 O1' ref1 ∧
        h4HasLocalSkyModuleDataV1 O1' x1_inv ∧ h4IsOpRefinementNear O1 O1' ref1 x1_inv ∧
        h_from2.base = id ∧ h_from2.Vsrc = O2'.UY ∧
        h_from2.f = (fun p => (ref2 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O2') (opToCalibratedAffine O2) h_from2 ∧
        h_to1.base = id ∧ h_to1.Vtgt = O1'.UY ∧
        h_to1.fInv = (fun p => (ref1 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
        (∀ a b z i, AtlasInChart O1.OY (O1.Q x1_inv a b z) i →
          atlasCoord O1.phiY (O1.Q x1_inv a b z) i ∈ h_to1.Vsrc i) ∧
        cInv.affHom.base = hInv.base ∧ cInv.spin = A⁻¹ ∧
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O2') (opToCalibratedAffine O1')
          (cInv.affHom, cInv.spin)
          (h4CompAffHom (opToCalibratedAffine O1)
            (h4CompAffHom (opToCalibratedAffine O2) h_from2 hInv) h_to1, A⁻¹) ∧
        h4AnchoredEndpointRootV1 (C := oldS2) ref2 Cs2 ∧
        h4AnchoredEndpointRootV1 (C := oldT1_inv) ref1 Ct1 ∧
        (∀ a, Cs2.index (old2 a) = ref2 (N2.index a)) ∧
        (∀ b, Ct1.index (old1 b) = ref1 (N1.index b)) ∧
        (∀ s, N2.flat s = Cs2.flat 0) ∧ (∀ s, N1.flat s = Ct1.flat 0) ∧
        h4SameOriginalRootSliceV1 Cs2 N2 old2 ∧
        h4SameOriginalRootSliceV1 Ct1 N1 old1 ∧
        IsRootedOpPhysicalComparisonV1 O2' O1' rho1 E1 phi1 psi1
          cInv N2 (hinv0.symm ▸ N1) := by
  subst hx
  exact hCommonRef.2 O2 O1 rho1 E1 phi1 psi1 hInv A⁻¹ oldS2 oldT1_inv
    hO2 hO1 hArrInv hLoc1 hClock1 hCone1

private lemma h4_roundtrip_id_uniqueness {Lam : ℂ} {κ σ : Type} [Fintype κ] [Fintype σ]
    (hH1b : T_h_4c2c_moving_groupoid_inv_assoc_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {O : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c_rt : OpPhysicalComparison κ κ} {r : MPt → κ → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := σ) (fun _ : MPt => O) (fun _ => (0 : MPt)) r)
    (C_rt : H1SlitProjectiveCalibrationAtlasV1 (α := σ) (fun _ : MPt => O)
      (fun _ => c_rt.affHom.base 0) r)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hStd : h4RootSliceStandardAtV1 C)
    (hCeq : ∀ h0 : (0 : MPt) = c_rt.affHom.base 0, h0 ▸ C = C_rt)
    (hId1 : IsRootedOpPhysicalComparisonV1 O O rho E phi psi (h4IdOpComparison O 1) C C)
    (hCen1 : IsRootedOpPhysicalComparisonV1 O O rho E phi psi
      (h4IdOpComparison O FullSpinGroup.central) C C)
    (hrt : IsRootedOpPhysicalComparisonV1 O O rho E phi psi c_rt C C_rt)
    (hBaseId : c_rt.affHom.base =ᶠ[𝓝 (0 : Point)] id)
    (hSpin1 : c_rt.spin = 1) :
    CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O) (opToCalibratedAffine O)
      (c_rt.affHom, c_rt.spin) (idCalibratedAffineHom (opToCalibratedAffine O), 1) ∧
    (OpPhysicalHomEquivV2 O O c_rt (h4IdOpComparison O 1) ∧
      ∀ P P' : κ → κ → F1ZSym,
        OpNormalizedCompIsoV2 O O c_rt (h4IdOpComparison O 1) P →
        OpNormalizedCompIsoV2 O O c_rt (h4IdOpComparison O 1) P' →
        ∃ W_eq : κ → κ → Set F1PhasePt,
          (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
            W_eq i j ⊆ opCompDtgt O O c_rt.affHom i j ∩
              opCompDtgt O O (h4IdOpComparison O 1).affHom i j ∧
            f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
          (∀ (i : κ) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
            t' ≠ 0 →
            let p := O.Q 0 ab1 ab2 z
            let p' := O.Q (c_rt.affHom.base 0) ab1' ab2' z'
            AtlasInChart O.OY p i → AtlasInChart O.OY p' j →
            atlasCoord O.phiY p i ∈ c_rt.affHom.Vsrc i →
            atlasCoord O.phiY p i ∈ (h4IdOpComparison O 1).affHom.Vsrc i →
            atlasCoord O.phiY p' j ∈ c_rt.affHom.Vtgt j →
            atlasCoord O.phiY p' j ∈ (h4IdOpComparison O 1).affHom.Vtgt j →
            AtlasMapsTo O.OY O.phiY O.OY O.phiY c_rt.affHom.Vsrc c_rt.affHom.f p p' →
            AtlasMapsTo O.OY O.phiY O.OY O.phiY
              (h4IdOpComparison O 1).affHom.Vsrc (h4IdOpComparison O 1).affHom.f p p' →
            f1ContactToPhase (atlasCoord O.phiY p' j) t' ∈ W_eq i j)) ∧
    ¬ OpPhysicalHomEquivV2 O O c_rt (h4IdOpComparison O FullSpinGroup.central) := by
  have hGerm1 : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O) (opToCalibratedAffine O)
      (c_rt.affHom, 1) (idCalibratedAffineHom (opToCalibratedAffine O), 1) :=
    hH1b.1.2.2.2 (h4_opCal hO) (hSpin1 ▸ hrt.1) hBaseId
  have hGerm : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O) (opToCalibratedAffine O)
      (c_rt.affHom, c_rt.spin) (idCalibratedAffineHom (opToCalibratedAffine O), 1) := by
    rwa [hSpin1]
  have hGermSymm : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O) (opToCalibratedAffine O)
      ((h4IdOpComparison O 1).affHom, (h4IdOpComparison O 1).spin)
      (c_rt.affHom, c_rt.spin) :=
    hH1b.1.2.1.2.1 (h4_opCal hO) hId1.1 hGerm
  have hLoc0 := h4_loc0 hO
  have hEqFwd : OpPhysicalHomEquivV2 O O (h4IdOpComparison O 1) c_rt :=
    (hFaith.1 C C C_rt hO hO hLoc0 hStd hCeq hId1 hrt).mpr hGermSymm
  have hEq : OpPhysicalHomEquivV2 O O c_rt (h4IdOpComparison O 1) :=
    hFaith.2.2.1.2.1 C C C_rt hO hO hId1 hrt hEqFwd
  refine ⟨hGerm, h4_unique_of_equiv hFaith hO hO hrt hEq, fun hCenEq => ?_⟩
  have hCenEq' : OpPhysicalHomEquivV2 O O (h4IdOpComparison O FullSpinGroup.central) c_rt :=
    hFaith.2.2.1.2.1 C C_rt C hO hO hrt hCen1 hCenEq
  have hCenGerm := (hFaith.1 C C C_rt hO hO hLoc0 hStd hCeq hCen1 hrt).mp hCenEq'
  exact hH1b.1.1.1 (hCenGerm.2.trans hSpin1)

private lemma h4_elim41_pair {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 Q : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 ∧ p28 ∧ p29 ∧ p30 ∧ p31 ∧
      p32 ∧ p33 ∧ p34 ∧ p35 ∧ p36 ∧ p37 ∧ p38 ∧ p39 ∧ p40 ∧ p41)
    (k : p1 → p2 → p3 → p4 → p5 → p6 → p8 → p10 → p27 → p28 → p29 → p30 → p31 →
      p33 → p34 → p35 → p37 → p39 → p40 → p41 → Q) : Q := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _, h8, _, h10, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, h27, h28, h29, h30, h31, _, h33, h34, h35, _, h37, _, h39, h40, h41⟩
  exact k h1 h2 h3 h4 h5 h6 h8 h10 h27 h28 h29 h30 h31 h33 h34 h35 h37 h39 h40 h41

/-! ### 3. Main Helper Assembly (`S_h_4c2c_moving_comp_coherence_helper_v2_v1`) -/

/-- Proof of S2 Helper H4 v2 (`T_h_4c2c_moving_comp_coherence_helper_v2`). -/
theorem S_h_4c2c_moving_comp_coherence_helper_v2_v1
    (hH1b : T_h_4c2c_moving_groupoid_inv_assoc_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hRootedComp : T_h_4c2c_rooted_composition_and_central_spin_v1) :
    T_h_4c2c_moving_comp_coherence_helper_v2 := by
  delta T_h_4c2c_moving_comp_coherence_helper_v2
  intro calPullbackAdm uniqueCompIso
  refine ⟨⟨?_, hRootedComp.2.2⟩, ?_, ?_, ?_⟩
  · -- Clause (4a.1): Moving left/right identity laws and central-spin (-1, -1) separation.
    intro Lam ι κ α β _ _ _ _ O1 O2 g2 hN2 rho2 E2 phi2 psi2 c rs rt Cs Ct
      _ _ _ hO1 hO2 _ hAdm2 hLoc2 hStd2 hc
    have hArrow := (hH1b.1.1.2 hAdm2.1).2 (psi2 (c.affHom.base 0)) hc.1.2.1 c.spin
    refine ⟨hArrow.1, hArrow.2.2.1, hArrow.2.2.2, ?_, ?_, ?_⟩
    · intro cL CtL hCtL hcL hGermL
      have hEqL := hRootedComp.2.1.2.1 Cs Ct CtL hO1 hO2 hLoc2 hStd2 hCtL hc hcL hGermL
      exact h4_unique_of_equiv hFaith hO1 hO2 hcL hEqL
    · intro cR CtR hCtR hcR hGermR
      have hEqR := hRootedComp.2.1.2.2 Cs Ct CtR hO1 hO2 hLoc2 hStd2 hCtR hc hcR hGermR
      exact h4_unique_of_equiv hFaith hO1 hO2 hcR hEqR
    · intro cCen CtCen hCtCen hcCen hCenSpin
      have hne : FullSpinGroup.central * c.spin ≠ c.spin := fun h =>
        hH1b.1.1.1 (mul_right_cancel (h.trans (one_mul c.spin).symm))
      refine ⟨hne, fun hEq => hne ?_⟩
      have hEq' := hFaith.2.2.1.2.1 Cs CtCen Ct hO1 hO2 hcCen hc hEq
      have hG := (hFaith.1 Cs Ct CtCen hO1 hO2 hLoc2 hStd2 hCtCen hc hcCen).mp hEq'
      exact hCenSpin.symm.trans hG.2.symm
  · -- Clause (4b): Moving-basepoint inverse law (-A⁻¹ a, A⁻¹) on actual rooted representatives.
    intro Lam ι₂ _ O2 g2 hN2 rho2 E2 phi2 psi2 A hO2 hRec2 hAdm2
    rcases hH1b.2.1 A hO2 hRec2 hAdm2 with ⟨δ_inv, hδpos, hδle, hInvCore⟩
    refine ⟨δ_inv, hδpos, hδle, ?_⟩
    intro ι₁ α₁₀ β₁₀ α₂₀ β₂₀ _ _ _ _ _ O1 g1 hN1 rho1 E1 phi1 psi1 c r1 r2 Cs Ct oldS2 oldT1_inv
      _ _ _ hO1 hRec1 hAdm1 hcSpin haBall haInvBall hLoc1 hClock1 hCone1 hc
    rcases hInvCore hO1 hRec1 hAdm1 (hcSpin ▸ hc.1) haBall haInvBall with
      ⟨hCompFwd, hCompRev, hFwd, hInv, hGermFwd, hArrFwd, hArrInv, hInv0, hRt1, hRt2⟩
    refine ⟨hCompFwd, hCompRev, hFwd, hInv, hGermFwd, hArrFwd, hArrInv, hInv0, hRt1, hRt2,
      h4_inv_lift_at hCommonRef O2 O1 rho1 E1 phi1 psi1 hInv A hInv0 oldS2 oldT1_inv
        hO2 hO1 hArrInv hLoc1 hClock1 hCone1,
      ?_, ?_⟩
    · intro κ₁ σ₁ _ _ O1'' c_rt1 r1'' C1'' C1''_rt
        hO1'' hStd1'' hC1eq hId1 hCen1 hrt1 hrt1Base hrt1Spin
      exact h4_roundtrip_id_uniqueness hH1b hFaith C1'' C1''_rt hO1'' hStd1'' hC1eq
        hId1 hCen1 hrt1 (hrt1Base.trans hRt1) hrt1Spin
    · intro κ₂ σ₂ _ _ O2'' c_rt2 r2'' C2'' C2''_rt
        hO2'' hStd2'' hC2eq hId2 hCen2 hrt2 hrt2Base hrt2Spin
      exact h4_roundtrip_id_uniqueness hH1b hFaith C2'' C2''_rt hO2'' hStd2'' hC2eq
        hId2 hCen2 hrt2 (hrt2Base.trans hRt2) hrt2Spin
  · -- Clause (4c): Curved moving-basepoint associativity with §8.3 double-shift spin labels.
    intro Lam ι₃ ι₄ _ _ O3 O4 g3 g4 hN3 hN4 rho3 rho4 E3 E4 phi3 psi3 phi4 psi4 h34 A B C
      hO3 hO4 hRec3 hRec4 hAdm3 hAdm4 hh34
    rcases hH1b.2.2.1 A B C hO3 hO4 hRec3 hRec4 hAdm3 hAdm4 hh34 with ⟨δ, hδpos, hδle, hAssocCore⟩
    refine ⟨δ, hδpos, hδle, ?_⟩
    intro ι₁ ι₂ _ _ O1 O2 g2 hN2 rho2 E2 phi2 psi2 h12 h23
      hO1 hO2 hRec2 hAdm2 hh12 hh23 hBall23 hBall12
    rcases hAssocCore hO1 hO2 hRec2 hAdm2 hh12 hh23 hBall23 hBall12 with
      ⟨ab, bc, dL, dR, AB, BC, LL, LR, ha1, ha2, ha3, ha4, hdEq, hLEq, hAssocGerm⟩
    refine ⟨ab, bc, dL, dR, AB, BC, LL, LR, ha1, ha2, ha3, ha4, hdEq, hLEq, ?_, ?_⟩
    · intro α₁ α₄ _ _ cL cR r1 r4 C1 C4L C4R hLoc4 hStd4 hC4eq hcL hcR hbL hbR hsL hsR
      have hG := hAssocGerm cL.affHom cR.affHom (hsL ▸ hcL.1) (hsR ▸ hcR.1) hbL hbR
      have hG' : CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O1) (opToCalibratedAffine O4)
          (cL.affHom, cL.spin) (cR.affHom, cR.spin) := ⟨hG.1, hsL.trans (hG.2.trans hsR.symm)⟩
      have hEq := (hFaith.1 C1 C4L C4R hO1 hO4 hLoc4 hStd4 hC4eq hcL hcR).mpr hG'
      exact h4_unique_of_equiv hFaith hO1 hO4 hcL hEq
    · intro αL βL γR δR α₀ β₀ α₁L β₁L α₂R β₂R _ _ _ _ _ _ _ _ _ _
        O1_L O4_L O1_R O4_R r1L r4L r1R r4R h_from1L h_to4L h_from1R h_to4R hL_O hR_O cL cR
        oldS oldT lsrc ltgt rsrc rtgt CsL CtL CsR CtR L1 L4 R1 R4 oldLS oldLT oldRS oldRT
        _ hO1_L hO4_L hO1_R hO4_R hLoc4 hClock4 hRef1L hRef4L hRef1R hRef4R hLoc4L hLoc4R
        hNear4L hNear4R hf1Lb hf1Lv hf1Lf hf1Lc ht4Lb ht4Lv ht4Li ht4Lc ht4Lcov
        hf1Rb hf1Rv hf1Rf hf1Rc ht4Rb ht4Rv ht4Ri ht4Rc ht4Rcov
        hhL_O hhR_O hbL_O hbR_O hsL hsR hGermL hGermR
        hAncSL hAncTL hAncSR hAncTR hIdxSL hIdxTL hIdxSR hIdxTR hFl1L hFl4L hFl1R hFl4R
        hlsrc hltgt hSameSL hSameTL hSameSR hSameTR hcL hcR
      have hG := hAssocGerm hL_O hR_O hhL_O hhR_O hbL_O hbR_O
      have hG' : CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O1) (opToCalibratedAffine O4)
          (hL_O, cL.spin) (hR_O, cR.spin) := ⟨hG.1, hsL.trans (hG.2.trans hsR.symm)⟩
      rcases hCommonRef.1 oldS oldT CsL CtL CsR CtR L1 L4 R1 R4 oldLS oldLT oldRS oldRT
          hO1 hO4 hO1_L hO4_L hO1_R hO4_R hLoc4 hClock4
          hRef1L hRef4L hRef1R hRef4R hLoc4L hLoc4R hNear4L hNear4R
          hf1Lb hf1Lv hf1Lf hf1Lc ht4Lb ht4Lv ht4Li ht4Lc ht4Lcov
          hf1Rb hf1Rv hf1Rf hf1Rc ht4Rb ht4Rv ht4Ri ht4Rc ht4Rcov
          (hsL.symm ▸ hhL_O) (hsR.symm ▸ hhR_O) (hsL.symm ▸ hGermL) (hsR.symm ▸ hGermR)
          hAncSL hAncTL hAncSR hAncTR hIdxSL hIdxTL hIdxSR hIdxTR hFl1L hFl4L hFl1R hFl4R
          hlsrc hltgt hSameSL hSameTL hSameSR hSameTR hcL hcR hG' with
        ⟨mC, nC, O1_C, O4_C, p1L, p4L, p1R, p4R, _, _, cL_C, cR_C,
          γC, δC, fγC, fδC, Cs_C, Ct_C, _, _, hLC0, hRC0, hR⟩
      let _ := fγC
      let _ := fδC
      exact h4_elim41_pair hR fun hO1_C hO4_C hRef1C hRef4C hRef1LC hRef4LC hLoc4C hNear4C
        hcLCs hcLCb hcLCk hcLCT hcLCF hcRCs hcRCb hcRCk hcRCF hcLCr hcRCr hEqC =>
        ⟨mC, nC, O1_C, O4_C, p1L, p4L, p1R, p4R, cL_C, cR_C,
          γC, δC, fγC, fδC, Cs_C, Ct_C, hLC0, hRC0,
          hO1_C, hO4_C, hRef1C, hRef4C, hRef1LC, hRef4LC, hLoc4C, hNear4C,
          hcLCs.trans hsL, hcLCb, hcLCk, hcLCT, hcLCF,
          hcRCs.trans hsR, hcRCb, hcRCk, hcRCF,
          hcLCr, hcRCr, h4_unique_of_equiv hFaith hO1_C hO4_C hcLCr hEqC⟩
  · -- Clause (4d): Conditioned finite diagram coherence across Fin-indexed directed paths.
    intro Lam V E _ _ src tgt ι _ O g hN ρ E_fr φ ψ h_e s_e hV _
      v_s v_t k1 k2 v1 e1 base1 spin1 v2 e2 base2 spin2
      _ _ _ hb10 hs10 hStep1 _ _ _ hb20 hs20 hStep2 _ _ _ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro base1' spin1' hb1'0 hs1'0 hStep1'
      exact hH1b.2.2.2 src tgt ι g hN ρ E_fr φ ψ h_e s_e (fun v => (hV v).2.2.1)
        k1 v1 e1 base1 base1' spin1 spin1' hb10 hs10 hb1'0 hs1'0 hStep1 hStep1'
    · intro base2' spin2' hb2'0 hs2'0 hStep2'
      exact hH1b.2.2.2 src tgt ι g hN ρ E_fr φ ψ h_e s_e (fun v => (hV v).2.2.1)
        k2 v2 e2 base2 base2' spin2 spin2' hb20 hs20 hb2'0 hs2'0 hStep2 hStep2'
    · intro α_s α_t _ _ c_p c_q rs rt Cs Ct1 Ct2 hLoc hStd hCteq hcp hcq hbp hsp hbq hsq
      refine ⟨fun ⟨hb12, hs12⟩ => ?_, fun hne hEq => ?_⟩
      · have hBasePQ : c_p.affHom.base =ᶠ[𝓝 (0 : Point)] c_q.affHom.base :=
          (hbp.trans hb12).trans hbq.symm
        have hSpinPQ : c_p.spin = c_q.spin := hsp.trans (hs12.trans hsq.symm)
        have hG := hH1b.1.2.2.1 (h4_opCal (hV v_s).1) (h4_opCal (hV v_t).1)
          (hV v_t).2.1 (hV v_t).2.2 hcp.1 (hSpinPQ.symm ▸ hcq.1) hBasePQ
        have hG' : CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine (O v_s)) (opToCalibratedAffine (O v_t))
            (c_p.affHom, c_p.spin) (c_q.affHom, c_q.spin) := ⟨hG.1, hSpinPQ⟩
        have hEq := (hFaith.1 Cs Ct1 Ct2 (hV v_s).1 (hV v_t).1 hLoc hStd hCteq hcp hcq).mpr hG'
        exact h4_unique_of_equiv hFaith (hV v_s).1 (hV v_t).1 hcp hEq
      · have hG := (hFaith.1 Cs Ct1 Ct2 (hV v_s).1 (hV v_t).1 hLoc hStd hCteq hcp hcq).mp hEq
        exact hne (hsp.symm.trans (hG.2.trans hsq))
    · intro ⟨hb12, hs12⟩ αA βA γB δB α₀ β₀ α₁A β₁A α₂B β₂B _ _ _ _ _ _ _ _ _ _
        O_sA O_tA O_sB O_tB r_sA r_tA r_sB r_tB h_fromA h_toA h_fromB h_toB h_p h_q c_p c_q
        oldS oldT asrc atgt bsrc btgt CsA CtA CsB CtB A1 A2 B1 B2 oldAS oldAT oldBS oldBT
        _ hO_sA hO_tA hO_sB hO_tB hLoc hClock hRefSA hRefTA hRefSB hRefTB hLocTA hLocTB
        hNearTA hNearTB hfAb hfAv hfAf hfAc htAb htAv htAi htAc htAcov
        hfBb hfBv hfBf hfBc htBb htBv htBi htBc htBcov
        hhp hhq hbp hbq hsp hsq hGermP hGermQ
        hAncSA hAncTA hAncSB hAncTB hIdxSA hIdxTA hIdxSB hIdxTB hFlA1 hFlA2 hFlB1 hFlB2
        hasrc hatgt hSameSA hSameTA hSameSB hSameTB hcp hcq
      have hBasePQ : h_p.base =ᶠ[𝓝 (0 : Point)] h_q.base := (hbp.trans hb12).trans hbq.symm
      have hG := hH1b.1.2.2.1 (h4_opCal (hV v_s).1) (h4_opCal (hV v_t).1)
        (hV v_t).2.1 (hV v_t).2.2 hhp (hs12.symm ▸ hhq) hBasePQ
      have hG' : CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (O v_s)) (opToCalibratedAffine (O v_t))
          (h_p, c_p.spin) (h_q, c_q.spin) := ⟨hG.1, hsp.trans (hs12.trans hsq.symm)⟩
      rcases hCommonRef.1 oldS oldT CsA CtA CsB CtB A1 A2 B1 B2 oldAS oldAT oldBS oldBT
          (hV v_s).1 (hV v_t).1 hO_sA hO_tA hO_sB hO_tB hLoc hClock
          hRefSA hRefTA hRefSB hRefTB hLocTA hLocTB hNearTA hNearTB
          hfAb hfAv hfAf hfAc htAb htAv htAi htAc htAcov
          hfBb hfBv hfBf hfBc htBb htBv htBi htBc htBcov
          (hsp.symm ▸ hhp) (hsq.symm ▸ hhq) (hsp.symm ▸ hGermP) (hsq.symm ▸ hGermQ)
          hAncSA hAncTA hAncSB hAncTB hIdxSA hIdxTA hIdxSB hIdxTB hFlA1 hFlA2 hFlB1 hFlB2
          hasrc hatgt hSameSA hSameTA hSameSB hSameTB hcp hcq hG' with
        ⟨mC, nC, O_sC, O_tC, p_sA, p_tA, p_sB, p_tB, _, _, c_p_C, c_q_C,
          γC, δC, fγC, fδC, Cs_C, Ct_C, _, _, hpC0, hqC0, hR⟩
      let _ := fγC
      let _ := fδC
      exact h4_elim41_pair hR fun hO_sC hO_tC hRefSC hRefTC hRefSAC hRefTAC hLocTC hNearTC
        hcpCs hcpCb hcpCk hcpCT hcpCF hcqCs hcqCb hcqCk hcqCF hcpCr hcqCr hEqC =>
        ⟨mC, nC, O_sC, O_tC, p_sA, p_tA, p_sB, p_tB, c_p_C, c_q_C,
          γC, δC, fγC, fδC, Cs_C, Ct_C, hpC0, hqC0,
          hO_sC, hO_tC, hRefSC, hRefTC, hRefSAC, hRefTAC, hLocTC, hNearTC,
          hcpCs.trans hsp, hcpCb, hcpCk, hcpCT, hcpCF,
          hcqCs.trans hsq, hcqCb, hcqCk, hcqCF,
          hcpCr, hcqCr, h4_unique_of_equiv hFaith hO_sC hO_tC hcpCr hEqC⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
