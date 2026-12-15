module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_moving_parent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_analytic_cone_flat_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h1_reindex_op_admitted {Lam : ℂ} {ι : Type}
    {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hFan : AnalyticAt ℂ F 0)
    (hCal : IsCalibratedAffineObject Lam (calibratedAffineBasePullback F (opToCalibratedAffine O)))
    {Wph Wmod Wmar : Set MPt}
    (hWph : IsOpen Wph ∧ F 0 ∈ Wph ∧ ∀ x ∈ Wph, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l))
    (hWmod : IsOpen Wmod ∧ F 0 ∈ Wmod ∧
      (∀ x ∈ Wmod, OpIsLocallyStandardModuleAtV2 O x) ∧
      (∀ i, ∀ x ∈ Wmod, ∀ pt ∈ O.modDom x i,
        AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
        O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
        (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
        O.totalCanonCocycle i j x ab1 ab2 p =
          O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
        O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
      (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
        O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
        O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
          O.rootSquareId i k x ab1 ab2 p) ∧
      (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ Wmod →
        (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
        AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
        O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
        O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
      (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) Wmod ∧
        ∀ x ∈ Wmod, O.baseCanonFactor i j x ≠ 0) ∧
      (∀ i, ∀ x ∈ Wmod, O.baseCanonFactor i i x = 1) ∧
      (∀ i j k, ∀ x ∈ Wmod,
        O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
      (∀ x ∈ Wmod, f1IsConeLocalSystem (O.coneLocSys x)) ∧
      (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
        AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) Wmod) ∧
      AnalyticOnNhd ℂ O.coneFrame Wmod ∧
      (∀ x ∈ Wmod, O.coneFrame x ≠ 0) ∧
      (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        (∀ x ∈ Wmod, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
        (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) Wmod) ∧
        ∀ x ∈ Wmod, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x))
    (hWmar : IsOpen Wmar ∧ F 0 ∈ Wmar ∧ ∃ rLo rHi fLo fHi : ℝ,
      0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧
      (∀ x ∈ Wmar, fLo ≤ ‖O.coneFrame x‖ ∧ ‖O.coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmar, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        rLo ≤ ‖O.rootTrans i j x ab1 ab2 p‖ ∧ ‖O.rootTrans i j x ab1 ab2 p‖ ≤ rHi)) :
    IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0 := by
  obtain ⟨Wfan, hWfan_sub, hWfan_o, h0_Wfan⟩ := _root_.mem_nhds_iff.mp hFan.eventually_analyticAt
  have hFcont : ContinuousOn F Wfan := fun x hx => (hWfan_sub hx).continuousAt.continuousWithinAt
  let W1 : Set MPt := Wfan ∩ F ⁻¹' Wph
  have hW1_o : IsOpen W1 := hFcont.isOpen_inter_preimage hWfan_o hWph.1
  have h0_W1 : (0 : MPt) ∈ W1 := ⟨h0_Wfan, hWph.2.1⟩
  let W2 : Set MPt := Wfan ∩ F ⁻¹' Wmod
  have hW2_o : IsOpen W2 := hFcont.isOpen_inter_preimage hWfan_o hWmod.1
  have h0_W2 : (0 : MPt) ∈ W2 := ⟨h0_Wfan, hWmod.2.1⟩
  let W3 : Set MPt := Wfan ∩ F ⁻¹' Wmar
  have hW3_o : IsOpen W3 := hFcont.isOpen_inter_preimage hWfan_o hWmar.1
  have h0_W3 : (0 : MPt) ∈ W3 := ⟨h0_Wfan, hWmar.2.1⟩
  rcases hWmod.2.2 with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    ⟨hCone, hCone1, hCone2, hCone3⟩⟩
  rcases hWmar.2.2 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
  have hInd : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) := by
    refine ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1,
      ⟨W1, hW1_o.mem_nhds h0_W1, hW1_o, fun x hx => hWph.2.2 (F x) hx.2⟩,
      hO.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1,
      hCal, ?_, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨W3, hW3_o.mem_nhds h0_W3, rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => hMf (F x) hx.2, fun i j a b x hx => hMr i j a b (F x) hx.2⟩⟩
    refine ⟨W2, hW2_o.mem_nhds h0_W2, hW2_o,
      fun x hx => hm1 (F x) hx.2,
      fun i x hx pt hpt => by
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        have hPair : AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (x, pt.1) :=
          (hFx.comp analyticAt_fst).prod analyticAt_snd
        exact AnalyticAt.comp (g := fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2)
          (f := fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (hm2 i (F x) hx.2 pt hpt) hPair,
      fun i j a b x hx p h1 h2 => by
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        have h := hm3 i j a b (F x) hx.2 p h1 h2
        have hPair : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) (x, p) :=
          (hFx.comp analyticAt_fst).prod analyticAt_snd
        exact ⟨AnalyticAt.comp (g := fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 a b xp.2)
          (f := fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) h.1 hPair, h.2⟩,
      fun i a b x hx p h1 => hm4 i a b (F x) hx.2 p h1,
      fun i j k a b x hx p h1 h2 h3 => hm5 i j k a b (F x) hx.2 p h1 h2 h3,
      fun i j x σ τ p hx => hm6 i j (F x) σ τ p hx.2,
      fun i j => ⟨fun x hx => ((hm7 i j).1 (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => (hm7 i j).2 (F x) hx.2⟩,
      fun i x hx => hm8 i (F x) hx.2,
      fun i j k x hx => hm9 i j k (F x) hx.2,
      fun x hx => hm10 (F x) hx.2,
      fun I J q hq x hx => (hm11 I J q hq (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => (hm12 (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => hm13 (F x) hx.2,
      ⟨fun x => hCone (F x), fun x hx => hCone1 (F x) hx.2,
        fun I q hq x hx => (hCone2 I q hq (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => hCone3 (F x) hx.2⟩⟩
  rcases hCal.1.2.2.1 with ⟨Whol, hWhol_mem, hWhol⟩
  rcases _root_.mem_nhds_iff.mp hWhol_mem with ⟨W4, hW4_sub, hW4_o, h0_W4⟩
  rcases _root_.mem_nhds_iff.mp hCal.1.2.2.2 with ⟨W5, hW5_sub, hW5_o, h0_W5⟩
  let Wloc : Set MPt := W1 ∩ W2 ∩ W4 ∩ W5
  have hWloc_o : IsOpen Wloc := ((hW1_o.inter hW2_o).inter hW4_o).inter hW5_o
  have h0_Wloc : (0 : MPt) ∈ Wloc := ⟨⟨⟨h0_W1, h0_W2⟩, h0_W4⟩, h0_W5⟩
  refine ⟨hInd, Wloc, hWloc_o.mem_nhds h0_Wloc, hWloc_o,
    fun a b y hy => hWhol a b y ⟨hW4_sub hy.1.1.2, hy.2⟩,
    fun x hx => ⟨hW5_sub hx.2, hWph.2.2 (F x) hx.1.1.1.2, hm1 (F x) hx.1.1.2.2⟩⟩

private def h4eReindex_fiber_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ} :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p ≃ H1SymbolFiber O (f 0) i U W p where
  toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  invFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
private def h4eReindex_germ_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p where
  toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)) hF⟩
  invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f)).symm hF⟩
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

private abbrev h4eReindex_root {ι α : Type} [Fintype α] {O2 : IndependentOperatorTuple ι} {f : MPt → MPt}
    {keep : MPt → ι → H3ModQ → Prop}
    (C2x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O2) (fun _ => f 0)
      keep) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => h4ReindexPointV1 O2 f) (fun _ => (0 : MPt))
      keep :=
  { index := C2x.index, X := C2x.X, V := C2x.V, open_base := C2x.open_base, open_angle := C2x.open_angle,
    standard := C2x.standard,
    line := fun a =>
      { frame := (C2x.line a).frame
        model := fun s hs p hp => (h4eReindex_germ_equiv (O := O2) (f := f)).trans ((C2x.line a).model s hs p hp)
        model_reads := fun s hs p hp v hv => (C2x.line a).model_reads s hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv },
    lift := C2x.lift, cover := C2x.cover, flat := C2x.flat, flat_iso := C2x.flat_iso,
    square := fun a b => C2x.square a b,
    angular := fun a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv =>
      C2x.angular a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv }

private theorem sameRoot {ι α : Type} [Fintype α] {Q : IndependentOperatorTuple ι}
    {F : MPt → MPt} (old : H4OriginalRootAtEndpointV1 (α := α) Q (F 0)) :
    ∃ new : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 Q F) 0,
      Thm912ReindexedRootV1 F old new ∧ (F = id → HEq old new) := by
  by_cases h : F = id
  · subst F
    refine ⟨old, ?_, fun _ => HEq.rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    intros
    rfl
  · let new : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 Q F) 0 :=
      ⟨old.keep, h4eReindex_root (f := F) old.atlas, old.cover, old.standard,
        old.rootAnalytic, old.canonical, old.canonicalBase, old.reference⟩
    refine ⟨new, ?_, fun hf => False.elim (h hf)⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    intros
    rfl

private theorem markFrame {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι} {x : MPt}
    (M : Thm912OriginalMarkV1 Λ Q x) :
    ∃ e : MPt ≃L[ℂ] MPt,
      (e : MPt →L[ℂ] MPt) = (Matrix.toLin' (thm912OriginalFrameV1 M)).toContinuousLinearMap ∧
      (x = 0 → thm912MarkInV1 x e = id ∧ thm912MarkOutV1 x e = id) := by
  have hN := M.calibrated.1
  have hc := hN.2.2.2.2.2.2.2.2.2.2 _ M.inside
  have hp := hc.2.2.2.1.self_of_nhds
  have hE := (hN.2.1.2 _ M.inside).2.1
  rw [← hp] at hE
  unfold ActualNonlinearMetricPullback.pullback at hE
  let J := thm912OriginalFrameV1 M
  have horth : Jᵀ * M.g (M.phi (M.psi x)) * J = FixedTangent.metric := by
    simpa only [J, thm912OriginalFrameV1, Matrix.transpose_mul, Matrix.mul_assoc] using hE
  have hJ : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hd := congrArg Matrix.det horth
    rw [Matrix.det_mul, hz, mul_zero] at hd
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero hd.symm
  let e : MPt ≃L[ℂ] MPt :=
    (LinearEquiv.ofLinearMap (Matrix.toLin' J) (Matrix.toLin' J⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hJ, Matrix.toLin'_one])).toContinuousLinearEquiv
  refine ⟨e, rfl, ?_⟩
  intro hx
  have hDphi : HasFDerivAt M.phi (ContinuousLinearMap.id ℂ Point) 0 := hN.2.2.2.2.1
  have hJac : ActualNonlinearMetricPullback.jacobian M.phi 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hDphi.fderiv, Matrix.one_apply, Pi.single_apply]
  have hJ1 : J = 1 := by
    unfold J thm912OriginalFrameV1
    rw [congrArg M.psi hx, hN.2.2.2.2.2.2.1, hJac, hN.2.1.1, mul_one]
  have he : ∀ z, e z = z := by
    intro z
    change Matrix.toLin' J z = z
    rw [hJ1, Matrix.toLin'_one]
    rfl
  constructor
  · funext z
    simp [thm912MarkInV1, hx, he]
  · funext z
    apply e.injective
    simp [thm912MarkOutV1, hx, he z]

variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (B : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (p : H1PassiveParameterV1 k) (x : MPt)

private theorem admitReindex
    (hCone : T_h_4c2c_retained_analytic_cone_flat_v1)
    (hs : (p,x) ∈ B.base.pointCore)
    {W : Set MPt} (hW : Thm912OperatorParentV1 (O p.1 p.2) W) (hx : x ∈ W)
    (F : MPt → MPt) (hF : AnalyticAt ℂ F 0) (h0 : F 0 = x)
    (hCal : IsCalibratedAffineObject (L p.1 p.2)
      (calibratedAffineBasePullback F (opToCalibratedAffine (O p.1 p.2)))) :
    IsIndependentOperatorObjectV2 (L p.1 p.2) (h4ReindexPointV1 (O p.1 p.2) F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 (O p.1 p.2) F) 0 := by
  let Q := O p.1 p.2
  obtain ⟨hWo, hph, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, rlo, rhi, hr1, hr2, hr⟩ := hW
  obtain ⟨_, _, hlo, _, hb⟩ := B.base.coneVector_margins
  let f := fun s : H1PassivePointV1 k => (O s.1.1 s.1.2).coneFrame s.2
  let S := h4ConeFrameParentV1 B.base.pointParent f
  obtain ⟨ho, hsub, g, hg, _⟩ := hCone.1 B.base.pointParent B.base.pointCore _ f
    B.base.flat_transition_joint B.base.coneVector_joint B.base.pointCore_subset
    (fun s h => norm_pos_iff.mp (hlo.trans_le (hb s h).1))
  let M := W ∩ {u | (p,u) ∈ S}
  have hMo : IsOpen M := hWo.inter (ho.preimage (continuous_const.prodMk continuous_id))
  have hMx : F 0 ∈ M := h0.symm ▸ (show x ∈ M from ⟨hx, hsub hs⟩)
  have hA : ∀ u : MPt, AnalyticAt ℂ (fun v => (p,v)) u :=
    fun _ => analyticAt_const.prod analyticAt_id
  have hc : AnalyticAt ℂ Q.coneFrame x :=
    (B.base.coneVector_joint (p,x) (B.base.pointCore_subset hs)).comp (hA x)
  let l := ‖Q.coneFrame x‖ / 2
  let h := ‖Q.coneFrame x‖ + 1
  have hpos : 0 < ‖Q.coneFrame x‖ := hlo.trans_le (hb _ hs).1
  have hl : l < ‖Q.coneFrame x‖ := half_lt_self hpos
  have hh : ‖Q.coneFrame x‖ < h := lt_add_one _
  let N := interior (W ∩ {u | ‖Q.coneFrame u‖ ∈ Ioo l h})
  have hNx : F 0 ∈ N := by
    rw [h0]
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hWo.mem_nhds hx)
      (hc.continuousAt.norm.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hl, hh⟩)))
  have hQ := B.base.fibre p (B.base.pointParent_subset (B.base.pointCore_subset hs)).1
  refine h1_reindex_op_admitted (Wph := W) (Wmod := M) (Wmar := N) hQ hF hCal
    ⟨hWo, h0.symm ▸ hx, hph⟩
    ⟨hMo, hMx, fun u hu => B.base.locally_standard (p,u) hu.2.1,
      fun i u hu => hm2 i u hu.1,
      fun i j a b u hu => hm3 i j a b u hu.1,
      fun i a b u hu => hm4 i a b u hu.1,
      fun i j t a b u hu => hm5 i j t a b u hu.1,
      fun i j u σ τ z hu => hm6 i j u σ τ z hu.1,
      fun i j => ⟨fun u hu => (hm7 i j).1 u hu.1, fun u hu => (hm7 i j).2 u hu.1⟩,
      fun i u hu => hm8 i u hu.1, fun i j t u hu => hm9 i j t u hu.1,
      fun u hu => B.base.flat_transition_joint.2.1 (p,u) hu.2.1,
      fun I J q hq u hu => (B.base.flat_transition_joint.2.2 I J q hq (p,u) hu.2.1).comp (hA u),
      fun u hu => (B.base.coneVector_joint (p,u) hu.2.1).comp (hA u),
      fun _ hu => hu.2.2, fun u => g (p,u), fun u hu => hg.1.1 (p,u) hu.2,
      fun I q hq u hu => (hg.1.2 I q hq (p,u) hu.2).comp (hA u), fun u hu => hg.2 (p,u) hu.2⟩
    ⟨isOpen_interior, hNx, rlo, rhi, l, h, hr1, hr2, half_pos hpos, (hl.trans hh).le,
      fun u hu => ⟨(interior_subset hu).2.1.le, (interior_subset hu).2.2.le⟩,
      fun i j a b u hu => hr i j a b u (interior_subset hu).1⟩

private theorem originalLocal
    (hs : (p,x) ∈ B.base.pointCore)
    {W : Set MPt} (hW : Thm912OperatorParentV1 (O p.1 p.2) W) (hx : x ∈ W)
    {P T : MPt → MPt} (hT : ∀ u, AnalyticAt ℂ T u)
    (hTx : T x = 0) (hPT : Function.RightInverse T P)
    (hLoc : h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 (O p.1 p.2) P) 0) :
    h4HasLocalSkyModuleDataV1 (O p.1 p.2) x := by
  obtain ⟨A, hA, ho, hhol, _⟩ := hLoc
  let V := W ∩ {u | (p,u) ∈ B.skyParent} ∩ T ⁻¹' A
  have hVo : IsOpen V := (hW.1.inter (B.skyParent_open.preimage
    (continuous_const.prodMk continuous_id))).inter
      (ho.preimage (continuous_iff_continuousAt.mpr fun y => (hT y).continuousAt))
  have hxV : x ∈ V := ⟨⟨hx, B.skyParent_core hs⟩, by rw [Set.mem_preimage, hTx]; exact mem_of_mem_nhds hA⟩
  refine ⟨V, hVo.mem_nhds hxV, hVo, ?_, fun u hu => ⟨B.sky_at (p,u) hu.1.2,
    hW.2.1 u hu.1.1, B.base.locally_standard (p,u) (B.skyParent_subset hu.1.2).1⟩⟩
  intro a b y hy
  let G := fun z : MPt × (ℂ × ℂ) => (T z.1, z.2)
  have hG : AnalyticAt ℂ G y := ((hT y.1).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨i, hi, hd⟩ := hhol a b (G y) ⟨hy.1.2, trivial⟩
  have hinv : ∀ u, P (T u) = u := hPT
  refine ⟨i, ?_, ?_⟩
  · simpa only [G, h4ReindexPointV1, Function.comp_apply, hinv] using hG.continuousAt.eventually hi
  · simpa only [G, h4ReindexPointV1, Function.comp_def, hinv] using hd.comp y hG.differentiableAt

theorem S_9_12_original_moving_parent_v1_projective_v1_v1
    (hSite : T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1)
    (hCone : T_h_4c2c_retained_analytic_cone_flat_v1) :
    T_9_12_original_moving_parent_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites B p x hs Q Λ W hW hx M
  have hQ := B.base.fibre p (B.base.pointParent_subset (B.base.pointCore_subset hs)).1
  obtain ⟨e, he, he0⟩ := markFrame M
  let P := thm912MarkInV1 x e
  let T := thm912MarkOutV1 x e
  have hP0 : P 0 = x := by simp [P, thm912MarkInV1]
  have hTx : T x = 0 := by simp [T, thm912MarkOutV1]
  have hleft : Function.LeftInverse T P := by
    intro z
    simp [T, P, thm912MarkOutV1, thm912MarkInV1]
  have hright : Function.RightInverse T P := by
    intro z
    simp [T, P, thm912MarkOutV1, thm912MarkInV1]
  have hPa : ∀ z, AnalyticAt ℂ P z := fun _ =>
    analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hTa : ∀ z, AnalyticAt ℂ T z := fun z =>
    (e.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hAd : ∀ (F : MPt → MPt) (A : FullSpinGroup.Spin), AnalyticAt ℂ F 0 → F 0 = x →
      HasFDerivAt F (Matrix.toLin' (thm912OriginalFrameV1 M *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
      IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine Q)) ∧
      CalibratedAffineRecovers (calibratedAffineBasePullback F (opToCalibratedAffine Q))
        (ActualNonlinearMetricPullback.pullback F M.g) := by
    intro F A ha hf hd
    exact M.calibrated.2 F A ha (by rw [hf]; exact M.inside) (by rw [hf]; exact M.inverse)
      (by rw [hf]; exact hd)
  have hc := hAd P 1 (hPa 0) hP0 (by
    rw [FullSpinGroup.vectorMatrix_one, mul_one, ← he]
    exact (e.toContinuousLinearMap.hasFDerivAt).const_add x)
  have hp := admitReindex B p x hCone hs hW hx P (hPa 0) hP0 hc.1
  have hloc := originalLocal B p x hs hW hx hTa hTx hright hp.2
  have hcanon : h4EndpointCanonicalRootFactorsV1 Q (P 0) := (hSite.1 _ hp.1).self_of_nhds
  rw [hP0] at hcanon
  refine ⟨hQ, hloc, hcanon, hSite.2 B.base (p,x) hs hloc (Or.inl hcanon),
    e, he, hP0, hTx, hleft, hright, fun z => ⟨hPa z, hTa z⟩, he0, ⟨hp.1, hc.2⟩, ?_⟩
  intro F A ha hf hd H
  have hcal := hAd F A ha hf hd
  have had := admitReindex B p x hCone hs hW hx F ha hf hcal.1
  refine ⟨had.1, had.2, hcal.2, ?_, congrArg Q.Q hf, congrArg Q.tau hf, congrArg Q.modDom hf,
    congrArg Q.modAct hf, congrArg Q.tauMod hf, congrArg Q.coneFrame hf, congrArg Q.skyFrame hf,
    congrArg Q.coneLocSys hf, fun old => sameRoot old⟩
  exact (hcal.1.2.2.2.2.1).mono (fun _ hu => hu.2.2.2.1)

end ProjectiveTwistorEinsteinGerms.Cards
end
