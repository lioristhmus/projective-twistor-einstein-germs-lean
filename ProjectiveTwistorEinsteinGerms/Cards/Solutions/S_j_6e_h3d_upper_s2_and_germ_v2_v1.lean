module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_mod_slit_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1b2_restricted_leg_op_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_upper_s2_and_germ_v2


@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/- Reuse the H3c1b and H3c3 constructions with general original
chart indices. Their common external requirement is the prescribed
target leg on the original object rather than a reindexing of it. -/
private lemma h3c1b_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h3c1b_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3c1b_cal hO).1.1
private lemma h3c1b_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3c1b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3c1b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h3c1b_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x :=
  (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).2.2
private lemma h3c1b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {r : κ → ι}
    (hR : IsOpFiniteRefinementV2 O O' r) : h4IsOpRefinementNear O O' r 0 := by
  filter_upwards [hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h3c1b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h3c1b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h3c1b_same_in_chart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (hS : AtlasSame O phi p q) {j : ι} (hIn : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord phi p j = atlasCoord phi q j := by
  have hT := h3c1b_same_trans hA hS (⟨hIn, rfl⟩ : AtlasSame O phi q (j, atlasCoord phi q j)); exact ⟨hT.1, hT.2⟩
private lemma h3c1b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h3c1b_p1 (a b : Bool × Bool) (z : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → z.1 ≠ 0) (h2 : a.2 ≠ b.2 → z.2 ≠ 0) :
    P1P1Same a.1 a.2 z b.1 b.2 (p1p1Coord a b z) := by
  constructor
  · by_cases h : a.1 = b.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : a.2 = b.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
private lemma h3c1b_fiber_quot_to {ι : Type} {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    {j : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    {s1 s2 : H1SymbolSection W}
    (h : Quot.mk (H1SymbolFiberRel (h4ReindexPointV1 O F) 0 j U W p) s1 = Quot.mk _ s2) :
    Quot.mk (H1SymbolFiberRel O (F 0) j U W p) s1 = Quot.mk _ s2 :=
  Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono fun a b hab => by
    cases hab with
    | agree h => exact .agree h
    | lower v hv ha => exact .lower v hv ha
    | balance P hP v w ha hb => exact .balance P hP v w ha hb)
private lemma h3c1b_fiber_quot_from {ι : Type} {O : IndependentOperatorTuple ι} {F : MPt → MPt}
    {j : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    {s1 s2 : H1SymbolSection W}
    (h : Quot.mk (H1SymbolFiberRel O (F 0) j U W p) s1 = Quot.mk _ s2) :
    Quot.mk (H1SymbolFiberRel (h4ReindexPointV1 O F) 0 j U W p) s1 = Quot.mk _ s2 :=
  Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono fun a b hab => by
    cases hab with
    | agree h => exact .agree h
    | lower v hv ha => exact .lower v hv ha
    | balance P hP v w ha hb => exact .balance P hP v w ha hb)
private def h3c1b_reindex_germ_equiv {ι : Type} (O : IndependentOperatorTuple ι) (F : MPt → MPt)
    (j : ι) (p : (ℂ × ℂ) × ℂ) :
    H1RootGermV1 (h4ReindexPointV1 O F) 0 j p ≃ H1RootGermV1 O (F 0) j p where
  toFun := Quot.lift (fun v => Quot.mk _ ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩)
    (fun _ _ ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, hEq⟩ =>
      Quot.sound ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, h3c1b_fiber_quot_to hEq⟩)
  invFun := Quot.lift (fun v => Quot.mk _ ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩)
    (fun _ _ ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, hEq⟩ =>
      Quot.sound ⟨U, W, L, hW, h1, h2, h3, h4, s1, s2, hs1, hs2, h3c1b_fiber_quot_from hEq⟩)
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quot.ind fun _ => rfl
private def h3c1b_transport_root {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} (F : MPt → MPt)
    (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => F 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom (F 0) j)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => h4ReindexPointV1 O F) (fun _ => (0 : MPt))
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 O F).modDom 0 j) where
  index := C_x.index
  X a := (fun s : MPt => s + F 0) ⁻¹' C_x.X a
  V := C_x.V
  open_base a := (C_x.open_base a).preimage (continuous_id.add continuous_const)
  open_angle := C_x.open_angle
  standard a s := C_x.standard a (s + F 0)
  line a :=
    let L := C_x.line a
    { frame :=
        { line := fun p => L.frame.line (p.1 + F 0, p.2)
          line_analytic := L.frame.line_analytic.comp
            ((analyticOnNhd_fst.add analyticOnNhd_const).prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare := fun p => L.frame.relativeSquare (p.1 + F 0, p.2)
          relativeSquare_analytic := L.frame.relativeSquare_analytic.comp
            ((analyticOnNhd_fst.add analyticOnNhd_const).prod analyticOnNhd_snd) (fun _ hp => hp)
          relativeSquare_ne := fun _ hp => L.frame.relativeSquare_ne _ hp
          baseFrame := fun s => L.frame.baseFrame (s + F 0)
          baseFrame_analytic := L.frame.baseFrame_analytic.comp
            (analyticOnNhd_id.add analyticOnNhd_const) (fun _ hs => hs)
          baseFrame_ne := fun _ hs => L.frame.baseFrame_ne _ hs }
      model := fun s hs p hp => (h3c1b_reindex_germ_equiv O F (C_x.index a) p).trans (L.model (s + F 0) hs p hp)
      model_reads := fun s hs p hp v hW => L.model_reads (s + F 0) hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hW }
  lift a s hs := C_x.lift a (s + F 0) hs
  cover s i q hq := C_x.cover (s + F 0) i q hq
  flat s := C_x.flat (s + F 0)
  flat_iso s := fun ⟨a, ha⟩ => C_x.flat_iso (s + F 0) ⟨a, ha⟩
  square a b s hs := C_x.square a b (s + F 0) hs
  angular a b s hsa hsb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv :=
    C_x.angular a b (s + F 0) hsa hsb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv
private lemma h3c1b_transport_props {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} (F : MPt → MPt)
    (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => F 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom (F 0) j))
    (hStd : h4RootSliceStandardAtV1 C_x)
    (hFl : C_x.flat (F 0) ((false, false), false) f1CalibratedConePt = O.coneFrame (F 0)) :
    let C_pb := h3c1b_transport_root F C_x
    j6eTransportedRootAt C_x C_pb ∧
    h4RootSliceStandardAtV1 C_pb ∧
    C_pb.flat 0 ((false, false), false) f1CalibratedConePt = (h4ReindexPointV1 O F).coneFrame 0 := by
  refine ⟨⟨fun a => ⟨rfl, rfl, by simp [h3c1b_transport_root]⟩,
    fun a => by simp [h3c1b_transport_root], by simp [h3c1b_transport_root],
    fun a q => ⟨by simp [h3c1b_transport_root], by simp [h3c1b_transport_root]⟩,
    fun a => by simp [h3c1b_transport_root]⟩,
    fun a ha V hVo hVsub => by
      have ha' : F 0 ∈ C_x.X a := by simpa [h3c1b_transport_root] using ha
      simpa [h3c1b_transport_root] using hStd a ha' V hVo hVsub,
    by simpa [h3c1b_transport_root, h4ReindexPointV1] using hFl⟩
private lemma h3c1b_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt}
    {phi1 : ι → ι → P9Pt → P9Pt} {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {phi2 : κ → κ → P9Pt → P9Pt} (hA1 : IsHoloAtlas 5 U1 O1 phi1)
    (hA2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    {p p' : ι × P9Pt} {q q' : κ × P9Pt} (hp : AtlasSame O1 phi1 p p')
    (hq : AtlasSame O2 phi2 q q') (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h3c1b_same_trans hA1 (h3c1b_same_symm hA1 hp) hpp0, hp0V, h3c1b_same_trans hA2 hfp0q hq⟩
private lemma h3c1b_fin2_eta (q : H3ModQ) : ![q 0, q 1] = q := by
  ext k; fin_cases k <;> rfl
private lemma h3c1b_sky_surj_of_cover {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {Os : IndependentOperatorTuple ι} {Ot : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => Os) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Ot) (fun _ => h.base 0) rt}
    (hOs : IsIndependentOperatorObjectV2 Λ Os) (hOt : IsIndependentOperatorObjectV2 Λ Ot)
    (hSkyT : IsSkyChartCompatible Ot.OY Ot.phiY (Ot.Q (h.base 0)))
    (cover : Finset (H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct))
    (hCov : ∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
      P1P1Same a b z (Ot.modPatch R.P.j).1 (Ot.modPatch R.P.j).2 w ∧
      (![w.1, w.2] : H3ModQ) ∈ R.window) :
    ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo Os.OY Os.phiY Ot.OY Ot.phiY h.Vsrc h.f
        (Os.Q 0 a1 b1 z1) (Ot.Q (h.base 0) ab1 ab2 z) := by
  have hAtS := h3c1b_at hOs; have hAtT := h3c1b_at hOt; have hModS := h3c1b_modAt (h3c1b_sky0 hOs)
  intro a b w
  rcases hCov a b w with ⟨R, _, w1, hSw, hw1⟩
  have hA := R.P.spec.2.2.2.2.2.2.2.1 ![w1.1, w1.2] (R.in_parent hw1)
  have hSrc : ((R.P.angle ![w1.1, w1.2] 0, R.P.angle ![w1.1, w1.2] 1), (1 : ℂ)) ∈
      h4ModSrcAtV1 Os Ot h 0 R.P.i R.P.j :=
    R.P.spec.2.2.2.1 ⟨by rw [h3c1b_fin2_eta]; exact hA.1, one_ne_zero⟩
  have hInS := ((hModS.2.1 R.P.i _ 1).mp hSrc.1.1).2
  exact ⟨(Os.modPatch R.P.i).1, (Os.modPatch R.P.i).2,
    (R.P.angle ![w1.1, w1.2] 0, R.P.angle ![w1.1, w1.2] 1),
    h3c1b_mapsTo_congr hAtS hAtT (h3c1b_same_refl hAtS ((hAtS.2.1 _ R.P.i).2 hInS))
      (h3c1b_same_symm hAtT (hSkyT a b w _ _ w1 hSw)) hA.2.2⟩
private lemma h3c1b_cast_std {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x j))
    (hStd : h4RootSliceStandardAtV1 C) :
    h4RootSliceStandardAtV1 (h.symm ▸ C) := by
  subst h; exact hStd
private lemma h3c1b_cast_flat {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x j))
    (hFl : C.flat x ((false, false), false) f1CalibratedConePt = O.coneFrame x) :
    (h.symm ▸ C).flat y ((false, false), false) f1CalibratedConePt = O.coneFrame y := by
  subst h; exact hFl
private lemma h3c1b_cast_anc_symm {ι κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {r : κ → ι}
    {x y : MPt} (h : y = x) {old : H4OriginalRootAtEndpointV1 (α := α) O x}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O') (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x j))
    (hA : j6eRefRootSliceAnchoredTo r old C) :
    j6eRefRootSliceAnchoredTo r old (h ▸ (h.symm ▸ C)) := by
  subst h; exact hA
private lemma h3c1b_cast_root_x {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 a)}
    {x y : MPt} (hy : y = x) (hg0 : c.affHom.base 0 = y)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
    (hR : IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs (hg0.symm ▸ Ct)) :
    IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs
      (@Eq.rec MPt x (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x b)) (hy ▸ Ct) (c.affHom.base 0) (hg0.trans hy).symm) := by
  subst hy; subst hg0; exact hR
private lemma h3c1b_cast_cover {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {F : ι → κ → OpModSec → OpModSec}
    {rs : MPt → ι → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {y : MPt} (hg0 : h.base 0 = y)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
    (hCov : ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs
        (@Eq.rec MPt y
          (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
          Ct (h.base 0) hg0.symm)),
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w ∧
        (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      ∀ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs
        (@Eq.rec MPt y
          (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
          Ct (h.base 0) hg0.symm), h4GluedSliceWindowSlitMarkComparisonV1 R F) :
    ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs (hg0.symm ▸ Ct)),
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w ∧
        (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R F := by
  subst hg0; rcases hCov with ⟨cov, h1, h2⟩; exact ⟨cov, h1, fun R _ => h2 R⟩
private lemma h3c1b_comp_sameAt {ι κ μ α β γ : Type} [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
    {O0 : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple κ} {O2 : IndependentOperatorTuple μ}
    {ref1 : κ → ι} {ref2 : μ → κ} {x y : MPt} (h : y = x)
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O0) (fun _ => x)
      (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O0.modDom x i)}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom x b)}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)}
    {old1 : β → α} {old2 : γ → β}
    (hR2 : IsOpFiniteRefinementV2 O1 O2 ref2) (hNear2 : h4IsOpRefinementNear O1 O2 ref2 x)
    (hSame1 : h4SameOriginalRootSliceV1 C0 C1 old1)
    (hS : (∀ a, (h.symm ▸ C1).index (old2 a) = ref2 (C2.index a)) ∧
      (∀ a, y ∈ (h.symm ▸ C1).X (old2 a) ∧ C2.V a ⊆ (h.symm ▸ C1).V (old2 a)) ∧
      (∀ a, C2.X a = Set.univ) ∧
      (∀ a s, C2.standard a s = (h.symm ▸ C1).standard (old2 a) y) ∧
      (∀ s, C2.flat s = (h.symm ▸ C1).flat y) ∧
      (∀ a s q, (C2.line a).frame.line (s, q) = ((h.symm ▸ C1).line (old2 a)).frame.line (y, q)) ∧
      (∀ a s q, (C2.line a).frame.relativeSquare (s, q) =
        ((h.symm ▸ C1).line (old2 a)).frame.relativeSquare (y, q)) ∧
      (∀ a s, (C2.line a).frame.baseFrame s = ((h.symm ▸ C1).line (old2 a)).frame.baseFrame y) ∧
      ∀ a s (hs : s ∈ C2.X a) p (hp : p ∈ h1SymbolCone (C2.V a)),
        ∃ (hs₀ : y ∈ (h.symm ▸ C1).X (old2 a)) (hp₀ : p ∈ h1SymbolCone ((h.symm ▸ C1).V (old2 a)))
          (e : H1RootGermV1 O2 y (C2.index a) p ≃ H1RootGermV1 O1 y ((h.symm ▸ C1).index (old2 a)) p),
          (∀ v, h1GermAngularReadV1 (C2.line a) s hs p hp v =
            h1GermAngularReadV1 ((h.symm ▸ C1).line (old2 a)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2 y (C2.index a) p,
            ∃ L : OpModDomLiftsInto O1 y ((h.symm ▸ C1).index (old2 a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O1 y ((h.symm ▸ C1).index (old2 a)) p,
            let U := v.U ∩ O2.UOp (C2.index a)
            let W := v.W ∩ O2.modDom y (C2.index a)
            ∃ (L : OpModDomLiftsInto O2 y (C2.index a) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    (∀ b, C1.index (old2 b) = ref2 ((h ▸ C2).index b)) ∧
    (∀ s, (h ▸ C2).flat s = C1.flat x) ∧
    h4SameOriginalRootSliceV1 C0 (h ▸ C2) (old1 ∘ old2) := by
  cases h
  refine ⟨hS.1, hS.2.2.2.2.1,
    fun b => ⟨(hSame1.1 (old2 b)).1, (hS.2.1 b).2.trans (hSame1.1 (old2 b)).2⟩,
    fun b s => (hS.2.2.2.1 b s).trans (hSame1.2.1 (old2 b) x),
    fun b s q => (hS.2.2.2.2.2.2.1 b s q).trans (hSame1.2.2.1 (old2 b) x q),
    fun b s => (hS.2.2.2.2.2.2.2.1 b s).trans (hSame1.2.2.2.1 (old2 b) x),
    fun b s hs p hp => ?_⟩
  rcases hS.2.2.2.2.2.2.2.2 b s hs p hp with ⟨hs1, hp1, e1, he1R, he1F, he1B⟩
  rcases hSame1.2.2.2.2 (old2 b) x hs1 p hp1 with ⟨hs0, hp0, e0, he0R, he0F, he0B⟩
  refine ⟨hs0, hp0, e1.trans e0, fun v => (he1R v).trans (he0R (e1 v)), fun v => ?_, fun v => ?_⟩
  · rcases he1F v with ⟨L1, hL1⟩; rcases he0F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L0, hL0⟩
    exact ⟨L0, by simp [hL1, hL0]⟩
  · rcases he0B v with ⟨L0, hW0, hv0, hEq0⟩
    rcases he1B ⟨v.U ∩ O1.UOp (C1.index (old2 b)), v.W ∩ O1.modDom x (C1.index (old2 b)), L0, hW0, ⟨v.rep.val, hv0⟩⟩ with
      ⟨L1, hW1, hv1, hEq1⟩
    have hUeq : (v.U ∩ O1.UOp (C1.index (old2 b))) ∩ O2.UOp (C2.index b) = v.U ∩ O2.UOp (C2.index b) := by
      ext q; constructor
      · intro hq; exact ⟨hq.1.1, hq.2⟩
      · intro hq; exact ⟨⟨hq.1, hS.1 b ▸ (hR2.1 (C2.index b)).2.2 hq.2⟩, hq.2⟩
    have hWeq : (v.W ∩ O1.modDom x (C1.index (old2 b))) ∩ O2.modDom x (C2.index b) = v.W ∩ O2.modDom x (C2.index b) := by
      ext q; constructor
      · intro hq; exact ⟨hq.1.1, hq.2⟩
      · intro hq; exact ⟨⟨hq.1, hS.1 b ▸ hNear2.self_of_nhds.2.2.1 (C2.index b) hq.2⟩, hq.2⟩
    refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
    change e1.symm (e0.symm (Quot.mk _ v)) = _
    rw [hEq0, hEq1]
    exact Quot.sound ⟨_, _, hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl,
      hWeq.symm.subset, Subset.rfl, ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
private def h3c1b_C3Goal (Λ : ℂ)
    (ι₁ ι₂ α₁ α₂ β₂ : Type)
    [Fintype α₁]
    [Fintype α₂]
    [Fintype β₂]
    (ι₁₁ : Type) (m₁ n₁ : ℕ)
    (Q₁₁ : IndependentOperatorTuple ι₁₁)
    (O₁ : IndependentOperatorTuple ι₁)
    (O₂ : IndependentOperatorTuple ι₂)
    (L : J6eFixedMarkLegData Λ O₁ O₂)
    (Q₁₁' : IndependentOperatorTuple (Fin m₁))
    (Q₁₂' : IndependentOperatorTuple (Fin n₁))
    (r1₁ : Fin m₁ → ι₁₁)
    (r2₁ : Fin n₁ → Fin L.m)
    (c₁ : OpPhysicalComparison (Fin m₁) (Fin n₁))
    (ρ_tr : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (φ ψ : Point → Point)
    (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
    (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₁ (c₁.affHom.base 0))
    (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) O₂ (c₁.affHom.base 0)) : Prop :=
    let x₂ : MPt := c₁.affHom.base 0
    ∃ (h_tau2_r : CalibratedAffineHom (Fin n₁) (Fin L.n))
      (h_from_r2 : CalibratedAffineHom (Fin n₁) (Fin L.m))
      (k_tr_pb k_tr_x2 : ℕ)
      (C_tr_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb) (fun _ : MPt => Q₁₂')
        (fun _ => c₁.affHom.base 0)
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₂'.modDom (c₁.affHom.base 0) j))
      (C_tr_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb)
        (fun _ : MPt => h4ReindexPointV1 Q₁₂' c₁.affHom.base)
        (fun _ => (0 : MPt))
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 Q₁₂' c₁.affHom.base).modDom 0 j))
      (C_tr_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_x2) (fun _ : MPt => L.tgtObj)
        (fun _ => h_tau2_r.base (c₁.affHom.base 0))
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L.tgtObj.modDom (h_tau2_r.base (c₁.affHom.base 0)) b))
      (M_tr : h4HasSliceGluedModuleMapsV1
        (h4ReindexPointV1 Q₁₂' c₁.affHom.base) L.tgtObj
        { h_tau2_r with base := fun u => h_tau2_r.base (c₁.affHom.base u) }
        (fun u b => L.cTo.kOp (r2₁ u) b)
        (fun u1 u2 b1 b2 => L.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2)
        C_tr_pb C_tr_tgt)
      (m_tr1 n_tr1 : ℕ)
      (Q₁₁_top : IndependentOperatorTuple (Fin m_tr1))
      (Q₂₂_top : IndependentOperatorTuple (Fin n_tr1))
      (p1_tr : Fin m_tr1 → Fin m₁) (p2_tr : Fin n_tr1 → Fin L.n)
      (mid_tr : Fin n_tr1 → Fin n₁)
      (h_from1_top : CalibratedAffineHom (Fin m_tr1) (Fin m₁))
      (h_to2_top : CalibratedAffineHom (Fin L.n) (Fin n_tr1))
      (c_tr_top : OpPhysicalComparison (Fin m_tr1) (Fin n_tr1))
      (k_tr_t1 k_tr_t2 : ℕ)
      (Cs_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t1) (fun _ : MPt => Q₁₁_top)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_top.modDom 0 a))
      (Ct_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t2) (fun _ : MPt => Q₂₂_top)
        (fun _ => c_tr_top.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_top.modDom (c_tr_top.affHom.base 0) b)),
      let FMod_tr := Classical.choose (Classical.choose_spec M_tr)
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂') (opToCalibratedAffine L.tgtObj) h_tau2_r ∧
      h_tau2_r.base = L.cTo.affHom.base ∧
      h_from_r2.base = id ∧ h_from_r2.Vsrc = Q₁₂'.UY ∧ h_from_r2.f = (fun p => (r2₁ p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂') (opToCalibratedAffine L.srcObj) h_from_r2 ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine Q₁₂') (opToCalibratedAffine L.tgtObj)
        h_tau2_r (h4CompAffHom (opToCalibratedAffine L.srcObj) h_from_r2 L.cTo.affHom) ∧
      j6eRefRootSliceAnchoredTo (L.srcRef ∘ r2₁) old₁₂ C_tr_x2 ∧
      j6eTransportedRootAt C_tr_x2 C_tr_pb ∧
      (∃ htg0 : h_tau2_r.base (c₁.affHom.base 0) = x₂,
        j6eRefRootSliceAnchoredTo L.tgtRef old₂₂ (htg0 ▸ C_tr_tgt)) ∧
      IsIndependentOperatorObjectV2 Λ Q₁₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_top ∧
      IsOpFiniteRefinementV2 Q₁₁' Q₁₁_top p1_tr ∧
      IsOpFiniteRefinementV2 L.tgtObj Q₂₂_top p2_tr ∧
      IsOpFiniteRefinementV2 Q₁₁ Q₁₁_top (r1₁ ∘ p1_tr) ∧
      IsOpFiniteRefinementV2 O₂ Q₂₂_top (L.tgtRef ∘ p2_tr) ∧
      h4HasLocalSkyModuleDataV1 Q₂₂_top x₂ ∧
      h4IsOpRefinementNear O₂ Q₂₂_top (L.tgtRef ∘ p2_tr) x₂ ∧
      h_from1_top.base = id ∧ h_from1_top.Vsrc = Q₁₁_top.UY ∧ h_from1_top.f = (fun p => (p1_tr p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₁₁') h_from1_top ∧
      h_to2_top.base = id ∧ h_to2_top.Vtgt = Q₂₂_top.UY ∧ h_to2_top.fInv = (fun p => (p2_tr p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine L.tgtObj) (opToCalibratedAffine Q₂₂_top) h_to2_top ∧
      (∀ a b z j, AtlasInChart L.tgtObj.OY (L.tgtObj.Q x₂ a b z) j →
        atlasCoord L.tgtObj.phiY (L.tgtObj.Q x₂ a b z) j ∈ h_to2_top.Vsrc j) ∧
      c_tr_top.spin = c₁.spin ∧
      c_tr_top.affHom.base = (fun u => L.cTo.affHom.base (c₁.affHom.base u)) ∧
      j6eCompDomainGuard Q₁₁' Q₁₂' c₁.affHom L.srcObj L.tgtObj L.cTo.affHom
        Q₁₁_top Q₂₂_top c_tr_top.affHom p1_tr mid_tr (r2₁ ∘ mid_tr) p2_tr ∧
      (∀ a b, c_tr_top.kOp a b = L.cTo.kOp (r2₁ (mid_tr b)) (p2_tr b) ∘ c₁.kOp (p1_tr a) (mid_tr b)) ∧
      (∀ a1 a2 b1 b2, c_tr_top.TOp a1 a2 b1 b2 =
        j6CompUnit (L.cTo.kOp (r2₁ (mid_tr b1)) (p2_tr b1))
          (c₁.TOp (p1_tr a1) (p1_tr a2) (mid_tr b1) (mid_tr b2))
          (L.cTo.TOp (r2₁ (mid_tr b1)) (r2₁ (mid_tr b2)) (p2_tr b1) (p2_tr b2))) ∧
      (∀ a b, c_tr_top.FMod a b = FMod_tr (mid_tr b) (p2_tr b) ∘ c₁.FMod (p1_tr a) (mid_tr b)) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₂₂_top)
        (c_tr_top.affHom, c_tr_top.spin)
        (h4CompAffHom (opToCalibratedAffine L.tgtObj)
          (h4CompAffHom (opToCalibratedAffine Q₁₁') h_from1_top
            (h4CompAffHom (opToCalibratedAffine Q₁₂') c₁.affHom h_tau2_r))
          h_to2_top, c₁.spin) ∧
      j6eRefRootSliceAnchoredTo (r1₁ ∘ p1_tr) old₁₁ Cs_tr_top ∧
      (∃ htrt0 : c_tr_top.affHom.base 0 = x₂,
        j6eRefRootSliceAnchoredTo (L.tgtRef ∘ p2_tr) old₂₂ (htrt0 ▸ Ct_tr_top)) ∧
      IsRootedOpPhysicalComparisonV1 Q₁₁_top Q₂₂_top ρ_tr E φ ψ c_tr_top Cs_tr_top Ct_tr_top ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁') (opToCalibratedAffine L.tgtObj)
        ρ_tr E φ ψ (h4CompAffHom (opToCalibratedAffine Q₁₂') c₁.affHom h_tau2_r) c₁.spin ∧
      h4IsOpRefinementNear L.tgtObj Q₂₂_top p2_tr x₂
private lemma h3c1b_clause3
    (hRefRoot : T_h_1_refined_slit_root_slice_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hTwoPart : T_h_4c2c_moving_comp_two_part_refinement_v1)
    (hModSlit : T_h_4c2c_moving_comp_mod_slit_helper_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3c1b1 : T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1)
    (hh3c1b2 : T_j_6e_h3c1b2_restricted_leg_op_data_v1)
    {Λ : ℂ} {ι₁ ι₂ α₀ β₀ α₁ α₂ β₂ : Type}
    [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype α₂] [Fintype β₂]
    {ι₁₁ : Type} {m₁ n₁ k₁ k₂ : ℕ}
    {Q₁₁ : IndependentOperatorTuple ι₁₁}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {h : CalibratedAffineHom ι₁ ι₂} {g : CalibratedAffineHom ι₂ ι₁}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ 0}
    (L : J6eFixedMarkLegData Λ O₁ O₂)
    (W_L : Set MPt) (hF_L : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Q₁₁' : IndependentOperatorTuple (Fin m₁))
    (Q₁₂' : IndependentOperatorTuple (Fin n₁))
    (r1₁ : Fin m₁ → ι₁₁) (r2₁ : Fin n₁ → Fin L.m)
    (c₁ : OpPhysicalComparison (Fin m₁) (Fin n₁))
    (ρ₁ ρ_tr : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
    (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₁ (c₁.affHom.base 0))
    (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) O₂ (c₁.affHom.base 0))
    (Cs₁ : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k₁) (fun _ => Q₁₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁'.modDom 0 a))
    (Ct₁ : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k₂) (fun _ => Q₁₂')
      (fun _ => c₁.affHom.base 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₂'.modDom (c₁.affHom.base 0) j))
    (hQ₁₁ : IsIndependentOperatorObjectV2 Λ Q₁₁)
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hQ₁₁' : IsIndependentOperatorObjectV2 Λ Q₁₁') (hQ₁₂' : IsIndependentOperatorObjectV2 Λ Q₁₂')
    (hr1₁ : IsOpFiniteRefinementV2 Q₁₁ Q₁₁' r1₁) (hr2₁ : IsOpFiniteRefinementV2 L.srcObj Q₁₂' r2₁)
    (hFull : ∀ u1 u2 y, y ∈ L.srcObj.OY (r2₁ u1) (r2₁ u2) → y ∈ Q₁₂'.UY u1 →
      L.srcObj.phiY (r2₁ u1) (r2₁ u2) y ∈ Q₁₂'.UY u2 → y ∈ Q₁₂'.OY u1 u2)
    (hUySub : ∀ u, Q₁₂'.UY u ⊆ L.cTo.affHom.Vsrc (r2₁ u))
    (hhb : h.base = id) (hL : IsValidJ6eFixedMarkLegData Λ O₁ O₂ h g oldS oldT L)
    (hWLo : IsOpen W_L) (h0WL : (0 : MPt) ∈ W_L)
    (hWL : ∀ x ∈ W_L,
      h4HasLocalSkyModuleDataV1 L.srcObj x ∧ h4IsOpRefinementNear O₁ L.srcObj L.srcRef x ∧
      h4HasLocalSkyModuleDataV1 L.tgtObj x ∧ h4IsOpRefinementNear O₂ L.tgtObj L.tgtRef x ∧
      h4MovingAffineClockAtV1 L.tgtObj x ∧
      h4c2c_chartsCoverSky L.srcObj x id L.cTo.affHom.Vsrc ∧
      IsAtlasNbhd L.srcObj.UY L.srcObj.OY L.srcObj.phiY L.cTo.affHom.Vsrc {p | ∃ a b z, p = L.srcObj.Q x a b z} ∧
      h4c2c_chartsCoverSky L.tgtObj x id L.cTo.affHom.Vtgt ∧
      IsAtlasNbhd L.tgtObj.UY L.tgtObj.OY L.tgtObj.phiY L.cTo.affHom.Vtgt {p | ∃ a b z, p = L.tgtObj.Q x a b z} ∧
      h4c2c_affineSkyMapAt (opToCalibratedAffine L.srcObj) (opToCalibratedAffine L.tgtObj) L.cTo.affHom x ∧
      L.srcObj.coneFrame x ≠ 0 ∧ L.tgtObj.coneFrame x ≠ 0 ∧
      f1IsConeLocalSystemIso (L.tgtObj.coneLocSys x) (L.srcObj.coneLocSys x) (hF_L x) ∧
      hF_L x ((false, false), false) f1CalibratedConePt * L.srcObj.coneFrame x = L.tgtObj.coneFrame x)
    (hx2WL : c₁.affHom.base 0 ∈ W_L)
    (hSat : ∀ (s t : Bool) (z : ℂ × ℂ), ∃ k : Fin L.n,
      let τ := L.tgtObj.modPatch k
      let p := L.tgtObj.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
      (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart L.tgtObj.OY p k ∧
      ((∃ s' t' z', AtlasSame L.tgtObj.OY L.tgtObj.phiY (L.tgtObj.Q (c₁.affHom.base 0) s' t' z') p) →
        atlasCoord L.tgtObj.phiY p k ∈ L.cTo.affHom.Vtgt k))
    (hSky1 : h4HasLocalSkyModuleDataV1 O₁ (c₁.affHom.base 0))
    (hSky2 : h4HasLocalSkyModuleDataV1 O₂ (c₁.affHom.base 0))
    (hSkyQ12' : h4HasLocalSkyModuleDataV1 Q₁₂' (c₁.affHom.base 0))
    (hNearQ12' : h4IsOpRefinementNear L.srcObj Q₁₂' r2₁ (c₁.affHom.base 0))
    (hSrcPbO : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 L.srcObj c₁.affHom.base))
    (hSrcPbSky : h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 L.srcObj c₁.affHom.base) 0)
    (hQ12PbO : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 Q₁₂' c₁.affHom.base))
    (hQ12PbSky : h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 Q₁₂' c₁.affHom.base) 0)
    (hBallTr : ψ (c₁.affHom.base 0) ∈ Metric.ball (0 : Point) ρ_tr)
    (hAnc11 : j6eRefRootSliceAnchoredTo r1₁ old₁₁ Cs₁)
    (hAnc12 : j6eRefRootSliceAnchoredTo (L.srcRef ∘ r2₁) old₁₂ Ct₁)
    (hFl11 : Cs₁.flat 0 ((false, false), false) f1CalibratedConePt = Q₁₁'.coneFrame 0)
    (hFl12 : Ct₁.flat (c₁.affHom.base 0) ((false, false), false) f1CalibratedConePt = Q₁₂'.coneFrame (c₁.affHom.base 0))
    (hc₁ : IsRootedOpPhysicalComparisonV1 Q₁₁' Q₁₂' ρ₁ E φ ψ c₁ Cs₁ Ct₁) :
    h3c1b_C3Goal Λ ι₁ ι₂ α₁ α₂ β₂ ι₁₁ m₁ n₁ Q₁₁ O₁ O₂ L Q₁₁' Q₁₂' r1₁ r2₁ c₁ ρ_tr E φ ψ old₁₁ old₁₂ old₂₂ := by
  have hSrcO := hL.1; have hTgtO := hL.2.1; have hSrcR := hL.2.2.1; have hTgtR := hL.2.2.2.1
  have hL_t1 := hL.2.2.2.2.2.2.2.2.2.2
  have hL_t2 := hL_t1.2.2.2.2.2.2.2.2.2
  have hL_t3 := hL_t2.2.2.2.2.2.2.2.2.2
  have hcTob : L.cTo.affHom.base = id := hL_t3.2.2.2.2.2.2.1.trans hhb
  rcases hL_t3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, hcToRoot, _, _, _, _⟩
  have hLegCmp : IsCalibratedAffineComparison (opToCalibratedAffine L.srcObj) (opToCalibratedAffine L.tgtObj) L.cTo.affHom :=
    ⟨hcToRoot.1.1, by simp [hcTob], by rw [hcTob]; exact hasFDerivAt_id 0,
     hcToRoot.1.2.2.2.2.1, by simpa [hcTob] using hcToRoot.1.2.2.2.2.2.1,
     hcToRoot.1.2.2.2.2.2.2.1, hcToRoot.1.2.2.2.2.2.2.2.1, hcToRoot.1.2.2.2.2.2.2.2.2.1,
     hcToRoot.1.2.2.2.2.2.2.2.2.2.1, hcToRoot.1.2.2.2.2.2.2.2.2.2.2.1,
     hcToRoot.1.2.2.2.2.2.2.2.2.2.2.2.1, hcToRoot.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hcToRoot.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  let x₂ : MPt := c₁.affHom.base 0
  have hAtX2 := hWL x₂ hx2WL
  have hInvSky0 : ∀ a b z, ∃ a' b' z', AtlasMapsTo L.tgtObj.OY L.tgtObj.phiY L.srcObj.OY L.srcObj.phiY
      L.cTo.affHom.Vtgt L.cTo.affHom.fInv (L.tgtObj.Q 0 a b z) (L.srcObj.Q 0 a' b' z') := by
    rcases hcToRoot.2.2.2.2.2.2.2.2.2.2 with ⟨cov0, hCov0, _⟩
    have hSkyT0 := ((h3c1b_sky0 hTgtO).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3c1b_sky0 hTgtO).choose_spec.1)).1.1
    have hSurj0 := h3c1b_sky_surj_of_cover hSrcO hTgtO (by simpa [hcTob] using hSkyT0) cov0 hCov0
    intro a b z; rcases hSurj0 a b z with ⟨a', b', z', hMp⟩
    exact ⟨a', b', z', hLegCmp.2.2.2.2.2.2.2.1 _ _ (by simpa [opToCalibratedAffine, hcTob] using hMp)⟩
  have hT1 := hh3c1b1.2.1 L W_L hF_L c₁.affHom.base ρ_tr E φ ψ c₁.spin old₁₂ old₂₂
      hO₁ hO₂ hhb hL hWLo h0WL hWL hSky1 hSky2 hc₁.1.1 hx2WL hSrcPbO hSrcPbSky
      hBallTr hc₁.1.2.2.1 hc₁.1.2.2.2.1
  rcases hT1 with
    ⟨_, _, _, _, _, M_src, _, _, _, _, _, _, _, _, _, _⟩
  have hInvSkyX : ∀ a b z, ∃ a' b' z', AtlasMapsTo L.tgtObj.OY L.tgtObj.phiY L.srcObj.OY L.srcObj.phiY
      L.cTo.affHom.Vtgt L.cTo.affHom.fInv (L.tgtObj.Q x₂ a b z) (L.srcObj.Q x₂ a' b' z') := by
    have hSkyTX := (hAtX2.2.2.1.choose_spec.2.2.2 x₂ (mem_of_mem_nhds hAtX2.2.2.1.choose_spec.1)).1.1
    have hSurjX := h3c1b_sky_surj_of_cover hSrcPbO hTgtO (by simpa [hcTob] using hSkyTX)
      (Classical.choose M_src) (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M_src))).1
    intro a b z; rcases hSurjX a b z with ⟨a', b', z', hMp⟩
    exact ⟨a', b', z', hLegCmp.2.2.2.2.2.2.2.1 _ _ (by simpa [opToCalibratedAffine, h4ReindexPointV1, hcTob] using hMp)⟩
  have hT2 := hh3c1b1.2.2.1 hSrcO hQ₁₂' hr2₁ hFull
  rcases hT2 with ⟨h_from_r2, hFb, hFV, hFf, hFU, hFSh, hFC⟩
  have hT3 := hh3c1b1.2.2.2 hSrcO hTgtO hQ₁₂' hr2₁ hFull hUySub hNearQ12' hLegCmp hcTob hFb hFV hFf hFU hFSh hInvSky0 hInvSkyX
  rcases hT3 with
    ⟨h_tau2_r, hTauCmp, hTaub, hTauVs, hTauVtSub, hTauf, hTauU, hTauFInv, hTauVtX, hTauSkyAt, hTauGerm⟩
  let Q_pb := h4ReindexPointV1 Q₁₂' c₁.affHom.base
  let h2_pb : CalibratedAffineHom (Fin n₁) (Fin L.n) := { h_tau2_r with base := fun u => h_tau2_r.base (c₁.affHom.base u) }
  have h2b_eq : h2_pb.base = c₁.affHom.base := by funext u; simp [h2_pb, hTaub, hcTob]
  have h2b0 : h2_pb.base 0 = x₂ := congrFun h2b_eq 0
  have hCovPbS : h4c2c_chartsCoverSky Q_pb 0 id h2_pb.Vsrc := fun a b z => by
    have hT4 := (h3c1b_modAt hQ12PbSky).2.2.2.1 a b z
    rcases hT4 with ⟨u, h1, h2, hIn⟩
    exact ⟨u, h1, h2, hIn, by
      rw [show h2_pb.Vsrc u = Q₁₂'.UY u from congrFun hTauVs u]
      exact ((h3c1b_at hQ₁₂').2.1 u _).2 ((h3c1b_at hQ₁₂').2.2.2.2.1 _ u hIn)⟩
  have hCovPbT : h4c2c_chartsCoverSky L.tgtObj x₂ id h2_pb.Vtgt := fun a b z => by
    have hT5 := hAtX2.2.2.2.2.2.2.2.1 a b z
    rcases hT5 with ⟨j, h1, h2, hIn, hV⟩
    exact ⟨j, h1, h2, hIn, hTauVtX _ _ _ j hIn hV⟩
  have hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_pb) (opToCalibratedAffine L.tgtObj) ρ_tr E φ ψ h2_pb c₁.spin := by
    have hEvSky : ∀ᶠ u in 𝓝 (0 : MPt), h4c2c_affineSkyMapAt (opToCalibratedAffine Q_pb) (opToCalibratedAffine L.tgtObj) h2_pb u := by
      filter_upwards [hc₁.1.1.continuousAt.eventually
        (Filter.inter_mem (hWLo.mem_nhds hx2WL) hNearQ12'.eventually_nhds)] with u ⟨huW, huN⟩
      simpa [Q_pb, h2_pb, h4ReindexPointV1, opToCalibratedAffine, h4c2c_affineSkyMapAt, hTaub, hcTob] using
        hTauSkyAt (c₁.affHom.base u) (hWL (c₁.affHom.base u) huW).2.2.2.2.2.2.2.2.2.1 huN
    refine ⟨by rw [h2b_eq]; exact hc₁.1.1, by rw [h2b0]; exact hBallTr, by rw [h2b0]; exact hc₁.1.2.2.1,
      by rw [h2b_eq]; exact hc₁.1.2.2.2.1,
      ⟨fun u => ⟨(hTauCmp.2.2.2.1.1 u).1, (hTauCmp.2.2.2.1.1 u).2⟩, fun p ⟨a, b, z, hp⟩ => by
        subst hp; rcases hCovPbS a b z with ⟨u, h1, h2, hIn, hU⟩
        have hSkyQ := (hQ12PbSky.choose_spec.2.2.2 0 (mem_of_mem_nhds hQ12PbSky.choose_spec.1)).1.1
        have hSp := hSkyQ a b z _ _ (p1p1Coord (a, b) (Q_pb.modPatch u) z) (h3c1b_p1 (a, b) (Q_pb.modPatch u) z h1 h2)
        exact ⟨(u, atlasCoord Q_pb.phiY (Q_pb.Q 0 _ _ _) u), h3c1b_same_trans (h3c1b_at hQ₁₂') hSp ⟨hIn, rfl⟩, hU⟩⟩,
      ⟨fun j => hTauCmp.2.2.2.2.1.1 j, fun p ⟨a, b, z, hp⟩ => by
        subst hp; rcases hCovPbT a b z with ⟨j, h1, h2, hIn, hV⟩
        have hSkyT := (hAtX2.2.2.1.choose_spec.2.2.2 x₂ (mem_of_mem_nhds hAtX2.2.2.1.choose_spec.1)).1.1
        have hSp := hSkyT a b z _ _ (p1p1Coord (a, b) (L.tgtObj.modPatch j) z) (h3c1b_p1 (a, b) (L.tgtObj.modPatch j) z h1 h2)
        exact ⟨(j, atlasCoord L.tgtObj.phiY (L.tgtObj.Q x₂ _ _ _) j), by rw [h2b0]; exact h3c1b_same_trans (h3c1b_at hTgtO) hSp ⟨hIn, rfl⟩, hV⟩⟩,
      hTauCmp.2.2.2.2.2.1, hTauCmp.2.2.2.2.2.2.1, hTauCmp.2.2.2.2.2.2.2.1, hTauCmp.2.2.2.2.2.2.2.2.1,
      hTauCmp.2.2.2.2.2.2.2.2.2.1, hTauCmp.2.2.2.2.2.2.2.2.2.2.1, hTauCmp.2.2.2.2.2.2.2.2.2.2.2.1, hEvSky⟩
  have hK2 := hh3c1b2 (F := c₁.affHom.base) hSrcO hTgtO hQ₁₂' hr2₁ hLegCmp
    (fun b => (hTauCmp.2.2.2.2.1.1 b).1) hTauCmp.2.2.2.2.2.2.1 (fun p q h => hTauCmp.2.2.2.2.2.2.2.2.1 q p h) hTauVs hTauf
    hUySub hTauVtSub hTauU hTauFInv
    hcToRoot.2.2.2.2.1 hcToRoot.2.2.2.2.2.1 hcToRoot.2.2.2.2.2.2.1
  have hT6 := hK2
  rcases hT6 with ⟨hDt2, hk2, hT2, hC2⟩
  have hStd11 : h4RootSliceStandardAtV1 Cs₁ := by
    rcases hAnc11.2 with ⟨C, oldN, hAncC, _, _, hSame⟩
    exact hCoverAnc.2.2.2.2.2.1 hQ₁₁ (h3c1b_sky0 hQ₁₁) old₁₁ C hAncC Cs₁ oldN hSame
  have hStd12 : h4RootSliceStandardAtV1 Ct₁ := by
    rcases hAnc12.2 with ⟨C, oldN, hAncC, _, _, hSame⟩
    exact hCoverAnc.2.2.2.2.2.1 hO₁ hSky1 old₁₂ C hAncC Ct₁ oldN hSame
  let C_tr_pb := h3c1b_transport_root c₁.affHom.base Ct₁
  have hT7 := h3c1b_transport_props c₁.affHom.base Ct₁ hStd12 hFl12
  rcases hT7 with ⟨hTr12, hStdPb12, hFlPb12⟩
  have hT8 := hh3m2.1 O₂ L.tgtObj L.tgtRef x₂ old₂₂ hO₂ hTgtO hTgtR hSky2 hAtX2.2.2.1 hAtX2.2.2.2.1
  rcases hT8 with
    ⟨k_tr_x2, C_tr_tgt0, hAncTgt0, hStdTgt0, hFlTgt0⟩
  let C_tr_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_x2) (fun _ : MPt => L.tgtObj)
      (fun _ => h2_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L.tgtObj.modDom (h2_pb.base 0) b) :=
    h2b0.symm ▸ C_tr_tgt0
  have hStdTgt : h4RootSliceStandardAtV1 C_tr_tgt := h3c1b_cast_std h2b0 C_tr_tgt0 hStdTgt0
  have hFlTgt : C_tr_tgt.flat (h2_pb.base 0) ((false, false), false) f1CalibratedConePt = L.tgtObj.coneFrame (h2_pb.base 0) :=
    h3c1b_cast_flat h2b0 C_tr_tgt0 hFlTgt0
  have hM_tr : h4HasSliceGluedModuleMapsV1 Q_pb L.tgtObj h2_pb (fun u b => L.cTo.kOp (r2₁ u) b)
      (fun u1 u2 b1 b2 => L.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2) C_tr_pb C_tr_tgt :=
    hGluing Q_pb L.tgtObj h2_pb c₁.spin (fun u b => L.cTo.kOp (r2₁ u) b) hQ12PbO hTgtO hArr2 hk2
      hArr2.1.continuousAt hArr2.2.2.2.2.2.2.2.2.2.2.2.2.2 hQ12PbSky (h2b0.symm ▸ hAtX2.2.2.1)
      hCovPbS (h2b0.symm ▸ hCovPbT) (fun u1 u2 b1 b2 => L.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2) hT2
      C_tr_pb C_tr_tgt hStdPb12 hStdTgt (fun _ _ _ hq => hq.1.1) (fun _ _ _ hq => hq.1.1) hFlPb12 hFlTgt
  let c1_pb_hom : CalibratedAffineHom (Fin m₁) (Fin n₁) := { c₁.affHom with base := id }
  have hc1PbCmp : IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁') (opToCalibratedAffine Q_pb) c1_pb_hom :=
    ⟨analyticAt_id, rfl, hasFDerivAt_id 0,
     hc₁.1.2.2.2.2.1, hc₁.1.2.2.2.2.2.1, hc₁.1.2.2.2.2.2.2.1, hc₁.1.2.2.2.2.2.2.2.1,
     hc₁.1.2.2.2.2.2.2.2.2.1, hc₁.1.2.2.2.2.2.2.2.2.2.1, hc₁.1.2.2.2.2.2.2.2.2.2.2.1,
     hc₁.1.2.2.2.2.2.2.2.2.2.2.2.1, hc₁.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hc₁.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hSurj1 : ∀ a b z, ∃ a1 b1 z1, AtlasMapsTo Q₁₁'.OY Q₁₁'.phiY Q_pb.OY Q_pb.phiY c₁.affHom.Vsrc c₁.affHom.f
      (Q₁₁'.Q 0 a1 b1 z1) (Q_pb.Q 0 a b z) := by
    rcases hc₁.2.2.2.2.2.2.2.2.2.2 with ⟨cov1, hCov1, _⟩
    have hSky12 := (hSkyQ12'.choose_spec.2.2.2 x₂ (mem_of_mem_nhds hSkyQ12'.choose_spec.1)).1.1
    exact h3c1b_sky_surj_of_cover hQ₁₁' hQ₁₂' hSky12 cov1 hCov1
  have hSurj2 : ∀ a b z, ∃ a2 b2 z2, AtlasMapsTo Q_pb.OY Q_pb.phiY L.tgtObj.OY L.tgtObj.phiY h2_pb.Vsrc h2_pb.f
      (Q_pb.Q 0 a2 b2 z2) (L.tgtObj.Q (h2_pb.base 0) a b z) := by
    have hSkyT := (hAtX2.2.2.1.choose_spec.2.2.2 x₂ (mem_of_mem_nhds hAtX2.2.2.1.choose_spec.1)).1.1
    exact h3c1b_sky_surj_of_cover hQ12PbO hTgtO (h2b0.symm ▸ hSkyT)
      (Classical.choose hM_tr) (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM_tr))).1
  have hCompArr := (hAffGerm.2.2.2.1.2.2.1 (h3c1b_cal hQ₁₁') (h3c1b_cal hQ12PbO) (h3c1b_cal hTgtO)
    rfl hc1PbCmp hArr2 (fun a b z => let ⟨a', b', z', hM⟩ := hSurj1 a b z; ⟨a', b', z', hc₁.1.2.2.2.2.2.2.2.2.1 _ _ hM⟩)
    (fun a b z => let ⟨a', b', z', hM⟩ := hSurj2 a b z; ⟨a', b', z', hArr2.2.2.2.2.2.2.2.2.1 _ _ hM⟩)).1
  have hSat2 : ∀ (s t : Bool) (z : ℂ × ℂ), ∃ k : Fin L.n,
      let τ := L.tgtObj.modPatch k; let p := L.tgtObj.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
      (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧ AtlasInChart L.tgtObj.OY p k ∧
      ((∃ s' t' z', AtlasSame L.tgtObj.OY L.tgtObj.phiY (L.tgtObj.Q (h2_pb.base 0) s' t' z') p) →
        atlasCoord L.tgtObj.phiY p k ∈ h2_pb.Vtgt k) := by
    intro s t z; rcases hSat s t z with ⟨k, h1, h2, hIn, hImp⟩
    refine ⟨k, h1, h2, hIn, fun ⟨s', t', z', hSm⟩ => ?_⟩
    have hSm' : AtlasSame L.tgtObj.OY L.tgtObj.phiY (L.tgtObj.Q x₂ s' t' z')
        (L.tgtObj.Q 0 (L.tgtObj.modPatch k).1 (L.tgtObj.modPatch k).2 (p1p1Coord (s, t) (L.tgtObj.modPatch k) z)) := by
      rw [h2b0] at hSm; exact hSm
    have hV := hImp ⟨s', t', z', hSm'⟩
    have hS' := h3c1b_same_in_chart (h3c1b_at hTgtO) hSm' hIn
    rw [← hS'.2] at hV ⊢; exact hTauVtX s' t' z' k hS'.1 hV
  have hClkEv : ∀ᶠ u in 𝓝 x₂, h4MovingAffineClockAtV1 L.tgtObj u :=
    Filter.Eventually.mono (hWLo.mem_nhds hx2WL) fun u hu => (hWL u hu).2.2.2.2.1
  have hT9 := hTwoPart.2 hQ₁₁' hQ₁₂' hQ12PbO hTgtO (h2b0.symm ▸ hAtX2.2.2.1) (h2b0.symm ▸ hClkEv)
      hc₁.1 hc₁.2.2.1 (fun a b z j hj => (hc₁.2.2.2.1 a b z j hj).1) hSurj1 hArr2
      hCovPbS (h2b0.symm ▸ hCovPbT) hSurj2 hSat2 hCompArr
  rcases hT9 with
    ⟨m_tr1, n_tr1, Q₁₁_top, Q₂₂_top, p1_tr, p2_tr, mid_tr, h_from1_top, _, h_to2_top, _, g_top,
      hO1t, hO2t, hp1, hp2, hSky2t, hNear2t, hf1b, hf1V, hf1f, hf1C, _, _, _, ht2b, ht2V, ht2I, ht2C, hCovT2,
      _, _, _, hgb_top, hgArr, hgGerm, hgCovS, hgCovT, hgInvS, hDtgtF, hDovF, hD3F, hModF, hUnitF⟩
  have hT10 := hRefRoot (B := MPt) (E := MPt) (fun _ => Q₁₁') (fun _ => (0 : MPt)) Cs₁ 0 Q₁₁_top p1_tr
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_top.modDom 0 a)
      (h3c1b_at hQ₁₁') hp1 (h3c1b_near0 hp1) (h3c1b_modAt (h3c1b_sky0 hQ₁₁')) (h3c1b_modAt (h3c1b_sky0 hO1t))
      (fun a => ⟨(hO1t.1.1 a).1, (hO1t.1.1 a).2⟩) (fun a q hq => ⟨hq, (h3c1b_near0 hp1).self_of_nhds.2.2.1 a hq⟩)
  rcases hT10 with
    ⟨γ₁, fγ₁, C1', old1, hI1, hX1, hV1, hX1u, hStd1', hFl1', hL1, hSq1, hBf1, _, _, hG1⟩
  have hT11 := hRefRoot (B := MPt) (E := MPt) (fun _ => L.tgtObj) (fun _ => h2_pb.base 0) C_tr_tgt (h2_pb.base 0) Q₂₂_top p2_tr
      (fun b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_top.modDom (h2_pb.base 0) b)
      (h3c1b_at hTgtO) hp2 hNear2t (h3c1b_modAt (h2b0.symm ▸ hAtX2.2.2.1)) (h3c1b_modAt hSky2t)
      (fun b => ⟨(hO2t.1.1 b).1, (hO2t.1.1 b).2⟩) (fun b q hq => ⟨hq, (hNear2t.self_of_nhds).2.2.1 b hq⟩)
  rcases hT11 with
    ⟨γ₃, fγ₃, C3', old3, hI3, hX3, hV3, hX3u, hStd3', hFl3', hL3, hSq3, hBf3, _, _, hG3⟩
  let _ := fγ₁
  let _ := fγ₃
  have hSame1' : (∀ a, Cs₁.index (old1 a) = p1_tr (C1'.index a)) ∧
      (∀ a, (0 : MPt) ∈ Cs₁.X (old1 a) ∧ C1'.V a ⊆ Cs₁.V (old1 a)) ∧ (∀ a, C1'.X a = Set.univ) ∧
      (∀ a s, C1'.standard a s = Cs₁.standard (old1 a) 0) ∧ (∀ s, C1'.flat s = Cs₁.flat 0) ∧
      (∀ a s q, (C1'.line a).frame.line (s, q) = (Cs₁.line (old1 a)).frame.line (0, q)) ∧
      (∀ a s q, (C1'.line a).frame.relativeSquare (s, q) = (Cs₁.line (old1 a)).frame.relativeSquare (0, q)) ∧
      (∀ a s, (C1'.line a).frame.baseFrame s = (Cs₁.line (old1 a)).frame.baseFrame 0) ∧
      ∀ a s (hs : s ∈ C1'.X a) p (hp : p ∈ h1SymbolCone (C1'.V a)),
        ∃ (hs₀ : (0 : MPt) ∈ Cs₁.X (old1 a)) (hp₀ : p ∈ h1SymbolCone (Cs₁.V (old1 a)))
          (e : H1RootGermV1 Q₁₁_top 0 (C1'.index a) p ≃ H1RootGermV1 Q₁₁' 0 (Cs₁.index (old1 a)) p),
          (∀ v, h1GermAngularReadV1 (C1'.line a) s hs p hp v = h1GermAngularReadV1 (Cs₁.line (old1 a)) 0 hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 Q₁₁_top 0 (C1'.index a) p, ∃ L : OpModDomLiftsInto Q₁₁' 0 (Cs₁.index (old1 a)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 Q₁₁' 0 (Cs₁.index (old1 a)) p,
            let U := v.U ∩ Q₁₁_top.UOp (C1'.index a); let W := v.W ∩ Q₁₁_top.modDom 0 (C1'.index a)
            ∃ (L : OpModDomLiftsInto Q₁₁_top 0 (C1'.index a) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩ :=
    ⟨hI1, fun a => ⟨hX1 a, by rw [hV1 a]; exact Set.inter_subset_left⟩, hX1u, hStd1', hFl1', hL1, hSq1, hBf1,
     fun a s hs p hp => let ⟨e, he1, he2, he3⟩ := hG1 a s hs p hp; ⟨hX1 a, ⟨(hV1 a ▸ hp.1).1, hp.2⟩, e, he1, he2, he3⟩⟩
  have hSame3' : (∀ a, C_tr_tgt.index (old3 a) = p2_tr (C3'.index a)) ∧
      (∀ a, h2_pb.base 0 ∈ C_tr_tgt.X (old3 a) ∧ C3'.V a ⊆ C_tr_tgt.V (old3 a)) ∧ (∀ a, C3'.X a = Set.univ) ∧
      (∀ a s, C3'.standard a s = C_tr_tgt.standard (old3 a) (h2_pb.base 0)) ∧ (∀ s, C3'.flat s = C_tr_tgt.flat (h2_pb.base 0)) ∧
      (∀ a s q, (C3'.line a).frame.line (s, q) = (C_tr_tgt.line (old3 a)).frame.line (h2_pb.base 0, q)) ∧
      (∀ a s q, (C3'.line a).frame.relativeSquare (s, q) = (C_tr_tgt.line (old3 a)).frame.relativeSquare (h2_pb.base 0, q)) ∧
      (∀ a s, (C3'.line a).frame.baseFrame s = (C_tr_tgt.line (old3 a)).frame.baseFrame (h2_pb.base 0)) ∧
      ∀ a s (hs : s ∈ C3'.X a) p (hp : p ∈ h1SymbolCone (C3'.V a)),
        ∃ (hs₀ : h2_pb.base 0 ∈ C_tr_tgt.X (old3 a)) (hp₀ : p ∈ h1SymbolCone (C_tr_tgt.V (old3 a)))
          (e : H1RootGermV1 Q₂₂_top (h2_pb.base 0) (C3'.index a) p ≃ H1RootGermV1 L.tgtObj (h2_pb.base 0) (C_tr_tgt.index (old3 a)) p),
          (∀ v, h1GermAngularReadV1 (C3'.line a) s hs p hp v = h1GermAngularReadV1 (C_tr_tgt.line (old3 a)) (h2_pb.base 0) hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 Q₂₂_top (h2_pb.base 0) (C3'.index a) p, ∃ L : OpModDomLiftsInto L.tgtObj (h2_pb.base 0) (C_tr_tgt.index (old3 a)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 L.tgtObj (h2_pb.base 0) (C_tr_tgt.index (old3 a)) p,
            let U := v.U ∩ Q₂₂_top.UOp (C3'.index a); let W := v.W ∩ Q₂₂_top.modDom (h2_pb.base 0) (C3'.index a)
            ∃ (L : OpModDomLiftsInto Q₂₂_top (h2_pb.base 0) (C3'.index a) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩ :=
    ⟨hI3, fun a => ⟨hX3 a, by rw [hV3 a]; exact Set.inter_subset_left⟩, hX3u, hStd3', hFl3', hL3, hSq3, hBf3,
     fun a s hs p hp => let ⟨e, he1, he2, he3⟩ := hG3 a s hs p hp; ⟨hX3 a, ⟨(hV3 a ▸ hp.1).1, hp.2⟩, e, he1, he2, he3⟩⟩
  have hg0 : g_top.base 0 = h2_pb.base 0 := congrFun hgb_top 0
  let FMod_tr := Classical.choose (Classical.choose_spec hM_tr)
  have hMS := hModSlit (c1 := c₁) (F2 := FMod_tr) Cs₁ Ct₁ C_tr_pb C_tr_tgt C1' C3' old1 old3 hg0
    hQ₁₁' hQ₁₂' hQ12PbO hTgtO hO1t hO2t (h2b0.symm ▸ hAtX2.2.2.1) hSky2t hp1 hp2 hNear2t
    hStd11 hStdPb12 hStdTgt (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    hFl11 hFlPb12 hFlTgt hTr12 hSame1' hSame3' hc₁ hArr2 hk2 hT2 hC2 (Or.inl ⟨hM_tr, rfl⟩)
    hgArr hgCovS hgCovT hgInvS hDtgtF hDovF hD3F hModF hUnitF
  let c_tr_top : OpPhysicalComparison (Fin m_tr1) (Fin n_tr1) :=
    ⟨g_top, c₁.spin,
     fun a b => L.cTo.kOp (r2₁ (mid_tr b)) (p2_tr b) ∘ c₁.kOp (p1_tr a) (mid_tr b),
     fun a1 a2 b1 b2 => f1ZProd 0 0 (L.cTo.kOp (r2₁ (mid_tr b1)) (p2_tr b1) (c₁.TOp (p1_tr a1) (p1_tr a2) (mid_tr b1) (mid_tr b2)))
       (L.cTo.TOp (r2₁ (mid_tr b1)) (r2₁ (mid_tr b2)) (p2_tr b1) (p2_tr b2)),
     fun a b => FMod_tr (mid_tr b) (p2_tr b) ∘ c₁.FMod (p1_tr a) (mid_tr b)⟩
  have hConeTop : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ u in 𝓝 (0 : MPt), Q₁₁_top.coneFrame u ≠ 0 ∧ Q₂₂_top.coneFrame (g_top.base u) ≠ 0 ∧
        f1IsConeLocalSystemIso (Q₂₂_top.coneLocSys (g_top.base u)) (Q₁₁_top.coneLocSys u) (hF u) ∧
        hF u ((false, false), false) f1CalibratedConePt * Q₁₁_top.coneFrame u = Q₂₂_top.coneFrame (g_top.base u) := by
    rcases hc₁.2.2.2.2.2.2.2.2.2.1 with ⟨hF1, hEv1⟩
    refine ⟨fun u I z => hF_L (c₁.affHom.base u) I z * hF1 u I z, ?_⟩
    filter_upwards [hEv1, hc₁.1.1.continuousAt.eventually (hWLo.mem_nhds hx2WL)] with u hu1 huW
    have hWL' := (hWL (c₁.affHom.base u) huW).2.2.2.2.2.2.2.2.2.2
    have hL1q : Q₁₁_top.coneLocSys u = Q₁₁'.coneLocSys u := congrFun hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u
    have hF1q : Q₁₁_top.coneFrame u = Q₁₁'.coneFrame u := congrFun hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u
    have hL2q : Q₂₂_top.coneLocSys (g_top.base u) = L.tgtObj.coneLocSys (c₁.affHom.base u) := by
      rw [hgb_top, h2b_eq]; exact congrFun hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    have hF2q : Q₂₂_top.coneFrame (g_top.base u) = L.tgtObj.coneFrame (c₁.affHom.base u) := by
      rw [hgb_top, h2b_eq]; exact congrFun hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _
    have hLr2 : Q₁₂'.coneLocSys (c₁.affHom.base u) = L.srcObj.coneLocSys (c₁.affHom.base u) :=
      congrFun hr2₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    have hFr2 : Q₁₂'.coneFrame (c₁.affHom.base u) = L.srcObj.coneFrame (c₁.affHom.base u) :=
      congrFun hr2₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _
    refine ⟨hF1q.symm ▸ hu1.1, hF2q.symm ▸ hWL'.2.1, ?_, ?_⟩
    · rw [hL1q, hL2q]
      refine ⟨fun I z hz => let ⟨r1, hr1, h1'⟩ := hWL'.2.2.1.1 I z hz; let ⟨r2, hr2, h2'⟩ := hu1.2.2.1.1 I z hz
        ⟨min r1 r2, lt_min hr1 hr2, fun w hw hd => by dsimp only; rw [h1' w hw (lt_of_lt_of_le hd (min_le_left _ _)), h2' w hw (lt_of_lt_of_le hd (min_le_right _ _))]⟩,
        fun I z hz => mul_ne_zero (hWL'.2.2.1.2.1 I z hz) (hu1.2.2.1.2.1 I z hz),
        fun I J z hz => by
          have hU12 := hu1.2.2.1.2.2 I J z hz; rw [hLr2] at hU12
          dsimp only; rw [mul_assoc, hU12, ← mul_assoc, hWL'.2.2.1.2.2 I J z hz, mul_assoc]⟩
    · rw [hF1q, hF2q, mul_assoc, hu1.2.2.2, hFr2]; exact hWL'.2.2.2
  have hSky2tAt := hSky2t.choose_spec.2.2.2 (h2_pb.base 0) (mem_of_mem_nhds hSky2t.choose_spec.1)
  have hRootRaw : IsRootedOpPhysicalComparisonV1 Q₁₁_top Q₂₂_top ρ_tr E φ ψ c_tr_top C1' (hg0.symm ▸ C3') :=
    ⟨hgArr, h3c1b_modAt (hg0.symm ▸ hSky2t), hgCovS,
     fun a b z j hj => ⟨hg0 ▸ hgCovT a b z j (hg0 ▸ hj), fun t ht => hg0.symm ▸ (hSky2tAt.2.1 a b z t ht).1 j (hg0 ▸ hj)⟩,
     hMS.1, hMS.2.1, hMS.2.2.1, hMS.2.2.2.1, hMS.2.2.2.2.1, hConeTop,
     h3c1b_cast_cover hg0 C3' hMS.2.2.2.2.2⟩
  have hRef11 : IsOpFiniteRefinementV2 Q₁₁ Q₁₁_top (r1₁ ∘ p1_tr) := hAffGerm.1 hQ₁₁ hQ₁₁' hO1t hr1₁ hp1
  have hRef22 : IsOpFiniteRefinementV2 O₂ Q₂₂_top (L.tgtRef ∘ p2_tr) := hAffGerm.1 hO₂ hTgtO hO2t hTgtR hp2
  have hNear22 : h4IsOpRefinementNear O₂ Q₂₂_top (L.tgtRef ∘ p2_tr) x₂ :=
    hh3b2.2.2.2.1 hTgtO hp2 hAtX2.2.2.2.1 (h2b0 ▸ hNear2t)
  rcases hAnc11.2 with ⟨CsA, old1A, hAnc1A, hIdx1A, hFl1A, hSame1A⟩
  rcases hAncTgt0.2 with ⟨CtA, old2A, hAnc2A, hIdx2A, hFl2A, hSame2A⟩
  have hT12 := h3c1b_comp_sameAt rfl hp1 (h3c1b_near0 hp1) hSame1A hSame1'
  rcases hT12 with ⟨hIdx1C, hFl1C, hSame1C⟩
  have hT13 := h3c1b_comp_sameAt h2b0 hp2 (h2b0 ▸ hNear2t) hSame2A hSame3'
  rcases hT13 with ⟨hIdx2C, hFl2C, hSame2C⟩
  have hcTop0 : c_tr_top.affHom.base 0 = x₂ := hg0.trans h2b0
  have hRootRawX := h3c1b_cast_root_x h2b0 hg0 C3' hRootRaw
  have hT14 := hh3m2.2 Λ Q₁₁ O₂ Q₁₁_top Q₂₂_top (r1₁ ∘ p1_tr) (L.tgtRef ∘ p2_tr) r1₁ L.tgtRef ρ_tr E φ ψ x₂
      c_tr_top old₁₁ old₂₂ CsA CtA C1' (h2b0 ▸ C3') (old1A ∘ old1) (old2A ∘ old3) hcTop0
      hQ₁₁ hO₂ hO1t hO2t hRef11 hRef22 hSky2 (h2b0 ▸ hSky2t) hNear22 hAnc1A hAnc2A
      (fun a => by rw [Function.comp_apply, hIdx1A, hIdx1C]; rfl)
      (fun b => by rw [Function.comp_apply, hIdx2A, hIdx2C]; rfl)
      (fun s => (hFl1C s).trans (hFl1A 0)) (fun s => (hFl2C s).trans (hFl2A x₂))
      (fun _ _ h => h) (fun _ _ h => h) hSame1C hSame2C hRootRawX
  rcases hT14 with
    ⟨k_tr_t1, k_tr_t2, Cs_tr_top, Ct_tr_top0, hAncT1, hAncT2, _, _, hRootFin⟩
  have hGuardTop : j6eCompDomainGuard Q₁₁' Q₁₂' c₁.affHom L.srcObj L.tgtObj L.cTo.affHom
      Q₁₁_top Q₂₂_top c_tr_top.affHom p1_tr mid_tr (r2₁ ∘ mid_tr) p2_tr := fun a b =>
    ⟨fun q hq => (hDt2 (mid_tr b) (p2_tr b) q ((hDtgtF a b).1 hq)).1,
     fun q hq => by
      show opCompPhaseMap L.srcObj L.cTo.affHom (r2₁ (mid_tr b)) (p2_tr b) q ∈ _; rw [← (hDt2 (mid_tr b) (p2_tr b) q ((hDtgtF a b).1 hq)).2]; exact (hDtgtF a b).2.1 hq⟩
  unfold h3c1b_C3Goal
  refine ⟨h_tau2_r, h_from_r2, k₂, k_tr_x2, Ct₁, C_tr_pb, C_tr_tgt, hM_tr,
    m_tr1, n_tr1, Q₁₁_top, Q₂₂_top, p1_tr, p2_tr, mid_tr, h_from1_top, h_to2_top, c_tr_top,
    k_tr_t1, k_tr_t2, Cs_tr_top, hcTop0.symm ▸ Ct_tr_top0,
    hTauCmp, hTaub, hFb, hFV, hFf, hFC, hTauGerm, hAnc12, hTr12,
    ⟨h2b0, h3c1b_cast_anc_symm h2b0 C_tr_tgt0 hAncTgt0⟩,
    hO1t, hO2t, hp1, hp2, hRef11, hRef22, (show h4HasLocalSkyModuleDataV1 Q₂₂_top x₂ from h2b0 ▸ hSky2t), hNear22,
    hf1b, hf1V, hf1f, hf1C, ht2b, ht2V, ht2I, ht2C, (show ∀ a b z j, AtlasInChart L.tgtObj.OY (L.tgtObj.Q x₂ a b z) j → atlasCoord L.tgtObj.phiY (L.tgtObj.Q x₂ a b z) j ∈ h_to2_top.Vsrc j from h2b0 ▸ hCovT2),
    rfl, by rw [show c_tr_top.affHom.base = g_top.base from rfl, hgb_top]; funext u; simp [h2_pb, hTaub],
    hGuardTop, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ⟨hgGerm, rfl⟩,
    hAncT1, ⟨hcTop0, h3c1b_cast_anc_symm hcTop0 Ct_tr_top0 hAncT2⟩, hRootFin,
    hCompArr, (show h4IsOpRefinementNear L.tgtObj Q₂₂_top p2_tr x₂ from h2b0 ▸ hNear2t)⟩

private lemma h3c3_germ_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c3_germ_radius {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hBall : ψ (h.base 0) ∈ Metric.ball (0 : Point) δ)
    (hPhysical : IsCalibratedAffinePhysicalArrow C1 C2 ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C1 C2 δ E φ ψ h s :=
  ⟨hPhysical.1, hBall, hPhysical.2.2⟩

theorem S_j_6e_h3d_upper_s2_and_germ_v2_v1
    (hRefRoot : T_h_1_refined_slit_root_slice_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hTwoPart : T_h_4c2c_moving_comp_two_part_refinement_v1)
    (hModSlit : T_h_4c2c_moving_comp_mod_slit_helper_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3c1b1 : T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1)
    (hh3c1b2 : T_j_6e_h3c1b2_restricted_leg_op_data_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (h3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1) :
    T_j_6e_h3d_upper_s2_and_germ_v2 := by
  constructor
  · exact fun L W_L hF_L Q₁₁' Q₁₂' r1₁ r2₁ c₁ ρ₁ ρ_tr E φ ψ old₁₁ old₁₂ old₂₂ Cs₁ Ct₁
             hQ₁₁ hO₁ hO₂ hQ₁₁' hQ₁₂' hr1₁ hr2₁ hFull hUySub hhb hL hWLo h0WL hWL hx2WL hSat hSky1 hSky2
             hSkyQ12' hNearQ12' hSrcPbO hSrcPbSky hQ12PbO hQ12PbSky hBallTr hAnc11 hAnc12 hFl11 hFl12 hc₁ =>
           h3c1b_clause3 hRefRoot hAffGerm hGluing hTwoPart hModSlit hCoverAnc hh3m2 hh3b2 hh3c1b1 hh3c1b2
             L W_L hF_L Q₁₁' Q₁₂' r1₁ r2₁ c₁ ρ₁ ρ_tr E φ ψ old₁₁ old₁₂ old₂₂ Cs₁ Ct₁
             hQ₁₁ hO₁ hO₂ hQ₁₁' hQ₁₂' hr1₁ hr2₁ hFull hUySub hhb hL hWLo h0WL hWL hx2WL hSat hSky1 hSky2
             hSkyQ12' hNearQ12' hSrcPbO hSrcPbSky hQ12PbO hQ12PbSky hBallTr hAnc11 hAnc12 hFl11 hFl12 hc₁
  · intro Λ i12 n22 nM κT _ Q12 Q22 M rM hToM hFromM ST gT hN ρ ρRay E φ ψ
      hQ22 hM hrM hToMB hToMV hToMI hToMC hFromMB hFromMV hFromMC hρ hAdm22 hAdmM
      hRayObjT hRayRecT hRayAdm
    have hCal22 := h3c3_germ_cal hQ22
    have hCalM := h3c3_germ_cal hM
    have hRecM := hh3b2.2.2.1 hρ hAdmM
    rcases h3a1.1.1 hToMC hToMB hFromMC hFromMB (hFromMV.trans hToMV.symm)
        hAdm22 hAdmM with ⟨W, hWo, h0W, hPostM⟩
    rcases h57.2.1.2 Λ (Fin nM) κT (inferInstance : Fintype κT) _ ST gT
        hCalM hRecM hRayObjT hRayRecT hN ρRay E φ ψ hRayAdm with
      ⟨ρM, hρM, _, _, hEquivM, _⟩
    let δ := min ρ ρM
    have hδ : 0 < δ := lt_min hρ hρM
    refine ⟨W, δ, hWo, h0W, hδ, min_le_left _ _, ?_⟩
    intro i11 m1 n1 mF nF κS _ Q11 A B AF BF rA pA pB
      hFromA hFromFA hToFB hCan hTau hTauR c1 cTop SS gS s
    dsimp only
    intro hQ11 hA hAF hBF hrA hpA hpB hrF hSky22 hSkyM hSkyBF hNearM hNearFB hNearBF
      hCovM hCovFB hFromAB hFromAV hFromAF hFromAC hFromFAB hFromFAV hFromFAF hFromFAC
      hToFBB hToFBV hToFBI hToFBC hRec11 hRayObjS hRayRecS hc1B hTauRB hc1S
      hxW hBall hMidPhysical hTopPhysical hLocalGerm
    let hMid := h4CompAffHom (opToCalibratedAffine B) c1.affHom hTauR
    let hTop := h4CompAffHom (opToCalibratedAffine Q12) hCan hTau
    let x2 := hTop.base 0
    have hMidB : hMid.base = hTop.base := by
      change (fun u => hTauR.base (c1.affHom.base u)) = (fun u => hTau.base (hCan.base u))
      rw [hTauRB, hc1B]
    have hCal11 := h3c3_germ_cal hQ11
    have hCalA := h3c3_germ_cal hA
    have hCalAF := h3c3_germ_cal hAF
    have hCalBF := h3c3_germ_cal hBF
    rcases h3b1.2.2.1.1 Q11 A AF rA pA hFromA hFromFA hQ11 hA hAF hrA hpA
        hFromAB hFromAV hFromAF hFromAC hFromFAB hFromFAV hFromFAF hFromFAC with
      ⟨hFromF, hFromFB, hFromFV, hFromFF, hFromFC⟩
    rcases h3b1.2.2.1.2.1 Q22 M BF rM pB x2 hToM hToFB hQ22 hM hBF hrM hpB hNearM
        hToMB hToMV hToMI hToMC hCovM hToFBB hToFBV hToFBI hToFBC hCovFB with
      ⟨hToF, hToFBasis, hToFV, hToFI, hToFC, hCovF⟩
    have hMidS : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine A)
        (opToCalibratedAffine M) ρ E φ ψ hMid s := hc1S ▸ hMidPhysical
    let hLocal := h4CompAffHom (opToCalibratedAffine A) hFromFA hMid
    let hOrig := h4CompAffHom (opToCalibratedAffine Q11) hFromF hTop
    let hOrigM := h4CompAffHom (opToCalibratedAffine Q22) hOrig hToM
    have hLocalA := h3a1.1.2 hCalAF hCalA hFromFAC hFromFAB hAdmM le_rfl hMidS
    have hOrigA := h3a1.1.2 hCalAF hCal11 hFromFC hFromFB hAdm22 le_rfl hTopPhysical
    have hOrigMA := hPostM hCalAF le_rfl hOrigA.2 (by rw [hOrigA.1]; exact hxW)
    have hLocalB : hLocal.base = hTop.base := hLocalA.1.trans hMidB
    have hOrigMB : hOrigM.base = hTop.base := hOrigMA.1.trans hOrigA.1
    have hRecAF := hh3b2.2.1 hCalAF hCal11 hRec11 hFromFC hFromFB
    have hLocalShort := h3c3_germ_radius
      (show ψ (hLocal.base 0) ∈ Metric.ball (0 : Point) δ from by rw [hLocalB]; exact hBall)
      hLocalA.2
    have hOrigMShort := h3c3_germ_radius
      (show ψ (hOrigM.base 0) ∈ Metric.ball (0 : Point) δ from by rw [hOrigMB]; exact hBall)
      hOrigMA.2
    have hAgree := ((hEquivM (Fin mF) κS (inferInstance : Fintype κS)
        (opToCalibratedAffine AF) SS gS hCalAF hRecAF hRayObjS hRayRecS δ hδ
        (min_le_right ρ ρM)).2.1 hLocal hOrigM s s hLocalShort hOrigMShort
        (Filter.EventuallyEq.of_eq (hLocalB.trans hOrigMB.symm)) rfl).1
    have hMoved := h3b3.2.2.2.1 hCalAF hCalM hCalBF hLocalA.2 hOrigMA.2 hToFBC hToFBB
      (by rw [hLocalB]; exact hCovFB) hAgree
    have hCollapsed := hh3b2.2.2.2.2.1 hAF hQ22 hM hBF hrM hpB hrF
      (by rw [hOrigA.1]; exact hSky22)
      (by rw [hOrigA.1]; exact hSkyM)
      (by rw [hOrigA.1]; exact hSkyBF)
      (by rw [hOrigA.1]; exact hNearM)
      (by rw [hOrigA.1]; exact hNearFB)
      (by rw [hOrigA.1]; exact hNearBF)
      hToMB hToMV hToMI hToMC (by rw [hOrigA.1]; exact hCovM)
      hToFBB hToFBV hToFBI hToFBC (by rw [hOrigA.1]; exact hCovFB)
      hToFBasis hToFV hToFI hToFC (by rw [hOrigA.1]; exact hCovF) hOrigA.2
    have hMU_local := h3b3.1 (C₁ := opToCalibratedAffine AF)
        (C₃ := opToCalibratedAffine BF) (h₁₂ := hLocal) (h₂₃ := hToFB)
      hCalM hLocalA.2.2.2.2.2.2.2.1.1 hToFBC.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hLocalA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hToFBC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_mid := h3b3.1 (C₁ := opToCalibratedAffine AF)
        (C₃ := opToCalibratedAffine BF) (h₁₂ := hOrigM) (h₂₃ := hToFB)
      hCalM hOrigMA.2.2.2.2.2.2.2.1.1 hToFBC.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hOrigMA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hToFBC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_final := h3b3.1 (C₁ := opToCalibratedAffine AF)
        (C₃ := opToCalibratedAffine BF) (h₁₂ := hOrig) (h₂₃ := hToF)
      hCal22 hOrigA.2.2.2.2.2.2.2.1.1 hToFC.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hOrigA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hToFC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    refine ⟨hFromF, hToF, hFromFB, hFromFV, hFromFF, hFromFC, hToFBasis, hToFV, hToFI, hToFC,
      hCovF, ?_, hLocalGerm.2.trans hc1S⟩
    exact hAffGerm.2.1.2.2 hCalAF hCalBF hMU_local.1 hMU_final.2 hLocalGerm.1
      (hAffGerm.2.1.2.2 hCalAF hCalBF hMU_mid.1 hMU_final.2 hMoved hCollapsed)

end ProjectiveTwistorEinsteinGerms.Cards
end
