module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_rooted_composition_and_coherence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_valid_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_refinement_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_coherence_helper_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Ring

/-!
# Proof of S2 Milestone (`T_h_4c2c_moving_rooted_composition_and_coherence_v1`)
Slim 7-seed assembly of `h1a1`, `c1`, `h3`, `h4_v2`, `rooted_faithfulness`, `common_refinement`,
and `moving_retained_incidence_root_atlas`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Basic Operator / Atlas / Germ Helpers -/

private lemma s2_opCal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma s2_loc0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    h4HasLocalSkyModuleDataV1 O 0 := by
  have hC := s2_opCal hO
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

private lemma s2_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma s2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma s2_atlasIn_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {V : ι → Set P9Pt} {p q : ι × P9Pt}
    (hSame : AtlasSame O phi p q) (hp : AtlasIn O phi V p) : AtlasIn O phi V q := by
  rcases hp with ⟨r, hpr, hrV⟩
  exact ⟨r, s2_same_trans hAt (s2_same_symm hAt hSame) hpr, hrV⟩

private lemma s2_germ_symm_trans_mid {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1 h2 hm : CalibratedAffineHom ι κ} {s1 s2 sm : FullSpinGroup.Spin}
    (hC1 : IsCalibratedAffineObject Lam C1)
    (hArr1 : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1 s1)
    (hG1 : CalibratedAffinePhysicalArrowGermEq C1 C2 (h1, s1) (hm, sm))
    (hG2 : CalibratedAffinePhysicalArrowGermEq C1 C2 (h2, s2) (hm, sm)) :
    CalibratedAffinePhysicalArrowGermEq C1 C2 (h1, s1) (h2, s2) := by
  have hAt1 := hC1.1.1
  have hCon1 := hC1.1.2.1
  have hTor1 := hC1.2.2.2.1
  rcases hG1 with ⟨⟨hb1, W1, hNbhd1, hIn1, hMap1, hUS1⟩, hs1⟩
  rcases hG2 with ⟨⟨hb2, W2, hNbhd2, hIn2, hMap2, hUS2⟩, hs2⟩
  let W : ι → Set P9Pt := fun i => {y ∈ W1 i | AtlasIn C1.O C1.phi W2 (i, y)}
  have hW_open : ∀ i, IsOpen (W i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hy1, ⟨⟨k, yk⟩, hSame, hykW2⟩⟩
    have hOik : y ∈ C1.O i k := hSame.1
    have hCont : ContinuousAt (C1.phi i k) y :=
      (hAt1.2.2.2.1 i k).continuousOn.continuousAt ((hAt1.2.1 i k).1.mem_nhds hOik)
    have hPre : C1.phi i k ⁻¹' W2 k ∈ 𝓝 y :=
      hCont.preimage_mem_nhds ((hNbhd2.1 k).1.mem_nhds (hSame.2.symm ▸ hykW2))
    filter_upwards [(hNbhd1.1 i).1.mem_nhds hy1, (hAt1.2.1 i k).1.mem_nhds hOik, hPre]
      with z hz1 hzO hzW2
    exact ⟨hz1, ⟨(k, C1.phi i k z), ⟨hzO, rfl⟩, hzW2⟩⟩
  have hNbhd : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨hW_open i, fun y hy => (hNbhd1.1 i).2 hy.1⟩, fun p hp => ?_⟩
    rcases hNbhd1.2 p hp with ⟨q1, hSame1, hq1W1⟩
    exact ⟨q1, hSame1, hq1W1, s2_atlasIn_same hAt1 hSame1 (hNbhd2.2 p hp)⟩
  have hW_to_12 : ∀ p, AtlasIn C1.O C1.phi W p →
      AtlasIn C1.O C1.phi W1 p ∧ AtlasIn C1.O C1.phi W2 p := fun p ⟨q, hSame, hq1, hq2⟩ =>
    ⟨⟨q, hSame, hq1⟩, s2_atlasIn_same hAt1 (s2_same_symm hAt1 hSame) hq2⟩
  refine ⟨⟨hb1.trans hb2.symm, W, hNbhd,
    fun p hp => ⟨(hIn1 p (hW_to_12 p hp).1).1, (hIn2 p (hW_to_12 p hp).2).1⟩,
    fun p q hp => (hMap1 p q (hW_to_12 p hp).1).trans (hMap2 p q (hW_to_12 p hp).2).symm,
    ?_⟩, hs1.trans hs2.symm⟩
  intro i i2 j y y2 hy1 hy2 hWp hSame hInC1 hInC2
  have hW12 := hW_to_12 (i, y) hWp
  have hMap1_pt : AtlasMapsTo C1.O C1.phi C2.O C2.phi h1.Vsrc h1.f
      (i, y) (j, atlasCoord C2.phi (h1.f (i, y)) j) :=
    ⟨(i, y), s2_same_refl hAt1 ((hArr1.2.2.2.2.1.1 i).2 hy1), hy1, ⟨hInC1, rfl⟩⟩
  rcases (hMap1 (i, y) (j, atlasCoord C2.phi (h1.f (i, y)) j) hW12.1).mp hMap1_pt with
    ⟨⟨i', y'⟩, hSame_m, hy'm, hSame_img⟩
  have hInm : AtlasInChart C2.O (hm.f (i', y')) j := hSame_img.1
  obtain ⟨hu1, hsh1⟩ := hUS1 i i' j y y' hy1 hy'm hW12.1 hSame_m hInC1 hInm
  have hW2_i2 : AtlasIn C1.O C1.phi W2 (i2, y2) := s2_atlasIn_same hAt1 hSame hW12.2
  have hSame_2m : AtlasSame C1.O C1.phi (i2, y2) (i', y') :=
    s2_same_trans hAt1 (s2_same_symm hAt1 hSame) hSame_m
  obtain ⟨hu2, hsh2⟩ := hUS2 i2 i' j y2 y' hy2 hy'm hW2_i2 hSame_2m hInC2 hInm
  have hy2_eq : C1.phi i i2 y = y2 := hSame.2
  have hO2m : C1.phi i i2 y ∈ C1.O i2 i' := hy2_eq.symm ▸ hSame_2m.1
  have hc_coc : C1.c i2 i' y2 * C1.c i i2 y = C1.c i i' y := by
    rw [← hy2_eq]; exact hCon1.1.2.2 i i2 i' y hSame.1 hO2m
  have ha_coc : C1.a i i' y = C1.a i2 i' y2 + (C1.c i2 i' y2)⁻¹ * C1.a i i2 y := by
    rw [← hy2_eq]; exact hTor1.2.2 i i2 i' y hSame.1 hO2m
  refine ⟨by rw [← hu2, mul_assoc, hc_coc, hu1], ?_⟩
  rw [← hu2, ← hsh2, ← hsh1, mul_inv, ha_coc]
  ring

private lemma s2_unique_of_equiv {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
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

/-! ### 2. Anchored Endpoint Root Helpers (Clause 3b) -/

private lemma s2_anchored_std {Lam : ℂ} {ι α₀ : Type} [Fintype ι] [Fintype α₀]
    {O : IndependentOperatorTuple ι} {x : MPt}
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLoc : h4HasLocalSkyModuleDataV1 O x)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := ι × α₀) (fun _ : MPt => O) (fun _ => x)
      (fun _ i q => (∃ n : ι, (id : ι → ι) n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (hAnc : h4AnchoredEndpointRootV1 (C := old) (id : ι → ι) C) :
    h4RootSliceStandardAtV1 C := by
  rcases hRetRoot (id : ι → ι) (fun _ => x) old.atlas rfl hO hLoc
      old.standard old.rootAnalytic old.canonical old.canonicalBase
      (fun i q _ => old.cover (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1)) with
    ⟨N0, _, hV0, hX0, _, _, hStd0, _, hStdProp⟩
  intro ⟨i, a⟩ hx W hWo hWsub
  have hVeq : N0.V (i, a) = C.V (i, a) := by rw [hV0 i a, hAnc.2.1 i a]; rfl
  have hx0 : x ∈ N0.X (i, a) := by rw [hX0 i a, hVeq, ← hAnc.2.2.1 i a x]; exact hx
  have hStdEq : C.standard (i, a) x = N0.standard (i, a) x := by
    funext v d q t; rw [hAnc.2.2.2.2.2.1 i a x v d q t, hStd0 i a x v d q t]
  rw [hStdEq]
  exact hStdProp i a x hx0 W hWo (by rwa [hVeq])

private def s2_anchored_reindex {ι ν α₀ : Type} [Fintype ι] [Fintype ν] [Fintype α₀]
    {O : IndependentOperatorTuple ι} {x : MPt}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    (ref : ν → ι)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := ι × α₀) (fun _ : MPt => O) (fun _ => x)
      (fun _ i q => (∃ n : ι, (id : ι → ι) n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (hAnc : h4AnchoredEndpointRootV1 (C := old) (id : ι → ι) C) :
    H1SlitProjectiveCalibrationAtlasV1 (α := ν × α₀) (fun _ : MPt => O) (fun _ => x)
      (fun _ i q => (∃ n : ν, ref n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i) where
  index := fun p => C.index (ref p.1, p.2)
  X := fun p => C.X (ref p.1, p.2)
  V := fun p => C.V (ref p.1, p.2)
  open_base := fun p => C.open_base (ref p.1, p.2)
  open_angle := fun p => C.open_angle (ref p.1, p.2)
  standard := fun p _ => C.standard (ref p.1, p.2) x
  line := fun p =>
    let hxOf : ∀ s, s ∈ C.X (ref p.1, p.2) → x ∈ C.X (ref p.1, p.2) := fun s hs =>
      (hAnc.2.2.1 (ref p.1) p.2 x).mpr ((hAnc.2.2.1 (ref p.1) p.2 s).mp hs)
    { frame :=
        { line := fun pt => (C.line (ref p.1, p.2)).frame.line (x, pt.2)
          line_analytic := fun pt hpt => by
            have hPair : AnalyticAt ℂ (fun point : MPt × H3ModQ => (x, point.2)) pt :=
              analyticAt_const.prod analyticAt_snd
            exact AnalyticAt.comp
              (g := fun point : MPt × H3ModQ => ((C.line (ref p.1, p.2)).frame.line point) 1)
              (f := fun point : MPt × H3ModQ => (x, point.2))
              ((C.line (ref p.1, p.2)).frame.line_analytic (x, pt.2) ⟨hxOf pt.1 hpt.1, hpt.2⟩)
              hPair
          relativeSquare := fun pt => (C.line (ref p.1, p.2)).frame.relativeSquare (x, pt.2)
          relativeSquare_analytic := fun pt hpt => by
            have hPair : AnalyticAt ℂ (fun point : MPt × H3ModQ => (x, point.2)) pt :=
              analyticAt_const.prod analyticAt_snd
            exact AnalyticAt.comp
              (g := (C.line (ref p.1, p.2)).frame.relativeSquare)
              (f := fun point : MPt × H3ModQ => (x, point.2))
              ((C.line (ref p.1, p.2)).frame.relativeSquare_analytic (x, pt.2)
                ⟨hxOf pt.1 hpt.1, hpt.2⟩)
              hPair
          relativeSquare_ne := fun pt hpt =>
            (C.line (ref p.1, p.2)).frame.relativeSquare_ne (x, pt.2) ⟨hxOf pt.1 hpt.1, hpt.2⟩
          baseFrame := fun _ => (C.line (ref p.1, p.2)).frame.baseFrame x
          baseFrame_analytic := fun _ _ => analyticAt_const
          baseFrame_ne := fun s hs =>
            (C.line (ref p.1, p.2)).frame.baseFrame_ne x (hxOf s hs) }
      model := fun s hs q hq => (C.line (ref p.1, p.2)).model x (hxOf s hs) q hq
      model_reads := fun s hs q hq v hW =>
        (C.line (ref p.1, p.2)).model_reads x (hxOf s hs) q hq v hW }
  lift := fun p s hs =>
    C.lift (ref p.1, p.2) x ((hAnc.2.2.1 (ref p.1) p.2 x).mpr ((hAnc.2.2.1 (ref p.1) p.2 s).mp hs))
  cover := fun s i q ⟨⟨n, hn⟩, hq⟩ => by
    obtain ⟨⟨i', a⟩, hidx, hs, hqV⟩ := C.cover s i q ⟨⟨i, rfl⟩, hq⟩
    have hi' : i' = ref n := by
      have h1 : C.index (i', a) = i' := hAnc.1 i' a
      rw [← h1, hidx, ← hn]
    subst hi'
    exact ⟨(n, a), hidx, hs, hqV⟩
  flat := fun _ => C.flat x
  flat_iso := fun s ⟨p, hs⟩ =>
    C.flat_iso x ⟨(ref p.1, p.2),
      (hAnc.2.2.1 (ref p.1) p.2 x).mpr ((hAnc.2.2.1 (ref p.1) p.2 s).mp hs)⟩
  square := fun p1 p2 s hs q hq h1 h2 =>
    C.square (ref p1.1, p1.2) (ref p2.1, p2.2) x
      ⟨(hAnc.2.2.1 (ref p1.1) p1.2 x).mpr ((hAnc.2.2.1 (ref p1.1) p1.2 s).mp hs.1),
       (hAnc.2.2.1 (ref p2.1) p2.2 x).mpr ((hAnc.2.2.1 (ref p2.1) p2.2 s).mp hs.2)⟩
      q hq h1 h2
  angular := fun p1 p2 s hs1 hs2 U1 U2 W1 W2 hOv L1 L2 hW1 hW2 q1 q2 hq h1 h2 r1 r2 v hv =>
    C.angular (ref p1.1, p1.2) (ref p2.1, p2.2) x
      ((hAnc.2.2.1 (ref p1.1) p1.2 x).mpr ((hAnc.2.2.1 (ref p1.1) p1.2 s).mp hs1))
      ((hAnc.2.2.1 (ref p2.1) p2.2 x).mpr ((hAnc.2.2.1 (ref p2.1) p2.2 s).mp hs2))
      U1 U2 W1 W2 hOv L1 L2 hW1 hW2 q1 q2 hq h1 h2 r1 r2 v hv

private lemma s2_anchored_reindex_spec {ι ν α₀ γ : Type}
    [Fintype ι] [Fintype ν] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple ν}
    {x y : MPt} {rt : MPt → ν → H3ModQ → Prop}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    (ref : ν → ι)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := ι × α₀) (fun _ : MPt => O) (fun _ => x)
      (fun _ i q => (∃ n : ι, (id : ι → ι) n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (hAnc : h4AnchoredEndpointRootV1 (C := old) (id : ι → ι) C)
    (C' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => x) rt)
    (old1 : γ → ι × α₀)
    (hy : y = x)
    (hSame :
      (∀ a, C.index (old1 a) = ref (C'.index a)) ∧
      (∀ a, x ∈ C.X (old1 a) ∧ C'.V a ⊆ C.V (old1 a)) ∧
      (∀ a, C'.X a = Set.univ) ∧
      (∀ a s, C'.standard a s = C.standard (old1 a) x) ∧
      (∀ s, C'.flat s = C.flat x) ∧
      (∀ a s q, (C'.line a).frame.line (s, q) = (C.line (old1 a)).frame.line (x, q)) ∧
      (∀ a s q, (C'.line a).frame.relativeSquare (s, q) =
        (C.line (old1 a)).frame.relativeSquare (x, q)) ∧
      (∀ a s, (C'.line a).frame.baseFrame s = (C.line (old1 a)).frame.baseFrame x) ∧
      ∀ a s (hs : s ∈ C'.X a) p (hp : p ∈ h1SymbolCone (C'.V a)),
        ∃ (hs₀ : x ∈ C.X (old1 a)) (hp₀ : p ∈ h1SymbolCone (C.V (old1 a)))
          (e : H1RootGermV1 R x (C'.index a) p ≃ H1RootGermV1 O x (C.index (old1 a)) p),
          (∀ v, h1GermAngularReadV1 (C'.line a) s hs p hp v =
            h1GermAngularReadV1 (C.line (old1 a)) x hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 R x (C'.index a) p,
            ∃ L : OpModDomLiftsInto O x (C.index (old1 a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O x (C.index (old1 a)) p,
            let U := v.U ∩ R.UOp (C'.index a)
            let W := v.W ∩ R.modDom x (C'.index a)
            ∃ (L : OpModDomLiftsInto R x (C'.index a) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    let N := s2_anchored_reindex ref C hAnc
    let C'y : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => y) rt :=
      hy.symm ▸ C'
    let oldA : γ → ν × α₀ := fun g => (C'y.index g, (old1 g).2)
    h4AnchoredEndpointRootV1 (C := old) ref N ∧
    (∀ a, N.index (oldA a) = ref (C'y.index a)) ∧
    (∀ s, C'y.flat s = N.flat 0) ∧
    h4SameOriginalRootSliceV1 N C'y oldA := by
  subst hy
  let N := s2_anchored_reindex ref C hAnc
  let oldA : γ → ν × α₀ := fun g => (C'.index g, (old1 g).2)
  have hPair : ∀ g, (ref (oldA g).1, (oldA g).2) = old1 g := fun g => by
    apply Prod.ext
    · change ref (C'.index g) = (old1 g).1
      rw [← hSame.1 g, hAnc.1 (old1 g).1 (old1 g).2]; rfl
    · rfl
  have hNAnc : h4AnchoredEndpointRootV1 (C := old) ref N := by
    refine ⟨fun n a => hAnc.1 (ref n) a, fun n a => hAnc.2.1 (ref n) a,
      fun n a s => hAnc.2.2.1 (ref n) a s, fun _ => hAnc.2.2.2.1 y,
      fun n a s hs q hq => hAnc.2.2.2.2.1 (ref n) a y
        ((hAnc.2.2.1 (ref n) a y).mpr ((hAnc.2.2.1 (ref n) a s).mp hs)) q hq,
      fun n a _ v d q t => hAnc.2.2.2.2.2.1 (ref n) a y v d q t,
      fun n a s hs p q hp hq hX hpq v w hw =>
        hAnc.2.2.2.2.2.2 (ref n) a y
          ((hAnc.2.2.1 (ref n) a y).mpr ((hAnc.2.2.1 (ref n) a s).mp hs))
          p q hp hq hX hpq v w hw⟩
  have hNSame : h4SameOriginalRootSliceV1 N C' oldA := by
    refine ⟨fun g => ?_, fun g s => ?_, fun g s q => ?_, fun g s => ?_, fun g s hs p hp => ?_⟩
    · change (0 : MPt) ∈ C.X (ref (oldA g).1, (oldA g).2) ∧ C'.V g ⊆ C.V (ref (oldA g).1, (oldA g).2)
      rw [hPair g]
      exact ⟨(hAnc.2.2.1 (old1 g).1 (old1 g).2 0).mpr
        ((hAnc.2.2.1 (old1 g).1 (old1 g).2 y).mp (hSame.2.1 g).1), (hSame.2.1 g).2⟩
    · change C'.standard g s = C.standard (ref (oldA g).1, (oldA g).2) y
      rw [hPair g]; exact hSame.2.2.2.1 g s
    · change (C'.line g).frame.relativeSquare (s, q) =
        (C.line (ref (oldA g).1, (oldA g).2)).frame.relativeSquare (y, q)
      rw [hPair g]; exact hSame.2.2.2.2.2.2.1 g s q
    · change (C'.line g).frame.baseFrame s = (C.line (ref (oldA g).1, (oldA g).2)).frame.baseFrame y
      rw [hPair g]; exact hSame.2.2.2.2.2.2.2.1 g s
    · obtain ⟨hs₀, hp₀, e, hAng, hFwd, hBwd⟩ := hSame.2.2.2.2.2.2.2.2 g s hs p hp
      have heq : (ref (oldA g).1, (oldA g).2) = old1 g := hPair g
      have h0X : (0 : MPt) ∈ N.X (oldA g) := by
        change (0 : MPt) ∈ C.X (ref (oldA g).1, (oldA g).2)
        rw [heq]
        exact (hAnc.2.2.1 (old1 g).1 (old1 g).2 0).mpr
          ((hAnc.2.2.1 (old1 g).1 (old1 g).2 y).mp hs₀)
      have hAux : ∀ (idx1 : ι × α₀) (h1 : idx1 = old1 g)
          (h0' : (0 : MPt) ∈ C.X idx1) (hx' : y ∈ C.X idx1) (hp' : p ∈ h1SymbolCone (C.V idx1)),
          ∃ (e' : H1RootGermV1 R y (C'.index g) p ≃ H1RootGermV1 O y (C.index idx1) p),
            (∀ v, h1GermAngularReadV1 (C'.line g) s hs p hp v =
              (C.line idx1).frame.line (y, h1ProjectiveAngleV1 p)
                ((C.line idx1).model y hx' p hp' (e' v))) ∧
            (∀ v : H1RootGermRepV1 R y (C'.index g) p,
              ∃ L : OpModDomLiftsInto O y (C.index idx1) v.U v.W,
                e' (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
            ∀ v : H1RootGermRepV1 O y (C.index idx1) p,
              let U := v.U ∩ R.UOp (C'.index g)
              let W := v.W ∩ R.modDom y (C'.index g)
              ∃ (L : OpModDomLiftsInto R y (C'.index g) U W) (hW : p ∈ W)
                (hv : opModIsAnalytic 0 W v.rep.val),
                e'.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩ := by
        rintro _ rfl _ _ _
        exact ⟨e, hAng, hFwd, hBwd⟩
      have hx' : y ∈ C.X (ref (oldA g).1, (oldA g).2) := by rw [heq]; exact hs₀
      have hp' : p ∈ h1SymbolCone (N.V (oldA g)) := by
        change p ∈ h1SymbolCone (C.V (ref (oldA g).1, (oldA g).2)); rw [heq]; exact hp₀
      obtain ⟨e', hAng', hFwd', hBwd'⟩ := hAux (ref (oldA g).1, (oldA g).2) heq h0X hx' hp'
      exact ⟨h0X, hp', e', hAng', hFwd', hBwd'⟩
  exact ⟨hNAnc, fun g => by change C.index (ref (oldA g).1, (oldA g).2) = _; rw [hPair g]; exact hSame.1 g,
    fun s => hSame.2.2.2.2.1 s, hNSame⟩

/-! ### 3. Conjunction-Pruning Combinators (Clauses 2a, 2b, 3b) -/

private lemma s2_drop34 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 ∧ p28 ∧ p29 ∧ p30 ∧ p31 ∧
      p32 ∧ p33 ∧ p34) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 ∧ p28 ∧ p29 ∧ p30 ∧ p31 ∧
      p32 ∧ p33 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

private lemma s2_drop28 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    p21 p22 p23 p24 p25 p26 p27 p28 : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 ∧ p28) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

private lemma s2_elim34_3b {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 Q : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 ∧ p28 ∧ p29 ∧ p30 ∧ p31 ∧
      p32 ∧ p33 ∧ p34)
    (k : p3 → p4 → p5 → p6 → p7 → p8 → p9 → p10 → p11 → p12 → p13 → p15 → p16 → p17 → p18 → p19 →
      p22 → p23 → p27 → p31 → p32 → Q) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p15 ∧ p16 ∧ p17 ∧ p18 ∧
      p19 ∧ p21 ∧ p22 ∧ p23 ∧ p26 ∧ p27 ∧ p28 ∧ p29 ∧ p30 ∧ p31 ∧ p32 ∧ Q := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15, h16, h17, h18,
    h19, _, h21, h22, h23, _, _, h26, h27, h28, h29, h30, h31, h32, _, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15, h16, h17, h18, h19, h21,
    h22, h23, h26, h27, h28, h29, h30, h31, h32,
    k h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h15 h16 h17 h18 h19 h22 h23 h27 h31 h32⟩

private lemma s2_elim41_3b {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 Q : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧
      p17 ∧ p18 ∧ p19 ∧ p20 ∧ p21 ∧ p22 ∧ p23 ∧ p24 ∧ p25 ∧ p26 ∧ p27 ∧ p28 ∧ p29 ∧ p30 ∧ p31 ∧
      p32 ∧ p33 ∧ p34 ∧ p35 ∧ p36 ∧ p37 ∧ p38 ∧ p39 ∧ p40 ∧ p41)
    (k : p1 → p2 → p3 → p4 → p5 → p6 → p8 → p10 → p27 → p28 → p29 → p30 → p31 →
      p33 → p34 → p35 → p37 → p39 → p40 → p41 → Q) : Q := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _, h8, _, h10, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, h27, h28, h29, h30, h31, _, h33, h34, h35, _, h37, _, h39, h40, h41⟩
  exact k h1 h2 h3 h4 h5 h6 h8 h10 h27 h28 h29 h30 h31 h33 h34 h35 h37 h39 h40 h41

/-! ### 4. Main Theorem Assembly (`S_h_4c2c_moving_rooted_composition_and_coherence_v1_v1`) -/

/-- Proof of the top-level S2 milestone `T_h_4c2c_moving_rooted_composition_and_coherence_v1`. -/
theorem S_h_4c2c_moving_rooted_composition_and_coherence_v1_v1
    (hH1a1 : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hC1 : T_h_4c2c_moving_recenter_valid_helper_v1)
    (hH3 : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hH4 : T_h_4c2c_moving_comp_coherence_helper_v2)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1) :
    T_h_4c2c_moving_rooted_composition_and_coherence_v1 := by
  delta T_h_4c2c_moving_rooted_composition_and_coherence_v1
  intro calPullbackAdm uniqueCompIso sameOriginalRootAt transportedRootAt
  refine ⟨hH1a1.1, hC1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hH4⟩
  · -- Clause (2a): Actual moving-basepoint composite representative on finite refinements.
    intro Lam ι₂ ι₃ α₂₀ α₃₀ _ _ _ _ O2 O3 g2 g3 hN2 hN3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
      c2 r2₀ r3₀ C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2
    rcases hH3.1 C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2 with
      ⟨δ, hδpos, hδle, h2a⟩
    refine ⟨δ, hδpos, hδle, ?_⟩
    intro ι₁ α₁ α₂ α₃ _ _ _ _ O1 c1 r1 r2x r3x C1 C2_x2 C3_x3
      _ _ _ _ hO1 hBall hStd1 hStd2x hStd3x hr1 hr2x hr3x hFl1 hFl2x hFl3x hc1
    rcases h2a C1 C2_x2 C3_x3 hO1 hBall hStd1 hStd2x hStd3x hr1 hr2x hr3x hFl1 hFl2x hFl3x hc1 with
      ⟨K_AB, C2_pb, M2, m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
        γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, h30, hRest⟩
    exact ⟨K_AB, C2_pb, M2, m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
      γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, h30, s2_drop34 hRest⟩
  · -- Clause (2b): Direct literal module composition from supplied recentered c2_x2.
    intro Lam ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ _ _ _ O1 O2 O3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
      c1 c2_x2 r1 r2x r3x C1 C2_x2 C2_pb C3_x3
      _ _ _ _ hO1 hO2 hO3 hO2_pb hLoc3 hClock3 hStd1 hStd2x hStd2pb hStd3x hr1 hr2x hr3x
      hFl1 hFl2x hFl2pb hFl3x hTransp hc1 hc2_x2
    rcases hH3.2 C1 C2_x2 C2_pb C3_x3 hO1 hO2 hO3 hO2_pb hLoc3 hClock3 hStd1 hStd2x hStd2pb hStd3x
        hr1 hr2x hr3x hFl1 hFl2x hFl2pb hFl3x hTransp hc1 hc2_x2 with
      ⟨m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
        γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, h30, hRest⟩
    exact ⟨m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
      γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, h30, s2_drop28 hRest⟩
  · -- Clause (3a): Same-refinement normalized isomorphism, uniqueness, and central-spin separation.
    intro Lam ι₁ ι₂ ι₃ α₁ α₃ _ _ _ _ _ m n O1 O2 O3 O1' O3' h_from1 h_to3 rho3 E3 phi3 psi3
      c1 c2 c3 c_sel K_AB r1' r3' C1' C3' C3_sel'
      _ hO1' hO3' hLoc3' hStd3' hC3_eq hc3 hcsel hGerm3
    refine ⟨fun hGermSel => ?_, fun hne hEq => ?_⟩
    · have hG := s2_germ_symm_trans_mid (s2_opCal hO1') hc3.1 hGerm3 hGermSel
      have hEq := (hFaith.1 C1' C3' C3_sel' hO1' hO3' hLoc3' hStd3' hC3_eq hc3 hcsel).mpr hG
      exact s2_unique_of_equiv hFaith hO1' hO3' hc3 hEq
    · have hG := (hFaith.1 C1' C3' C3_sel' hO1' hO3' hLoc3' hStd3' hC3_eq hc3 hcsel).mp hEq
      exact hne (hG.2.symm.trans hGerm3.2)
  · -- Clause (3b): Cross-refinement completion condition over common finite refinement (O1_C, O3_C).
    intro Lam ι₂ ι₃ α₂₀ α₃₀ _ _ _ _ O2 O3 g2 g3 hN2 hN3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
      c2 r2₀ r3₀ C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2
    rcases hH1a1.2 C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2 with
      ⟨δ₁, hδ₁pos, hδ₁le, hCore1⟩
    rcases hH3.1 C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2 with
      ⟨δ₂, hδ₂pos, _, h2a⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, (min_le_left _ _).trans hδ₁le, ?_⟩
    intro ι₁ α₀ β₀ α₂ _ _ _ _ O1 c1 r2x oldS oldT C1 C2_x2 C3_x3
      _ _ _ _ _ hO1 hBall hAnc1 hAnc3 hStd2x hr2x hFl2x hc1
    have hBall₁ : psi2 (c1.affHom.base 0) ∈ Metric.ball (0 : Point) δ₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hBall) (min_le_left _ _))
    have hBall₂ : psi2 (c1.affHom.base 0) ∈ Metric.ball (0 : Point) δ₂ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hBall) (min_le_right _ _))
    rcases hCore1 C1 C2_x2 hO1 hBall₁ hc1 with ⟨_, _, _, hLoc3x, hClock3x, _⟩
    have hStd1 : h4RootSliceStandardAtV1 C1 :=
      s2_anchored_std hRetRoot hO1 (s2_loc0 hO1) oldS C1 hAnc1
    have hStd3 : h4RootSliceStandardAtV1 C3_x3 :=
      s2_anchored_std hRetRoot hO3 hLoc3x oldT C3_x3 hAnc3
    have hFl1 : C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 := by
      rw [hAnc1.2.2.2.1 0]; exact oldS.reference
    have hFl3 : C3_x3.flat (c2.affHom.base (c1.affHom.base 0))
        ((false, false), false) f1CalibratedConePt =
        O3.coneFrame (c2.affHom.base (c1.affHom.base 0)) := by
      rw [hAnc3.2.2.2.1 _]; exact oldT.reference
    rcases h2a C1 C2_x2 C3_x3 hO1 hBall₂ hStd1 hStd2x hStd3
        (fun i q hq => ⟨⟨i, rfl⟩, hq⟩) hr2x (fun k q hq => ⟨⟨k, rfl⟩, hq⟩)
        hFl1 hFl2x hFl3 hc1 with
      ⟨K_AB, C2_pb, M2, m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
        γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, h30, hA⟩
    let _ := fγ₁
    let _ := fγ₃
    refine ⟨K_AB, C2_pb, M2, m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
      γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, h30, s2_elim34_3b hA fun
        hCompArr hO1' hO3' hRef1 hRef3 hLoc3' hRef3Near hf1b hf1v hf1f hf1c
        ht3b ht3v ht3i ht3c ht3cov hSame1 hSame3 hc3s hGerm3 hc3Rooted => ?_⟩
    intro γ δB α₂B β₂B _ _ _ _ O1_B O3_B r1B r3B h_from1B h_to3B h_sel_O c_sel bsrc btgt
      CsB CtB B1 B3 oldBS oldBT
      hO1_B hO3_B hRef1B hRef3B hLoc3B hRef3NearB
      hf1Bb hf1Bv hf1Bf hf1Bc ht3Bb ht3Bv ht3Bi ht3Bc ht3Bcov
      hselArr hGermSel hAnc1B hAnc3B hIdx1B hIdx3B hFl1B hFl3B hSame1B hSame3B hcsel hCompSel
    let CsA := s2_anchored_reindex p1 C1 hAnc1
    let CtA := s2_anchored_reindex p3 C3_x3 hAnc3
    let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
      ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom (c2.affHom.base (c1.affHom.base 0)) b
    let C3'_y : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ : MPt => O3')
        (fun _ => c3.affHom.base 0) keep3 :=
      h30.symm ▸ (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ : MPt => O3')
        (fun _ => c2.affHom.base (c1.affHom.base 0)) keep3)
    let oldAS : γ₁ → Fin m × α₀ := fun g => (C1'.index g, (old1 g).2)
    let oldAT : γ₃ → Fin n × β₀ := fun g => (C3'_y.index g, (old3 g).2)
    have hSpecS := s2_anchored_reindex_spec p1 C1 hAnc1 C1' old1 rfl hSame1
    have hSpecT := s2_anchored_reindex_spec (rt := keep3) p3 C3_x3 hAnc3 C3' old3 h30 hSame3
    have hSpinSel : c_sel.spin = K_AB := hCompSel.2.symm
    rcases hCommonRef.1 oldS oldT CsA CtA CsB CtB C1' C3'_y B1 B3 oldAS oldAT oldBS oldBT
        hO1 hO3 hO1' hO3' hO1_B hO3_B hLoc3x hClock3x
        hRef1 hRef3 hRef1B hRef3B hLoc3' hLoc3B hRef3Near hRef3NearB
        hf1b hf1v hf1f hf1c ht3b ht3v ht3i ht3c ht3cov
        hf1Bb hf1Bv hf1Bf hf1Bc ht3Bb ht3Bv ht3Bi ht3Bc ht3Bcov
        (hc3s.symm ▸ hCompArr) hselArr (hc3s.symm ▸ hGerm3) hGermSel
        hSpecS.1 hSpecT.1 hAnc1B hAnc3B
        hSpecS.2.1 hSpecT.2.1 hIdx1B hIdx3B
        hSpecS.2.2.1 hSpecT.2.2.1 hFl1B hFl3B
        (fun _ _ h => h) (fun _ _ hq => by rw [h30] at hq; exact hq)
        hSpecS.2.2.2 hSpecT.2.2.2 hSame1B hSame3B
        hc3Rooted hcsel (hc3s.symm ▸ hCompSel) with
      ⟨mC, nC, O1_C, O3_C, p1A, p3A, p1B, p3B, _, _, c3_C, c_sel_C,
        γC, δC, fγC, fδC, Cs_C, Ct_C, _, _, h3C0, hselC0, hR⟩
    let _ := fγC
    let _ := fδC
    exact s2_elim41_3b hR fun hO1_C hO3_C hRef1C hRef3C hRef1AC hRef3AC hLoc3C hRef3NearC
      hc3Cs hc3Cb hc3Ck hc3CT hc3CF hcselCs hcselCb hcselCk hcselCF hc3Cr hcselCr hEqC =>
      ⟨mC, nC, O1_C, O3_C, p1A, p3A, p1B, p3B, c3_C, c_sel_C,
        γC, δC, fγC, fδC, Cs_C, Ct_C, h3C0, hselC0,
        hO1_C, hO3_C, hRef1C, hRef3C, hRef1AC, hRef3AC, hLoc3C, hRef3NearC,
        hc3Cs.trans hc3s, hc3Cb, hc3Ck, hc3CT, hc3CF,
        hcselCs.trans hSpinSel, hcselCb, hcselCk, hcselCF,
        hc3Cr, hcselCr, s2_unique_of_equiv hFaith hO1_C hO3_C hc3Cr hEqC⟩

end ProjectiveTwistorEinsteinGerms.Cards

end

