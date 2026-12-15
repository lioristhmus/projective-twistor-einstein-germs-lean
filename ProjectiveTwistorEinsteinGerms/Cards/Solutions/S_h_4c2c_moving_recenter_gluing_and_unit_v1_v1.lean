module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_gluing_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_slice_sheaf_module_maps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Proof of S2 Helper H1a2 (`T_h_4c2c_moving_recenter_gluing_and_unit_v1`)

Slim proof (6 `--uses` theorem cards, 0 warnings, standard axioms) closing:
- Constant-in-`s` root-atlas transport `C2_pb` (`transportedRootAt`),
- Direct `IsCalibratedAffinePhysicalArrow` for `h4CompAffHom`,
- Canonically recentered glued `FMod2_x2` and universal `h4GluedSliceWindowSlitMarkComparisonV1`,
- `IsRootedOpPhysicalComparisonV1` for `c2_rec`, `uniqueCompIso`, and `P = 1` consistency via
  `T_f_1_local_model_v1` commutator Poisson-bracket plus Euler-homogeneity vanishing.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Root-Atlas Transport, Gluing Cover, and Sky-Surjectivity Helpers -/

private lemma h1_opCal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1


private lemma h1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩


private lemma h1_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩


private def h1_rootFiber_fwd {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p → H1SymbolFiber O (f 0) i U W p :=
  Quot.lift (Quot.mk _) fun _ _ h => by
    cases h with
    | agree h1 => exact Quot.sound (H1SymbolFiberRel.agree h1)
    | lower v hv ha => exact Quot.sound (H1SymbolFiberRel.lower v hv ha)
    | balance P hP v w ha hb => exact Quot.sound (H1SymbolFiberRel.balance P hP v w ha hb)


private def h1_rootFiber_bwd {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolFiber O (f 0) i U W p → H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p :=
  Quot.lift (Quot.mk _) fun _ _ h => by
    cases h with
    | agree h1 => exact Quot.sound (H1SymbolFiberRel.agree h1)
    | lower v hv ha => exact Quot.sound (H1SymbolFiberRel.lower v hv ha)
    | balance P hP v w ha hb => exact Quot.sound (H1SymbolFiberRel.balance P hP v w ha hb)


private def h1_rootGerm_equiv {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (p : (ℂ × ℂ) × ℂ) :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p := by
  let toRep : H1RootGermRepV1 (h4ReindexPointV1 O f) 0 i p → H1RootGermRepV1 O (f 0) i p :=
    fun r => ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩
  let ofRep : H1RootGermRepV1 O (f 0) i p → H1RootGermRepV1 (h4ReindexPointV1 O f) 0 i p :=
    fun r => ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩
  let fwd : H1RootGermV1 (h4ReindexPointV1 O f) 0 i p → H1RootGermV1 O (f 0) i p :=
    Quot.lift (fun r => Quot.mk _ (toRep r)) fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ =>
      Quot.sound ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb,
        congrArg (h1_rootFiber_fwd O f i U W p) he⟩
  let bwd : H1RootGermV1 O (f 0) i p → H1RootGermV1 (h4ReindexPointV1 O f) 0 i p :=
    Quot.lift (fun r => Quot.mk _ (ofRep r)) fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ =>
      Quot.sound ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb,
        congrArg (h1_rootFiber_bwd O f i U W p) he⟩
  exact ⟨fwd, bwd, Quot.ind fun _ => rfl, Quot.ind fun _ => rfl⟩


private def h1_transport_root_atlas {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    {r : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => f 0) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun _ : MPt => h4ReindexPointV1 O f) (fun _ => (0 : MPt)) (fun _ j q => r (f 0) j q) where
  index := C.index
  X := fun a => if f 0 ∈ C.X a then Set.univ else ∅
  V := C.V
  open_base := fun a => by by_cases h : f 0 ∈ C.X a <;> simp [h]
  open_angle := C.open_angle
  standard := fun a _ => C.standard a (f 0)
  line := fun a =>
    let ha : ∀ s, s ∈ (if f 0 ∈ C.X a then (Set.univ : Set MPt) else ∅) → f 0 ∈ C.X a := fun s hs => by
      by_cases h : f 0 ∈ C.X a
      · exact h
      · simp [h] at hs
    { frame :=
        { line := fun pt => (C.line a).frame.line (f 0, pt.2)
          line_analytic := fun pt hpt => by
            have hPair : AnalyticAt ℂ (fun point : MPt × H3ModQ => (f 0, point.2)) pt :=
              analyticAt_const.prod analyticAt_snd
            exact AnalyticAt.comp (g := fun point : MPt × H3ModQ => ((C.line a).frame.line point) 1)
              (f := fun point : MPt × H3ModQ => (f 0, point.2))
              ((C.line a).frame.line_analytic (f 0, pt.2) ⟨ha pt.1 hpt.1, hpt.2⟩) hPair
          relativeSquare := fun pt => (C.line a).frame.relativeSquare (f 0, pt.2)
          relativeSquare_analytic := fun pt hpt => by
            have hPair : AnalyticAt ℂ (fun point : MPt × H3ModQ => (f 0, point.2)) pt :=
              analyticAt_const.prod analyticAt_snd
            exact AnalyticAt.comp (g := (C.line a).frame.relativeSquare)
              (f := fun point : MPt × H3ModQ => (f 0, point.2))
              ((C.line a).frame.relativeSquare_analytic (f 0, pt.2) ⟨ha pt.1 hpt.1, hpt.2⟩) hPair
          relativeSquare_ne := fun pt hpt =>
            (C.line a).frame.relativeSquare_ne (f 0, pt.2) ⟨ha pt.1 hpt.1, hpt.2⟩
          baseFrame := fun _ => (C.line a).frame.baseFrame (f 0)
          baseFrame_analytic := fun _ _ => analyticAt_const
          baseFrame_ne := fun s hs => (C.line a).frame.baseFrame_ne (f 0) (ha s hs) }
      model := fun s hs p hp =>
        (h1_rootGerm_equiv O f (C.index a) p).trans ((C.line a).model (f 0) (ha s hs) p hp)
      model_reads := fun s hs p hp v hv =>
        (C.line a).model_reads (f 0) (ha s hs) p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv }
  lift := fun a s hs => by
    by_cases h : f 0 ∈ C.X a
    · exact C.lift a (f 0) h
    · simp [h] at hs
  cover := fun _ j q hq => by
    obtain ⟨a, ha1, ha2, ha3⟩ := C.cover (f 0) j q hq
    exact ⟨a, ha1, by simp [ha2], ha3⟩
  flat := fun _ => C.flat (f 0)
  flat_iso := fun s ⟨a, ha⟩ => by
    by_cases h : f 0 ∈ C.X a
    · exact C.flat_iso (f 0) ⟨a, h⟩
    · simp [h] at ha
  square := fun a b s hs p hp h1 h2 => by
    have ha : f 0 ∈ C.X a := by by_cases h : f 0 ∈ C.X a; exact h; simp [h] at hs
    have hb : f 0 ∈ C.X b := by by_cases h : f 0 ∈ C.X b; exact h; simp [h] at hs
    exact C.square a b (f 0) ⟨ha, hb⟩ p hp h1 h2
  angular := fun a b s hsA hsB Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hp hpa hpb ra rb v hv => by
    have ha : f 0 ∈ C.X a := by by_cases h : f 0 ∈ C.X a; exact h; simp [h] at hsA
    have hb : f 0 ∈ C.X b := by by_cases h : f 0 ∈ C.X b; exact h; simp [h] at hsB
    exact C.angular a b (f 0) ha hb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hp hpa hpb ra rb v hv


private lemma h1_glued_cov {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct) :
    ∀ a b (z : ℂ × ℂ), ∃ R ∈ Classical.choose M, ∃ w,
      P1P1Same a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w ∧
      (![w.1, w.2] : H3ModQ) ∈ R.window :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M))).1

private lemma h1_glued_slitMark_all {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct) :
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct,
      h4GluedSliceWindowSlitMarkComparisonV1 R (Classical.choose (Classical.choose_spec M)) := by
  let FMod := Classical.choose (Classical.choose_spec M)
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M))
  have hSlitAll := hSpec.2.2.2.2.2.2.1
  have hGlueAll := hSpec.2.2.2.2.2.2.2.2.2.1
  intro R
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨Us, hLs⟩ := Cs.lift R.s 0 R.source_base
    obtain ⟨Ut, hLt⟩ := Ct.lift R.t (h.base 0) R.target_base
    have hLs' : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone (Cs.V R.s)) := by
      simpa [R.source_index] using hLs
    have hLt' : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone (Ct.V R.t)) := by
      simpa [R.target_index] using hLt
    rcases R.P.spec with ⟨_, hSrcOpen, _, _, _, _, hAngInvAn, hAng_spec, hAngInv_spec, _⟩
    let Vt : Set H3ModQ := R.window
    let Vs : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' R.window
    have hVto : IsOpen Vt := Metric.isOpen_ball
    have hVso : IsOpen Vs := hAngInvAn.continuousOn.isOpen_inter_preimage hSrcOpen hVto
    have hConeO : ∀ {V : Set H3ModQ}, IsOpen V → IsOpen (h1SymbolCone V) := fun hVo =>
      (hVo.preimage (continuous_pi fun j => by
        fin_cases j
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
    have hVsSub : Vs ⊆ R.P.source ∩ Cs.V R.s := fun u hu =>
      ⟨hu.1, by have h1 := R.in_source hu.2; rwa [(hAngInv_spec u hu.1).2] at h1⟩
    have hAngq := hAng_spec q (R.in_parent hq)
    refine ⟨Vs, Vt, Us, Ut, hVso, hVto, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
      hVsSub, Subset.rfl,
      fun u hu => ⟨(hAng_spec u (R.in_parent hu)).1, by simpa [(hAng_spec u (R.in_parent hu)).2.1] using hu⟩,
      fun u hu => hu.2,
      ⟨hLs'.1, hLs'.2.1, hLs'.2.2.1, hConeO hVso, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
        fun pt hpt => hLs'.2.2.2.2.2.1 ⟨(hVsSub hpt.1).2, hpt.2⟩,
        fun pt hpt => hLs'.2.2.2.2.2.2 pt ⟨(hVsSub hpt.1).2, hpt.2⟩⟩,
      ⟨hLt'.1, hLt'.2.1, hLt'.2.2.1, hConeO hVto, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
        fun pt hpt => hLt'.2.2.2.2.2.1 ⟨R.in_target hpt.1, hpt.2⟩,
        fun pt hpt => hLt'.2.2.2.2.2.2 pt ⟨R.in_target hpt.1, hpt.2⟩⟩⟩
  · intro q hq Vs Vt hVso hVs hVto hVt hMap hMapInv Us Ut Ls Lt Is It zs zt
      hzs hzt ps pt hps hpt hs ht v
    rcases R.P.spec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFwd_spec, _⟩
    have hFwdA : opModIsAnalytic 0 (h1SymbolCone Vt) (R.P.forward v.val) :=
      (hFwd_spec Vs Vt hVso (fun u hu => (hVs hu).1) hVto (hVt.trans R.in_parent) hMap).2.2.2.1 0 v.val v.property
    obtain ⟨hfR, hEq1, hEq2⟩ := hSlitAll R q hq Vs Vt hVso hVs hVto
      (fun u hu => ⟨R.in_parent (hVt hu), R.in_target (hVt hu)⟩) hMap
      Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v hFwdA
    have hGlue := (hGlueAll R Vs Vt hVso (fun u hu => (hVs hu).1) hVto hVt hMap hMapInv).1 0 v.val v.property
    refine ⟨hGlue.2.1, ?_⟩
    have hGerm : (Quot.mk (H1RootGermRelV1 (O := O2) (x := h.base 0) (i := R.P.j) (p := pt))
        ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨FMod R.P.i R.P.j v.val, hGlue.2.1⟩⟩ : H1RootGermV1 O2 (h.base 0) R.P.j pt) =
      Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht,
        ⟨opModSmul (O2.coneFrame (h.base 0) / O1.coneFrame 0 / R.eta R.center) (R.P.forward v.val), hfR⟩⟩ :=
      Quot.sound ⟨Ut, h1SymbolCone Vt, Lt, ht, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
        ⟨_, hfR⟩, ⟨_, hfR⟩, hGlue.1, fun _ _ _ => rfl, rfl⟩
    rw [hGerm]
    exact ⟨hEq1, hEq2⟩


private lemma h1_surj_of_cover {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (_hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : IsSkyChartCompatible O2.OY O2.phiY (O2.Q (h.base 0)))
    (hInv : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q →
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (cover : Finset (H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct))
    (hCov : ∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
      P1P1Same a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window) :
    ∀ a b z, ∃ a' b' z',
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (O2.Q (h.base 0) a b z) (O1.Q 0 a' b' z') := by
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := (h1_opCal hO2).1.1
  intro a b z
  obtain ⟨R, _, w, hSameW, hwWin⟩ := hCov a b z
  rcases R.P.spec with ⟨_, _, _, _, _, _, _, hAng, _⟩
  have hMap := (hAng ![w.1, w.2] (R.in_parent hwWin)).2.2
  have hMapInv := hInv _ _ hMap
  have hQSame := hSky2 a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w hSameW
  obtain ⟨q0, hq0s, hq0V, hq0f⟩ := hMapInv
  exact ⟨(O1.modPatch R.P.i).1, (O1.modPatch R.P.i).2, (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
    q0, h1_atlasSame_trans hAt2 hQSame hq0s, hq0V, hq0f⟩


/-! ### 2. `P = 1` Unit-Triviality Consistency via `T_f_1_local_model_v1` -/

private lemma h1_toDrop_ofDrop (m : ℤ) (A : F1DropSym) :
    f1ToDrop m (f1OfDrop m A) = A := by
  funext k y p; simp [f1ToDrop, f1OfDrop]


private lemma h1_f1ZCoord_analytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (a : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY a) ∧ f1ZIsAnalytic 1 U (f1ZCoordP a) := by
  constructor
  · refine ⟨fun d hd q _ => by
        change (if d ≤ 0 then f1DropQ0 (fun z => z.1 a) (0 - d).toNat q.1 q.2 else 0) = 0
        simp only [not_le.mpr hd, ↓reduceIte],
      hUo, hUc, fun r => ?_, fun K hKc _ => ?_⟩
    · cases r with
      | zero =>
          have hf : f1Piece (f1ToDrop 0 (f1ZCoordY a)) 0 = fun q => q.1 a := by
            funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [hf]
          exact ⟨fun _ _ => ((ContinuousLinearMap.proj a : F1Coord →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst,
            fun _ _ c _ => by simp⟩
      | succ r =>
          have hf : f1Piece (f1ToDrop 0 (f1ZCoordY a)) (r + 1) = fun _ => 0 := by
            funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [hf]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
    · obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
        (((continuous_apply a).comp continuous_fst).continuousOn)
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero =>
          have h1 : f1ToDrop 0 (f1ZCoordY a) 0 q.1 q.2 = q.1 a := by
            simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [h1]; simpa using (hM q hq).trans (le_max_left M 0)
      | succ r =>
          have h0 : f1ToDrop 0 (f1ZCoordY a) (r + 1) q.1 q.2 = 0 := by
            simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [h0, norm_zero]; positivity
  · refine ⟨fun d hd q _ => by
        change (if d ≤ 1 then f1DropQ0 (fun z => z.2 a) (1 - d).toNat q.1 q.2 else 0) = 0
        simp only [not_le.mpr hd, ↓reduceIte],
      hUo, hUc, fun r => ?_, fun K hKc _ => ?_⟩
    · cases r with
      | zero =>
          have hf : f1Piece (f1ToDrop 1 (f1ZCoordP a)) 0 = fun q => q.2 a := by
            funext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
          rw [hf]
          exact ⟨fun _ _ => ((ContinuousLinearMap.proj a : F1Coord →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd,
            fun q _ c _ => by simp [Pi.smul_apply]⟩
      | succ r =>
          have hf : f1Piece (f1ToDrop 1 (f1ZCoordP a)) (r + 1) = fun _ => 0 := by
            funext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]; intro h; omega
          rw [hf]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
    · obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
        (((continuous_apply a).comp continuous_snd).continuousOn)
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero =>
          have h1 : f1ToDrop 1 (f1ZCoordP a) 0 q.1 q.2 = q.2 a := by
            simp [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
          rw [h1]; simpa using (hM q hq).trans (le_max_left M 0)
      | succ r =>
          have h0 : f1ToDrop 1 (f1ZCoordP a) (r + 1) q.1 q.2 = 0 := by
            simp [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]; intro h; omega
          rw [h0, norm_zero]; positivity


private lemma h1_phaseToContact_diff {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    DifferentiableAt ℂ f1PhaseToContact q := by
  have hY : ∀ i : Fin 3, AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hP : ∀ i : Fin 3, AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  refine (analyticAt_pi_iff.mpr fun a => ?_).differentiableAt
  fin_cases a
  · exact hY 0
  · exact hY 1
  · exact (hP 1).div (hP 0) hq
  · exact (hP 2).div (hP 0) hq
  · exact hY 2


private lemma h1_contactToPhase_diff {x : P9Pt} {t : ℂ} :
    DifferentiableAt ℂ (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) (x, t) := by
  have hX : ∀ i : Fin 5, DifferentiableAt ℂ (fun xt : P9Pt × ℂ => xt.1 i) (x, t) := fun i =>
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).differentiableAt).comp (x, t) differentiableAt_fst
  refine DifferentiableAt.prodMk (differentiableAt_pi.mpr fun a => ?_) (differentiableAt_pi.mpr fun a => ?_)
  · fin_cases a
    · exact hX 0
    · exact hX 1
    · exact hX 4
  · fin_cases a
    · exact differentiableAt_snd
    · exact differentiableAt_snd.mul (hX 2)
    · exact differentiableAt_snd.mul (hX 3)


private lemma h1_contact_phase_inv {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  apply Prod.ext <;> ext a <;> fin_cases a <;>
    simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]


private lemma h1_phase_contact_inv (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private lemma h1_drop_unit_trivial (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {P : F1ZSym} (hPAn : f1ZIsAnalytic 0 U P) (hPFU : f1FirstUnitClass U P)
    (hU1 : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne)
    {Φ Ψ : F1PhasePt → F1PhasePt}
    (hPhiDiff : ∀ q ∈ U, DifferentiableAt ℂ Φ q)
    (hPsiDiff : ∀ q ∈ U, DifferentiableAt ℂ Ψ (Φ q))
    (hLeftInv : ∀ q ∈ U, (fun z => Ψ (Φ z)) =ᶠ[𝓝 q] id)
    (hCoordY : ∀ a : Fin 3, ∃ B : F1ZSym, f1ZIsAnalytic 0 U B ∧
      (∀ q ∈ U, f1Principal 0 B q = (Φ q).1 a) ∧
      f1ZEqOn U B (f1ZProd 0 0 (f1ZProd 0 0 P B) (f1ZAdjoint 0 P)))
    (hCoordP : ∀ a : Fin 3, ∃ B : F1ZSym, f1ZIsAnalytic 1 U B ∧
      (∀ q ∈ U, f1Principal 1 B q = (Φ q).2 a) ∧
      f1ZEqOn U B (f1ZProd 1 0 (f1ZProd 0 1 P B) (f1ZAdjoint 0 P))) :
    f1ZEqOn U P f1ZOne := by
  have h5 := hF1.2.2.2.2.2.2.2.2.2.1
  have h6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hOneAn : f1ZIsAnalytic 0 U f1ZOne := h6.2.1 U hUo hUc
  have hPAdjAn : f1ZIsAnalytic 0 U (f1ZAdjoint 0 P) := h6.2.2.2.2.2.2.2.2.1 U 0 P hPAn
  let R : F1ZSym := f1ZSub P f1ZOne
  have hRAn : f1ZIsAnalytic 0 U R := h6.2.2.2.2.2.1 U 0 P f1ZOne hPAn hOneAn
  have hPeq : f1ZEqOn U P (f1ZAdd R f1ZOne) := fun d q _ => by
    change P d q.1 q.2 = (P d q.1 q.2 - f1ZOne d q.1 q.2) + f1ZOne d q.1 q.2
    ring
  have hCommZero : ∀ {m : ℤ} {B : F1ZSym}, f1ZIsAnalytic m U B →
      f1ZEqOn U B (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P)) →
      f1ZEqOn U (f1ZProd 0 m R B) (f1ZProd m 0 B R) := by
    intro m B hBAn hBC
    have hPBAn : f1ZIsAnalytic m U (f1ZProd 0 m P B) := by
      simpa only [zero_add] using h6.2.2.2.2.2.2.2.1 U 0 m P B hPAn hBAn
    have hCommP : f1ZEqOn U (f1ZProd 0 m P B) (f1ZProd m 0 B P) := by
      have h1 : f1ZEqOn U (f1ZProd m 0 B P)
          (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P)) P) :=
        h7.1 U hUo m 0 B _ P P hBC (fun _ _ _ => rfl)
      have h2 := h7.2.2.1 U m 0 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P) P hPBAn hPAdjAn hPAn
      have h3 : f1ZEqOn U (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZProd 0 0 (f1ZAdjoint 0 P) P))
          (f1ZProd m 0 (f1ZProd 0 m P B) f1ZOne) :=
        h7.1 U hUo m 0 _ _ _ _ (fun _ _ _ => rfl) hU1
      have h4 : f1ZEqOn U (f1ZProd m 0 (f1ZProd 0 m P B) f1ZOne) (f1ZProd 0 m P B) :=
        h7.2.2.2.2.1 U m (f1ZProd 0 m P B) hPBAn
      intro d q hq
      have h2' : f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P)) P d q.1 q.2 =
          f1ZProd m 0 (f1ZProd 0 m P B) (f1ZProd 0 0 (f1ZAdjoint 0 P) P) d q.1 q.2 := by
        simpa only [add_zero] using h2 d q hq
      exact ((h1 d q hq).trans (h2'.trans ((h3 d q hq).trans (h4 d q hq)))).symm
    have hL1 := h7.1 U hUo 0 m P _ B B hPeq (fun _ _ _ => rfl)
    have hL2 := h7.2.2.2.2.2.1 0 m U hUo R f1ZOne B (fun r => (hRAn.2.2.2.1 r).1) (fun r => (hOneAn.2.2.2.1 r).1)
    have hL3 := h7.2.2.2.1 U m B hBAn
    have hR1 := h7.1 U hUo m 0 B B P _ (fun _ _ _ => rfl) hPeq
    have hR2 := h7.2.2.2.2.2.2.1 m 0 U hUo B R f1ZOne (fun r => (hRAn.2.2.2.1 r).1) (fun r => (hOneAn.2.2.2.1 r).1)
    have hR3 := h7.2.2.2.2.1 U m B hBAn
    intro d q hq
    have hEq := (hL2 d q hq).symm.trans ((hL1 d q hq).symm.trans ((hCommP d q hq).trans ((hR1 d q hq).trans (hR2 d q hq))))
    change f1ZProd 0 m R B d q.1 q.2 + f1ZProd 0 m f1ZOne B d q.1 q.2 =
        f1ZProd m 0 B R d q.1 q.2 + f1ZProd m 0 B f1ZOne d q.1 q.2 at hEq
    rw [hL3 d q hq, hR3 d q hq] at hEq
    exact add_right_cancel hEq
  have hMain : ∀ r : ℕ, 1 ≤ r → ∀ q ∈ U, P (-(r : ℤ)) q.1 q.2 = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      have hRfilt : f1InFiltration (-(r : ℤ)) U R := by
        intro d hd q hq
        change P d q.1 q.2 - f1ZOne d q.1 q.2 = 0
        by_cases hd0 : 0 < d
        · rw [hPAn.1 d hd0 q hq, hOneAn.1 d hd0 q hq, sub_self]
        · by_cases hdEq : d = 0
          · subst hdEq
            have h1 : f1ZOne 0 q.1 q.2 = 1 := by simp [f1ZOne, f1OfDrop, f1DropOne]
            rw [hPFU.2 q hq, h1, sub_self]
          · have hlt0 : d < 0 := lt_of_le_of_ne (not_lt.mp hd0) hdEq
            have h1 : 1 ≤ (-d).toNat := by omega
            have h2 : (-d).toNat < r := by omega
            have hEqd : -(((-d).toNat : ℕ) : ℤ) = d := by omega
            have hPd : P d q.1 q.2 = 0 := by
              have h := ih (-d).toNat h2 h1 q hq
              rwa [hEqd] at h
            have hOd : f1ZOne d q.1 q.2 = 0 := by
              have hle : d ≤ 0 := le_of_lt hlt0
              have hne : (0 - d).toNat ≠ 0 := by omega
              change (if d ≤ 0 then f1DropOne (0 - d).toNat q.1 q.2 else 0) = 0
              simp only [hle, ↓reduceIte, f1DropOne, hne]
            rw [hPd, hOd, sub_self]
      have hRprin : f1Principal (-(r : ℤ)) R = f1Piece (f1ToDrop 0 P) r := by
        funext z
        have hle : (-(r : ℤ)) ≤ 0 := by omega
        have hne : (0 - (-(r : ℤ))).toNat ≠ 0 := by omega
        have hOd : f1ZOne (-(r : ℤ)) z.1 z.2 = 0 := by
          change (if (-(r : ℤ)) ≤ 0 then f1DropOne (0 - (-(r : ℤ))).toNat z.1 z.2 else 0) = 0
          simp only [hle, ↓reduceIte, f1DropOne, hne]
        change P (-(r : ℤ)) z.1 z.2 - f1ZOne (-(r : ℤ)) z.1 z.2 = P (0 - (r : ℤ)) z.1 z.2
        rw [hOd, sub_zero, zero_sub]
      have hPois : ∀ {m : ℤ} {B : F1ZSym}, f1ZIsAnalytic m U B →
          f1ZEqOn U B (f1ZProd m 0 (f1ZProd 0 m P B) (f1ZAdjoint 0 P)) →
          ∀ q ∈ U, f1Poisson (f1Piece (f1ToDrop 0 P) r) (f1Principal m B) q = 0 := by
        intro m B hBAn hBC q hq
        have hC := hCommZero hBAn hBC
        have hOrdL := h5.1 U hUo (-(r : ℤ)) 0 m m (by omega) le_rfl R B hRfilt hBAn.1
        have hOrdR := h5.1 U hUo m m (-(r : ℤ)) 0 le_rfl (by omega) B R hBAn.1 hRfilt
        have hCommR : f1ZComm (-(r : ℤ)) m R B (-(r : ℤ) + m - 1) q.1 q.2 = 0 := by
          change f1ZProd (-(r : ℤ)) m R B _ q.1 q.2 - f1ZProd m (-(r : ℤ)) B R _ q.1 q.2 = 0
          rw [← hOrdL _ q hq, ← hOrdR _ q hq, hC _ q hq, sub_self]
        have hPr := (h5.2.2.1 U (-(r : ℤ)) m R B).2 q hq
        rw [hRprin] at hPr
        rw [← hPr]
        exact hCommR
      intro q hq
      have hPY : ∀ a : Fin 3, f1Poisson (f1Piece (f1ToDrop 0 P) r) (fun z => (Φ z).1 a) q = 0 := by
        intro a
        obtain ⟨B, hBAn, hBP, hBC⟩ := hCoordY a
        have hev : f1Principal 0 B =ᶠ[𝓝 q] (fun z => (Φ z).1 a) :=
          Filter.Eventually.mono (hUo.mem_nhds hq) hBP
        simpa [f1Poisson, f1DY, f1DP, Filter.EventuallyEq.fderiv_eq hev] using hPois hBAn hBC q hq
      have hPP : ∀ a : Fin 3, f1Poisson (f1Piece (f1ToDrop 0 P) r) (fun z => (Φ z).2 a) q = 0 := by
        intro a
        obtain ⟨B, hBAn, hBP, hBC⟩ := hCoordP a
        have hev : f1Principal 1 B =ᶠ[𝓝 q] (fun z => (Φ z).2 a) :=
          Filter.Eventually.mono (hUo.mem_nhds hq) hBP
        simpa [f1Poisson, f1DY, f1DP, Filter.EventuallyEq.fderiv_eq hev] using hPois hBAn hBC q hq
      let f := f1Piece (f1ToDrop 0 P) r
      let u : F1PhasePt := (fun l => f1DP l f q, fun l => -f1DY l f q)
      have huDecomp : u = ∑ l : Fin 3,
          (u.1 l • ((Pi.single l (1 : ℂ) : F1Coord), (0 : F1Coord)) +
           u.2 l • ((0 : F1Coord), (Pi.single l (1 : ℂ) : F1Coord))) := by
        apply Prod.ext <;> ext i <;> fin_cases i <;> simp [Fin.sum_univ_three]
      have hFdu : fderiv ℂ Φ q u = 0 := by
        have hPhiD := hPhiDiff q hq
        apply Prod.ext <;> ext a
        · have hProj : fderiv ℂ (fun z => (Φ z).1 a) q u = (fderiv ℂ Φ q u).1 a := by
            let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
            exact congrArg (fun M : F1PhasePt →L[ℂ] ℂ => M u) (L.hasFDerivAt.comp q hPhiD.hasFDerivAt).fderiv
          rw [← hProj, huDecomp, map_sum]
          refine (Finset.sum_congr rfl fun l _ => ?_).trans (hPY a)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          change u.1 l * f1DY l (fun z => (Φ z).1 a) q + u.2 l * f1DP l (fun z => (Φ z).1 a) q = _
          simp only [u]; ring
        · have hProj : fderiv ℂ (fun z => (Φ z).2 a) q u = (fderiv ℂ Φ q u).2 a := by
            let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
            exact congrArg (fun M : F1PhasePt →L[ℂ] ℂ => M u) (L.hasFDerivAt.comp q hPhiD.hasFDerivAt).fderiv
          rw [← hProj, huDecomp, map_sum]
          refine (Finset.sum_congr rfl fun l _ => ?_).trans (hPP a)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          change u.1 l * f1DY l (fun z => (Φ z).2 a) q + u.2 l * f1DP l (fun z => (Φ z).2 a) q = _
          simp only [u]; ring
      have hu0 : u = 0 := by
        have hCompD := ((hPsiDiff q hq).hasFDerivAt.comp q (hPhiDiff q hq).hasFDerivAt).fderiv
        have hLeftInv' : Ψ ∘ Φ =ᶠ[𝓝 q] id := hLeftInv q hq
        have hIdD : fderiv ℂ (Ψ ∘ Φ) q = ContinuousLinearMap.id ℂ F1PhasePt := by
          rw [Filter.EventuallyEq.fderiv_eq hLeftInv', fderiv_id]
        have h1 : fderiv ℂ Ψ (Φ q) (fderiv ℂ Φ q u) = u := by
          change ((fderiv ℂ Ψ (Φ q)).comp (fderiv ℂ Φ q)) u = u
          rw [← hCompD, hIdD]; rfl
        rw [hFdu, map_zero] at h1
        exact h1.symm
      have hEul := h5.2.2.2.1 (0 - (r : ℤ)) U hUc f (hPAn.2.2.2.1 r).1 (hPAn.2.2.2.1 r).2 q hq
      have hSum0 : ∑ i : Fin 3, q.2 i * f1DP i f q = 0 :=
        Finset.sum_eq_zero fun l _ => by
          have hl : f1DP l f q = 0 := congrArg (fun v : F1PhasePt => v.1 l) hu0
          rw [hl, mul_zero]
      rw [hSum0, zero_sub] at hEul
      have hne : ((-(r : ℤ) : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (-(r : ℤ)) ≠ 0 by omega)
      have hf0 : f q = 0 := (mul_eq_zero.mp hEul.symm).resolve_left hne
      simpa [f, f1Piece, f1ToDrop] using hf0
  intro d q hq
  by_cases hd0 : 0 < d
  · rw [hPAn.1 d hd0 q hq]
    change (0 : ℂ) = if d ≤ 0 then _ else 0
    simp only [not_le.mpr hd0, ↓reduceIte]
  · by_cases hdEq : d = 0
    · subst hdEq; simpa [f1ZOne, f1OfDrop, f1DropOne] using hPFU.2 q hq
    · have hle : d ≤ 0 := by omega
      have hpos : 1 ≤ (0 - d).toNat := by omega
      have hEqd : -(((0 - d).toNat : ℕ) : ℤ) = d := by omega
      have h0 : P d q.1 q.2 = 0 := by
        have h := hMain (0 - d).toNat hpos q hq
        rwa [hEqd] at h
      rw [h0]
      change (0 : ℂ) = if d ≤ 0 then f1DropOne (0 - d).toNat q.1 q.2 else 0
      have hne0 : (0 - d).toNat ≠ 0 := by omega
      simp only [hle, ↓reduceIte, f1DropOne, hne0]


private lemma h1_comp_iso_one (hF1 : T_f_1_local_model_v1) {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cA cB : OpPhysicalComparison ι κ} {P : ι → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hcA : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cA Cs Ct)
    (hAffEq : cB.affHom = cA.affHom) (_hSpinEq : cB.spin = cA.spin)
    (hkEq : cB.kOp = cA.kOp) (hTEq : cB.TOp = cA.TOp)
    (hP : OpNormalizedCompIsoV2 O1 O2 cA cB P) :
    OpNormalizedCompIsoV2 O1 O2 cA cB (fun _ _ => f1ZOne) := by
  set h := cA.affHom
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := (h1_opCal hO1).1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := (h1_opCal hO2).1.1
  have hArr := hcA.1
  have hMod2 := hcA.2.1
  have hkA := hcA.2.2.2.2.1
  have hTA := hcA.2.2.2.2.2.1
  have hFModA := hcA.2.2.2.2.2.2.2.1
  rcases hP with ⟨hGerm, W_op, hWop_prop, hWop_cov, hWop_P, hWop_T⟩
  let W_eq : ι → κ → Set F1PhasePt := fun i j =>
    {q ∈ W_op i j |
      let y := atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i
      y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j}
  have hFInvDiff : ∀ (i : ι) (j : κ) (y' : P9Pt), y' ∈ h.Vtgt j →
      AtlasInChart O1.OY (h.fInv (j, y')) i →
      (∀ᶠ w in 𝓝 y', AtlasInChart O1.OY (h.fInv (j, w)) i) ∧
      DifferentiableAt ℂ (fun w => atlasCoord O1.phiY (h.fInv (j, w)) i) y' := by
    intro i j y' hy' hIn
    obtain ⟨i', hi'Ev, hi'D⟩ := hArr.2.2.2.2.2.2.2.1.2 (j, y') hy'
    have hSame : AtlasSame O1.OY O1.phiY (i', atlasCoord O1.phiY (h.fInv (j, y')) i')
        (i, atlasCoord O1.phiY (h.fInv (j, y')) i) :=
      h1_atlasSame_trans hAt1 (h1_atlasSame_symm hAt1 ⟨hi'Ev.self_of_nhds, rfl⟩) ⟨hIn, rfl⟩
    have hOEv : ∀ᶠ w in 𝓝 y', atlasCoord O1.phiY (h.fInv (j, w)) i' ∈ O1.OY i' i :=
      hi'D.continuousAt.preimage_mem_nhds ((hAt1.2.1 i' i).1.mem_nhds hSame.1)
    have hEvIn : ∀ᶠ w in 𝓝 y', AtlasInChart O1.OY (h.fInv (j, w)) i ∧
        atlasCoord O1.phiY (h.fInv (j, w)) i = O1.phiY i' i (atlasCoord O1.phiY (h.fInv (j, w)) i') := by
      filter_upwards [hi'Ev, hOEv] with w h1 h2
      have hS := h1_atlasSame_trans hAt1 (q := (i', atlasCoord O1.phiY (h.fInv (j, w)) i'))
        (r := (i, O1.phiY i' i (atlasCoord O1.phiY (h.fInv (j, w)) i'))) ⟨h1, rfl⟩ ⟨h2, rfl⟩
      exact ⟨hS.1, hS.2⟩
    have hDphi : DifferentiableAt ℂ (O1.phiY i' i) (atlasCoord O1.phiY (h.fInv (j, y')) i') :=
      (hAt1.2.2.2.1 i' i).differentiableAt ((hAt1.2.1 i' i).1.mem_nhds hSame.1)
    exact ⟨hEvIn.mono fun _ hw => hw.1,
      (hDphi.comp y' hi'D).congr_of_eventuallyEq (hEvIn.mono fun _ hw => hw.2)⟩
  have hFDiff : ∀ (i : ι) (j : κ) (y : P9Pt), y ∈ h.Vsrc i →
      AtlasInChart O2.OY (h.f (i, y)) j →
      (∀ᶠ w in 𝓝 y, AtlasInChart O2.OY (h.f (i, w)) j) ∧
      DifferentiableAt ℂ (fun w => atlasCoord O2.phiY (h.f (i, w)) j) y := by
    intro i j y hy hIn
    obtain ⟨j', hj'Ev, hj'D⟩ := hArr.2.2.2.2.2.2.1.2 (i, y) hy
    have hSame : AtlasSame O2.OY O2.phiY (j', atlasCoord O2.phiY (h.f (i, y)) j')
        (j, atlasCoord O2.phiY (h.f (i, y)) j) :=
      h1_atlasSame_trans hAt2 (h1_atlasSame_symm hAt2 ⟨hj'Ev.self_of_nhds, rfl⟩) ⟨hIn, rfl⟩
    have hOEv : ∀ᶠ w in 𝓝 y, atlasCoord O2.phiY (h.f (i, w)) j' ∈ O2.OY j' j :=
      hj'D.continuousAt.preimage_mem_nhds ((hAt2.2.1 j' j).1.mem_nhds hSame.1)
    have hEvIn : ∀ᶠ w in 𝓝 y, AtlasInChart O2.OY (h.f (i, w)) j ∧
        atlasCoord O2.phiY (h.f (i, w)) j = O2.phiY j' j (atlasCoord O2.phiY (h.f (i, w)) j') := by
      filter_upwards [hj'Ev, hOEv] with w h1 h2
      have hS := h1_atlasSame_trans hAt2 (q := (j', atlasCoord O2.phiY (h.f (i, w)) j'))
        (r := (j, O2.phiY j' j (atlasCoord O2.phiY (h.f (i, w)) j'))) ⟨h1, rfl⟩ ⟨h2, rfl⟩
      exact ⟨hS.1, hS.2⟩
    have hDphi : DifferentiableAt ℂ (O2.phiY j' j) (atlasCoord O2.phiY (h.f (i, y)) j') :=
      (hAt2.2.2.2.1 j' j).differentiableAt ((hAt2.2.1 j' j).1.mem_nhds hSame.1)
    exact ⟨hEvIn.mono fun _ hw => hw.1,
      (hDphi.comp y hj'D).congr_of_eventuallyEq (hEvIn.mono fun _ hw => hw.2)⟩
  have hWeq_prop : ∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧ W_eq i j ⊆ W_op i j := by
    intro i j
    refine ⟨isOpen_iff_mem_nhds.mpr fun q hq => ?_, fun q hq c hc => ?_, fun _ hq => hq.1⟩
    · have hqDt : q ∈ opCompDtgt O1 O2 h i j := ((hWop_prop i j).2.2.1 hq.1).1
      have hq0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 hqDt.1
      have hDpc : DifferentiableAt ℂ f1PhaseToContact q := h1_phaseToContact_diff hq0
      have hDy := (hFInvDiff i j (f1PhaseToContact q) hqDt.2.1 hqDt.2.2.1).2
      have hYcont : ContinuousAt (fun z => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i) q :=
        hDy.continuousAt.comp hDpc.continuousAt
      have hVev : ∀ᶠ z in 𝓝 q, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i ∈ h.Vsrc i :=
        hYcont.preimage_mem_nhds ((hArr.2.2.2.2.1.1 i).1.mem_nhds hq.2.1)
      have hFev : ∀ᶠ z in 𝓝 q,
          AtlasInChart O2.OY (h.f (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i)) j :=
        hYcont.tendsto.eventually (hFDiff i j _ hq.2.1 hq.2.2).1
      filter_upwards [(hWop_prop i j).1.mem_nhds hq.1, hVev, hFev] with z hz1 hz2 hz3
      exact ⟨hz1, hz2, hz3⟩
    · have hq0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 (((hWop_prop i j).2.2.1 hq.1).1).1
      have hpc : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
        ext a; fin_cases a <;> simp [f1PhaseToContact, Pi.smul_apply, mul_div_mul_left _ _ hc]
      exact ⟨(hWop_prop i j).2.1 q hq.1 c hc, by simpa [hpc] using hq.2.1, by simpa [hpc] using hq.2.2⟩
  have hPeq1 : ∀ i j, f1ZEqOn (W_eq i j) (P i j) f1ZOne := by
    intro i j
    have hUo : IsOpen (W_eq i j) := (hWeq_prop i j).1
    have hUc : f1IsConic (W_eq i j) := (hWeq_prop i j).2.1
    have hSubOp : W_eq i j ⊆ W_op i j := (hWeq_prop i j).2.2
    have hSubDt : W_eq i j ⊆ opCompDtgt O1 O2 h i j := fun q hq => ((hWop_prop i j).2.2.1 (hSubOp hq)).1
    let Φ := opCompPhaseMap O1 h i j
    let Ψ : F1PhasePt → F1PhasePt := fun z =>
      let y := f1PhaseToContact z
      f1ContactToPhase (atlasCoord O2.phiY (h.f (i, y)) j) ((h.unit i j y)⁻¹ * z.2 0)
    have hUnitDiff : ∀ y, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
        DifferentiableAt ℂ (h.unit i j) y := by
      intro y hy hIn
      have hEv : ∀ᶠ w in 𝓝 y, w ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, w)) j :=
        Filter.inter_mem ((hArr.2.2.2.2.1.1 i).1.mem_nhds hy) (hFDiff i j y hy hIn).1
      exact (hArr.2.2.2.2.2.2.2.2.2.2.1 i j).1.differentiableAt hEv
    have hPhiDiff : ∀ q ∈ W_eq i j, DifferentiableAt ℂ Φ q := fun q hq => by
      have hqDt := hSubDt hq
      have hq0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 hqDt.1
      have hDy := (hFInvDiff i j (f1PhaseToContact q) hqDt.2.1 hqDt.2.2.1).2.comp q (h1_phaseToContact_diff hq0)
      have hDu := (hUnitDiff _ hq.2.1 hq.2.2).comp q hDy
      have hDt := hDu.mul ((differentiableAt_apply 0 _).comp q differentiableAt_snd)
      exact h1_contactToPhase_diff.comp q (hDy.prodMk hDt)
    have hPsiDiff : ∀ q ∈ W_eq i j, DifferentiableAt ℂ Ψ (Φ q) := fun q hq => by
      have hqDt := hSubDt hq
      have hq0 : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 hqDt.1
      set y := atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i
      have hu_ne : h.unit i j y ≠ 0 := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hq.2.1 hq.2.2).1
      have hPhi0 : (Φ q).2 0 ≠ 0 := mul_ne_zero hu_ne hq0
      have hPhiY : f1PhaseToContact (Φ q) = y := h1_phase_contact_inv y hPhi0
      have hDpc := h1_phaseToContact_diff hPhi0
      have hDf := (hFDiff i j y hq.2.1 hq.2.2).2
      have hDf' : DifferentiableAt ℂ (fun w => atlasCoord O2.phiY (h.f (i, w)) j) (f1PhaseToContact (Φ q)) := by
        rwa [hPhiY]
      have hDu' : DifferentiableAt ℂ (h.unit i j) (f1PhaseToContact (Φ q)) := by
        rw [hPhiY]; exact hUnitDiff y hq.2.1 hq.2.2
      have hDt : DifferentiableAt ℂ (fun z : F1PhasePt => (h.unit i j (f1PhaseToContact z))⁻¹ * z.2 0) (Φ q) :=
        ((hDu'.comp (Φ q) hDpc).inv (by change h.unit i j (f1PhaseToContact (Φ q)) ≠ 0; rwa [hPhiY])).mul
          (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).differentiableAt)
      exact h1_contactToPhase_diff.comp (Φ q) ((hDf'.comp (Φ q) hDpc).prodMk hDt)
    have hLeftInv : ∀ q ∈ W_eq i j, (fun z => Ψ (Φ z)) =ᶠ[𝓝 q] id := fun q hq => by
      filter_upwards [hUo.mem_nhds hq] with z hz
      have hzDt := hSubDt hz
      have hz0 : z.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 hzDt.1
      set y := atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact z)) i
      have hu_ne : h.unit i j y ≠ 0 := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hz.2.1 hz.2.2).1
      have hPhi0 : (Φ z).2 0 ≠ 0 := mul_ne_zero hu_ne hz0
      have hPhiY : f1PhaseToContact (Φ z) = y := h1_phase_contact_inv y hPhi0
      have hMapInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv
          (j, f1PhaseToContact z) (i, y) :=
        ⟨(j, f1PhaseToContact z),
          ⟨by rw [(hAt2.2.2.1 j).1]; exact (hArr.2.2.2.2.2.1.1 j).2 hzDt.2.1,
            (hAt2.2.2.1 j).2 _ ((hArr.2.2.2.2.2.1.1 j).2 hzDt.2.1)⟩,
          hzDt.2.1, ⟨hzDt.2.2.1, rfl⟩⟩
      obtain ⟨p0, hp0s, hp0V, hp0f⟩ := hArr.2.2.2.2.2.2.2.2.2.1 _ _ hMapInv
      have hSameF : AtlasSame O2.OY O2.phiY (h.f (i, y)) (j, f1PhaseToContact z) :=
        h1_atlasSame_trans hAt2 (hArr.2.2.2.2.2.2.1.1 (i, y) p0 hz.2.1 hp0V hp0s) hp0f
      have hCoordEq : atlasCoord O2.phiY (h.f (i, y)) j = f1PhaseToContact z := hSameF.2
      change f1ContactToPhase (atlasCoord O2.phiY (h.f (i, f1PhaseToContact (Φ z))) j)
          ((h.unit i j (f1PhaseToContact (Φ z)))⁻¹ * (Φ z).2 0) = z
      rw [hPhiY, hCoordEq]
      have hScale : (h.unit i j y)⁻¹ * (Φ z).2 0 = z.2 0 := by
        change (h.unit i j y)⁻¹ * (h.unit i j y * z.2 0) = z.2 0
        rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
      rw [hScale, h1_contact_phase_inv hz0]
    have hP_ij := hWop_P i j
    have hPAn : f1ZIsAnalytic 0 (W_eq i j) (P i j) :=
      ⟨fun d hd q hq => hP_ij.1.1 d hd q (hSubOp hq), hUo, hUc,
        fun r => ⟨(hP_ij.1.2.2.2.1 r).1.mono hSubOp,
          fun q hq c hc => (hP_ij.1.2.2.2.1 r).2 q (hSubOp hq) c hc⟩,
        fun K hKc hKs => hP_ij.1.2.2.2.2 K hKc (hKs.trans hSubOp)⟩
    have hPFU : f1FirstUnitClass (W_eq i j) (P i j) :=
      ⟨fun d hd q hq => hP_ij.2.1.1 d hd q (hSubOp hq), fun q hq => hP_ij.2.1.2 q (hSubOp hq)⟩
    have hkLoc := hkA i j (O1.UOp i) (W_eq i j) (hO1.1.1 i).1 (hO1.1.1 i).2 Subset.rfl
      hUo hUc hSubDt (fun q hq => (hSubDt hq).2.2.2)
    refine h1_drop_unit_trivial hF1 hUo hUc hPAn hPFU
      (fun d q hq => hP_ij.2.2.1 d q (hSubOp hq))
      hPhiDiff hPsiDiff hLeftInv (fun a => ?_) (fun a => ?_)
    · have hYA := (h1_f1ZCoord_analytic (hO1.1.1 i).1 (hO1.1.1 i).2 a).1
      have hkY := hkLoc.2.2.2.2.1 0 (f1ZCoordY a) hYA
      have hComm := hP_ij.2.2.2.2.1 (O1.UOp i) (W_eq i j) (hO1.1.1 i).1 (hO1.1.1 i).2 Subset.rfl
        hUo hUc hSubOp (fun q hq => (hSubDt hq).2.2.2) (by rw [hAffEq]; exact fun q hq => (hSubDt hq).2.2.2)
        0 (f1ZCoordY a) hYA
      rw [hkEq] at hComm
      exact ⟨cA.kOp i j (f1ZCoordY a), hkY.1,
        fun q hq => by simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using hkY.2 q hq,
        hComm⟩
    · have hPA := (h1_f1ZCoord_analytic (hO1.1.1 i).1 (hO1.1.1 i).2 a).2
      have hkP := hkLoc.2.2.2.2.1 1 (f1ZCoordP a) hPA
      have hComm := hP_ij.2.2.2.2.1 (O1.UOp i) (W_eq i j) (hO1.1.1 i).1 (hO1.1.1 i).2 Subset.rfl
        hUo hUc hSubOp (fun q hq => (hSubDt hq).2.2.2) (by rw [hAffEq]; exact fun q hq => (hSubDt hq).2.2.2)
        1 (f1ZCoordP a) hPA
      rw [hkEq] at hComm
      exact ⟨cA.kOp i j (f1ZCoordP a), hkP.1,
        fun q hq => by simpa [f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] using hkP.2 q hq,
        hComm⟩
  have h5 := hF1.2.2.2.2.2.2.2.2.2.1
  have h6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have h7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hAdj1 : f1ZAdjoint 0 f1ZOne = f1ZOne := by
    have hTo1 : f1ToDrop 0 f1ZOne = f1DropOne := h1_toDrop_ofDrop 0 f1DropOne
    have hDropAdj1 : f1DropAdjoint f1DropOne = f1DropOne := by
      funext k y p; exact h5.2.2.2.2 k (y, p)
    simp only [f1ZAdjoint, hTo1, hDropAdj1]; rfl
  refine ⟨hGerm, W_eq,
    fun i j => ⟨(hWeq_prop i j).1, (hWeq_prop i j).2.1,
      fun q hq => (hWop_prop i j).2.2.1 ((hWeq_prop i j).2.2 hq),
      fun q hq => (hWop_prop i j).2.2.2 q ((hWeq_prop i j).2.2 hq)⟩,
    fun i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hVs1 hVs2 hVt1 hVt2 hM1 hM2 => ?_,
    fun i j => ?_, fun i1 i2 j1 j2 => ?_⟩
  · refine ⟨hWop_cov i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hVs1 hVs2 hVt1 hVt2 hM1 hM2, ?_⟩
    set p := O1.Q 0 ab1 ab2 z
    set p' := O2.Q (h.base 0) ab1' ab2' z'
    have hpc : f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY p' j) t') = atlasCoord O2.phiY p' j :=
      h1_phase_contact_inv _ ht'
    have hMInv := hArr.2.2.2.2.2.2.2.2.1 p p' hM1
    obtain ⟨q0, hq0s, hq0V, hq0f⟩ := hMInv
    have hSameQ : AtlasSame O2.OY O2.phiY (j, atlasCoord O2.phiY p' j) q0 :=
      h1_atlasSame_trans hAt2 (h1_atlasSame_symm hAt2 ⟨hIn2, rfl⟩) hq0s
    have hFInvSame : AtlasSame O1.OY O1.phiY (h.fInv (j, atlasCoord O2.phiY p' j)) p :=
      h1_atlasSame_trans hAt1 (hArr.2.2.2.2.2.2.2.1.1 _ _ hVt1 hq0V hSameQ) hq0f
    have hCoord : atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY p' j)) i = atlasCoord O1.phiY p i :=
      (h1_atlasSame_trans hAt1 (r := (i, atlasCoord O1.phiY p i)) hFInvSame ⟨hIn1, rfl⟩).2
    rw [hpc, hCoord]
    refine ⟨hVs1, ?_⟩
    obtain ⟨p0, hp0s, hp0V, hp0f⟩ := hM1
    have hSameP : AtlasSame O1.OY O1.phiY (i, atlasCoord O1.phiY p i) p0 :=
      h1_atlasSame_trans hAt1 (h1_atlasSame_symm hAt1 ⟨hIn1, rfl⟩) hp0s
    have hFSame : AtlasSame O2.OY O2.phiY (h.f (i, atlasCoord O1.phiY p i)) p' :=
      h1_atlasSame_trans hAt2 (hArr.2.2.2.2.2.2.1.1 _ _ hVs1 hp0V hSameP) hp0f
    exact (h1_atlasSame_trans hAt2 (r := (j, atlasCoord O2.phiY p' j)) hFSame ⟨hIn2, rfl⟩).1
  · have hAn1 := h6.2.1 (W_eq i j) (hWeq_prop i j).1 (hWeq_prop i j).2.1
    have hFU1 : f1FirstUnitClass (W_eq i j) f1ZOne :=
      ⟨hAn1.1, fun q _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩
    have hProd11 : f1ZEqOn (W_eq i j) (f1ZProd 0 0 f1ZOne f1ZOne) f1ZOne :=
      h7.2.2.2.1 (W_eq i j) 0 f1ZOne hAn1
    refine ⟨hAn1, hFU1, fun d q hq => by rw [hAdj1]; exact hProd11 d q hq,
      fun d q hq => by rw [hAdj1]; exact hProd11 d q hq,
      fun V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hM1 _ m A hAAn => ?_,
      fun W_src W_tgt hPair1 hPair2 hWsub d v hv => ?_⟩
    · have hkA_an := (hkA i j V_src V_tgt hVso hVsc hVsSub hVto hVtc
        (hVtSub.trans fun q hq => ((hWop_prop i j).2.2.1 ((hWeq_prop i j).2.2 hq)).1) hM1).2.2.2.2.1 m A hAAn
      rw [hkEq, hAdj1]
      have hL := h7.2.2.2.1 V_tgt m (cA.kOp i j A) hkA_an.1
      have hMid := h7.1 V_tgt hVto m 0 _ _ f1ZOne f1ZOne hL (fun _ _ _ => rfl)
      have hR := h7.2.2.2.2.1 V_tgt m (cA.kOp i j A) hkA_an.1
      exact fun d q hq => ((hMid d q hq).trans (hR d q hq)).symm
    · have hWsubOp : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 cA.affHom i j ∩ opCompModDtgtV2 O1 O2 cB.affHom i j |
          f1ContactToPhase (atlasCoord O2.phiY
            (O2.Q (cA.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j) pt'.2 ∈ W_op i j} :=
        fun pt hpt => ⟨(hWsub hpt).1, (hWeq_prop i j).2.2 (hWsub hpt).2⟩
      have hModP := (hWop_P i j).2.2.2.2.2 W_src W_tgt hPair1 hPair2 hWsubOp d v hv
      have hLifts : OpModDomLiftsInto O2 (h.base 0) j (W_eq i j) W_tgt := by
        refine ⟨(hWeq_prop i j).1, (hWeq_prop i j).2.1,
          fun q hq => (((hWop_prop i j).2.2.1 ((hWeq_prop i j).2.2 hq)).1).1,
          hPair1.2.2.2.1, hPair1.2.2.2.2.1, fun pt hpt => (hPair1.2.2.2.2.2.1 hpt).1.1,
          fun pt hpt => ⟨(hMod2.2.1 j pt.1 pt.2).mp (hPair1.2.2.2.2.2.1 hpt).1.1 |>.2, (hWsub hpt).2⟩⟩
      have hPAn_eq : f1ZIsAnalytic 0 (W_eq i j) (P i j) :=
        ⟨fun d hd q hq => (hWop_P i j).1.1 d hd q ((hWeq_prop i j).2.2 hq),
          (hWeq_prop i j).1, (hWeq_prop i j).2.1,
          fun r => ⟨((hWop_P i j).1.2.2.2.1 r).1.mono (hWeq_prop i j).2.2,
            fun q hq c hc => ((hWop_P i j).1.2.2.2.1 r).2 q ((hWeq_prop i j).2.2 hq) c hc⟩,
          fun K hKc hKs => (hWop_P i j).1.2.2.2.2 K hKc (hKs.trans (hWeq_prop i j).2.2)⟩
      have hFvAn : opModIsAnalytic d W_tgt (cA.FMod i j v) :=
        ((hFModA i j).1 W_src W_tgt hPair1).2.2.2 d v hv
      have hActCongr := hMod2.2.2.2.2.1 j (W_eq i j) W_tgt 0 d (P i j) f1ZOne
        (cA.FMod i j v) (cA.FMod i j v) hLifts hPAn_eq hAn1 hFvAn hFvAn (hPeq1 i j)
        (fun _ _ _ => rfl)
      exact fun k pt hpt => (hModP k pt hpt).trans (hActCongr k pt hpt)
  · dsimp only
    have hTAn := (hTA i1 i2 j1 j2).1
    have hL := h7.2.2.2.1 (opCompDov O1 O2 h i1 i2 j1 j2) 0 (cA.TOp i1 i2 j1 j2) hTAn
    have hPhi : f1ZEqOn (opCompDov O1 O2 h i1 i2 j1 j2) (O2.phiOp j1 j2 f1ZOne) f1ZOne :=
      fun d q hq => (hO2.1.2.2.2.2.1 j1 j2).2.1 d q hq.1
    have hR1 := h7.1 (opCompDov O1 O2 h i1 i2 j1 j2) hTAn.2.1 0 0
      (cA.TOp i1 i2 j1 j2) (cA.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 f1ZOne) f1ZOne
      (fun _ _ _ => rfl) hPhi
    have hR2 := h7.2.2.2.2.1 (opCompDov O1 O2 h i1 i2 j1 j2) 0 (cA.TOp i1 i2 j1 j2) hTAn
    rw [hTEq]
    exact fun d q hq => ((hR1 d q hq.1.1).trans (hR2 d q hq.1.1)).trans (hL d q hq.1.1).symm


/-! ### 3. Main Theorem Assembly (`T_h_4c2c_moving_recenter_gluing_and_unit_v1`) -/

/-- Proof of S2 Helper H1a2 (`T_h_4c2c_moving_recenter_gluing_and_unit_v1`). -/
theorem S_h_4c2c_moving_recenter_gluing_and_unit_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_h_4c2c_moving_recenter_gluing_and_unit_v1 := by
  dsimp only [T_h_4c2c_moving_recenter_gluing_and_unit_v1]
  intro Lam ι₁ ι₂ ι₃ α₁ α₂ α₃ α₂₀ α₃₀ _ _ _ _ _ _ _ _ O1 O2 O3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
    c1 c2 K_AB r1 r2₀ r3₀ r2x r3x C1 C2_0 C3_y3 C2_x2 C3_x3
    hO1 hO2 hO2_pb hO3 hc1 hc2 hg2pb_arr hLoc2_pb hLoc3_x3 hCov2_pb hCov3_x3 hAffSky_pb
    hStd2 hStd3 hr2x hr3x hFlat2 hFlat3
  let x2 : MPt := c1.affHom.base 0
  let x3 : MPt := c2.affHom.base x2
  let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
  let g2_pb : CalibratedAffineHom ι₂ ι₃ :=
    { c2.affHom with base := fun u => c2.affHom.base (c1.affHom.base u) }
  let h_comp : CalibratedAffineHom ι₁ ι₃ :=
    h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
  have hC1 : IsCalibratedAffineObject Lam (opToCalibratedAffine O1) := h1_opCal hO1
  have hC2_pb : IsCalibratedAffineObject Lam (opToCalibratedAffine O2_pb) := h1_opCal hO2_pb
  have hC3 : IsCalibratedAffineObject Lam (opToCalibratedAffine O3) := h1_opCal hO3
  have ⟨Wloc3, hWloc3_mem, _, _, hWloc3_at⟩ := hLoc3_x3
  have hx3_at := hWloc3_at x3 (mem_of_mem_nhds hWloc3_mem)
  -- (a) Transported original root atlas `C2_pb` and glued module maps `M2`.
  let C2_pb := h1_transport_root_atlas O2 c1.affHom.base C2_x2
  have hStd2_pb : h4RootSliceStandardAtV1 C2_pb := fun a ha W hWo hWV => by
    have hx : c1.affHom.base 0 ∈ C2_x2.X a := by
      by_cases h : c1.affHom.base 0 ∈ C2_x2.X a
      · exact h
      · simp only [C2_pb, h1_transport_root_atlas, h, ↓reduceIte] at ha; exact ha.elim
    exact hStd2 a hx W hWo hWV
  have M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 g2_pb c2.kOp c2.TOp C2_pb C3_x3 :=
    hGlue O2_pb O3 g2_pb K_AB c2.kOp hO2_pb hO3 hg2pb_arr hc2.2.2.2.2.1 hg2pb_arr.1.continuousAt
      hAffSky_pb hLoc2_pb hLoc3_x3 hCov2_pb hCov3_x3
      c2.TOp hc2.2.2.2.2.2.1 C2_pb C3_x3 hStd2_pb hStd3
      (fun j k q hq => hr2x j ![q.1, q.2] (by simpa [O2_pb, h4ReindexPointV1] using hq.1.1))
      (fun j k q hq => hr3x k ![q.1, q.2] (by simpa using hq.1.1))
      hFlat2 hFlat3
  -- (b) Direct `IsCalibratedAffinePhysicalArrow` for `h_comp := h4CompAffHom C2 c1.affHom c2.affHom`.
  have hComp_arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h_comp K_AB := by
    have hc1_pb : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb)
        { c1.affHom with base := id } :=
      ((h57.2.1.1 ι₁ ι₂ (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        rho2 E2 phi2 psi2 c1.affHom c1.spin).mp hc1.1).2
    have hSurj1 : ∀ a b z, ∃ a' b' z',
        AtlasMapsTo O2_pb.OY O2_pb.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv
          (O2_pb.Q 0 a b z) (O1.Q 0 a' b' z') := by
      obtain ⟨cov1, hCov1, _⟩ := hc1.2.2.2.2.2.2.2.2.2.2
      have hSky2_x2 : IsSkyChartCompatible O2.OY O2.phiY (O2.Q x2) :=
        ((h1_opCal hO2_pb).1.2.2.2.self_of_nhds).1
      exact h1_surj_of_cover hO1 hO2 hSky2_x2 hc1.1.2.2.2.2.2.2.2.2.1 cov1 hCov1
    have hSurj2 : ∀ a b z, ∃ a' b' z',
        AtlasMapsTo O3.OY O3.phiY O2_pb.OY O2_pb.phiY g2_pb.Vtgt g2_pb.fInv
          (O3.Q x3 a b z) (O2_pb.Q 0 a' b' z') :=
      h1_surj_of_cover hO2_pb hO3 hx3_at.1.1 hg2pb_arr.2.2.2.2.2.2.2.2.1
        (Classical.choose M2) (h1_glued_cov M2)
    exact (hAff.2.2.2.1.2.2.1 hC1 hC2_pb hC3 rfl hc1_pb hg2pb_arr hSurj1 hSurj2).1
  -- (c) Rooted comparison `c2_rec`, `uniqueCompIso`, and `P = 1` consistency.
  refine ⟨hComp_arr, C2_pb,
    ⟨fun a => ⟨rfl, rfl, by
        by_cases h : c1.affHom.base 0 ∈ C2_x2.X a <;>
          simp [C2_pb, h1_transport_root_atlas, h]⟩,
      fun _ => rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩,
    hStd2_pb, hFlat2, M2, h1_glued_slitMark_all M2, ?_⟩
  intro c2_given hc2g0 hGaff hGspin hGk hGT hc2g
  rcases c2_given with ⟨affG, spinG, kG, TG, FG⟩
  dsimp only at hc2g0 hGaff hGspin hGk hGT hc2g
  subst affG; subst spinG; subst kG; subst TG
  let FMod2_x2 := Classical.choose (Classical.choose_spec M2)
  let c2_rec : OpPhysicalComparison ι₂ ι₃ := ⟨g2_pb, K_AB, c2.kOp, c2.TOp, FMod2_x2⟩
  have hMod2_sheaf := hSheaf hg2pb_arr hO2_pb hO3 hLoc2_pb hLoc3_x3 M2
  have hc2_rec : IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3 c2_rec C2_pb C3_x3 :=
    ⟨hg2pb_arr, hx3_at.2.2, hc2g.2.2.1, hc2g.2.2.2.1,
      hc2.2.2.2.2.1, hc2.2.2.2.2.2.1, hc2.2.2.2.2.2.2.1,
      fun j k => ⟨(hMod2_sheaf.1 j k).1, ⟨_, (hMod2_sheaf.1 j k).2.1⟩, (hMod2_sheaf.1 j k).2.2⟩,
      hMod2_sheaf.2, hc2g.2.2.2.2.2.2.2.2.2.1,
      ⟨Classical.choose M2, h1_glued_cov M2, fun R _ => h1_glued_slitMark_all M2 R⟩⟩
  have hEquiv : OpPhysicalHomEquivV2 O2_pb O3 c2_rec ⟨g2_pb, K_AB, c2.kOp, c2.TOp, FG⟩ := by
    have hGermSelf : CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3)
        (g2_pb, K_AB) (g2_pb, K_AB) :=
      ⟨hAff.2.1.1 hC2_pb hC3 hg2pb_arr.2.2.2.2.1 hg2pb_arr.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
    exact (hFaith.1 C2_pb C3_x3 C3_x3 hO2_pb hO3 hLoc3_x3 hStd3 (fun _ => rfl) hc2_rec hc2g).mpr
      hGermSelf
  obtain ⟨P, hP⟩ := hEquiv
  have hOne := h1_comp_iso_one (cB := ⟨g2_pb, K_AB, c2.kOp, c2.TOp, FG⟩) hF1 hO2_pb hO3 hc2_rec rfl rfl rfl rfl hP
  exact ⟨hc2_rec,
    ⟨⟨P, hP⟩, fun P1 P2 h1 h2 => hFaith.2.1 C2_pb C3_x3 hO2_pb hO3 hc2_rec h1 h2⟩,
    hOne⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
