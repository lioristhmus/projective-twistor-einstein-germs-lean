module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_analytic_cone_flat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Cone-Flat and Refinement Helpers -/

private lemma s33a0_flat_const_mul {g₁ g₂ : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {f : F1ConeCoverIdx → F1QuadricPt → ℂ} (hf : f1IsConeLocalSystemIso g₁ g₂ f)
    {c : ℂ} (hc : c ≠ 0) :
    f1IsConeLocalSystemIso g₁ g₂ (fun I z => c * f I z) := by
  refine ⟨fun I z hz => ?_, fun I z hz => mul_ne_zero hc (hf.2.1 I z hz), fun I J z hz => ?_⟩
  · obtain ⟨r, hr, he⟩ := hf.1 I z hz
    exact ⟨r, hr, fun w hw hd => congrArg (fun t => c * t) (he w hw hd)⟩
  · change (c * f I z) * g₂ I J z = g₁ I J z * (c * f J z)
    rw [mul_assoc, hf.2.2 I J z hz]; ring

private lemma s33a0_ref_slit_mem :
    f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := by
  norm_num [f1SkyConeSlitDom, f1SkyConeSet, f1CalibratedConePt, f1SkyConeSlot, f1SlitPlane]

private lemma s33a0_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma s33a0_refNear {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) : h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

/-! ### Section 2: Part (1) Whole-Parameter Normalized Cone Flat `f₁` -/

private lemma s33a0_part1 (hFlat : T_h_4c2c_retained_analytic_cone_flat_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites) :
    let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
      fun w => (O w.1.1 w.1.2).coneLocSys w.2
    let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
    let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
    IsOpen S₁ ∧ F.base.pointCore ⊆ S₁ ∧
    ∃ f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ,
      h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ ∧
      (∀ w ∈ S₁, ∀ v : F1ConeCoverIdx → F1QuadricPt → ℂ,
        f1IsConeLocalSystemIso (g₁ w) f1TrivialConeLocalSystem v →
        v ((false, false), false) f1CalibratedConePt = e₁ w →
        ∀ I z, z ∈ f1SkyConeSlitDom I → v I z = f₁ w I z) ∧
      (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
        ∀ I z, z ∈ f1SkyConeSlitDom I →
          (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
            F.base.rootAtlas.flat w I z = f₁ w I z) := by
  dsimp only
  obtain ⟨lo, _, hlo, _, hBnd⟩ := F.base.coneVector_margins
  have hCoreNe : ∀ w ∈ F.base.pointCore, (O w.1.1 w.1.2).coneFrame w.2 ≠ 0 := fun w hw h0 => by
    have h1 := (hBnd w hw).1; rw [h0, norm_zero] at h1; linarith
  obtain ⟨hS1o, hCoreSub, f₁, hf₁, hUniq⟩ :=
    hFlat.1 F.base.pointParent F.base.pointCore _ _ F.base.flat_transition_joint
      F.base.coneVector_joint F.base.pointCore_subset hCoreNe
  refine ⟨hS1o, hCoreSub, f₁, hf₁, hUniq, fun w hw hAct I z hz => ?_⟩
  have hIso := F.base.rootAtlas.flat_iso w hAct
  have hRef : F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt ≠ 0 :=
    hIso.2.1 _ _ s33a0_ref_slit_mem
  have hcNe : (O w.1.1 w.1.2).coneFrame w.2 /
      F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt ≠ 0 :=
    div_ne_zero hw.2 hRef
  exact hUniq w hw (fun I' z' =>
    ((O w.1.1 w.1.2).coneFrame w.2 /
      F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
      F.base.rootAtlas.flat w I' z')
    (s33a0_flat_const_mul hIso hcNe) (div_mul_cancel₀ _ hRef) I z hz

/-! ### Section 3: Part (2) Open-Neighborhood Endpoint Root Builder `K_ep` -/

private lemma s33a0_part2 (hFlat : T_h_4c2c_retained_analytic_cone_flat_v1)
    (hSlice : T_h_1_slit_moving_point_pullback_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω_m : Set (H1PassiveParameterV1 k)) (p₀ : H1PassiveParameterV1 k)
    (hf₁ : h4HasNormalizedConeFlatV1 (h4ConeFrameParentV1 F.base.pointParent (fun w => (O w.1.1 w.1.2).coneFrame w.2))
      (fun w => (O w.1.1 w.1.2).coneLocSys w.2) (fun w => (O w.1.1 w.1.2).coneFrame w.2) f₁)
    (hΩo : IsOpen Ω_m) (hΩsub : Ω_m ⊆ F.param) (hp₀ : p₀ ∈ Ω_m) (hp₀_core : (p₀, (0 : MPt)) ∈ F.base.pointCore) :
    let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
    let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
    ∃ Ω_ep : Set (H1PassiveParameterV1 k),
      IsOpen Ω_ep ∧ p₀ ∈ Ω_ep ∧ Ω_ep ⊆ Ω_m ∧
      ∀ p ∈ Ω_ep,
        (p, (0 : MPt)) ∈ S₁ ∧
        ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0,
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
          K_ep.keep = (fun (_ : MPt) (i : ι) (q : H3ModQ) =>
            ∃ c : α, F.base.rootAtlas.index c = i ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
              q ∈ F.base.rootAtlas.V c) ∧
          ∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
            K_ep.atlas.flat 0 I z = f₁ (p, (0 : MPt)) I z := by
  dsimp only
  obtain ⟨hS1o, hCoreS1, f₁', _, hUniq, _⟩ := s33a0_part1 hFlat F
  have hf1_eq : ∀ w ∈ h4ConeFrameParentV1 F.base.pointParent (fun w => (O w.1.1 w.1.2).coneFrame w.2),
      ∀ I z, z ∈ f1SkyConeSlitDom I → f₁ w I z = f₁' w I z := fun w hw I z hz =>
    hUniq w hw (f₁ w) (hf₁.1.1 w hw) (hf₁.2 w hw) I z hz
  let emb0 : H1PassiveParameterV1 k → H1PassivePointV1 k := fun p => (p, (0 : MPt))
  have hCont0 : Continuous emb0 := continuous_id.prodMk continuous_const
  have hAct_mp : ∀ c : α, ∃ U_c : Set (H1PassiveParameterV1 k), IsOpen U_c ∧ p₀ ∈ U_c ∧
      ((p₀, (0 : MPt)) ∈ F.base.rootAtlas.X c →
        ∀ p ∈ U_c, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
          (O p.1 p.2).modPatch (F.base.rootAtlas.index c) = (O p₀.1 p₀.2).modPatch (F.base.rootAtlas.index c)) := by
    intro c
    by_cases hc : (p₀, (0 : MPt)) ∈ F.base.rootAtlas.X c
    · have hEv := hCont0.continuousAt.preimage_mem_nhds (F.modPatch_locally_constant c (p₀, 0) hc)
      obtain ⟨U1, hU1s, hU1o, hpU1⟩ := _root_.mem_nhds_iff.mp hEv
      let U2 := emb0 ⁻¹' F.base.rootAtlas.X c
      exact ⟨U1 ∩ U2, hU1o.inter ((F.base.rootAtlas.open_base c).preimage hCont0), ⟨hpU1, hc⟩,
        fun _ p hp => ⟨hp.2, hU1s hp.1⟩⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => (hc h).elim⟩
  choose U_c hUco hpUc hUcP using hAct_mp
  let Ω_ep := Ω_m ∩ (emb0 ⁻¹' h4ConeFrameParentV1 F.base.pointParent (fun w => (O w.1.1 w.1.2).coneFrame w.2)) ∩
    ⋂ c : α, U_c c
  have hΩep_o : IsOpen Ω_ep := (hΩo.inter (hS1o.preimage hCont0)).inter (isOpen_iInter_of_finite hUco)
  have hp₀_ep : p₀ ∈ Ω_ep := ⟨⟨hp₀, hCoreS1 hp₀_core⟩, Set.mem_iInter.mpr hpUc⟩
  refine ⟨Ω_ep, hΩep_o, hp₀_ep, fun _ hp => hp.1.1, fun p hp => ⟨hp.1.2, ?_⟩⟩
  have hpS1 : (p, (0 : MPt)) ∈ h4ConeFrameParentV1 F.base.pointParent (fun w => (O w.1.1 w.1.2).coneFrame w.2) := hp.1.2
  have hOp : IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) :=
    F.base.fibre p (F.param_subset (hΩsub hp.1.1))
  have hCov : ∀ (l m : Bool) (z : ℂ × ℂ), ∃ (c : α) (q : H3ModQ),
      (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c ∧
      P1P1Same l m z ((O p.1 p.2).modPatch (F.base.rootAtlas.index c)).1
        ((O p.1 p.2).modPatch (F.base.rootAtlas.index c)).2 (q 0, q 1) := by
    intro l m z
    obtain ⟨i, q, hP, hq⟩ := F.base.whole_sky (p₀, 0) hp₀_core l m z
    obtain ⟨c, hci, hrc⟩ := F.base.rootCore_covers i ((p₀, 0), q) hq
    obtain ⟨_, hXc, hVc⟩ := F.base.rootCore_actual c hrc
    obtain ⟨hXp, hMP⟩ := hUcP c hXc p (Set.mem_iInter.mp hp.2 c)
    exact ⟨c, q, hXp, hVc, hMP.symm ▸ hci.symm ▸ hP⟩
  have hAct : ∃ c : α, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c := by
    obtain ⟨c, _, hc, _, _⟩ := hCov false false (0, 0); exact ⟨c, hc⟩
  have hFlat_p := F.base.rootAtlas.flat_iso (p, 0) hAct
  have hRefNe : F.base.rootAtlas.flat (p, 0) ((false, false), false) f1CalibratedConePt ≠ 0 :=
    hFlat_p.2.1 _ _ s33a0_ref_slit_mem
  let sc : ℂ := (O p.1 p.2).coneFrame 0 / F.base.rootAtlas.flat (p, 0) ((false, false), false) f1CalibratedConePt
  have hscNe : sc ≠ 0 := div_ne_zero hpS1.2 hRefNe
  obtain ⟨C₀, hi, hX, hV, hStd, _, hline, hSq, hBase, hModel⟩ :=
    hSlice F.base.rootAtlas (Set.univ : Set MPt) (fun _ => (p, (0 : MPt))) isOpen_univ analyticOnNhd_const
  have hX' : ∀ c t, t ∈ C₀.X c ↔ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c := fun c t => by
    rw [hX c]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  let keepEp : MPt → ι → H3ModQ → Prop := fun _ i q =>
    ∃ c : α, F.base.rootAtlas.index c = i ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c
  let C₁ : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O p.1 p.2) (fun _ => (0 : MPt)) keepEp :=
    { index := C₀.index, X := C₀.X, V := C₀.V, open_base := C₀.open_base, open_angle := C₀.open_angle,
      standard := C₀.standard, line := C₀.line, lift := C₀.lift,
      cover := fun s i q ⟨c, hci, hcX, hqV⟩ => ⟨c, (hi c).trans hci, (hX' c s).mpr hcX, (hV c).symm ▸ hqV⟩,
      flat := fun _ I z => sc * F.base.rootAtlas.flat (p, 0) I z,
      flat_iso := fun _ _ => s33a0_flat_const_mul hFlat_p hscNe,
      square := C₀.square, angular := C₀.angular }
  obtain ⟨Wm, hWmn, _, _, _, hPair, _, _, _, hBn, _, hBc, _⟩ := hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0m : (0 : MPt) ∈ Wm := mem_of_mem_nhds hWmn
  have hQMapAn : AnalyticOnNhd ℂ (fun q : H3ModQ => ((0 : MPt), (q 0, q 1))) Set.univ := fun q _ =>
    analyticAt_const.prod
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q).prod
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q))
  let K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0 :=
    { keep := keepEp, atlas := C₁,
      cover := fun l m z => by
        obtain ⟨c, q, hXc, hVc, hP⟩ := hCov l m z
        exact ⟨c, q, (hX' c 0).mpr hXc, (hV c).symm ▸ hVc, by simpa [C₁, hi c] using hP⟩,
      standard := fun c hc W hWo hW => by
        obtain ⟨q0, rZ, rTh, ph, st, inv, hCh⟩ := F.base.atlas_standard c (p, 0) ((hX' c 0).mp hc)
        have hW' : W ⊆ F.base.rootAtlas.V c := hV c ▸ hW
        have hCone : h1SymbolCone W = {pt ∈ (O p.1 p.2).modDom 0 (F.base.rootAtlas.index c) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ W} := by
          ext ⟨⟨u, v⟩, t⟩; constructor
          · intro h; exact ⟨hCh.2.2.2.2.2.1 _ (hW' h.1) t h.2, h.1⟩
          · rintro ⟨h, hq⟩; exact ⟨hq, ((F.base.locally_standard (p, 0) hpS1.1).1 _).2 _ h |>.1⟩
        have hLaws := hCh.2.2.2.2.2.2.2.2.2.2.2.2 W hWo hW'
        dsimp only at hLaws; rw [← hCone] at hLaws
        change (∀ v, _ → opModIsAnalytic 0 (h1SymbolCone W) (C₀.standard c 0 v)) ∧ _
        rw [hStd]
        exact ⟨fun v hv => (hLaws.2.2.2.1 0 v hv).1, fun b v hv => (hLaws.2.2.1 0 b v hv).1,
          fun v w hv hw he => (hLaws.1 0 v w hv hw he).1⟩,
      rootAnalytic := fun i j q hq => by
        have hOuter : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) =>
            (O p.1 p.2).rootTrans i j xp.1 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 xp.2)
            ((0 : MPt), (q 0, q 1)) :=
          (hPair i j ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 0 h0m (q 0, q 1)
            hq.2.2.2.1 hq.2.2.2.2.1).1
        exact AnalyticAt.comp (f := fun w : H3ModQ => ((0 : MPt), (w 0, w 1))) hOuter (hQMapAn q trivial),
      canonical := fun i j q hq => by
        have h := hPair i j ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 0 h0m (q 0, q 1)
          hq.2.2.2.1 hq.2.2.2.2.1
        exact ⟨h.2.2.1, (hBn i j).2 0 h0m, h.2.2.2⟩,
      canonicalBase := fun i j l _ _ => hBc i j l 0 h0m,
      reference := div_mul_cancel₀ _ hRefNe }
  refine ⟨K_ep, ⟨hi, hX', hV, fun c t => congrFun (congrFun hStd c) t, hline, hSq, hBase, ?_, hModel⟩, rfl, ?_⟩
  · intro t I z; unfold h1ProjectiveFlatReadV1
    change sc * F.base.rootAtlas.flat (p, 0) I z /
        (sc * F.base.rootAtlas.flat (p, 0) ((false, false), false) f1CalibratedConePt) =
      F.base.rootAtlas.flat (p, 0) I z /
        F.base.rootAtlas.flat (p, 0) ((false, false), false) f1CalibratedConePt
    field_simp [hscNe, hRefNe]
  · intro I z hz
    rw [hf1_eq (p, 0) hpS1 I z hz]
    exact hUniq (p, 0) hpS1 (fun I' z' => sc * F.base.rootAtlas.flat (p, 0) I' z')
      (s33a0_flat_const_mul hFlat_p hscNe) (div_mul_cancel₀ _ hRefNe) I z hz

/-! ### Section 4: Part (3) One-Sided Anchored Refined Root Slice `C_p` -/

private lemma s33a0_part3 (hRef : T_h_1_refined_slit_root_slice_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p : H1PassiveParameterV1 k) (n : ℕ) (ref : Fin n → ι) (R : IndependentOperatorTuple (Fin n))
    (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (hp : p ∈ F.param) (hR : IsIndependentOperatorObjectV2 (L p.1 p.2) R)
    (hFin : IsOpFiniteRefinementV2 (O p.1 p.2) R ref)
    (hKeep : h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep)
    (hKeepEq : K_ep.keep = (fun (_ : MPt) (i : ι) (q : H3ModQ) =>
      ∃ c : α, F.base.rootAtlas.index c = i ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
        q ∈ F.base.rootAtlas.V c))
    (hRoot : ∀ (j : Fin n) (q : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 j →
      ∃ c : α, F.base.rootAtlas.index c = ref j ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
        q ∈ F.base.rootAtlas.V c) :
    let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c
    ∃ (γ : Type) (fγ : Fintype γ),
      let _ := fγ
      ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
          (fun _ : MPt => (0 : MPt)) keepP)
        (old_p : γ → α),
        h4RootSliceStandardAtV1 C_p ∧
        (∀ c : γ, C_p.X c = Set.univ ∧
          F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧
          (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
        (∀ (c : γ) (s : MPt) (q : H3ModQ),
          (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
        (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
        C_p.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 := by
  have hOp := F.base.fibre p (F.param_subset hp)
  have hStdO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
    (mem_of_mem_nhds hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hStdR := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
    (mem_of_mem_nhds hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  obtain ⟨γ, fγ, C_p, old_p, hi, hx, hV, hX, hStd, hFlat, hLine, hSq, hBase, _, hCF, hGerm⟩ :=
    hRef (E := MPt) (fun _ : MPt => O p.1 p.2) (fun _ : MPt => (0 : MPt)) K_ep.atlas (0 : MPt) R ref
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)
      (s33a0_calObj hOp).1.1 hFin (s33a0_refNear hFin) hStdO hStdR
      (fun a => hR.1.1 a) (fun a q hq => ⟨hq, hKeepEq.symm ▸ hRoot a q hq⟩)
  let _ := fγ
  obtain ⟨hKi, hKX, _, _, _, _, _, _, _⟩ := hKeep
  have hStdC : h4RootSliceStandardAtV1 C_p := fun g _ W hWo hW => by
    have hW' : W ⊆ K_ep.atlas.V (old_p g) := hW.trans (by rw [hV g]; exact Set.inter_subset_left)
    have hK := K_ep.standard (old_p g) (hx g) W hWo hW'
    rw [hStd g 0]; exact ⟨hK.1, hK.2.1⟩
  have hSame : h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p :=
    ⟨fun g => ⟨hx g, by rw [hV g]; exact Set.inter_subset_left⟩, hStd, hSq, hBase,
     fun g s hs pt hpt => by
       have hpt0 : pt ∈ h1SymbolCone (K_ep.atlas.V (old_p g)) :=
         ⟨by have hq := hpt.1; change h1ProjectiveAngleV1 pt ∈ C_p.V g at hq; rw [hV g] at hq; exact hq.1, hpt.2⟩
       obtain ⟨e, h1, h2, h3⟩ := hGerm g s hs pt hpt
       exact ⟨hx g, hpt0, e, h1, h2, h3⟩⟩
  refine ⟨γ, fγ, C_p, old_p, hStdC, fun g => ⟨hX g, (hKi (old_p g)).symm.trans (hi g), (hKX (old_p g) 0).mp (hx g)⟩,
    hSame, hLine, hFlat, by rw [hFlat 0, K_ep.reference, hCF]⟩

/-- Final solution theorem for S3 Helper S3.3a0. -/
theorem S_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1_v1
    (hFlat : T_h_4c2c_retained_analytic_cone_flat_v1)
    (hSlice : T_h_1_slit_moving_point_pullback_v1)
    (hRef : T_h_1_refined_slit_root_slice_v1) :
    T_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1 :=
  ⟨fun F => s33a0_part1 hFlat F,
   fun F f₁ Ω_m p₀ hf₁ hΩo hΩsub hp₀ hp₀c => s33a0_part2 hFlat hSlice F f₁ Ω_m p₀ hf₁ hΩo hΩsub hp₀ hp₀c,
   fun F p n ref R K_ep hp hR hFin hKeep hKeepEq hRoot => s33a0_part3 hRef F p n ref R K_ep hp hR hFin hKeep hKeepEq hRoot⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
