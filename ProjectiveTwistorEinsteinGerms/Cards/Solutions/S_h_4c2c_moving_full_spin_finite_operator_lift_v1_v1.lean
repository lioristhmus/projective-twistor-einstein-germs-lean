module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_full_spin_finite_operator_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_physical_chart_saturation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantize_prescribed_moving_cells_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_independent_quantized_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem guarded_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {U : ι → Set P9Pt}
    (h : OpIsLocallyStandardModuleAtV2 O x)
    (hU : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ U i) :
    h4c2c_chartsCoverSky O x id U := by
  intro a b z
  obtain ⟨i,ha,hb,hi⟩ := h.2.2.2.1 a b z
  exact ⟨i,ha,hb,hi,hU _ _ _ _ hi⟩

private theorem module_at_of_sky_data {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (h : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  obtain ⟨W,hW,_,_,hd⟩ := h
  exact (hd x (mem_of_mem_nhds hW)).2.2

private theorem choose_original_slit_root_at
    (hSlice : T_h_1_refined_slit_root_slice_v1)
    {Lam : ℂ} {ι κ α : Type} [Fintype κ] [Fintype α]
    {O : IndependentOperatorTuple ι} {ref : κ → ι} {U : κ → Set P9Pt}
    (R : H4C2cChosenRefinement Lam O ref U) (hO : IsIndependentOperatorObjectV2 Lam O)
    (x : MPt → MPt) {retain : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x retain)
    (y : MPt) (hy : x 0 = y)
    (hS : h4HasLocalSkyModuleDataV1 O y) (hR : h4HasLocalSkyModuleDataV1 R.object y)
    (hNear : h4IsOpRefinementNear O R.object ref y)
    (hStd : ∀ a, 0 ∈ C.X a → ∀ W, IsOpen W → W ⊆ C.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v → opModIsAnalytic 0 (h1SymbolCone W) (C.standard a 0 v)) ∧
      ∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (C.standard a 0 (opModSmul c v)) (opModSmul c (C.standard a 0 v)))
    (hKeep : ∀ a q, ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom y a → retain 0 (ref a) q) :
    let keep := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom y a
    ∃ (γ : Type) (fγ : Fintype γ),
      letI := fγ
      ∃ (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R.object) (fun _ => y) keep)
        (old : γ → α),
        (∀ a, C.index (old a) = ref (N.index a)) ∧
        (∀ a s q, (N.line a).frame.line (s,q) = (C.line (old a)).frame.line (0,q)) ∧
        (∀ s, N.flat s = C.flat 0) ∧ h4SameOriginalRootSliceV1 C N old ∧
        h4RootSliceStandardAtV1 N ∧ R.object.coneFrame y = O.coneFrame y := by
  subst y
  intro keep
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨γ,fγ,N,old,hi,hx,hV,_,hStdE,hFlat,hLine,hSquare,hBase,_,hFrame,hGerm⟩ :=
    hSlice (E := MPt) (fun _ => O) x C 0 R.object ref (keep 0) hAt R.finite hNear
      (module_at_of_sky_data hS) (module_at_of_sky_data hR) (fun a => R.independent.1.1 a)
      (fun a q hq => ⟨hq,hKeep a q hq⟩)
  let _ : Fintype γ := fγ
  have hSub (a : γ) : N.V a ⊆ C.V (old a) := by
    rw [hV a]
    exact Set.inter_subset_left
  have hSame : h4SameOriginalRootSliceV1 C N old := by
    refine ⟨fun a => ⟨hx a,hSub a⟩,hStdE,hSquare,hBase,?_⟩
    intro a s hs p hp
    obtain ⟨e,hRead,hLift,hInv⟩ := hGerm a s hs p hp
    exact ⟨hx a,⟨hSub a hp.1,hp.2⟩,e,hRead,hLift,hInv⟩
  refine ⟨γ,fγ,N,old,hi,hLine,hFlat,hSame,?_,hFrame⟩
  intro a _ W hWo hW
  rw [hStdE a (x 0)]
  exact hStd (old a) (hx a) W hWo (hW.trans (hSub a))

private theorem slit_read_on_gluing
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hM : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    h4GluedSliceWindowSlitMarkComparisonV1 R (Classical.choose (Classical.choose_spec hM)) := by
  have hMaps := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
  rcases hMaps with ⟨_,_,_,_,_,_,hMark,_,_,hRealizes,_,hGlue⟩
  constructor
  · intro q hq
    have hSame : P1P1Same (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0,q 1)
        (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0,q 1) :=
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨_,Bs,_,Bt,_,Us,_,Ut,_,hSo,_,hTo,_,hLs,_,hLt,_,hps,_,hpt,
      _,hSs,_,hTs,hN,_,_,_,_,_,hM,hI,_,_⟩ := hGlue R R q hq q hq hSame
        (Cs.V R.s) R.window (Cs.open_angle _) Metric.isOpen_ball (R.in_source hq) hq
    have hEta (w : H3ModQ) : (![w 0,w 1] : H3ModQ) = w := by
      funext k
      fin_cases k <;> rfl
    have hSc : R.P.angle q ∈ Bs := by
      have hIn := hps.1
      change (![R.P.angle q 0,R.P.angle q 1] : H3ModQ) ∈ Bs at hIn
      simpa only [hEta] using hIn
    have hTc : q ∈ Bt := by
      have hIn := hpt.1
      change (![q 0,q 1] : H3ModQ) ∈ Bt at hIn
      simpa only [hEta] using hIn
    exact ⟨Bs,Bt,Us,Ut,hSo,hTo,hSc,hTc,fun _ hz => ⟨hSs hz,hN hz⟩,hTs,hM,hI,hLs,hLt⟩
  intro q hq Vs Vt hSo hVs hTo hVt hMap hInv Us Ut Ls Lt Is It zs zt
    hzs hzt ps pt hps hpt hs ht v f hs' ht' source νs νt ks kt y
  have hVt' : Vt ⊆ R.P.target ∩ Ct.V R.t :=
    fun _ hq' => ⟨R.in_parent (hVt hq'),R.in_target (hVt hq')⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hForw,_,_,_,_,_⟩ := R.P.spec
  have hFP := (hForw Vs Vt hSo (hVs.trans Set.inter_subset_left) hTo
    (hVt'.trans Set.inter_subset_left) hMap).2.2.2.1 0 v.val v.property
  obtain ⟨hLoc,hMarkApply⟩ := hMark R q hq Vs Vt hSo hVs hTo hVt' hMap Us Ut Ls Lt
    Is It zs zt hzs hzt hps hpt hs ht v hFP
  obtain ⟨hEq,hAn,_⟩ := (hRealizes R Vs Vt hSo (hVs.trans Set.inter_subset_left) hTo hVt
    hMap hInv).1 0 v.val v.property
  refine ⟨hAn,?_⟩
  intro target
  let f₀ := opModSmul ((O2.coneFrame (h.base 0) / O1.coneFrame 0) / R.eta R.center)
    (R.P.forward v.val)
  let a : H1SymbolSection (h1SymbolCone Vt) := ⟨f v.val,hAn⟩
  let b : H1SymbolSection (h1SymbolCone Vt) := ⟨f₀,hLoc⟩
  have hGerm : (Quot.mk _ ⟨Ut,_,Lt,ht,a⟩ : H1RootGermV1 O2 (h.base 0) R.P.j pt) =
      Quot.mk _ ⟨Ut,_,Lt,ht,b⟩ :=
    Quot.sound ⟨Ut,_,Lt,ht,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,b,b,hEq,fun _ _ _ => rfl,rfl⟩
  dsimp only [target]
  rw [hGerm]
  exact hMarkApply


private theorem rooted_module_for_fixed_table
    (hSlice : T_h_1_refined_slit_root_slice_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1) :
  ∀ (Lam : ℂ) (ι κ α β : Type) [Fintype α] [Fintype β] (m n : ℕ)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (ref1 : Fin m → ι) (ref2 : Fin n → κ) (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
    (R1 : H4C2cChosenRefinement Lam O1 ref1 U1) (R2 : H4C2cChosenRefinement Lam O2 ref2 U2)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : Fin m → Fin n → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    let H := h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom
    let x₂ := h.base 0
    IsCalibratedAffinePhysicalArrow C D rho E phi psi h A → H.base = h.base →
    h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi H A k →
    ∀ T : Fin m → Fin m → Fin n → Fin n → F1ZSym,
    h4c2cHasOperatorOverlapUnits R1.object R2.object H k T →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 x₂ →
    h4HasLocalSkyModuleDataV1 R1.object 0 → h4HasLocalSkyModuleDataV1 R2.object x₂ →
    h4IsOpRefinementNear O1 R1.object ref1 0 → h4IsOpRefinementNear O2 R2.object ref2 x₂ →
    ∀ (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt),
    x_s 0 = 0 → x_t 0 = x₂ →
    (∀ a, 0 ∈ Cs.X a → ∀ W, IsOpen W → W ⊆ Cs.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Cs.standard a 0 v)) ∧
      (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Cs.standard a 0 (opModSmul c v))
          (opModSmul c (Cs.standard a 0 v)))) →
    (∀ a, 0 ∈ Ct.X a → ∀ W, IsOpen W → W ⊆ Ct.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Ct.standard a 0 v)) ∧
      (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Ct.standard a 0 (opModSmul c v))
          (opModSmul c (Ct.standard a 0 v)))) →
    (∀ a q, ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a → rs 0 (ref1 a) q) →
    (∀ a q, ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom x₂ a → rt 0 (ref2 a) q) →
    Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
    Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame x₂ →
    let keep₁ : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
      ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
    let keep₂ : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
      ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom (H.base 0) a
    ∃ (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
      letI := fγ
      letI := fδ
      ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R1.object) (fun _ => (0 : MPt)) keep₁)
        (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => R2.object) (fun _ => H.base 0) keep₂)
        (old1 : γ → α) (old2 : δ → β),
        (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧ (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
        (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
        (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
        (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
        h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
        ∃ M : h4HasSliceGluedModuleMapsV1 R1.object R2.object H k T N1 N2,
          let F := Classical.choose (Classical.choose_spec M)
          ∀ P : H4RootedPhysicalSliceWindowV1 (h := H) (k := k) N1 N2,
            h4GluedSliceWindowSlitMarkComparisonV1 P F := by
  intro Lam ι κ α β _ _ m n O1 O2 ref1 ref2 U1 U2 R1 R2 rho E phi psi h A k hO1 hO2 C D H x₂
    _ hBase hQuant T hUnitsT hS hT hRS hRT hnS hnT x_s x_t rs rt Cs Ct hx_s hx_t hStdS hStdT hKeepS hKeepT hFrameS hFrameT
    keep₁ keep₂
  have hBase0 : H.base 0 = x₂ := congrFun hBase 0
  have hT' : h4HasLocalSkyModuleDataV1 O2 (H.base 0) := hBase0.symm ▸ hT
  have hRT' : h4HasLocalSkyModuleDataV1 R2.object (H.base 0) := hBase0.symm ▸ hRT
  have hnT' : h4IsOpRefinementNear O2 R2.object ref2 (H.base 0) := hBase0.symm ▸ hnT
  obtain ⟨γ,fγ,N1,old1,hi1,hL1,hF1,hOrig1,hNstd1,hCone1⟩ :=
    choose_original_slit_root_at hSlice R1 hO1 x_s Cs 0 hx_s hS hRS hnS hStdS hKeepS
  let _ : Fintype γ := fγ
  obtain ⟨δ,fδ,N2,old2,hi2,hL2,hF2,hOrig2,hNstd2,hCone2⟩ :=
    choose_original_slit_root_at hSlice R2 hO2 x_t Ct (H.base 0) (hx_t.trans hBase0.symm)
      hT' hRT' hnT' hStdT (fun a q hq => hKeepT a q (hBase0 ▸ hq))
  let _ : Fintype δ := fδ
  obtain ⟨hArrow,hSrc,hTgt,_,_,hk⟩ := hQuant
  have ⟨hAn,_,_,_,_,_,_,_,_,_,_,_,_,hGraph⟩ := hArrow
  have hMark1 : N1.flat 0 ((false,false),false) f1CalibratedConePt = R1.object.coneFrame 0 := by
    rw [hF1,hCone1]
    exact hFrameS
  have hMark2 : N2.flat (H.base 0) ((false,false),false) f1CalibratedConePt = R2.object.coneFrame (H.base 0) := by
    rw [hF2,hCone2,hBase0]
    exact hFrameT
  have M := hGlue R1.object R2.object H A k R1.independent R2.independent hArrow hk hAn.continuousAt
    hGraph hRS hRT' (guarded_cover (module_at_of_sky_data hRS) hSrc)
    (guarded_cover (module_at_of_sky_data hRT') hTgt) T hUnitsT.1 N1 N2 hNstd1 hNstd2
    (fun i j q hq => by simpa using hq.1.1) (fun i j q hq => by simpa using hq.1.1) hMark1 hMark2
  exact ⟨γ,δ,fγ,fδ,N1,N2,old1,old2,hi1,hi2,hL1,hL2,hF1,hF2,hOrig1,hOrig2,M,
    slit_read_on_gluing M⟩


private theorem cone_trivialization_ratio
    {g1 g2 : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {h1 h2 : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (ht1 : f1IsConeLocalSystemIso g1 f1TrivialConeLocalSystem h1)
    (ht2 : f1IsConeLocalSystemIso g2 f1TrivialConeLocalSystem h2) :
    f1IsConeLocalSystemIso g2 g1 (fun I q => h2 I q / h1 I q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I q hq
    obtain ⟨r1, hr1, hr1eq⟩ := ht1.1 I q hq
    obtain ⟨r2, hr2, hr2eq⟩ := ht2.1 I q hq
    refine ⟨min r1 r2, lt_min hr1 hr2, fun z hz hDist => ?_⟩
    change h2 I z / h1 I z = h2 I q / h1 I q
    rw [hr1eq z hz (hDist.trans_le (min_le_left _ _)),
      hr2eq z hz (hDist.trans_le (min_le_right _ _))]
  · intro I q hq
    exact div_ne_zero (ht2.2.1 I q hq) (ht1.2.1 I q hq)
  · intro I J q hq
    have h1I := ht1.2.1 I q hq.1
    have h1J := ht1.2.1 J q hq.2
    have h1eq : h1 I q = g1 I J q * h1 J q := by
      simpa only [f1TrivialConeLocalSystem, mul_one] using ht1.2.2 I J q hq
    have h2eq : h2 I q = g2 I J q * h2 J q := by
      simpa only [f1TrivialConeLocalSystem, mul_one] using ht2.2.2 I J q hq
    change h2 I q / h1 I q * g1 I J q = g2 I J q * (h2 J q / h1 J q)
    field_simp [h1I, h1J]
    rw [h1eq, h2eq]
    ring


theorem S_h_4c2c_moving_full_spin_finite_operator_lift_v1_v1
    (hSky : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hSat : T_h_4c2c_moving_physical_chart_saturation_v1)
    (hCells : T_h_4c2c_quantize_prescribed_moving_cells_v1)
    (hChoose : T_h_4c2c_chosen_moving_sky_clock_v1)
    (hTransport : T_h_4c2c_moving_independent_quantized_transport_v1)
    (hUnits : T_h_4c2c_independent_actual_overlap_units_v1)
    (hSlice : T_h_1_refined_slit_root_slice_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1) :
    T_h_4c2c_moving_full_spin_finite_operator_lift_v1 := by
  intro Lam ι κ α₀ β₀ O1 O2 rho E phi psi h A hO1 hO2 C D hArrow hNearY hClockY
    parent1 U parent2 V hU hCovS hV hVU hCovT hCovY
  let sat := h4CompAffHom D (h4CompAffHom C (idCalibratedAffineHom C) h) (idCalibratedAffineHom D)
  obtain ⟨hA,hB,_,hKS,hKT,hGraph,_,hVT,hAffine⟩ :=
    hSat Lam ι κ O1 O2 rho E phi psi h A hO1 hO2 hArrow hNearY hClockY
  have hB0 : sat.base 0 = h.base 0 := congrFun hB 0
  have hNearY' : h4HasLocalSkyModuleDataV1 O2 (sat.base 0) := hB0.symm ▸ hNearY
  have hClockY' : ∀ᶠ x in 𝓝 (sat.base 0), h4MovingAffineClockAtV1 O2 x := hB0.symm ▸ hClockY
  have hCovY' : h4c2c_chartsCoverSky O2 (sat.base 0) parent2 V := hB0.symm ▸ hCovY
  have hKT' : ∀ a b z j, AtlasInChart O2.OY (O2.Q (sat.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (sat.base 0) a b z) j ∈ sat.Vtgt j := by
    rw [hB0]
    exact hKT
  have hNear1 := (hSky.1 O1 hO1).self_of_nhds
  have hNear2 := (hSky.1 O2 hO2).self_of_nhds
  obtain ⟨m,n,p₁,p₂,c₁,c₂,r₁,r₂,k,hCell1,hCell2,hCover1,hCover2,hCoverY,hK⟩ :=
    hCells Lam ι κ α₀ β₀ O1 O2 rho E phi psi sat A hO1 hO2 hA hNear1 hNear2 hNearY' hKS hKT'
      parent1 U hU hCovS parent2 V hV hVU hCovT hCovY'
  let ref1 := parent1 ∘ p₁
  let ref2 := parent2 ∘ p₂
  let U₁ := fun a => Metric.ball (c₁ a) (r₁ a)
  let U₂ := fun b => Metric.ball (c₂ b) (r₂ b)
  have hDom₁ : ∀ a, U₁ a ⊆ sat.Vsrc (ref1 a) :=
    fun a => Metric.ball_subset_closedBall.trans (hCell1 a).2.2
  have hDom₂ : ∀ b, U₂ b ⊆ O2.UY (ref2 b) :=
    fun b => Metric.ball_subset_closedBall.trans ((hCell2 b).2.trans (hVU (p₂ b)))
  obtain ⟨R1,hR1Clock⟩ := hChoose Lam ι m O1 ref1 U₁ hO1 (fun _ => Metric.isOpen_ball)
    (fun a => (hDom₁ a).trans (hA.2.2.2.2.1.1 (ref1 a)).2) hCover1
  obtain ⟨R2,hR2⟩ := hChoose Lam κ n O2 ref2 U₂ hO2 (fun _ => Metric.isOpen_ball) hDom₂ hCover2
  let H := h4CompAffHom D (h4CompAffHom C R1.fromHom sat) R2.toHom
  obtain ⟨hHb,hQuant,hRY,hnRY,hCRY,hGerm⟩ :=
    hTransport Lam ι κ m n O1 O2 ref1 ref2 U₁ U₂ R1 R2 rho E phi psi sat A k hO1 hO2
      hNear1 hNearY' hR2 hClockY' hA hKS hKT' hVT hDom₁ hCoverY hK
  have hnR1 : h4IsOpRefinementNear O1 R1.object ref1 0 := by
    obtain ⟨_,_,_,_,hS,hP,_,_,_,_,_,hM,_⟩ := R1.finite
    filter_upwards [hS,hP,hM] with x hxS hxP hxM
    exact ⟨hxS,hxP,hxM⟩
  have hR1 := (hSky.1 R1.object R1.independent).self_of_nhds
  obtain ⟨T,hUnitsT⟩ := hUnits Lam (Fin m) (Fin n) R1.object R2.object rho E phi psi H A k
    R1.independent R2.independent hQuant
  refine ⟨m,n,p₁,p₂,c₁,c₂,r₁,r₂,R1,R2,H,k,fun a => ⟨(hCell1 a).1,(hCell1 a).2.1⟩,
    hCell2,hCover1,hCover2,hB0 ▸ hCoverY,hHb.trans hB,hGerm h hArrow hB hGraph hAffine,hQuant,hR1,
    hB0 ▸ hRY, hnR1, hB0 ▸ hnRY,hB0 ▸ hCRY,T,hUnitsT,?_,?_⟩
  · intro W₁ W₂ hW₁ hW₂ f₁ f₂ hf₁ hf₂ hAn₁ hAn₂ hF₁ hF₂ ρ
    have hBaseAn : AnalyticAt ℂ h.base 0 := hArrow.1
    have hY : ∀ᶠ x in 𝓝 (0 : MPt), h.base x ∈ W₂ := hBaseAn.continuousAt.tendsto.eventually hW₂
    have hGood : {x | x ∈ W₁ ∧ h.base x ∈ W₂ ∧ AnalyticAt ℂ h.base x} ∈ 𝓝 (0 : MPt) := by
      filter_upwards [hW₁,hY,hBaseAn.eventually_analyticAt] with x h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨W,hW,hOpen,h0⟩ := mem_nhds_iff.mp hGood
    refine ⟨W,hOpen.mem_nhds h0,hOpen,fun x hx => (hW hx).1,
      fun x hx => (hW hx).2.1,?_,?_⟩
    · intro I z hz x hx
      obtain ⟨h₁,h₂,h₃⟩ := hW hx
      exact ((hAn₂ I z hz (h.base x) h₂).comp h₃).div (hAn₁ I z hz x h₁) ((hf₁ x h₁).2.1 I z hz)
    · intro x hx
      obtain ⟨h₁,h₂,_⟩ := hW hx
      have hBfull : H.base = h.base := hHb.trans hB
      rw [hBfull,(hR1Clock.1 x).1,(hR1Clock.1 x).2,
        (hR2.1 (h.base x)).1,(hR2.1 (h.base x)).2]
      refine ⟨cone_trivialization_ratio (hf₁ x h₁) (hf₂ (h.base x) h₂),?_⟩
      dsimp only [ρ]
      rw [(hF₁ x h₁).1, hF₂ (h.base x) h₂]
      exact div_mul_cancel₀ _ (hF₁ x h₁).2
  · intro α β _ _ x_s x_t rs rt Cs Ct hxS hxT hStdS hStdT hKeepS hKeepT hFrameS hFrameT
    exact rooted_module_for_fixed_table hSlice hGlue Lam ι κ α β m n O1 O2 ref1 ref2 U₁ U₂ R1 R2 rho E phi psi sat A k hO1 hO2
      hA hHb hQuant T hUnitsT hNear1 hNearY' hR1 hRY hnR1 hnRY x_s x_t Cs Ct hxS (hxT.trans hB0.symm)
      hStdS hStdT hKeepS (fun b q hq => hKeepT b q (hB0 ▸ hq)) hFrameS (hB0.symm ▸ hFrameT)

end ProjectiveTwistorEinsteinGerms.Cards

end
