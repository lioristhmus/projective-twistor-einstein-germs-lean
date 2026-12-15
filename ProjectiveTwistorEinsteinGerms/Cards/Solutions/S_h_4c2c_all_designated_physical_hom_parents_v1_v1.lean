module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_all_designated_physical_hom_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_slit_original_frame_physical_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_overlap_retained_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_retained_physical_straightening_v1

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem chartsCoverSky_in_chart {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {G : ι → Set P9Pt} (hG : ∀ i, G i ⊆ O.UY i)
    (hCov : h4c2c_chartsCoverSky O x id G) :
    h4c2c_chartsCoverSky O x id (fun i => O.UY i ∩ G i) := by
  intro a b z
  obtain ⟨i, hn1, hn2, hIn, hMem⟩ := hCov a b z
  exact ⟨i, hn1, hn2, hIn, hG i hMem, hMem⟩

private theorem source_slice {ι : Type} {O : IndependentOperatorTuple ι}
    {W : Set MPt} {x : MPt} (hx : x ∈ W)
    (hHol : ∀ a b, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => O.Q p.1 a b p.2)) :
    ∀ a b, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x a b z) := by
  intro a b z _
  obtain ⟨j, hin, hd⟩ := hHol a b (x, z) ⟨hx, trivial⟩
  have hComp : ContinuousAt (fun w : ℂ × ℂ => (x, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨j, hComp.eventually hin, hd.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩

private theorem local_maps_with_fixed_quantizer
    (hCover : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hRecenter : T_h_4c2b_recenter_retained_source_v1)
    (hRetained : T_h_4c2b_retained_physical_straightening_v1) :
    (
  ∀ {Lam : ℂ} {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (x₀ : MPt) (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j)
      (k i j) (opCompPhaseMap O1 h i j)) →
    ContinuousAt h.base x₀ →
    (∀ᶠ x in 𝓝 x₀,
      h4c2c_affineSkyMapAt (opToCalibratedAffine O1) (opToCalibratedAffine O2) h x) →
    h4HasLocalSkyModuleDataV1 O1 x₀ → h4HasLocalSkyModuleDataV1 O2 (h.base x₀) →
    h4c2c_chartsCoverSky O1 x₀ id h.Vsrc →
    h4c2c_chartsCoverSky O2 (h.base x₀) id h.Vtgt →
    ∃ W ∈ 𝓝 x₀, IsOpen W ∧ ∀ x ∈ W,
      OpIsLocallyStandardModuleAtV2 O1 x ∧ OpIsLocallyStandardModuleAtV2 O2 (h.base x) ∧
      ∀ a' b' w, ∃ (i : ι) (j : κ) (q' : ℂ × ℂ),
        P1P1Same a' b' w (O2.modPatch j).1 (O2.modPatch j).2 q' ∧
        (q', (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h x i j ∧
        h4RetainedMovingLocalMapV1 O1 O2 h k x i j q') := by
  intro Lam ι κ O1 O2 rho E phi psi x₀ h A k hO1 hO2 hArr hk hBase0 hGraph
    hLoc1 hLoc2 hGuard1 hGuard2
  have ⟨_, _, _, _, hVs, hVt, hf, hfInv, hFwd, hBwd, hDiff, hContact, _, _⟩ := hArr
  have ⟨hZ1, _, _, hDarb1, hPhase1, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  have ⟨hZ2, _, _, hDarb2, hPhase2, _, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  have hAt1 := hCal1.1.1
  have hAt2 := hCal2.1.1
  have hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i) :=
    fun i => ⟨(hZ1.1 i).1, (hZ1.1 i).2, hPhase1 i⟩
  have hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j) :=
    fun j => ⟨(hZ2.1 j).1, (hZ2.1 j).2, hPhase2 j⟩
  obtain ⟨Wc, hWc, _, hCovered⟩ :=
    hCover.2 x₀ id id O1.UY O2.UY k hO1 hO2 hArr hBase0 hGraph hLoc1 hLoc2
      hAt1.1 hAt2.1
      (chartsCoverSky_in_chart (fun i => (hVs.1 i).2) hGuard1)
      (chartsCoverSky_in_chart (fun j => (hVt.1 j).2) hGuard2)
      (fun i j V U hV hcV hVs' hU hcU hU' hMap =>
        hk i j V U hV hcV hVs' hU hcU (fun _ hy => (hU' hy).1) hMap)
  obtain ⟨Ws, hWs, _, hHol1, hData1⟩ := hLoc1
  obtain ⟨Wt, hWt, _, _, hData2⟩ := hLoc2
  have hPull : ∀ᶠ x in 𝓝 x₀, h.base x ∈ Wt :=
    hBase0.preimage_mem_nhds hWt
  have hNear : ∀ᶠ x in 𝓝 x₀, (x ∈ Wc ∧ x ∈ Ws) ∧ h.base x ∈ Wt :=
    (Filter.Eventually.and (Filter.Eventually.and hWc hWs) hPull)
  obtain ⟨W, hSub, hOpen, h0⟩ := mem_nhds_iff.mp hNear
  refine ⟨W, hOpen.mem_nhds h0, hOpen, ?_⟩
  intro x hx
  obtain ⟨⟨hxc, hxs⟩, hxt⟩ := hSub hx
  obtain ⟨hStd1, hStd2, hCov⟩ := hCovered x hxc
  refine ⟨hStd1,hStd2,?_⟩
  intro a' b' w
  let R := h4RecenterPointV1 O1 x
  let g := h4RecenterArrowSourceV1 h x
  obtain ⟨hStdR, hSkyR, hQ, hMod, hAct, _, _, _, _, hBase, hDom⟩ := hRecenter O1 O2 h x
  change R.Q 0 = O1.Q x at hQ
  change R.modDom 0 = O1.modDom x at hMod
  change R.modAct 0 = O1.modAct x at hAct
  change g.base 0 = h.base x at hBase
  change ∀ i j, opCompPhaseMap R g i j = opCompPhaseMap O1 h i j ∧
    opCompDtgt R O2 g i j = opCompDtgt O1 O2 h i j ∧
    opCompModDsrcV2 R O2 g i j = h4ModSrcAtV1 O1 O2 h x i j ∧
    opCompModDtgtV2 R O2 g i j = h4ModTgtAtV1 O1 O2 h x i j at hDom
  have hCoverX (a b : Bool) (z : ℂ × ℂ) : ∃ i j q',
      P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 q' ∧
      (q', (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h x i j := by
    obtain ⟨i, j, _, q', hSame, _, _, _, _, _, _, _, _, _, _, _, _, hRad⟩ := hCov a b z
    exact ⟨i, j, q', hSame, (hRad 1 one_ne_zero).2.2.2⟩
  have hCovR (a b : Bool) (z : ℂ × ℂ) : ∃ i j q', True ∧
      P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 q' ∧
      (q', (1 : ℂ)) ∈ opCompModDtgtV2 R O2 g i j := by
    obtain ⟨i, j, q', hSame, hq'⟩ := hCoverX a b z
    refine ⟨i, j, q', trivial, hSame, ?_⟩
    rwa [(hDom i j).2.2.2]
  obtain ⟨i, j, q', hSame, hq'⟩ := hCoverX a' b' w
  have hHolR : ∀ a b, IsAtlasHolOn R.OY R.phiY Set.univ (fun z : ℂ × ℂ => R.Q 0 a b z) := by
    rw [hQ]
    exact source_slice hxs hHol1
  have hStdT : OpIsLocallyStandardModuleAtV2 O2 (g.base 0) := by
    rwa [hBase]
  have hSkyT : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (g.base 0) := by
    rw [hBase]
    exact (hData2 (h.base x) hxt).1
  have hkR (i : ι) (j : κ) (_ : True) :
      f1IsSheafLocalOpMap (R.UOp i) (opCompDtgt R O2 g i j) (k i j) (opCompPhaseMap R g i j) := by
    rw [(hDom i j).1, (hDom i j).2.1]
    exact hk i j
  have hHit : (q', (1 : ℂ)) ∈ opCompModDtgtV2 R O2 g i j := by
    rwa [(hDom i j).2.2.2]
  have hLocal := hRetained (O1 := R) (O2 := O2) (h := g) (kOp := k) (Allowed := fun _ _ => True)
    hAt1 hAt2 (hSkyR.mpr (hData1 x hxs).1) hSkyT hHolR hDarb1 hDarb2 hUOp1 hUOp2
    (hStdR.mpr hStd1) hStdT hVs.1 hVt.1 hf hfInv (fun p q => ⟨hFwd p q, hBwd p q⟩)
    (fun i j => (hDiff i j).1) hContact hCovR hkR i j trivial q' hHit
  have hLift (U : Set F1PhasePt) (V : Set ((ℂ × ℂ) × ℂ)) :
      OpModDomLiftsInto R 0 i U V ↔ OpModDomLiftsInto O1 x i U V := by
    unfold OpModDomLiftsInto
    rw [hQ, hMod]
    rfl
  refine ⟨i, j, q', hSame, hq', ?_⟩
  unfold h4RetainedMovingLocalMapV1
  simp only [hBase, hQ, hAct, hLift, (hDom i j).1, (hDom i j).2.1, (hDom i j).2.2.1,
    (hDom i j).2.2.2] at hLocal
  simpa only [R, g, h4RecenterPointV1, h4ReindexPointV1, h4RecenterArrowSourceV1] using hLocal


private lemma h4c2c_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hz, (inv_inv z).symm⟩

private lemma h4c2c_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private theorem h4c2c_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a1 b1 z a2 b2 w) : P1P1Same a2 b2 w a1 b1 z :=
  ⟨h4c2c_p1Same_symm h.1, h4c2c_p1Same_symm h.2⟩

private theorem h4c2c_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2c_p1Same_trans h1.1 h2.1, h4c2c_p1Same_trans h1.2 h2.2⟩

private theorem h4c2c_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private theorem h4c2c_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private lemma h4b1_p1_norm_le_one (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (z' : ℂ), P1Same a z a' z' ∧ ‖z'‖ ≤ 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, h⟩
  · push Not at h
    have hz : z ≠ 0 := by intro hz0; subst hz0; simp at h; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hz, rfl⟩, ?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h.le

private lemma h4b1_p1p1_norm_le_one (a b : Bool) (z : ℂ × ℂ) :
    ∃ (a' b' : Bool) (z' : ℂ × ℂ), P1P1Same a b z a' b' z' ∧ ‖z'.1‖ ≤ 1 ∧ ‖z'.2‖ ≤ 1 := by
  obtain ⟨a', z1', h1, hn1⟩ := h4b1_p1_norm_le_one a z.1
  obtain ⟨b', z2', h2, hn2⟩ := h4b1_p1_norm_le_one b z.2
  exact ⟨a', b', (z1', z2'), ⟨h1, h2⟩, hn1, hn2⟩

private def angularOverlap (σ τ : P1P1Chart) : Set (ℂ × ℂ) :=
  {z | (σ.1 ≠ τ.1 → z.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → z.2 ≠ 0)}

private lemma angularOverlap_open (σ τ : P1P1Chart) : IsOpen (angularOverlap σ τ) := by
  have hz : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have h₁ : IsOpen {z : ℂ × ℂ | σ.1 ≠ τ.1 → z.1 ≠ 0} := by
    by_cases hh : σ.1 = τ.1
    · simp [hh]
    · have heq : {z : ℂ × ℂ | σ.1 ≠ τ.1 → z.1 ≠ 0} = Prod.fst ⁻¹' {z : ℂ | z ≠ 0} := by
        ext z
        simp [hh]
      rw [heq]
      exact hz.preimage continuous_fst
  have h₂ : IsOpen {z : ℂ × ℂ | σ.2 ≠ τ.2 → z.2 ≠ 0} := by
    by_cases hh : σ.2 = τ.2
    · simp [hh]
    · have heq : {z : ℂ × ℂ | σ.2 ≠ τ.2 → z.2 ≠ 0} = Prod.snd ⁻¹' {z : ℂ | z ≠ 0} := by
        ext z
        simp [hh]
      rw [heq]
      exact hz.preimage continuous_snd
  exact h₁.inter h₂

private lemma angularOverlap_cont (σ τ : P1P1Chart) :
    ContinuousOn (fun z : ℂ × ℂ => (![(p1p1Coord σ τ z).1, (p1p1Coord σ τ z).2] : H3ModQ))
      (angularOverlap σ τ) := by
  have h₁ : ContinuousOn (fun z : ℂ × ℂ => p1FactorCoord σ.1 τ.1 z.1) (angularOverlap σ τ) := by
    by_cases h : σ.1 = τ.1
    · simpa only [p1FactorCoord,h,ite_true] using continuous_fst.continuousOn
    · have hinv := continuous_fst.continuousOn.inv₀ (s := angularOverlap σ τ) (fun z hz => hz.1 h)
      refine hinv.congr (fun z _ => ?_)
      simp [p1FactorCoord,h,Pi.inv_apply]
  have h₂ : ContinuousOn (fun z : ℂ × ℂ => p1FactorCoord σ.2 τ.2 z.2) (angularOverlap σ τ) := by
    by_cases h : σ.2 = τ.2
    · simpa only [p1FactorCoord,h,ite_true] using continuous_snd.continuousOn
    · have hinv := continuous_snd.continuousOn.inv₀ (s := angularOverlap σ τ) (fun z hz => hz.2 h)
      refine hinv.congr (fun z _ => ?_)
      simp [p1FactorCoord,h,Pi.inv_apply]
  exact continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨h₁,h₂⟩)

private theorem choose_finite_sky_parents
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (hAll : ∀ a b (z : ℂ × ℂ), ∃ P : H4FinitePhysicalParentV1 O1 O2 h k,
      P1P1Same a b z (O2.modPatch P.j).1 (O2.modPatch P.j).2 P.center) :
    ∃ parents : Finset (H4FinitePhysicalParentV1 O1 O2 h k),
      ∀ a b (z : ℂ × ℂ), ∃ P ∈ parents, ∃ w,
        P1P1Same a b z (O2.modPatch P.j).1 (O2.modPatch P.j).2 w ∧
        (![w.1,w.2] : H3ModQ) ∈ P.target := by
  classical
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  let G (σ : P1P1Chart) (P : H4FinitePhysicalParentV1 O1 O2 h k) : Set (ℂ × ℂ) :=
    {z ∈ angularOverlap σ (O2.modPatch P.j) |
      (![ (p1p1Coord σ (O2.modPatch P.j) z).1, (p1p1Coord σ (O2.modPatch P.j) z).2] : H3ModQ) ∈ P.target}
  have hGo (σ : P1P1Chart) (P : H4FinitePhysicalParentV1 O1 O2 h k) : IsOpen (G σ P) :=
    (angularOverlap_cont σ (O2.modPatch P.j)).isOpen_inter_preimage
      (angularOverlap_open σ (O2.modPatch P.j)) Metric.isOpen_ball
  have hCov (σ : P1P1Chart) : K ⊆ ⋃ P, G σ P := by
    intro z _
    obtain ⟨P,hP⟩ := hAll σ.1 σ.2 z
    obtain ⟨h₁,h₂,hcoord⟩ := h4c2c_p1p1Coord_of_same hP
    refine Set.mem_iUnion.mpr ⟨P,⟨⟨h₁,h₂⟩,?_⟩⟩
    rw [show p1p1Coord σ (O2.modPatch P.j) z = P.center from hcoord]
    exact Metric.mem_ball_self P.spec.1
  have hFin (σ : P1P1Chart) := hK.elim_finite_subcover (G σ) (hGo σ) (hCov σ)
  choose sub hSub using hFin
  refine ⟨Finset.univ.biUnion sub,?_⟩
  intro a b z
  obtain ⟨a',b',z',hz,hn1,hn2⟩ := h4b1_p1p1_norm_le_one a b z
  have hzK : z' ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hn1,
     by simpa only [Metric.mem_closedBall, dist_zero_right] using hn2⟩
  have hCover := hSub (a',b') hzK
  simp only [Set.mem_iUnion] at hCover
  obtain ⟨P,hP,hz'⟩ := hCover
  let w := p1p1Coord (a',b') (O2.modPatch P.j) z'
  have hIn : P1P1Same a' b' z' (O2.modPatch P.j).1 (O2.modPatch P.j).2 w :=
    h4c2c_p1p1Same_p1p1Coord hz'.1.1 hz'.1.2
  exact ⟨P,Finset.mem_biUnion.mpr ⟨(a',b'),Finset.mem_univ _,hP⟩,w,
    h4c2c_p1p1Same_trans hz hIn,hz'.2⟩

theorem S_h_4c2c_all_designated_physical_hom_parents_v1_v1
    (hCover : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hRecenter : T_h_4c2b_recenter_retained_source_v1)
    (hRetained : T_h_4c2b_retained_physical_straightening_v1)
    (hRoot : T_h_4c2b_slit_original_frame_physical_v1)
    (hHom : T_h_4c2b_hom_overlap_retained_windows_v1) :
    T_h_4c2c_all_designated_physical_hom_parents_v1 := by
  intro Lam ι κ O1 O2 rho E phi psi h A k hO1 hO2 hPhys hk hBase hGraph hLoc1 hLoc2 hGuard1 hGuard2 T hT
  obtain ⟨W,hW,_,hMap⟩ := local_maps_with_fixed_quantizer hCover hRecenter hRetained
    O1 O2 0 h A k hO1 hO2 hPhys hk hBase hGraph hLoc1 hLoc2 hGuard1 hGuard2
  obtain ⟨hStd1,hStd2,hOverSky⟩ := hMap 0 (mem_of_mem_nhds hW)
  have hAllPairs : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j →
      ∃ P : H4FinitePhysicalParentV1 O1 O2 h k, P.i = i ∧ P.j = j ∧ P.center = q := by
    have ⟨_, _, _, _, hVs, hVt, hf, hfInv, hFwd, hBwd, hDiff, hContact, _, _⟩ := hPhys
    have ⟨hZ1, _, _, hDarb1, hPhase1, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
    have ⟨hZ2, _, _, hDarb2, hPhase2, _, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
    obtain ⟨Ws, hWs, _, hHol1, hData1⟩ := hLoc1
    obtain ⟨Wt, hWt, _, _, hData2⟩ := hLoc2
    have h0 := mem_of_mem_nhds hWs
    have hx := mem_of_mem_nhds hWt
    let R := h4RecenterPointV1 O1 0
    let g := h4RecenterArrowSourceV1 h 0
    obtain ⟨hStdR,hSkyR,hQ,hMod,hAct,_,_,_,_,hBase,hDom⟩ := hRecenter O1 O2 h 0
    change R.Q 0 = O1.Q 0 at hQ
    change R.modDom 0 = O1.modDom 0 at hMod
    change R.modAct 0 = O1.modAct 0 at hAct
    change g.base 0 = h.base 0 at hBase
    change ∀ i j, opCompPhaseMap R g i j = opCompPhaseMap O1 h i j ∧
      opCompDtgt R O2 g i j = opCompDtgt O1 O2 h i j ∧
      opCompModDsrcV2 R O2 g i j = h4ModSrcAtV1 O1 O2 h 0 i j ∧
      opCompModDtgtV2 R O2 g i j = h4ModTgtAtV1 O1 O2 h 0 i j at hDom
    have hCov : ∀ a b (z : ℂ × ℂ), ∃ i j q, True ∧
        P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 q ∧
        (q, (1 : ℂ)) ∈ opCompModDtgtV2 R O2 g i j := by
      intro a b z
      obtain ⟨i,j,q,hSame,hHit,_⟩ := hOverSky a b z
      exact ⟨i,j,q,trivial,hSame,by rwa [(hDom i j).2.2.2]⟩
    have hHolR : ∀ a b, IsAtlasHolOn R.OY R.phiY Set.univ (fun z : ℂ × ℂ => R.Q 0 a b z) := by
      rw [hQ]
      exact source_slice h0 hHol1
    have hStdT : OpIsLocallyStandardModuleAtV2 O2 (g.base 0) := by rwa [hBase]
    have hSkyT : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (g.base 0) := by
      rw [hBase]
      exact (hData2 (h.base 0) hx).1
    have hkR (i : ι) (j : κ) (_ : True) :
        f1IsSheafLocalOpMap (R.UOp i) (opCompDtgt R O2 g i j) (k i j) (opCompPhaseMap R g i j) := by
      rw [(hDom i j).1, (hDom i j).2.1]
      exact hk i j
    intro i j q hHit
    have hgHit : (q,(1 : ℂ)) ∈ opCompModDtgtV2 R O2 g i j := by rwa [(hDom i j).2.2.2]
    have hData := hRetained (O1 := R) (O2 := O2) (h := g) (kOp := k) (Allowed := fun _ _ => True)
      hCal1.1.1 hCal2.1.1 (hSkyR.mpr (hData1 0 h0).1) hSkyT hHolR
      hDarb1 hDarb2 (fun a => ⟨(hZ1.1 a).1,(hZ1.1 a).2,hPhase1 a⟩)
      (fun a => ⟨(hZ2.1 a).1,(hZ2.1 a).2,hPhase2 a⟩)
      (hStdR.mpr hStd1) hStdT hVs.1 hVt.1 hf hfInv (fun p q => ⟨hFwd p q,hBwd p q⟩)
      (fun a b => (hDiff a b).1) hContact hCov hkR i j trivial q hgHit
    have hLift (U : Set F1PhasePt) (V : Set ((ℂ × ℂ) × ℂ)) :
        OpModDomLiftsInto R 0 i U V ↔ OpModDomLiftsInto O1 0 i U V := by
      unfold OpModDomLiftsInto
      rw [hQ,hMod]
      rfl
    have hData' : h4RetainedMovingLocalMapV1 O1 O2 h k 0 i j q := by
      unfold h4RetainedMovingLocalMapV1
      simp only [hBase,hQ,hAct,hLift,(hDom i j).1,(hDom i j).2.1,(hDom i j).2.2.1,
        (hDom i j).2.2.2] at hData
      simpa only [R,g,h4RecenterPointV1,h4ReindexPointV1,h4RecenterArrowSourceV1] using hData
    obtain ⟨r,Vs,F,FI,χ,χI,lam,J,φ1,φ1I,φ2,φ2I,Φ,iso1,iso1I,iso2,iso2I,τ,τI,hAll⟩ :=
      hRoot O1 O2 h k 0 i j q hStd1 hStd2 hData'
    exact ⟨⟨i,j,q,hHit,r,Vs,F,FI,χ,χI,lam,J,φ1,φ1I,φ2,φ2I,Φ,iso1,iso1I,iso2,iso2I,τ,τI,hAll⟩,
      rfl,rfl,rfl⟩
  have hAll (a b : Bool) (z : ℂ × ℂ) : ∃ P : H4FinitePhysicalParentV1 O1 O2 h k,
      P1P1Same a b z (O2.modPatch P.j).1 (O2.modPatch P.j).2 P.center := by
    obtain ⟨i,j,q,hSame,hDom,_⟩ := hOverSky a b z
    obtain ⟨P,_,hj,hq⟩ := hAllPairs i j q hDom
    exact ⟨P,by rwa [hj,hq]⟩
  obtain ⟨fin,hFin⟩ := choose_finite_sky_parents hAll
  refine ⟨hAllPairs,fin,hFin,?_⟩
  intro P Q u hu v hv hSame Ns Nt hNs hNt hs ht
  obtain ⟨hZ1,hPhi1,_,hDarb1,hPhase1,hOPhase1,_,_,_,_,_,_,hCal1,_,_⟩ := hO1
  obtain ⟨hZ2,hPhi2,_,hDarb2,hPhase2,hOPhase2,_,_,_,_,_,_,hCal2,_,_⟩ := hO2
  obtain ⟨_,_,_,_,hVs,hVt,hf,hfInv,hFwd,hBwd,hDiff,hC,hCoc,_⟩ := hPhys
  obtain ⟨W₁,hW₁,_,_,hD₁⟩ := hLoc1
  obtain ⟨W₂,hW₂,_,_,hD₂⟩ := hLoc2
  obtain ⟨hSky1,hAxes1,_⟩ := hD₁ 0 (mem_of_mem_nhds hW₁)
  obtain ⟨hSky2,hAxes2,_⟩ := hD₂ (h.base 0) (mem_of_mem_nhds hW₂)
  have hP := P.spec
  change 0 < P.radius ∧ _ at hP
  obtain ⟨_,hPs,_,hPsDom,hPtDom,hPa,hPaI,hPc,hPcI,_,_,_,_,_,_,_,_,_,_,hFP,hFIP,hPP,_,_,_⟩ := hP
  have hQ := Q.spec
  change 0 < Q.radius ∧ _ at hQ
  obtain ⟨_,hQs,_,hQsDom,hQtDom,hQa,hQaI,hQc,hQcI,_,_,_,_,_,_,_,_,_,_,hFQ,hFIQ,hQQ,_,_,_⟩ := hQ
  have hSurj (A B : Set H3ModQ) (hAo : IsOpen A) (hA : A ⊆ Q.source)
      (hBo : IsOpen B) (hB : B ⊆ Q.target)
      (hχ : Set.MapsTo Q.angle B A) (hχI : Set.MapsTo Q.angleInv A B)
      (d : ℤ) (w : OpModSec) (hw : opModIsAnalytic d (h1SymbolCone B) w) :
      ∃ v, opModIsAnalytic d (h1SymbolCone A) v ∧ opModEqOn (h1SymbolCone B) (Q.forward v) w :=
    ⟨Q.reverse w, (hFIQ A B hAo hA hBo hB hχI).2.2.2 d w hw,
      (hQQ A B hAo hA hBo hB hχ hχI).2 d w hw⟩
  exact hHom (O1 := O1) (O2 := O2) (h := h) (kOp := k) (TOp := T)
    hCal1.1.1 hCal2.1.1 hCal1.1.2.1 hCal2.1.2.1 hSky1 hSky2 hDarb1 hDarb2
    (fun i => ⟨(hZ1.1 i).1,(hZ1.1 i).2,hPhase1 i⟩)
    (fun j => ⟨(hZ2.1 j).1,(hZ2.1 j).2,hPhase2 j⟩)
    (fun i j => ⟨(hZ1.2.1 i j).1,(hZ1.2.1 i j).2.1,(hZ1.2.1 i j).2.2,(hOPhase1 i j).1⟩)
    (fun i j => ⟨(hZ2.2.1 i j).1,(hZ2.2.1 i j).2.1,(hZ2.2.1 i j).2.2,(hOPhase2 i j).1⟩)
    (fun a b z t ht => (hAxes1 a b z t ht).2.1)
    (fun a b z t ht => (hAxes2 a b z t ht).2.1)
    hPhi1 hPhi2 hStd1 hStd2 hVs.1 hVt.1 hf hfInv (fun p q => ⟨hFwd p q,hBwd p q⟩)
    (fun i j => (hDiff i j).1) hC (fun i i' j j' y y' a b c d e => (hCoc i i' j j' y y' a b c d e).1)
    (hk P.i P.j) (hk Q.i Q.j) (hT P.i Q.i P.j Q.j)
    hPs Metric.isOpen_ball hQs Metric.isOpen_ball hPsDom hPtDom hQsDom hQtDom
    hPa hPaI hQa hQaI hPc hPcI hQc hQcI hFP hFIP hPP hFQ hSurj hu hv hSame hNs hNt hs ht

end ProjectiveTwistorEinsteinGerms.Cards

end
