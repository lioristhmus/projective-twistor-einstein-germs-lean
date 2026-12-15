module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3a_moving_ref_eval_and_iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3c_src_id_rooted_transfer_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Atlas, Sky, and Phase Utilities -/

private lemma h3m3c_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m3c_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3m3c_cal hO).1.1

private lemma h3m3c_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3m3c_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3m3c_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3m3c_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩; exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma h3m3c_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3m3c_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3m3c_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3m3c_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3m3c_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h3m3c_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  intro h0
  have h := (h3m3c_cal hO).1.2.1.1.2.2 i j i y hy ((h3m3c_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h3m3c_cal hO).1.2.1.1.2.1 i y (((h3m3c_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm

private lemma h3m3c_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h3m3c_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]

private lemma h3m3c_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact continuous_snd
    · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h3m3c_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) :
    ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h3m3c_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c := h3m3c_contOn_p2c (fun q (hq : q ∈ O.OOp i j) => (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq))
  have hMaps := (hO.2.2.2.2.2.1 i j).1
  exact h3m3c_cont_c2p.comp_continuousOn (((h3m3c_at hO).2.2.2.1 i j).continuousOn.comp hP2c hMaps |>.prodMk
    (((((h3m3c_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hMaps).inv₀
      (fun q hq => h3m3c_cY_ne_zero hO i j _ (hMaps hq))).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn))

private lemma h3m3c_atlasMap_open_cont {ι κ : Type}
    {U2 : κ → Set P9Pt} {O1 : ι → ι → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {φ1 : ι → ι → P9Pt → P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V1 : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hV1 : ∀ i, IsOpen (V1 i))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V1 f) (i : ι) (j : κ) :
    IsOpen {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord φ2 (f (i, y)) j)
      {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} := by
  have hLoc : ∀ y, y ∈ V1 i → AtlasInChart O2 (f (i, y)) j →
      (∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j) ∧
      ContinuousAt (fun y' => atlasCoord φ2 (f (i, y')) j) y := by
    intro y hy hIn
    rcases hMap.2 (i, y) hy with ⟨j0, hIn0, hDiff⟩
    have hInO : atlasCoord φ2 (f (i, y)) j0 ∈ O2 j0 j :=
      (h3m3c_same_trans hA2 (h3m3c_same_symm hA2 (h3m3c_in_coord hIn0.self_of_nhds)) (h3m3c_in_coord hIn)).1
    have hEv := Filter.Eventually.and ((hV1 i).mem_nhds hy)
      (hIn0.and (hDiff.continuousAt.preimage_mem_nhds ((hA2.2.1 j0 j).1.mem_nhds hInO)))
    refine ⟨hEv.mono fun y' ⟨hy', h0', hO'⟩ => ⟨hy', (h3m3c_same_trans hA2 (h3m3c_in_coord h0')
      (⟨hO', rfl⟩ : AtlasSame O2 φ2 (j0, atlasCoord φ2 (f (i, y')) j0) (j, φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)))).1⟩, ?_⟩
    have hComp : ContinuousAt (fun y' => φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)) y :=
      ContinuousAt.comp (g := φ2 j0 j) (f := fun y' => atlasCoord φ2 (f (i, y')) j0)
        ((hA2.2.2.2.1 j0 j).continuousOn.continuousAt ((hA2.2.1 j0 j).1.mem_nhds hInO)) hDiff.continuousAt
    exact hComp.congr (hEv.mono fun y' ⟨_, h0', hO'⟩ => (hA2.2.2.2.2.2.2.1 (f (i, y')).1 j0 j (f (i, y')).2 h0' hO').2)
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => (hLoc y hy.1 hy.2).1, fun y hy => (hLoc y hy.1 hy.2).2.continuousWithinAt⟩

private lemma h3m3c_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {V : ι → Set P9Pt}
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O x id V := fun a b z => by
  rcases (h3m3c_modAt hSky).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma h3m3c_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by fin_cases k <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)

private lemma h3m3c_p1p1_cont (σ τ : Bool × Bool) :
    ContinuousOn (fun q : ℂ × ℂ => p1p1Coord σ τ q) {q | (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0)} := by
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
  refine ContinuousOn.prodMk ?_ ?_
  · cases s1 <;> cases t1 <;> dsimp only [p1p1Coord]
    · exact continuous_fst.continuousOn
    · exact continuous_fst.continuousOn.inv₀ fun q hq => hq.1 (by decide)
    · exact continuous_fst.continuousOn.inv₀ fun q hq => hq.1 (by decide)
    · exact continuous_fst.continuousOn
  · cases s2 <;> cases t2 <;> dsimp only [p1p1Coord]
    · exact continuous_snd.continuousOn
    · exact continuous_snd.continuousOn.inv₀ fun q hq => hq.2 (by decide)
    · exact continuous_snd.continuousOn.inv₀ fun q hq => hq.2 (by decide)
    · exact continuous_snd.continuousOn

/-! ### Section 2: Main Source-`id` Rooted Transfer -/

private lemma h3m3c_top_descent {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    (_hO1C : IsIndependentOperatorObjectV2 Lam O1_C)
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hcC_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi cC.affHom cC.spin)
    (hcC_T : ∀ a1 a2 b1 b2, let Dov := opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2
      f1ZIsAnalytic 0 Dov (cC.TOp a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (cC.TOp a1 a2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (cC.TOp a1 a2 b1 b2)) (cC.TOp a1 a2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (cC.TOp a1 a2 b1 b2) (f1ZAdjoint 0 (cC.TOp a1 a2 b1 b2))) f1ZOne ∧
      ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O1_C.UOp a2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
        MapsTo (fun q => opCompPhaseMap O1_C cC.affHom a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (cC.kOp a1 b1 (O1_C.phiOp a1 a2 P))
          (f1ZProd m 0 (f1ZProd 0 m (cC.TOp a1 a2 b1 b2) (O2_C.phiOp b1 b2 (cC.kOp a2 b2 P))) (f1ZAdjoint 0 (cC.TOp a1 a2 b1 b2))))
    (hArrE : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) rho E phi psi hE cC.spin)
    (hU : ∀ a b y, hE.unit a b y = cC.affHom.unit a b y)
    (hMapsU : ∀ (a : Fin m) (b : Fin n) (w : P9Pt), w ∈ hE.Vtgt b → AtlasInChart O1_E.OY (hE.fInv (b, w)) a →
      atlasCoord O1_E.phiY (hE.fInv (b, w)) a ∈ cC.affHom.Vsrc a ∧
      AtlasInChart O2_C.OY (cC.affHom.f (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a)) b ∧
      atlasCoord O2_C.phiY (cC.affHom.f (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a)) b = w)
    (hDtgt : ∀ a b q, q ∈ opCompDtgt O1_E O2_C hE a b →
      q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧
      opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q)
    (hDovSub : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_C hE a1 a2 b1 b2 →
      q ∈ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2)
    (hPhCont : ∀ (a : Fin m) (b : Fin n),
      let D := O2_C.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b ∧ AtlasInChart O1_E.OY (hE.fInv (b, w)) a}
      IsOpen D ∧ ContinuousOn (opCompPhaseMap O1_E hE a b) D)
    (hkOp : ∀ a b, f1IsSheafLocalOpMap (O1_E.UOp a) (opCompDtgt O1_E O2_C hE a b)
      (cC.kOp a b) (opCompPhaseMap O1_E hE a b)) :
    ∀ a1 a2 b1 b2, let Dov := opCompDov O1_E O2_C hE a1 a2 b1 b2
      f1ZIsAnalytic 0 Dov (cC.TOp a1 a2 b1 b2) ∧ f1FirstUnitClass Dov (cC.TOp a1 a2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (cC.TOp a1 a2 b1 b2)) (cC.TOp a1 a2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (cC.TOp a1 a2 b1 b2) (f1ZAdjoint 0 (cC.TOp a1 a2 b1 b2))) f1ZOne ∧
      ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O1_E.UOp a2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
        MapsTo (fun q => opCompPhaseMap O1_E hE a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (cC.kOp a1 b1 (O1_E.phiOp a1 a2 P))
          (f1ZProd m 0 (f1ZProd 0 m (cC.TOp a1 a2 b1 b2) (O2_C.phiOp b1 b2 (cC.kOp a2 b2 P))) (f1ZAdjoint 0 (cC.TOp a1 a2 b1 b2))) := by
  have hA1E := h3m3c_at hO1E
  have hDovOC : ∀ a1 a2 b1 b2, IsOpen (opCompDov O1_E O2_C hE a1 a2 b1 b2) ∧ f1IsConic (opCompDov O1_E O2_C hE a1 a2 b1 b2) := by
    intro a1 a2 b1 b2
    have hP1 := hPhCont a1 b1; have hP2 := hPhCont a2 b2
    have hSC := h3m3c_symp_contOn hO2C b1 b2
    let S1 := O2_C.OOp b1 b2 ∩ (O2_C.UOp b1 ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b1 ∧ AtlasInChart O1_E.OY (hE.fInv (b1, w)) a1})
    have hS1o : IsOpen S1 := (hO2C.1.2.1 b1 b2).1.inter hP1.1
    have hS2o : IsOpen (S1 ∩ f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) ⁻¹'
        (O2_C.UOp b2 ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b2 ∧ AtlasInChart O1_E.OY (hE.fInv (b2, w)) a2})) :=
      (hSC.mono Set.inter_subset_left).isOpen_inter_preimage hS1o hP2.1
    have hS3o := (hP1.2.mono (Set.inter_subset_left.trans Set.inter_subset_right)).isOpen_inter_preimage hS2o (hO1E.1.2.1 a1 a2).1
    have hS4o := ((hP2.2.comp (hSC.mono (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)))
      (fun _ h => h.1.2))).isOpen_inter_preimage hS3o (hO1E.1.1 a2).1
    have hEqDov : opCompDov O1_E O2_C hE a1 a2 b1 b2 =
        ((S1 ∩ f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) ⁻¹'
          (O2_C.UOp b2 ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b2 ∧ AtlasInChart O1_E.OY (hE.fInv (b2, w)) a2})) ∩
          opCompPhaseMap O1_E hE a1 b1 ⁻¹' O1_E.OOp a1 a2) ∩
        (opCompPhaseMap O1_E hE a2 b2 ∘ f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2)) ⁻¹' O1_E.UOp a2 := by
      ext q; constructor
      · intro hq
        have hY := (hO2C.2.2.2.2.2.1 b1 b2).1 hq.1
        have hP2cS : f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) = O2_C.phiY b1 b2 (f1PhaseToContact q) :=
          h3m3c_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3m3c_cY_ne_zero hO2C b1 b2 _ hY)) ((hO2C.2.2.2.2.1 b1).1 ((hO2C.1.2.1 b1 b2).2.2 hq.1)))
        exact ⟨⟨⟨⟨hq.1, (hO2C.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1⟩,
          (hO2C.1.2.1 b2 b1).2.2 ((hO2C.2.2.2.2.2.1 b1 b2).2 hq.1),
          by rw [hP2cS]; exact hq.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1⟩, hq.2.2.2.2.2.1⟩, hq.2.2.2.2.2.2⟩
      · intro hq
        have hY := (hO2C.2.2.2.2.2.1 b1 b2).1 hq.1.1.1.1
        have hP2cS : f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) = O2_C.phiY b1 b2 (f1PhaseToContact q) :=
          h3m3c_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3m3c_cY_ne_zero hO2C b1 b2 _ hY)) ((hO2C.2.2.2.2.1 b1).1 ((hO2C.1.2.1 b1 b2).2.2 hq.1.1.1.1)))
        exact ⟨hq.1.1.1.1, hq.1.1.1.2.2.1, by rw [← hP2cS]; exact hq.1.1.2.2.1,
          hq.1.1.1.2.2.2, by rw [← hP2cS]; exact hq.1.1.2.2.2, hq.1.2, hq.2⟩
    refine ⟨hEqDov.symm ▸ hS4o, fun q hq s0 hs0 => ?_⟩
    have hP2cS := h3m3c_p2c_scale q hs0
    have hSympS : f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) (q.1, s0 • q.2) =
        ((f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q).1, s0 • (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q).2) := by
      ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
    have hPh1S : opCompPhaseMap O1_E hE a1 b1 (q.1, s0 • q.2) =
        ((opCompPhaseMap O1_E hE a1 b1 q).1, s0 • (opCompPhaseMap O1_E hE a1 b1 q).2) := by
      ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
    have hPh2S : opCompPhaseMap O1_E hE a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) (q.1, s0 • q.2)) =
        ((opCompPhaseMap O1_E hE a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)).1,
          s0 • (opCompPhaseMap O1_E hE a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)).2) := by
      rw [hSympS]
      have hP2cS2 := h3m3c_p2c_scale (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) hs0
      ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS2] <;> ring)
    exact ⟨(hO2C.1.2.1 b1 b2).2.1 q hq.1 s0 hs0, by rw [hP2cS]; exact hq.2.1, by rw [hP2cS]; exact hq.2.2.1,
      by rw [hP2cS]; exact hq.2.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1,
      by rw [hPh1S]; exact (hO1E.1.2.1 a1 a2).2.1 _ hq.2.2.2.2.2.1 s0 hs0,
      by rw [hPh2S]; exact (hO1E.1.1 a2).2 _ hq.2.2.2.2.2.2 s0 hs0⟩
  intro a1 a2 b1 b2
  have hT := hcC_T a1 a2 b1 b2
  have hSub : opCompDov O1_E O2_C hE a1 a2 b1 b2 ⊆ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2 := fun q hq => hDovSub a1 a2 b1 b2 q hq
  refine ⟨⟨fun d hd q hq => hT.1.1 d hd q (hSub hq), (hDovOC a1 a2 b1 b2).1, (hDovOC a1 a2 b1 b2).2,
      fun r => ⟨(hT.1.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hT.1.2.2.2.1 r).2 q (hSub hq) s hs⟩,
      fun K hK hKsub => hT.1.2.2.2.2 K hK (hKsub.trans hSub)⟩,
    ⟨fun d hd q hq => hT.2.1.1 d hd q (hSub hq), fun q hq => hT.2.1.2 q (hSub hq)⟩,
    fun d q hq => hT.2.2.1 d q (hSub hq), fun d q hq => hT.2.2.2.1 d q (hSub hq),
    fun Vs Vt h1 h2 h3 h4 h5 h6 h7 m P hP => ?_⟩
  have hSub1 : ∀ q ∈ Vt, opCompPhaseMap O1_E hE a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) =
      opCompPhaseMap O1_C cC.affHom a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) := fun q hq => by
    have hD := h6 hq
    have hY := (hO2C.2.2.2.2.2.1 b1 b2).1 hD.1
    have hP2cS : f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) = O2_C.phiY b1 b2 (f1PhaseToContact q) :=
      h3m3c_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3m3c_cY_ne_zero hO2C b1 b2 _ hY)) ((hO2C.2.2.2.2.1 b1).1 ((hO2C.1.2.1 b1 b2).2.2 hD.1)))
    exact (hDtgt a2 b2 _ ⟨(hO2C.1.2.1 b2 b1).2.2 ((hO2C.2.2.2.2.2.1 b1 b2).2 hD.1),
      by rw [hP2cS]; exact hD.2.2.1, by rw [hP2cS]; exact hD.2.2.2.2.1, hD.2.2.2.2.2.2⟩).2
  have hDesc := hT.2.2.2.2 Vs Vt h1 h2 (h3.trans (hR1CE.1 a2).2.2) h4 h5 (h6.trans hSub)
    (fun q hq => by dsimp only; rw [← hSub1 q hq]; exact h7 hq) m P hP
  let U12 := O1_E.OOp a1 a2 ∩ f1ContactSymplect (O1_E.phiY a1 a2) (O1_E.cY a1 a2) ⁻¹' Vs
  have hU12o : IsOpen U12 := (h3m3c_symp_contOn hO1E a1 a2).isOpen_inter_preimage (hO1E.1.2.1 a1 a2).1 h1
  have hU12c : f1IsConic U12 := fun q hq s0 hs0 => by
    have hP2cS := h3m3c_p2c_scale q hs0
    have hS : f1ContactSymplect (O1_E.phiY a1 a2) (O1_E.cY a1 a2) (q.1, s0 • q.2) =
        ((f1ContactSymplect (O1_E.phiY a1 a2) (O1_E.cY a1 a2) q).1, s0 • (f1ContactSymplect (O1_E.phiY a1 a2) (O1_E.cY a1 a2) q).2) := by
      ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
    exact ⟨(hO1E.1.2.1 a1 a2).2.1 q hq.1 s0 hs0, by show f1ContactSymplect _ _ _ ∈ Vs; rw [hS]; exact h2 _ hq.2 s0 hs0⟩
  have hPhiEq : f1ZEqOn U12 (O1_E.phiOp a1 a2 P) (O1_C.phiOp a1 a2 P) :=
    hR1CE.2.2.2.2.2.2.2.2.2.1 a1 a2 Vs U12 m P h1 h2 h3 hU12o hU12c Set.inter_subset_left (fun _ h => h.2) hP
  have hMaps1 : MapsTo (opCompPhaseMap O1_E hE a1 b1) Vt U12 := by
    intro q hq; have hD := h6 hq; refine ⟨hD.2.2.2.2.2.1, ?_⟩
    have hSympComm : f1ContactSymplect (O1_E.phiY a1 a2) (O1_E.cY a1 a2) (opCompPhaseMap O1_E hE a1 b1 q) =
        opCompPhaseMap O1_E hE a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) := by
      have hY12 := (hO2C.2.2.2.2.2.1 b1 b2).1 hD.1
      have hP2c2 : f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) = O2_C.phiY b1 b2 (f1PhaseToContact q) :=
        h3m3c_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3m3c_cY_ne_zero hO2C b1 b2 _ hY12)) ((hO2C.2.2.2.2.1 b1).1 ((hO2C.1.2.1 b1 b2).2.2 hD.1)))
      have hM1 := hMapsU a1 b1 (f1PhaseToContact q) hD.2.1 hD.2.2.2.1
      have hM2 := hMapsU a2 b2 (O2_C.phiY b1 b2 (f1PhaseToContact q)) hD.2.2.1 hD.2.2.2.2.1
      have hUnz1 : hE.unit a1 b1 (atlasCoord O1_E.phiY (hE.fInv (b1, f1PhaseToContact q)) a1) ≠ 0 := by
        rw [hU]; exact (hcC_arr.2.2.2.2.2.2.2.2.2.2.2.1 a1 _ b1 hM1.1 hM1.2.1).1
      have hP2c1 : f1PhaseToContact (opCompPhaseMap O1_E hE a1 b1 q) = atlasCoord O1_E.phiY (hE.fInv (b1, f1PhaseToContact q)) a1 :=
        h3m3c_p2c_c2p _ (mul_ne_zero hUnz1 ((hO2C.2.2.2.2.1 b1).1 ((hO2C.1.2.1 b1 b2).2.2 hD.1)))
      have hSameInv := hArrE.2.2.2.2.2.2.2.1.1 (b1, f1PhaseToContact q) (b2, O2_C.phiY b1 b2 (f1PhaseToContact q)) hD.2.1 hD.2.2.1 ⟨hY12, rfl⟩
      have hS12 := h3m3c_same_trans hA1E (h3m3c_same_symm hA1E (h3m3c_in_coord hD.2.2.2.1))
        (h3m3c_same_trans hA1E hSameInv (h3m3c_in_coord hD.2.2.2.2.1))
      have hCoc := (hcC_arr.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 b1 b2 _ _ hM1.1 hM2.1
        ⟨(hR1CE.2.1 a1 a2).1 hS12.1, (hR1CE.2.2.2.2.2.2.1 a1 a2 _ hS12.1).1.symm.trans hS12.2⟩ hM1.2.1 hM2.2.1).1
      dsimp only [opToCalibratedAffine] at hCoc; rw [hM1.2.2] at hCoc
      have hC1eq := (hR1CE.2.2.2.2.2.2.1 a1 a2 _ hS12.1).2.1
      have hc1Nz := h3m3c_cY_ne_zero hO1E a1 a2 _ hS12.1
      have hc2Nz := h3m3c_cY_ne_zero hO2C b1 b2 _ hY12
      change f1ContactToPhase (O1_E.phiY a1 a2 (f1PhaseToContact (opCompPhaseMap O1_E hE a1 b1 q)))
          ((O1_E.cY a1 a2 (f1PhaseToContact (opCompPhaseMap O1_E hE a1 b1 q)))⁻¹ * (opCompPhaseMap O1_E hE a1 b1 q).2 0) =
        f1ContactToPhase (atlasCoord O1_E.phiY (hE.fInv (b2, f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q))) a2)
          (hE.unit a2 b2 (atlasCoord O1_E.phiY (hE.fInv (b2, f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q))) a2) *
            (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q).2 0)
      rw [hP2c1, hP2c2, hS12.2]
      congr 1
      dsimp only [opCompPhaseMap, f1ContactSymplect, f1ContactToPhase]
      rw [hU, hU, hC1eq]
      rw [hC1eq] at hc1Nz
      simp only [Matrix.cons_val_zero, id_eq] at hc1Nz ⊢
      field_simp [hc1Nz, hc2Nz] at hCoc ⊢; linear_combination -q.2 0 * hCoc
    show f1ContactSymplect (O1_E.phiY a1 a2) (O1_E.cY a1 a2) (opCompPhaseMap O1_E hE a1 b1 q) ∈ Vs
    rw [hSympComm]; exact h7 hq
  have hKCong := (hkOp a1 b1 U12 Vt hU12o hU12c (Set.inter_subset_left.trans (hO1E.1.2.1 a1 a2).2.2) h4 h5
    (h6.trans fun q hq => ⟨(hO2C.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1E.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩) hMaps1).1
    _ _ hPhiEq
  exact fun d q hq => (hKCong d q hq).trans (hDesc d q hq)

private lemma h3m3c_cop_assoc {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hCAssoc : ∀ a1 a2 a3 b1 b2 b3,
      f1ZEqOn (opCompD3 O1_C O2_C cC.affHom a1 a2 a3 b1 b2 b3)
        (f1ZProd 0 0 (f1ZProd 0 0 (cC.TOp a1 a2 b1 b2) (O2_C.phiOp b1 b2 (cC.TOp a2 a3 b2 b3)))
          (O2_C.COp b1 b2 b3))
        (f1ZProd 0 0 (cC.kOp a1 b1 (O1_C.COp a1 a2 a3)) (cC.TOp a1 a3 b1 b3)))
    (hF3 : ∀ a1 a2 a3 b1 b2 b3,
      opCompD3 O1_E O2_C hE a1 a2 a3 b1 b2 b3 ⊆ opCompD3 O1_C O2_C cC.affHom a1 a2 a3 b1 b2 b3)
    (hPhCont : ∀ (a : Fin m) (b : Fin n),
      let D := O2_C.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b ∧ AtlasInChart O1_E.OY (hE.fInv (b, w)) a}
      IsOpen D ∧ ContinuousOn (opCompPhaseMap O1_E hE a b) D)
    (hkOp : ∀ a b, f1IsSheafLocalOpMap (O1_E.UOp a) (opCompDtgt O1_E O2_C hE a b) (cC.kOp a b) (opCompPhaseMap O1_E hE a b))
    (a1 a2 a3 : Fin m) (b1 b2 b3 : Fin n) :
    f1ZEqOn (opCompD3 O1_E O2_C hE a1 a2 a3 b1 b2 b3)
      (f1ZProd 0 0 (f1ZProd 0 0 (cC.TOp a1 a2 b1 b2) (O2_C.phiOp b1 b2 (cC.TOp a2 a3 b2 b3)))
        (O2_C.COp b1 b2 b3))
      (f1ZProd 0 0 (cC.kOp a1 b1 (O1_E.COp a1 a2 a3)) (cC.TOp a1 a3 b1 b3)) := by
  intro d q hq
  have hCOpEq : f1ZEqOn (O1_E.O3Op a1 a2 a3) (O1_E.COp a1 a2 a3) (O1_C.COp a1 a2 a3) :=
    hR1CE.2.2.2.2.2.2.2.2.2.2.1 a1 a2 a3
  have hP1 := hPhCont a1 b1
  let Vt := (O2_C.UOp b1 ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b1 ∧ AtlasInChart O1_E.OY (hE.fInv (b1, w)) a1}) ∩
    opCompPhaseMap O1_E hE a1 b1 ⁻¹' O1_E.O3Op a1 a2 a3
  have hVto : IsOpen Vt := hP1.2.isOpen_inter_preimage hP1.1 (hO1E.1.2.2.1 a1 a2 a3).1
  have hVtc : f1IsConic Vt := fun q' hq' s0 hs0 => by
    have hP2cS := h3m3c_p2c_scale q' hs0
    have hPhS : opCompPhaseMap O1_E hE a1 b1 (q'.1, s0 • q'.2) = ((opCompPhaseMap O1_E hE a1 b1 q').1, s0 • (opCompPhaseMap O1_E hE a1 b1 q').2) := by
      ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
    exact ⟨⟨(hO2C.1.1 b1).2 q' hq'.1.1 s0 hs0, by rw [hP2cS]; exact hq'.1.2.1, by rw [hP2cS]; exact hq'.1.2.2⟩,
      Set.mem_preimage.mpr (by rw [hPhS]; exact (hO1E.1.2.2.1 a1 a2 a3).2.1 _ hq'.2 s0 hs0)⟩
  have hK := (hkOp a1 b1 (O1_E.O3Op a1 a2 a3) Vt (hO1E.1.2.2.1 a1 a2 a3).1 (hO1E.1.2.2.1 a1 a2 a3).2.1
    ((hO1E.1.2.2.1 a1 a2 a3).2.2.1.trans (hO1E.1.2.1 a1 a2).2.2) hVto hVtc
    (fun q' hq' => ⟨hq'.1.1, hq'.1.2.1, hq'.1.2.2, (hO1E.1.2.1 a1 a2).2.2 ((hO1E.1.2.2.1 a1 a2 a3).2.2.1 hq'.2)⟩)
    (fun _ hq' => hq'.2)).1 _ _ hCOpEq
  have hqVt : q ∈ Vt := ⟨⟨(hO2C.1.2.1 b1 b2).2.2 ((hO2C.1.2.2.1 b1 b2 b3).2.2.1 hq.1), hq.2.1, hq.2.2.2.2.1⟩, hq.2.2.2.2.2.2.2⟩
  have hEq0 := hCAssoc a1 a2 a3 b1 b2 b3 d q (hF3 a1 a2 a3 b1 b2 b3 hq)
  have hProdCong : f1ZProd 0 0 (cC.kOp a1 b1 (O1_E.COp a1 a2 a3)) (cC.TOp a1 a3 b1 b3) d q.1 q.2 =
      f1ZProd 0 0 (cC.kOp a1 b1 (O1_C.COp a1 a2 a3)) (cC.TOp a1 a3 b1 b3) d q.1 q.2 := by
    unfold f1ZProd f1OfDrop; split_ifs with hd
    · unfold f1DropProd; apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro a0 _
      apply Finset.sum_congr rfl; intro a1' _
      dsimp only [f1IterP, f1Piece]
      congr 1; congr 1
      have hIter : ∀ (n0 : ℕ) (i0 : Fin 3) (f g : F1PhasePt → ℂ),
          Set.EqOn f g Vt → Set.EqOn ((f1DP i0)^[n0] f) ((f1DP i0)^[n0] g) Vt := by
        intro n0 i0; induction n0 with
        | zero => intro _ _ h; exact h
        | succ n0 ih =>
          intro f g hEq q0 hq0
          simp only [Function.iterate_succ_apply']
          have hEv : ((f1DP i0)^[n0] f) =ᶠ[𝓝 q0] ((f1DP i0)^[n0] g) :=
            Filter.Eventually.mono (hVto.mem_nhds hq0) (ih f g hEq)
          exact congrArg (fun L => L (0, Pi.single i0 1)) (hEv.fderiv_eq (𝕜 := ℂ))
      have h0 : Set.EqOn (fun p => f1ToDrop 0 (cC.kOp a1 b1 (O1_E.COp a1 a2 a3)) r p.1 p.2)
          (fun p => f1ToDrop 0 (cC.kOp a1 b1 (O1_C.COp a1 a2 a3)) r p.1 p.2) Vt := fun p hp => hK (0 - r) p hp
      exact hIter ((0 + 0 - d).toNat - r - s - a0 - a1') 2 _ _ (hIter a1' 1 _ _ (hIter a0 0 _ _ h0)) hqVt
    · rfl
  exact hEq0.trans hProdCong.symm

private lemma h3m3c_mod_overlap {Lam : ℂ} {m n kS kT : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    {Cs_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ : MPt => O1_E)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a)}
    {Ct_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ : MPt => O2_C)
      (fun _ => hE.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom (hE.base 0) b)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C) (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hEb0 : hE.base 0 = cC.affHom.base 0)
    (hcC_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi cC.affHom cC.spin)
    (hcC_fmod : ∀ a b, ∀ W_src W_tgt, OpCompModPair O1_C O2_C cC.affHom a b W_src W_tgt →
      (∀ d v1 v2, opModIsAnalytic d W_src v1 → opModIsAnalytic d W_src v2 →
        opModEqOn W_src v1 v2 → opModEqOn W_tgt (cC.FMod a b v1) (cC.FMod a b v2)) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (cC.FMod a b v)))
    (hcC_ov : ∀ a1 a2 b1 b2 W_src W_ov,
      (IsOpen W_src ∧ ∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 O1_C O2_C cC.affHom a2 b2 ∩ opModDomOv O1_C 0 a2 a1 →
      (IsOpen W_ov ∧ ∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 O1_C O2_C cC.affHom a1 a2 b1 b2 →
      (∀ pt ∈ W_ov, ∀ q1, AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
        (O1_C.Q 0 (O1_C.modPatch a1).1 (O1_C.modPatch a1).2 q1)
        (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b1).1 (O2_C.modPatch b1).2 pt.1) →
        (p1p1Coord (O1_C.modPatch a1) (O1_C.modPatch a2) q1, pt.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (cC.FMod a1 b1 (O1_C.tauMod 0 a1 a2 v))
          (O2_C.modAct (cC.affHom.base 0) b1 (cC.TOp a1 a2 b1 b2)
            (O2_C.tauMod (cC.affHom.base 0) b1 b2 (cC.FMod a2 b2 v))))
    (hFPair : ∀ a b Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt → OpCompModPair O1_C O2_C cC.affHom a b Ws Wt)
    (hFOv : ∀ a1 a2 b1 b2, opCompModDovV2 O1_E O2_C hE a1 a2 b1 b2 ⊆ opCompModDovV2 O1_C O2_C cC.affHom a1 a2 b1 b2)
    (hMapsQ : ∀ a b q1 q2, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) (O2_C.Q (hE.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
      (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2))
    (hDsrcV2Sub : ∀ a b, opCompModDsrcV2 O1_E O2_C hE a b ⊆ opCompModDsrcV2 O1_C O2_C cC.affHom a b)
    (hModOvSub : ∀ a1 a2, opModDomOv O1_E 0 a1 a2 ⊆ opModDomOv O1_C 0 a1 a2)
    (hPtG : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1_E O2_C hE 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := hE) (k := cC.kOp) Cs_fin Ct_fin,
        P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (a1 a2 : Fin m) (b1 b2 : Fin n) (Ws Wov : Set ((ℂ × ℂ) × ℂ))
    (hWs1 : IsOpen Ws ∧ ∀ pt ∈ Ws, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Ws)
    (hWs2 : Ws ⊆ opCompModDsrcV2 O1_E O2_C hE a2 b2 ∩ opModDomOv O1_E 0 a2 a1)
    (hWov1 : IsOpen Wov ∧ ∀ pt ∈ Wov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wov)
    (hWov2 : Wov ⊆ opCompModDovV2 O1_E O2_C hE a1 a2 b1 b2)
    (hMpOv : ∀ pt ∈ Wov, ∀ q1, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch a1).1 (O1_E.modPatch a1).2 q1)
      (O2_C.Q (hE.base 0) (O2_C.modPatch b1).1 (O2_C.modPatch b1).2 pt.1) →
      (p1p1Coord (O1_E.modPatch a1) (O1_E.modPatch a2) q1, pt.2) ∈ Ws)
    (d : ℤ) (v : OpModSec) (hv : opModIsAnalytic d Ws v) :
    opModEqOn Wov (cC.FMod a1 b1 (O1_E.tauMod 0 a1 a2 v))
      (O2_C.modAct (hE.base 0) b1 (cC.TOp a1 a2 b1 b2)
        (O2_C.tauMod (hE.base 0) b1 b2 (cC.FMod a2 b2 v))) := by
  have hA1C := h3m3c_at hO1C; have hA1E := h3m3c_at hO1E; have hA2C := h3m3c_at hO2C
  intro d' pt' hpt'
  have hMpOvC : ∀ pt0 ∈ Wov, ∀ q1, AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
      (O1_C.Q 0 (O1_C.modPatch a1).1 (O1_C.modPatch a1).2 q1) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b1).1 (O2_C.modPatch b1).2 pt0.1) →
      (p1p1Coord (O1_C.modPatch a1) (O1_C.modPatch a2) q1, pt0.2) ∈ Ws := by
    intro pt0 hpt0 q1 hMC
    rcases (hWov2 hpt0).2.1.2 with ⟨q1', _, hME⟩
    have hMC' := hMapsQ a1 b1 q1' pt0.1 hME
    have hMPa1 : O1_E.modPatch a1 = O1_C.modPatch a1 := (hR1CE.1 a1).1
    have hMPa2 : O1_E.modPatch a2 = O1_C.modPatch a2 := (hR1CE.1 a2).1
    rw [← hMPa1] at hMC'
    rcases hcC_arr.2.2.2.2.2.2.2.2.1 _ _ hMC with ⟨q0, hq0S, hq0V, hq0I⟩
    rcases hcC_arr.2.2.2.2.2.2.2.2.1 _ _ hMC' with ⟨q0', hq0'S, hq0'V, hq0'I⟩
    have hSameQ := h3m3c_same_trans hA1C (h3m3c_same_symm hA1C hq0I)
      (h3m3c_same_trans hA1C (hcC_arr.2.2.2.2.2.2.2.1.1 q0 q0' hq0V hq0'V
        (h3m3c_same_trans hA2C (h3m3c_same_symm hA2C hq0S) hq0'S)) hq0'I)
    have hP1 := ((h3m3c_sky0 hO1C).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3c_sky0 hO1C).choose_spec.1)).1.2.1.1
      _ _ q1 _ _ q1' hSameQ
    rw [hMPa1] at hP1
    have hqEq : q1 = q1' := Prod.ext (by rcases hP1.1 with ⟨_, h⟩ | ⟨hne, _, _⟩; exact h; exact (hne rfl).elim)
      (by rcases hP1.2 with ⟨_, h⟩ | ⟨hne, _, _⟩; exact h; exact (hne rfl).elim)
    rw [hqEq, ← hMPa1, ← hMPa2]; exact hMpOv pt0 hpt0 q1' hME
  have hMain := hcC_ov a1 a2 b1 b2 Ws Wov hWs1
    (fun pt hpt => ⟨hDsrcV2Sub a2 b2 (hWs2 hpt).1, hModOvSub a2 a1 (hWs2 hpt).2⟩)
    hWov1 (hWov2.trans (hFOv a1 a2 b1 b2)) hMpOvC d v hv d' pt' hpt'
  have hPt1 : (pt'.1, (1 : ℂ)) ∈ h4ModTgtAtV1 O1_E O2_C hE 0 a1 b1 :=
    (hWov2 (by simpa [inv_mul_cancel₀ (hWov1.2 pt' hpt').1] using (hWov1.2 pt' hpt').2 (pt'.2)⁻¹ (inv_ne_zero (hWov1.2 pt' hpt').1))).2.1
  rcases hPtG a1 b1 pt'.1 hPt1 with ⟨P, hPi, hPj, hPc⟩
  subst hPi; subst hPj
  have hPspec := P.P.spec
  have hOpenAng := hPspec.2.2.2.2.2.1.continuousOn
  have hOpenAngInv := hPspec.2.2.2.2.2.2.1.continuousOn
  let cP : H3ModQ := ![pt'.1.1, pt'.1.2]
  have hcPt : cP ∈ P.P.target := by
    have h := P.in_parent (Metric.mem_ball_self P.positive_radius)
    rwa [hPc] at h
  have hMpCenter : AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch P.P.i).1 (O1_E.modPatch P.P.i).2 (P.P.angle cP 0, P.P.angle cP 1))
      (O2_C.Q (hE.base 0) (O2_C.modPatch P.P.j).1 (O2_C.modPatch P.P.j).2 pt'.1) := by
    have h0 := (hPspec.2.2.2.2.2.2.2.1 cP hcPt).2.2
    simpa [cP] using h0
  have hCenterInWs : (p1p1Coord (O1_E.modPatch P.P.i) (O1_E.modPatch a2) (P.P.angle cP 0, P.P.angle cP 1), (1 : ℂ)) ∈ Ws :=
    hMpOv (pt'.1, 1) (by simpa [inv_mul_cancel₀ (hWov1.2 pt' hpt').1] using (hWov1.2 pt' hpt').2 (pt'.2)⁻¹ (inv_ne_zero (hWov1.2 pt' hpt').1)) _ hMpCenter
  let σ1 := O1_E.modPatch P.P.i; let σ2 := O1_E.modPatch a2
  have hDomCenter : (σ1.1 ≠ σ2.1 → P.P.angle cP 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle cP 1 ≠ 0) := by
    have hOv := (hWs2 hCenterInWs).2
    refine ⟨fun hne h0 => ?_, fun hne h0 => ?_⟩
    · have hne' := hOv.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, σ1, σ2, hne, h0] at hne'
    · have hne' := hOv.2.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, σ1, σ2, hne, h0] at hne'
  let Vt : Set H3ModQ := P.P.target ∩
    {q | ((q 0, q 1), (1 : ℂ)) ∈ Wov} ∩
    {q | (σ1.1 ≠ σ2.1 → P.P.angle q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle q 1 ≠ 0)} ∩
    {q | (p1p1Coord σ1 σ2 (P.P.angle q 0, P.P.angle q 1), (1 : ℂ)) ∈ Ws}
  have hVto : IsOpen Vt := by
    have h1 : IsOpen (P.P.target ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ Wov}) :=
      Metric.isOpen_ball.inter (hWov1.1.preimage ((Continuous.prodMk ((continuous_apply 0).prodMk (continuous_apply 1)) continuous_const)))
    have h2 : IsOpen (P.P.target ∩ {q | (σ1.1 ≠ σ2.1 → P.P.angle q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle q 1 ≠ 0)}) := by
      have hA01 : IsOpen {q : H3ModQ | σ1.1 ≠ σ2.1 → q 0 ≠ 0} := by
        by_cases h : σ1.1 ≠ σ2.1
        · simpa [h] using isOpen_ne.preimage (continuous_apply 0)
        · simp [h]
      have hA02 : IsOpen {q : H3ModQ | σ1.2 ≠ σ2.2 → q 1 ≠ 0} := by
        by_cases h : σ1.2 ≠ σ2.2
        · simpa [h] using isOpen_ne.preimage (continuous_apply 1)
        · simp [h]
      exact hOpenAng.isOpen_inter_preimage Metric.isOpen_ball (hA01.inter hA02)
    have hAngPair : ContinuousOn (fun q : H3ModQ => (P.P.angle q 0, P.P.angle q 1))
        ((P.P.target ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ Wov}) ∩ {q | (σ1.1 ≠ σ2.1 → P.P.angle q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle q 1 ≠ 0)}) :=
      ((continuous_apply 0).comp_continuousOn (hOpenAng.mono (Set.inter_subset_left.trans Set.inter_subset_left))).prodMk
        ((continuous_apply 1).comp_continuousOn (hOpenAng.mono (Set.inter_subset_left.trans Set.inter_subset_left)))
    have hCompC : ContinuousOn (fun q : H3ModQ => (p1p1Coord σ1 σ2 (P.P.angle q 0, P.P.angle q 1), (1 : ℂ)))
        ((P.P.target ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ Wov}) ∩ {q | (σ1.1 ≠ σ2.1 → P.P.angle q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle q 1 ≠ 0)}) :=
      ((h3m3c_p1p1_cont σ1 σ2).comp hAngPair (fun _ h => h.2)).prodMk continuousOn_const
    have hEq12 : (P.P.target ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ Wov}) ∩
        {q | (σ1.1 ≠ σ2.1 → P.P.angle q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle q 1 ≠ 0)} =
        (P.P.target ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ Wov}) ∩
        (P.P.target ∩ {q | (σ1.1 ≠ σ2.1 → P.P.angle q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → P.P.angle q 1 ≠ 0)}) := by
      ext q; simp [and_assoc, and_left_comm]
    exact hCompC.isOpen_inter_preimage (hEq12.symm ▸ h1.inter h2) hWs1.1
  let Vs : Set H3ModQ := P.P.source ∩ P.P.angleInv ⁻¹' Vt
  have hVso : IsOpen Vs := hOpenAngInv.isOpen_inter_preimage hPspec.2.1 hVto
  have hPairE : OpCompModPair O1_E O2_C hE P.P.i P.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
    refine ⟨h3m3c_cone_open hVso, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
      fun pt hpt => hPspec.2.2.2.1 ⟨hpt.1.1, hpt.2⟩,
      h3m3c_cone_open hVto, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
      fun pt hpt => hPspec.2.2.2.2.1 ⟨hpt.1.1.1.1, hpt.2⟩, fun pt hpt => ?_⟩
    have hS := hPspec.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] hpt.1.1.1.1
    have hEq : ![P.P.angle ![pt.1.1, pt.1.2] 0, P.P.angle ![pt.1.1, pt.1.2] 1] = P.P.angle ![pt.1.1, pt.1.2] := by
      funext k; fin_cases k <;> rfl
    refine ⟨(P.P.angle ![pt.1.1, pt.1.2] 0, P.P.angle ![pt.1.1, pt.1.2] 1),
      ⟨⟨hEq.symm ▸ hS.1, by
        show P.P.angleInv ![P.P.angle ![pt.1.1, pt.1.2] 0, P.P.angle ![pt.1.1, pt.1.2] 1] ∈ Vt
        rw [hEq, hS.2.1]; exact hpt.1⟩, hpt.2⟩, hS.2.2⟩
  have hOvPairE : OpModOvPair O1_E 0 P.P.i a2 Ws (h1SymbolCone Vs) := by
    refine ⟨hWs1.1, hWs1.2, fun pt hpt => (hWs2 hpt).2, h3m3c_cone_open hVso,
      fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩, ?_, ?_⟩
    · intro pt hpt
      have hInv := hPspec.2.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] hpt.1.1
      have hVtIn := hpt.1.2
      have hEqQ : (P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 0, P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 1) = pt.1 := by
        rw [hInv.2]; rfl
      have hInWs : (p1p1Coord σ1 σ2 pt.1, pt.2) ∈ Ws := by
        have h1 : (p1p1Coord σ1 σ2 (P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 0,
            P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 1), (1 : ℂ)) ∈ Ws := hVtIn.2
        rw [hEqQ] at h1
        simpa [mul_one] using (hWs1.2 _ h1).2 pt.2 hpt.2
      have hOv2 := (hWs2 hInWs).2
      have hDom1 : (σ1.1 ≠ σ2.1 → pt.1.1 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → pt.1.2 ≠ 0) := by
        have h2 : (σ1.1 ≠ σ2.1 → P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 0 ≠ 0) ∧
            (σ1.2 ≠ σ2.2 → P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 1 ≠ 0) := hVtIn.1.2
        rw [hInv.2] at h2; exact h2
      have hSameP : AtlasSame O1_E.OY O1_E.phiY (O1_E.Q 0 σ1.1 σ1.2 pt.1) (O1_E.Q 0 σ2.1 σ2.2 (p1p1Coord σ1 σ2 pt.1)) :=
        ((h3m3c_sky0 hO1E).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3c_sky0 hO1E).choose_spec.1)).1.1
          σ1.1 σ1.2 pt.1 σ2.1 σ2.2 (p1p1Coord σ1 σ2 pt.1)
          ⟨by cases h1 : σ1.1 <;> cases h2 : σ2.1 <;> simp [P1Same, p1p1Coord, p1FactorCoord, h1, h2]
              · exact hDom1.1 (by simp [h1, h2])
              · exact hDom1.1 (by simp [h1, h2]),
           by cases h1 : σ1.2 <;> cases h2 : σ2.2 <;> simp [P1Same, p1p1Coord, p1FactorCoord, h1, h2]
              · exact hDom1.2 (by simp [h1, h2])
              · exact hDom1.2 (by simp [h1, h2])⟩
      have hM1 := hPspec.2.2.2.1 ⟨hpt.1.1, hpt.2⟩
      have hIn1 := hM1.1.2.1
      have hIn2 : AtlasInChart O1_E.OY (O1_E.Q 0 σ1.1 σ1.2 pt.1) a2 :=
        (h3m3c_same_trans hA1E hSameP (h3m3c_in_coord hOv2.2.2.2.1)).1
      have hSky1E := (h3m3c_sky0 hO1E).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3c_sky0 hO1E).choose_spec.1)
      exact ⟨hM1.1.1, hDom1.1, hDom1.2, hIn1, hIn2,
        (hSky1E.2.1 σ1.1 σ1.2 pt.1 pt.2 hpt.2).2.1 P.P.i a2 hIn1 hIn2, hOv2.1⟩
    · intro pt hpt
      have hInv := hPspec.2.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] hpt.1.1
      have h1 : (p1p1Coord σ1 σ2 (P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 0,
          P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 1), (1 : ℂ)) ∈ Ws := hpt.1.2.2
      have hEqQ : (P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 0, P.P.angle (P.P.angleInv ![pt.1.1, pt.1.2]) 1) = pt.1 := by
        rw [hInv.2]; rfl
      rw [hEqQ] at h1; simpa [mul_one] using (hWs1.2 _ h1).2 pt.2 hpt.2
  have hOvPairC : OpModOvPair O1_C 0 P.P.i a2 Ws (h1SymbolCone Vs) :=
    ⟨hOvPairE.1, hOvPairE.2.1, hOvPairE.2.2.1.trans (hModOvSub a2 P.P.i), hOvPairE.2.2.2.1, hOvPairE.2.2.2.2.1,
     hOvPairE.2.2.2.2.2.1.trans (hModOvSub P.P.i a2), fun pt hpt => by
       have hMPi : O1_E.modPatch P.P.i = O1_C.modPatch P.P.i := (hR1CE.1 P.P.i).1
       have hMPa2 : O1_E.modPatch a2 = O1_C.modPatch a2 := (hR1CE.1 a2).1
       rw [← hMPi, ← hMPa2]; exact hOvPairE.2.2.2.2.2.2 pt hpt⟩
  have hEqTau := ((h3m3c_near0 hR1CE).self_of_nhds).2.2.2.2.1 P.P.i a2 Ws (h1SymbolCone Vs) d v hOvPairE hv
  have hAnE := ((h3m3c_modAt (h3m3c_sky0 hO1E)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P.P.i a2 Ws (h1SymbolCone Vs) hOvPairE).2.2.2 d v hv
  have hAnC := ((h3m3c_modAt (h3m3c_sky0 hO1C)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P.P.i a2 Ws (h1SymbolCone Vs) hOvPairC).2.2.2 d v hv
  have hFcong := (hcC_fmod P.P.i P.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) (hFPair P.P.i P.P.j _ _ hPairE)).1 d _ _ hAnE hAnC hEqTau
  have hpt'In : pt' ∈ h1SymbolCone Vt :=
    ⟨⟨⟨⟨hcPt,
        by simpa [inv_mul_cancel₀ (hWov1.2 pt' hpt').1] using (hWov1.2 pt' hpt').2 (pt'.2)⁻¹ (inv_ne_zero (hWov1.2 pt' hpt').1)⟩,
      hDomCenter⟩, hCenterInWs⟩, (hWov1.2 pt' hpt').1⟩
  exact (hFcong d' pt' hpt'In).trans (by simpa [hEb0] using hMain)

private lemma h3m3c_mod_dom_subs {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C) (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hcC_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi cC.affHom cC.spin)
    (hEb0 : hE.base 0 = cC.affHom.base 0)
    (hVs : ∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a)
    (hMp : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q)
    (hU : ∀ a b, hE.unit a b = cC.affHom.unit a b)
    (hF1 : ∀ a b, ∀ q ∈ opCompDtgt O1_E O2_C hE a b, q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧
      opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q) :
    (∀ a b q1 q2, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) (O2_C.Q (hE.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
      (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2)) ∧
    (∀ a b, opCompModDsrcV2 O1_E O2_C hE a b ⊆ opCompModDsrcV2 O1_C O2_C cC.affHom a b) ∧
    (∀ a1 a2, opModDomOv O1_E 0 a1 a2 ⊆ opModDomOv O1_C 0 a1 a2) := by
  have hA1C := h3m3c_at hO1C; have hA1E := h3m3c_at hO1E; have hA2C := h3m3c_at hO2C
  have hMapsQ : ∀ a b q1 q2, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) (O2_C.Q (hE.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
      (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) := by
    intro a b q1 q2 hM
    rcases ((hR1CE.2.2.2.2.1.self_of_nhds) (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1).1 with ⟨a', ha', ha'S⟩
    have hS1 : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1)
        (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) := by
      have hMPa : O1_E.modPatch a = O1_C.modPatch a := (hR1CE.1 a).1
      rw [← hMPa]; exact h3m3c_same_trans hA1C (h3m3c_same_symm hA1C ha'S)
        (h3m3c_same_symm hA1C ⟨(hR1CE.2.1 _ a').1 ha', (hR1CE.2.2.2.2.2.2.1 _ a' _ ha').1.symm⟩)
    rcases hMp _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨p0, h3m3c_same_trans hA1C hS1 hp0S, hp0V, hEb0 ▸ hp0F⟩
  refine ⟨hMapsQ, fun a b pt ⟨h1, q', h2, hM⟩ => ?_, fun a1 a2 pt hpt => ?_⟩
  · have hS1 : ∀ pt0 ∈ opCompModDsrc O1_E O2_C hE a b, pt0 ∈ opCompModDsrc O1_C O2_C cC.affHom a b := fun pt0 hpt0 => by
      have hMP : O1_E.modPatch a = O1_C.modPatch a := (hR1CE.1 a).1
      have hSym := h3m3c_same_symm hA1C (((hR1CE.2.2.2.2.1.self_of_nhds) _ _ pt0.1).2 a hpt0.2.1).1
      set yE := atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt0.1) a
      have hSym2 : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt0.1) a = yE := by
        simpa [atlasCoord, id_eq] using hSym.2
      rcases hMp _ _ ⟨(a, yE), h3m3c_same_refl hA1E (hVs a hpt0.2.2.1).1, hpt0.2.2.1, h3m3c_in_coord hpt0.2.2.2.1⟩ with
        ⟨p0, hp0S, hp0V, hp0F⟩
      have hSF := h3m3c_same_trans hA2C (hcC_arr.2.2.2.2.2.2.1.1 (a, yE) p0 (hVs a hpt0.2.2.1).2 hp0V hp0S) hp0F
      have hSF2 : atlasCoord O2_C.phiY (cC.affHom.f (a, yE)) b = atlasCoord O2_C.phiY (hE.f (a, yE)) b := hSF.2
      exact ⟨((hR1CE.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 a) hpt0.1, by rw [← hMP]; exact hSym.1,
        by rw [← hMP, hSym2]; exact (hVs a hpt0.2.2.1).2, by rw [← hMP, hSym2]; exact hSF.1,
        by rw [← hMP, hSym2, hSF2, ← hU]; exact (hF1 a b _ hpt0.2.2.2.2).1⟩
    exact ⟨hS1 pt h1, q', ⟨hEb0 ▸ h2.1, hEb0 ▸ h2.2.1, (hF1 a b _ (hEb0 ▸ h2.2.2)).1⟩, hMapsQ a b pt.1 q' hM⟩
  · have hMP1 : O1_E.modPatch a1 = O1_C.modPatch a1 := (hR1CE.1 a1).1
    have hMP2 : O1_E.modPatch a2 = O1_C.modPatch a2 := (hR1CE.1 a2).1
    have hS1 := h3m3c_same_symm hA1C (((hR1CE.2.2.2.2.1.self_of_nhds) _ _ pt.1).2 a1 hpt.2.2.2.1).1
    have hS2 := h3m3c_same_symm hA1C (((hR1CE.2.2.2.2.1.self_of_nhds) _ _ pt.1).2 a2 hpt.2.2.2.2.1).1
    have hS1eq : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a1).1 (O1_E.modPatch a1).2 pt.1) a1 =
        atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a1).1 (O1_E.modPatch a1).2 pt.1) a1 := by
      simpa [atlasCoord, id_eq] using hS1.2
    exact ⟨((hR1CE.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 a1) hpt.1,
      by rw [← hMP1, ← hMP2]; exact hpt.2.1, by rw [← hMP1, ← hMP2]; exact hpt.2.2.1,
      by rw [← hMP1]; exact hS1.1, by rw [← hMP1]; exact hS2.1,
      by rw [← hMP1, hS1eq]; exact (hR1CE.2.1 a1 a2).2 hpt.2.2.2.2.2.1,
      by rw [← hMP1, ← hMP2]; exact ((hR1CE.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 a2) hpt.2.2.2.2.2.2⟩

private lemma h3m3c_faith_helper (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {Lam : ℂ} {m n kS kT : ℕ}
    {O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {x2 : MPt} {cRef cE : OpPhysicalComparison (Fin m) (Fin n)}
    (Cs_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_E) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a))
    (Ct_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => x2)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
    (hRef0 : cRef.affHom.base 0 = x2) (hE0 : cE.affHom.base 0 = x2)
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hSky2C : h4HasLocalSkyModuleDataV1 O2_C x2)
    (hcRef : IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi cRef Cs_fin (hRef0.symm ▸ Ct_fin))
    (hFModAn : ∀ a b Ws Wt, OpCompModPair O1_E O2_C cE.affHom a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (cE.FMod a b v))
    (hIsoRef : OpPhysicalHomEquivV2 O1_E O2_C cRef cE)
    (R : H4RootedPhysicalSliceWindowV1 (h := cE.affHom) (k := cE.kOp) Cs_fin (hE0.symm ▸ Ct_fin)) :
    h4GluedSliceWindowSlitMarkComparisonV1 R cE.FMod := by
  let rt : MPt → Fin n → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b
  have hRt1 : (fun (_ : MPt) b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom (cRef.affHom.base 0) b) = rt := by
    rw [hRef0]
  have hRt2 : (fun (_ : MPt) b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom (cE.affHom.base 0) b) = rt := by
    rw [hE0]
  let Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => cRef.affHom.base 0) rt :=
    hRt1 ▸ (hRef0.symm ▸ Ct_fin)
  let Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => cE.affHom.base 0) rt :=
    hRt2 ▸ (hE0.symm ▸ Ct_fin)
  have hcRef' : IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi cRef Cs_fin Ct1 := by
    have hG : ∀ {r1 r2 : MPt → Fin n → H3ModQ → Prop} (hr : r1 = r2)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => cRef.affHom.base 0) r1),
        IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi cRef Cs_fin C →
        IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi cRef Cs_fin (hr ▸ C) := by
      rintro _ _ rfl _ h; exact h
    exact hG hRt1 (hRef0.symm ▸ Ct_fin) hcRef
  have hEqCt : ∀ {a b : MPt} (ha : a = x2) (hb : b = x2) (hab : a = b),
      let hr1 : (fun (_ : MPt) j q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom a j) = rt := by rw [ha]
      let hr2 : (fun (_ : MPt) j q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom b j) = rt := by rw [hb]
      hab ▸ (hr1 ▸ (ha.symm ▸ Ct_fin)) = hr2 ▸ (hb.symm ▸ Ct_fin) := by
    rintro _ _ rfl rfl _; rfl
  have hCastW : ∀ {r1 r2 : MPt → Fin n → H3ModQ → Prop} (hr : r1 = r2)
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => cE.affHom.base 0) r1)
      (W : H4RootedPhysicalSliceWindowV1 (h := cE.affHom) (k := cE.kOp) Cs_fin C),
      (∀ W' : H4RootedPhysicalSliceWindowV1 (h := cE.affHom) (k := cE.kOp) Cs_fin (hr ▸ C),
        h4GluedSliceWindowSlitMarkComparisonV1 W' cE.FMod) →
      h4GluedSliceWindowSlitMarkComparisonV1 W cE.FMod := by
    rintro _ _ rfl _ W h; exact h W
  exact hCastW hRt2 (hE0.symm ▸ Ct_fin) R fun R' =>
    hFaith.2.2.2 (c1 := cRef) (c2 := cE) (rt := rt) Cs_fin Ct1 Ct2
      hO1E hO2C (hRef0.symm ▸ hSky2C) (fun h0 => hEqCt hRef0 hE0 h0) hcRef' hFModAn hIsoRef R'

private lemma h3m3c_kop_transfer {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C) (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hcC1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi cC.affHom cC.spin)
    (hcCk : ∀ a b, f1IsSheafLocalOpMap (O1_C.UOp a) (opCompDtgt O1_C O2_C cC.affHom a b) (cC.kOp a b) (opCompPhaseMap O1_C cC.affHom a b))
    (hArrE : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) rho E phi psi hE cC.spin)
    (hUYsub : ∀ a, O1_E.UY a ⊆ cC.affHom.Vsrc a)
    (hVt : ∀ b, hE.Vtgt b ⊆ O2_C.UY b ∩ cC.affHom.Vtgt b)
    (hFI : ∀ b w, w ∈ hE.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w)))
    (hU : ∀ a b, hE.unit a b = cC.affHom.unit a b)
    (hF1 : ∀ a b q, q ∈ opCompDtgt O1_E O2_C hE a b →
      q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧ opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q) :
    (∀ (a : Fin m) (b : Fin n) (w : P9Pt), w ∈ hE.Vtgt b → AtlasInChart O1_E.OY (hE.fInv (b, w)) a →
      atlasCoord O1_E.phiY (hE.fInv (b, w)) a ∈ cC.affHom.Vsrc a ∧
      AtlasInChart O2_C.OY (cC.affHom.f (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a)) b ∧
      atlasCoord O2_C.phiY (cC.affHom.f (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a)) b = w) ∧
    (∀ (a : Fin m) (b : Fin n),
      let D := O2_C.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b ∧ AtlasInChart O1_E.OY (hE.fInv (b, w)) a}
      IsOpen D ∧ ContinuousOn (opCompPhaseMap O1_E hE a b) D) ∧
    (∀ a b, f1IsSheafLocalOpMap (O1_E.UOp a) (opCompDtgt O1_E O2_C hE a b) (cC.kOp a b) (opCompPhaseMap O1_E hE a b)) := by
  have hA1C := h3m3c_at hO1C; have hA1E := h3m3c_at hO1E; have hA2C := h3m3c_at hO2C
  have hMapsU : ∀ (a : Fin m) (b : Fin n) (w : P9Pt), w ∈ hE.Vtgt b → AtlasInChart O1_E.OY (hE.fInv (b, w)) a →
      atlasCoord O1_E.phiY (hE.fInv (b, w)) a ∈ cC.affHom.Vsrc a ∧
      AtlasInChart O2_C.OY (cC.affHom.f (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a)) b ∧
      atlasCoord O2_C.phiY (cC.affHom.f (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a)) b = w := by
    intro a b w hw hIn
    have hyE : atlasCoord O1_E.phiY (hE.fInv (b, w)) a ∈ O1_E.UY a := (hA1E.2.1 a _).2 (hA1E.2.2.2.2.1 _ a hIn)
    have hSC := h3m3c_same_trans hA1C (hFI b w hw) (h3m3c_in_coord ((hR1CE.2.1 _ a).1 hIn))
    have hEqC : atlasCoord O1_C.phiY (hE.fInv (b, w)) a = atlasCoord O1_E.phiY (hE.fInv (b, w)) a :=
      (hR1CE.2.2.2.2.2.2.1 _ a _ hIn).1.symm
    rcases hcC1.2.2.2.2.2.2.2.2.2.1 _ _ ⟨(b, w), h3m3c_same_refl hA2C (hVt b hw).1, (hVt b hw).2, hEqC ▸ hSC⟩ with
      ⟨p0, hp0S, hp0V, hp0F⟩
    have hSf := h3m3c_same_trans hA2C (hcC1.2.2.2.2.2.2.1.1 (a, atlasCoord O1_E.phiY (hE.fInv (b, w)) a) p0 (hUYsub a hyE) hp0V (by simpa [id_eq] using hp0S)) hp0F
    exact ⟨hUYsub a hyE, hSf.1, hSf.2⟩
  have hPhCont : ∀ (a : Fin m) (b : Fin n),
      let D := O2_C.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b ∧ AtlasInChart O1_E.OY (hE.fInv (b, w)) a}
      IsOpen D ∧ ContinuousOn (opCompPhaseMap O1_E hE a b) D := by
    intro a b
    let D := O2_C.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ hE.Vtgt b ∧ AtlasInChart O1_E.OY (hE.fInv (b, w)) a}
    have hP2c := h3m3c_contOn_p2c (fun q (hq : q ∈ O2_C.UOp b) => (hO2C.2.2.2.2.1 b).1 hq)
    have hOC := h3m3c_atlasMap_open_cont hA1E (fun k => (hArrE.2.2.2.2.2.1.1 k).1) hArrE.2.2.2.2.2.2.2.1 b a
    have hDo : IsOpen D := hP2c.isOpen_inter_preimage (hO2C.1.1 b).1 hOC.1
    have hC := hOC.2.comp (hP2c.mono Set.inter_subset_left) (fun _ h => h.2)
    have hEq : Set.EqOn (opCompPhaseMap O1_E hE a b)
        (fun q => f1ContactToPhase (atlasCoord O1_E.phiY (hE.fInv (b, f1PhaseToContact q)) a)
          (cC.affHom.unit a b (atlasCoord O1_E.phiY (hE.fInv (b, f1PhaseToContact q)) a) * q.2 0)) D :=
      fun _ _ => by unfold opCompPhaseMap; dsimp only; rw [hU]
    exact ⟨hDo, (h3m3c_cont_c2p.comp_continuousOn (hC.prodMk
      (((hcC1.2.2.2.2.2.2.2.2.2.2.1 a b).1.continuousOn.comp hC
        (fun _ h => ⟨(hMapsU a b _ h.2.1 h.2.2).1, (hMapsU a b _ h.2.1 h.2.2).2.1⟩)).mul
        ((continuous_apply 0).comp continuous_snd).continuousOn))).congr hEq⟩
  have hkOp : ∀ a b, f1IsSheafLocalOpMap (O1_E.UOp a) (opCompDtgt O1_E O2_C hE a b) (cC.kOp a b) (opCompPhaseMap O1_E hE a b) := by
    intro a b Vs Vt h1 h2 h3 h4 h5 h6 h7
    have hL := hcCk a b Vs Vt h1 h2 (h3.trans (hR1CE.1 a).2.2) h4 h5
      (fun q hq => (hF1 a b q (h6 hq)).1) (fun q hq => by rw [← (hF1 a b q (h6 hq)).2]; exact h7 hq)
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1,
      fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1, fun q hq => by
        dsimp only; rw [(hF1 a b q (h6 hq)).2]; exact (hL.2.2.2.2.1 m P hP).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  exact ⟨hMapsU, hPhCont, hkOp⟩

private lemma h3m3c_fmod_transfer {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {hC hE : CalibratedAffineHom (Fin m) (Fin n)} {kOp : Fin m → Fin n → F1ZSym → F1ZSym}
    {FMod : Fin m → Fin n → OpModSec → OpModSec}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hEb0 : hE.base 0 = hC.base 0)
    (hF1 : ∀ a b q, q ∈ opCompDtgt O1_E O2_C hE a b →
      q ∈ opCompDtgt O1_C O2_C hC a b ∧ opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C hC a b q)
    (hFModPair : ∀ a b Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt → OpCompModPair O1_C O2_C hC a b Ws Wt)
    (hMapsQ : ∀ a b q1 q2, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1)
      (O2_C.Q (hE.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY hC.Vsrc hC.f
        (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1)
        (O2_C.Q (hC.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2))
    (hFModC : ∀ a b,
      (∀ Ws Wt, OpCompModPair O1_C O2_C hC a b Ws Wt →
        (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w → opModEqOn Ws v w →
          opModEqOn Wt (FMod a b v) (FMod a b w)) ∧
        (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w →
          opModEqOn Wt (FMod a b (opModAdd v w)) (opModAdd (FMod a b v) (FMod a b w))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d Ws v →
          opModEqOn Wt (FMod a b (opModSmul c v)) (opModSmul c (FMod a b v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (FMod a b v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair O1_C O2_C hC a b Ws Wt →
        (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w → opModEqOn Wt v w →
          opModEqOn Ws (inv v) (inv w)) ∧
        (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
          opModEqOn Ws (inv (opModAdd v w)) (opModAdd (inv v) (inv w))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d Wt v →
          opModEqOn Ws (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (FMod a b v)) v) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (FMod a b (inv v)) v)) ∧
      (∀ Us Ut Ws Wt, OpCompModPair O1_C O2_C hC a b Ws Wt →
        OpModDomLiftsInto O1_C 0 a Us Ws → OpModDomLiftsInto O2_C (hC.base 0) b Ut Wt →
        Ut ⊆ opCompDtgt O1_C O2_C hC a b → Set.MapsTo (opCompPhaseMap O1_C hC a b) Ut Us →
        ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
          opModEqOn Wt (FMod a b (O1_C.modAct 0 a P v))
            (O2_C.modAct (hC.base 0) b (kOp a b P) (FMod a b v)))) (a : Fin m) (b : Fin n) :
    (∀ Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt →
      (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w → opModEqOn Ws v w →
        opModEqOn Wt (FMod a b v) (FMod a b w)) ∧
      (∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w →
        opModEqOn Wt (FMod a b (opModAdd v w)) (opModAdd (FMod a b v) (FMod a b w))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d Ws v →
        opModEqOn Wt (FMod a b (opModSmul c v)) (opModSmul c (FMod a b v))) ∧
      (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (FMod a b v))) ∧
    (∃ inv : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair O1_E O2_C hE a b Ws Wt →
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w → opModEqOn Wt v w →
        opModEqOn Ws (inv v) (inv w)) ∧
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
        opModEqOn Ws (inv (opModAdd v w)) (opModAdd (inv v) (inv w))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d Wt v →
        opModEqOn Ws (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
      (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
      (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (FMod a b v)) v) ∧
      (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (FMod a b (inv v)) v)) ∧
    (∀ Us Ut Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt →
      OpModDomLiftsInto O1_E 0 a Us Ws → OpModDomLiftsInto O2_C (hE.base 0) b Ut Wt →
      Ut ⊆ opCompDtgt O1_E O2_C hE a b → Set.MapsTo (opCompPhaseMap O1_E hE a b) Ut Us →
      ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
        opModEqOn Wt (FMod a b (O1_E.modAct 0 a P v))
          (O2_C.modAct (hE.base 0) b (kOp a b P) (FMod a b v))) := by
  have hA1C := h3m3c_at hO1C
  refine ⟨fun Ws Wt hP => (hFModC a b).1 Ws Wt (hFModPair a b Ws Wt hP),
    let ⟨inv, hInv⟩ := (hFModC a b).2.1
    ⟨inv, fun Ws Wt hB => hInv Ws Wt ⟨hFModPair a b Ws Wt hB.1, fun pt hpt =>
      let ⟨q2, hq2, hM⟩ := hB.2 pt hpt
      ⟨q2, hq2, hMapsQ a b pt.1 q2 hM⟩⟩⟩,
    fun Us Ut Ws Wt hP hLs hLt hSub hMpU m d P v hP' hv => by
      have hPC := hFModPair a b Ws Wt hP
      have hLsC : OpModDomLiftsInto O1_C 0 a Us Ws :=
        ⟨hLs.1, hLs.2.1, hLs.2.2.1.trans (hR1CE.1 a).2.2, hLs.2.2.2.1, hLs.2.2.2.2.1,
         hLs.2.2.2.2.2.1.trans ((h3m3c_near0 hR1CE).self_of_nhds.2.2.1 a), fun pt hpt => by
           have hS := h3m3c_same_symm hA1C ((((h3m3c_near0 hR1CE).self_of_nhds).1 _ _ pt.1).2 a (hLs.2.2.2.2.2.2 pt hpt).1).1
           have hMPa : O1_E.modPatch a = O1_C.modPatch a := (hR1CE.1 a).1
           have hS2 : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a =
               atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a := by
             simpa [atlasCoord, id_eq] using hS.2
           rw [← hMPa]; exact ⟨hS.1, by rw [hS2]; exact (hLs.2.2.2.2.2.2 pt hpt).2⟩⟩
      have hEqAct := ((h3m3c_near0 hR1CE).self_of_nhds).2.2.2.1 a Us Ws m d P v hLs hP' hv
      have hAnE := (h3m3c_modAt (h3m3c_sky0 hO1E)).2.2.2.2.2.1 a Us Ws m d P v hLs hP' hv
      have hAnC := (h3m3c_modAt (h3m3c_sky0 hO1C)).2.2.2.2.2.1 a Us Ws m d P v hLsC hP' hv
      have hFcong := ((hFModC a b).1 Ws Wt hPC).1 (m + d) _ _ hAnE hAnC hEqAct
      have hSemi := (hFModC a b).2.2 Us Ut Ws Wt hPC hLsC (by rw [← hEb0]; exact hLt)
        (fun q hq => (hF1 a b q (hSub hq)).1) (fun q hq => by rw [← (hF1 a b q (hSub hq)).2]; exact hMpU hq) m d P v hP' hv
      exact fun d' pt hpt => (hFcong d' pt hpt).trans (by rw [hEb0]; exact hSemi d' pt hpt)⟩

private lemma h3m3c_gluing_cover
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    {Lam : ℂ} {m n kS kT : ℕ}
    {O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    (Cs_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_E) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a))
    (Ct_fin : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => hE.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom (hE.base 0) b))
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (hE.base 0))
    (hStdS_fin : h4RootSliceStandardAtV1 Cs_fin) (hStdT_fin : h4RootSliceStandardAtV1 Ct_fin)
    (hFlS_fin : Cs_fin.flat 0 ((false, false), false) f1CalibratedConePt = O1_E.coneFrame 0)
    (hFlT_fin : Ct_fin.flat (hE.base 0) ((false, false), false) f1CalibratedConePt = O2_C.coneFrame (hE.base 0))
    (hArrE : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) rho E phi psi hE cC.spin)
    (hCovS : ∀ a b z i, AtlasInChart O1_E.OY (O1_E.Q 0 a b z) i → atlasCoord O1_E.phiY (O1_E.Q 0 a b z) i ∈ hE.Vsrc i)
    (hCovT : ∀ a b z j, AtlasInChart O2_C.OY (O2_C.Q (hE.base 0) a b z) j → atlasCoord O2_C.phiY (O2_C.Q (hE.base 0) a b z) j ∈ hE.Vtgt j)
    (hkOp : ∀ i j, f1IsSheafLocalOpMap (O1_E.UOp i) (opCompDtgt O1_E O2_C hE i j) (cC.kOp i j) (opCompPhaseMap O1_E hE i j))
    (hTOp : ∀ i1 i2 j1 j2,
      let Dov := opCompDov O1_E O2_C hE i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (cC.TOp i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (cC.TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (cC.TOp i1 i2 j1 j2)) (cC.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (cC.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (cC.TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ O1_E.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1_E hE i2 j2 (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (cC.kOp i1 j1 (O1_E.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (cC.TOp i1 i2 j1 j2) (O2_C.phiOp j1 j2 (cC.kOp i2 j2 P))) (f1ZAdjoint 0 (cC.TOp i1 i2 j1 j2)))) :
    ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := hE) (k := cC.kOp) Cs_fin Ct_fin),
      (∀ a b z, ∃ R ∈ cover, ∃ w, P1P1Same a b z (O2_C.modPatch R.P.j).1 (O2_C.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window) ∧
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1_E O2_C hE 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := hE) (k := cC.kOp) Cs_fin Ct_fin,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) := by
  have hGl := hGluing O1_E O2_C hE cC.spin cC.kOp hO1E hO2C hArrE hkOp hArrE.1.continuousAt
    hArrE.2.2.2.2.2.2.2.2.2.2.2.2.2 (h3m3c_sky0 hO1E) hSky2C
    (h3m3c_id_cover (h3m3c_sky0 hO1E) hCovS) (h3m3c_id_cover hSky2C hCovT)
    cC.TOp hTOp Cs_fin Ct_fin hStdS_fin hStdT_fin
    (fun a b q hq => hq.1.1) (fun a b q hq => hq.1.1) hFlS_fin hFlT_fin
  rcases hGl with ⟨cover, _, _, hCovG, hPtG, _⟩
  exact ⟨cover, hCovG, hPtG⟩

set_option maxHeartbeats 400000 in
theorem S_j_6e_h3m3c_src_id_rooted_transfer_v1_v1
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1) :
    T_j_6e_h3m3c_src_id_rooted_transfer_v1 := by
  intro Lam m n kS kT γC δC _ _ O1_C O1_E O2_C rho E phi psi x2 cC cRef hE rSC rTC
    Cs_C Ct_C Cs_fin Ct_fin hC0 hE0 hRef0 hO1C hO1E hO2C hR1CE hSky2C hStdS_fin hStdT_fin
    hFlS_fin hFlT_fin hcC hArrE hEb hUYsub hVs hVt hFI hMp hU hCovS hCovT hcRef hIsoRef
  -- Here `x2` is literally `hE.base 0`. The transport `hE0.symm ▸ ·` of the root atlas reduces by K.
  subst hE0
  show IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi { cC with affHom := hE } Cs_fin Ct_fin
  have hEb0 : hE.base 0 = cC.affHom.base 0 := congrFun hEb 0
  have hSky2E : h4HasLocalSkyModuleDataV1 O2_C (hE.base 0) := hSky2C
  rcases hcC with ⟨hcC_arr, _, _, _, hcC_k, hcC_T, hcC_assoc, hcC_F, hcC_ov, hcC_cone, _⟩
  have hF := hh3m3a.2.2.1 hO1C hO1E hO2C hR1CE hcC_arr hEb hVs hVt hFI hMp hU
  obtain ⟨hMapsU, hPhCont, hkOp⟩ := h3m3c_kop_transfer hO1C hO1E hO2C hR1CE hcC_arr hcC_k hArrE
    hUYsub hVt hFI hU hF.1
  have hTOp := h3m3c_top_descent hO1C hO1E hO2C hR1CE hcC_arr hcC_T hArrE
    (fun a b y => congrFun (hU a b) y) hMapsU hF.1 hF.2.1 hPhCont hkOp
  obtain ⟨cover, hCovG, hPtG⟩ := h3m3c_gluing_cover hGluing Cs_fin Ct_fin hO1E hO2C hSky2E
    hStdS_fin hStdT_fin hFlS_fin hFlT_fin
    hArrE hCovS hCovT hkOp hTOp
  obtain ⟨hMapsQ, hDsrcV2Sub, hModOvSub⟩ := h3m3c_mod_dom_subs hO1C hO1E hO2C hR1CE hcC_arr hEb0 hVs hMp hU hF.1
  have hFModE := h3m3c_fmod_transfer hO1C hO1E hR1CE hEb0 hF.1 hF.2.2.2.1 hMapsQ hcC_F
  have hFModAn : ∀ a b Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (cC.FMod a b v) :=
    fun a b Ws Wt hP => (hFModE a b).1 Ws Wt hP |>.2.2.2
  have hSky2At := hSky2E.choose_spec.2.2.2 (hE.base 0) (mem_of_mem_nhds hSky2E.choose_spec.1)
  have hConeE : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt),
        O1_E.coneFrame x ≠ 0 ∧ O2_C.coneFrame (hE.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2_C.coneLocSys (hE.base x)) (O1_E.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1_E.coneFrame x =
          O2_C.coneFrame (hE.base x) := by
    rcases hcC_cone with ⟨hF, hEv⟩
    have hConeEq := hR1CE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hF, ?_⟩
    rw [hEb, hConeEq.1, hConeEq.2]
    exact hEv
  have hFaithE := h3m3c_faith_helper hFaith (cE := { cC with affHom := hE }) Cs_fin Ct_fin hRef0 rfl
    hO1E hO2C hSky2C hcRef hFModAn hIsoRef
  have hAssocE := fun a1 a2 a3 b1 b2 b3 =>
    h3m3c_cop_assoc hO1E hO2C hR1CE hcC_assoc hF.2.2.1 hPhCont hkOp a1 a2 a3 b1 b2 b3
  have hModOvE := fun a1 a2 b1 b2 Ws Wov hWs1 hWs2 hWov1 hWov2 hMpOv d v hv =>
    h3m3c_mod_overlap hO1C hO1E hO2C hR1CE hEb0 hcC_arr
      (fun a b Ws' Wt' hP => ⟨((hcC_F a b).1 Ws' Wt' hP).1, ((hcC_F a b).1 Ws' Wt' hP).2.2.2⟩)
      hcC_ov hF.2.2.2.1 hF.2.2.2.2 hMapsQ hDsrcV2Sub hModOvSub hPtG
      a1 a2 b1 b2 Ws Wov hWs1 hWs2 hWov1 hWov2 hMpOv d v hv
  refine ⟨hArrE, h3m3c_modAt hSky2E, hCovS,
    fun a b z j hj => ⟨hCovT a b z j hj, fun t' ht' => (hSky2At.2.1 a b z t' ht').1 j hj⟩,
    hkOp, hTOp, hAssocE, hFModE, hModOvE, hConeE, ⟨cover, hCovG, fun R _ => hFaithE R⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
