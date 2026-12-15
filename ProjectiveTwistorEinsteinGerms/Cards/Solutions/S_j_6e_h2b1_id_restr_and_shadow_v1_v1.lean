module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_op_module_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b1_id_restr_and_shadow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Atlas, Phase-Map Continuity, and Open Good-Domain Utilities -/

private lemma h2b1_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b1_cal hO).1.1
private lemma h2b1_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b1_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2b1_conic_sector {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i
private lemma h2b1_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2b1_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2b1_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2b1_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2b1_ref_Q {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧ O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a)) :=
  hRef.2.2.2.2.1
private lemma h2b1_ref_phiY {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) (a b : κ) (y : P9Pt) (hy : y ∈ O'.OY a b) :
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧ O'.cY a b y = O.cY (ref a) (ref b) y ∧ O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y :=
  hRef.2.2.2.2.2.2.1 a b y hy
private lemma h2b1_ref_phiOp {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ a b V_src V_tgt m P, IsOpen V_src → f1IsConic V_src → V_src ⊆ O'.UOp b → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ O'.OOp a b →
      Set.MapsTo (f1ContactSymplect (O'.phiY a b) (O'.cY a b)) V_tgt V_src → f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (O'.phiOp a b P) (O.phiOp (ref a) (ref b) P) :=
  hRef.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_ref_mod {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v → opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
  intro h0
  have h := (h2b1_cal hO).1.2.1.1.2.2 i j i y hy ((h2b1_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h2b1_cal hO).1.2.1.1.2.1 i y (((h2b1_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm
private lemma h2b1_ref_phiY_id {m : ℕ} {O O' : IndependentOperatorTuple (Fin m)}
    (hRef : IsOpFiniteRefinementV2 O O' id) (a b : Fin m) (y : P9Pt) (hy : y ∈ O'.OY a b) :
    O'.phiY a b y = O.phiY a b y ∧ O'.cY a b y = O.cY a b y := let h := h2b1_ref_phiY hRef a b y hy; ⟨h.1, h.2.1⟩
private lemma h2b1_f1_prod_cong (hf1 : T_f_1_local_model_v1) :
    ∀ (U : Set F1PhasePt), IsOpen U → ∀ (m n : ℤ) (P P' Q Q' : F1ZSym),
      f1ZEqOn U P P' → f1ZEqOn U Q Q' → f1ZEqOn U (f1ZProd m n P Q) (f1ZProd m n P' Q') := hf1.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_f1_prod_one_l (hf1 : T_f_1_local_model_v1) :
    ∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P → f1ZEqOn U (f1ZProd 0 m f1ZOne P) P :=
  hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_f1_prod_one_r (hf1 : T_f_1_local_model_v1) :
    ∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P → f1ZEqOn U (f1ZProd m 0 P f1ZOne) P :=
  hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [h2b1_ref_Q hRef, hRef.2.2.2.2.2.1, h2b1_ref_mod hRef] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h2b1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h2b1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2b1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2b1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2b1_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {V : ι → Set P9Pt} (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2b1_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩; exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma h2b1_atlasMap_open_cont {ι κ : Type}
    {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {φ' : κ → κ → P9Pt → P9Pt}
    (hA' : IsHoloAtlas 5 U' O' φ') {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hV : ∀ i, IsOpen (V i)) (hMap : IsAtlasMapOn O φ O' φ' V f) (i : ι) (j : κ) :
    IsOpen {w | w ∈ V i ∧ AtlasInChart O' (f (i, w)) j} ∧
    ContinuousOn (fun w => atlasCoord φ' (f (i, w)) j) {w | w ∈ V i ∧ AtlasInChart O' (f (i, w)) j} := by
  have hLoc : ∀ w, w ∈ V i ∧ AtlasInChart O' (f (i, w)) j →
      (∀ᶠ w' in 𝓝 w, w' ∈ V i ∧ AtlasInChart O' (f (i, w')) j) ∧
      ContinuousAt (fun w' => atlasCoord φ' (f (i, w')) j) w := by
    intro w ⟨hwV, hwJ⟩
    rcases hMap.2 (i, w) hwV with ⟨k, hkIn, hkDiff⟩
    have hkAt : AtlasInChart O' (f (i, w)) k := hkIn.self_of_nhds
    have hSame : AtlasSame O' φ' (k, atlasCoord φ' (f (i, w)) k) (j, atlasCoord φ' (f (i, w)) j) :=
      h2b1_same_trans hA' (h2b1_same_symm hA' (h2b1_in_coord hkAt)) (h2b1_in_coord hwJ)
    have hCk : ContinuousAt (fun w' => atlasCoord φ' (f (i, w')) k) w := hkDiff.continuousAt
    have hCphi : ContinuousAt (φ' k j) (atlasCoord φ' (f (i, w)) k) :=
      (hA'.2.2.2.1 k j).continuousOn.continuousAt ((hA'.2.1 k j).1.mem_nhds hSame.1)
    have hPre : ∀ᶠ w' in 𝓝 w, atlasCoord φ' (f (i, w')) k ∈ O' k j :=
      hCk.preimage_mem_nhds ((hA'.2.1 k j).1.mem_nhds hSame.1)
    have hEv : ∀ᶠ w' in 𝓝 w, w' ∈ V i ∧ AtlasInChart O' (f (i, w')) j ∧
        atlasCoord φ' (f (i, w')) j = φ' k j (atlasCoord φ' (f (i, w')) k) := by
      filter_upwards [(hV i).mem_nhds hwV, hkIn, hPre] with w' h1 h2 h3
      have hT := hA'.2.2.2.2.2.2.1 (f (i, w')).1 k j (f (i, w')).2 h2 h3
      exact ⟨h1, hT.1, hT.2.symm⟩
    have hComp : ContinuousAt (fun w' => φ' k j (atlasCoord φ' (f (i, w')) k)) w :=
      ContinuousAt.comp (g := φ' k j) (f := fun w' => atlasCoord φ' (f (i, w')) k) hCphi hCk
    exact ⟨hEv.mono fun _ h => ⟨h.1, h.2.1⟩, hComp.congr (hEv.mono fun _ h => h.2.2.symm)⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun w hw => (hLoc w hw).1,
    fun w hw => (hLoc w hw).2.continuousWithinAt⟩

private lemma h2b1_jac_id (x : Point) : ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]

private lemma h2b1_phys_to_aff {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2b1_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

private lemma h2b1_relLT_one {ι κ : Type} (c1 c2 : OpPhysicalComparison ι κ)
    (h1 : c1.spin = 1) (h2 : c2.spin = 1) : j3RelativeLTMatrix c1 c2 = 1 := by
  have hId : i3FullSpinMatrix 1 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [i3FullSpinMatrix, i3Block4]
  unfold j3RelativeLTMatrix j3InducedLTMatrix
  rw [h1, h2, hId, Matrix.mul_nonsing_inv _ (by simp)]

private lemma h2b1_coneIso_of_objs {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hAn : AnalyticAt ℂ h.base 0) (h0 : h.base 0 = 0) :
    ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x) := by
  rcases h2b1_locMod hO1 with ⟨W1, hW1n, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf1, h1, hh1i, _, hh1c⟩
  rcases h2b1_locMod hO2 with ⟨W2, hW2n, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf2, h2, hh2i, _, hh2c⟩
  refine ⟨fun x I q => h2 (h.base x) I q / h1 x I q, ?_⟩
  filter_upwards [hW1n, hAn.continuousAt.preimage_mem_nhds (by rwa [h0])] with x hx1 hx2
  have h1i := hh1i x hx1; have h2i := hh2i (h.base x) hx2
  refine ⟨hcf1 x hx1, hcf2 (h.base x) hx2, ⟨fun I q hq => ?_, fun I q hq => div_ne_zero (h2i.2.1 I q hq) (h1i.2.1 I q hq),
    fun I J q hq => ?_⟩, by rw [hh1c x hx1, hh2c (h.base x) hx2]; exact div_mul_cancel₀ _ (hcf1 x hx1)⟩
  · rcases h1i.1 I q hq with ⟨r1, hr1, hc1'⟩; rcases h2i.1 I q hq with ⟨r2, hr2, hc2'⟩
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hdy => by
      dsimp only; rw [hc2' y hy (hdy.trans_le (min_le_right _ _)), hc1' y hy (hdy.trans_le (min_le_left _ _))]⟩
  · have h1j := h1i.2.2 I J q hq; have h2j := h2i.2.2 I J q hq
    simp only [f1TrivialConeLocalSystem, mul_one] at h1j h2j
    rw [eq_div_of_mul_eq (h1i.2.1 J q hq.2) h1j.symm, eq_div_of_mul_eq (h2i.2.1 J q hq.2) h2j.symm]
    have h1I := h1i.2.1 I q hq.1; have h2J := h2i.2.1 J q hq.2
    calc h2 (h.base x) I q / h1 x I q * (h1 x I q / h1 x J q)
        = (h2 (h.base x) I q * h1 x I q) / (h1 x I q * h1 x J q) := div_mul_div_comm _ _ _ _
      _ = h2 (h.base x) I q / h1 x J q := by rw [mul_comm (h2 (h.base x) I q), mul_div_mul_left _ _ h1I]
      _ = (h2 (h.base x) I q * h2 (h.base x) J q) / (h2 (h.base x) J q * h1 x J q) := by
            rw [mul_comm (h2 (h.base x) J q), mul_div_mul_right _ _ h2J]
      _ = h2 (h.base x) I q / h2 (h.base x) J q * (h2 (h.base x) J q / h1 x J q) := (div_mul_div_comm _ _ _ _).symm

private lemma h2b1_sym_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hO, hC,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hP.2.2.2.1 r).2 q (hSub hq) s hs⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩

private lemma h2b1_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h2b1_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]

private lemma h2b1_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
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

private lemma h2b1_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) :
    ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h2b1_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c := h2b1_contOn_p2c (fun q (hq : q ∈ O.OOp i j) => (h2b1_conic_sector hO i).1 ((hO.1.2.1 i j).2.2 hq))
  have hMaps : MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) := (hO.2.2.2.2.2.1 i j).1
  have hPhi := ((h2b1_at hO).2.2.2.1 i j).continuousOn.comp hP2c hMaps
  have hc := ((h2b1_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hMaps
  have hcNz : ∀ q ∈ O.OOp i j, O.cY i j (f1PhaseToContact q) ≠ 0 :=
    fun q hq => h2b1_cY_ne_zero hO i j _ (hMaps hq)
  exact h2b1_cont_c2p.comp_continuousOn
    (hPhi.prodMk ((hc.inv₀ hcNz).mul ((continuous_apply 0).comp continuous_snd).continuousOn))

private def h2b1_dgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h2b1_dgood_props {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (i : ι) (j : κ) :
    IsOpen (h2b1_dgood O1 O2 h i j) ∧ f1IsConic (h2b1_dgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (h2b1_dgood O1 O2 h i j) := by
  have hA1 := h2b1_at hO1; have hA2 := h2b1_at hO2
  have hP2c := h2b1_contOn_p2c (fun q (hq : q ∈ O2.UOp j) => (h2b1_conic_sector hO2 j).1 hq)
  have hInvOC := h2b1_atlasMap_open_cont hA1 (fun k => (hh.2.2.2.2.1.1 k).1) hh.2.2.2.2.2.2.1 j i
  have hS1 : IsOpen (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) :=
    hP2c.isOpen_inter_preimage (hO2.1.1 j).1 hInvOC.1
  have hCoord1 : ContinuousOn (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)
      (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) :=
    hInvOC.2.comp (hP2c.mono Set.inter_subset_left) (fun _ hq => hq.2)
  let S0 := (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) ∩
    (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) ⁻¹' h.Vsrc i
  have hS0O : IsOpen S0 := hCoord1.isOpen_inter_preimage hS1 (hh.2.2.2.1.1 i).1
  have hMapsU : MapsTo (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) S0
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} := by
    intro q hq
    have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, f1PhaseToContact q)
        (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) :=
      ⟨(j, f1PhaseToContact q), h2b1_same_refl hA2 ((hh.2.2.2.2.1.1 j).2 hq.1.2.1), hq.1.2.1, h2b1_in_coord hq.1.2.2⟩
    rcases hh.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    have hF := hh.2.2.2.2.2.1.1 (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) p0 hq.2 hp0V hp0S
    exact ⟨hq.2, (h2b1_same_trans hA2 hF hp0F).1⟩
  have hCont0 : ContinuousOn (opCompPhaseMap O1 h i j) S0 :=
    h2b1_cont_c2p.comp_continuousOn
      ((hCoord1.mono Set.inter_subset_left).prodMk
        (((hh.2.2.2.2.2.2.2.2.2.1 i j).1.continuousOn.comp (hCoord1.mono Set.inter_subset_left) hMapsU).mul
          ((continuous_apply 0).comp continuous_snd).continuousOn))
  have hEq : h2b1_dgood O1 O2 h i j = S0 ∩ opCompPhaseMap O1 h i j ⁻¹' O1.UOp i := by
    ext q; simp [h2b1_dgood, opCompDtgt, S0, and_assoc, and_left_comm, and_comm]
  refine ⟨by rw [hEq]; exact hCont0.isOpen_inter_preimage hS0O (hO1.1.1 i).1, ?_,
    by rw [hEq]; exact hCont0.mono Set.inter_subset_left⟩
  intro q hq s hs
  have hP2cS := h2b1_p2c_scale q hs
  have hPhS : opCompPhaseMap O1 h i j (q.1, s • q.2) =
      ((opCompPhaseMap O1 h i j q).1, s • (opCompPhaseMap O1 h i j q).2) := by
    ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
  exact ⟨⟨(hO2.1.1 j).2 q hq.1.1 s hs, by rw [hP2cS]; exact hq.1.2.1,
    by rw [hP2cS]; exact hq.1.2.2.1, by rw [hPhS]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 s hs⟩,
    by rw [hP2cS]; exact hq.2⟩

private lemma h2b1_mk_dgood {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {i : ι} {j : κ} {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ} {t' : ℂ} (ht' : t' ≠ 0)
    (hp : AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i)
    (hp' : AtlasInChart O2.OY (O2.Q 0 ab1' ab2' z') j)
    (hpV : atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h.Vsrc i)
    (hp'V : atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j ∈ h.Vtgt j)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 ab1 ab2 z) (O2.Q 0 ab1' ab2' z')) :
    f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j) t' ∈ h2b1_dgood O1 O2 h i j ∧
    atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j)) i =
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i := by
  have hA1 := h2b1_at hO1; have hA2 := h2b1_at hO2
  have hSky1 := (h2b1_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b1_sky0 hO1).choose_spec.1)
  have hSky2 := (h2b1_sky0 hO2).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b1_sky0 hO2).choose_spec.1)
  have hM' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) (j, atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j) := by
    rcases hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨p0, h2b1_same_trans hA1 (h2b1_same_symm hA1 (h2b1_in_coord hp)) hp0S, hp0V,
      h2b1_same_trans hA2 hp0F (h2b1_in_coord hp')⟩
  rcases hh.2.2.2.2.2.2.2.1 _ _ hM' with ⟨q0, hq0S, hq0V, hq0F⟩
  have hS := h2b1_same_trans hA1 (hh.2.2.2.2.2.2.1.1 _ q0 hp'V hq0V hq0S) hq0F
  have hCoordEq : atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j)) i =
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i := hS.2
  have hInF : AtlasInChart O2.OY (h.f (i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i)) j := by
    rcases hM' with ⟨p0, hp0S, hp0V, hp0F⟩
    exact (h2b1_same_trans hA2 (hh.2.2.2.2.2.1.1 _ p0 hpV hp0V hp0S) hp0F).1
  have hUnz := (hh.2.2.2.2.2.2.2.2.2.2.1 i _ j hpV hInF).1
  have hPhEq : opCompPhaseMap O1 h i j (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j) t') =
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i)
        (h.unit i j (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) * t') := by
    unfold opCompPhaseMap; dsimp only; rw [h2b1_p2c_c2p _ ht', hCoordEq]; rfl
  have hU1 : opCompPhaseMap O1 h i j (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j) t') ∈ O1.UOp i := by
    rw [hPhEq]; exact (hSky1.2.1 ab1 ab2 z _ (mul_ne_zero hUnz ht')).1 i hp
  exact ⟨⟨⟨(hSky2.2.1 ab1' ab2' z' t' ht').1 j hp', by rw [h2b1_p2c_c2p _ ht']; exact hp'V,
    by rw [h2b1_p2c_c2p _ ht']; exact hS.1, hU1⟩, by rw [h2b1_p2c_c2p _ ht', hCoordEq]; exact hpV⟩, hCoordEq⟩

/-! ### Section 2: Clause (1) — Target Germ-Agreement Neighborhood -/

private lemma h2b1_finv_sky (h57aff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv
      (C2.Q 0 a b z) (C1.Q 0 a' b' z') := by
  obtain ⟨hInv, hhInv, _, _, _, hV, _, hf, _, _⟩ := h57aff.2.1.2.2 Lam ι κ C1 C2 hC1 hC2 h hh
  rcases hhInv.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
  intro a b z
  refine ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), ?_⟩
  have h1 := (hr a b z).1; rwa [hV, hf, hhInv.2.1] at h1

private lemma h2b1_germ_eq_tgt_nbhd (h57aff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h1 h2 : CalibratedAffineHom ι κ}
    (hh1 : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1)
    (hh2 : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2)
    (hCov1 : ∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ h1.Vtgt j)
    (hCov2 : ∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ h2.Vtgt j)
    (hEq : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2) :
    ∃ W_tgt : κ → Set P9Pt,
      (∀ b, IsOpen (W_tgt b) ∧ W_tgt b ⊆ h1.Vtgt b ∩ h2.Vtgt b) ∧
      (∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ W_tgt j) ∧
      (∀ i j w, w ∈ W_tgt j → AtlasInChart O1.OY (h2.fInv (j, w)) i →
        let y := atlasCoord O1.phiY (h2.fInv (j, w)) i
        y ∈ h1.Vsrc i → y ∈ h2.Vsrc i →
        AtlasInChart O1.OY (h1.fInv (j, w)) i ∧
        atlasCoord O1.phiY (h1.fInv (j, w)) i = y ∧
        h1.unit i j y = h2.unit i j y) := by
  have hA1 := h2b1_at hO1; have hA2 := h2b1_at hO2
  rcases hEq with ⟨_, W, hWN, _, hWMaps, hWUnit⟩
  let W_tgt : κ → Set P9Pt := fun j => {w ∈ h1.Vtgt j ∩ h2.Vtgt j | AtlasIn O1.OY O1.phiY W (h2.fInv (j, w))}
  refine ⟨W_tgt, fun j => ⟨?_, fun _ hw => hw.1⟩, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]; intro w ⟨⟨hw1, hw2⟩, q, hqS, hqW⟩
    have hOC := h2b1_atlasMap_open_cont hA1 (fun k => (hh2.2.2.2.2.1.1 k).1) hh2.2.2.2.2.2.2.1 j q.1
    have hSubO := hOC.2.isOpen_inter_preimage hOC.1 (hWN.1 q.1).1
    exact Filter.mem_of_superset (((hh1.2.2.2.2.1.1 j).1.inter hSubO).mem_nhds
        ⟨hw1, ⟨hw2, hqS.1⟩, by have hqEq : atlasCoord O1.phiY (h2.fInv (j, w)) q.1 = q.2 := hqS.2; show atlasCoord O1.phiY (h2.fInv (j, w)) q.1 ∈ W q.1; rw [hqEq]; exact hqW⟩)
      fun w' hw' => ⟨⟨hw'.1, hw'.2.1.1⟩, (q.1, atlasCoord O1.phiY (h2.fInv (j, w')) q.1), h2b1_in_coord hw'.2.1.2, hw'.2.2⟩
  · intro a b z j hj
    have hw1 := hCov1 a b z j hj; have hw2 := hCov2 a b z j hj
    rcases h2b1_finv_sky h57aff (h2b1_cal hO1) (h2b1_cal hO2) hh2 a b z with ⟨a', b', z', p0, hp0S, hp0V, hp0F⟩
    have hSameF := hh2.2.2.2.2.2.2.1.1 (j, atlasCoord O2.phiY (O2.Q 0 a b z) j) p0 hw2 hp0V
      (h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_in_coord hj)) hp0S)
    have hSameQ := h2b1_same_trans hA1 hSameF hp0F
    rcases hWN.2 (O1.Q 0 a' b' z') ⟨a', b', z', rfl⟩ with ⟨q, hqS, hqW⟩
    exact ⟨⟨hw1, hw2⟩, q, h2b1_same_trans hA1 hSameQ hqS, hqW⟩
  · dsimp only
    intro i j w ⟨⟨hw1, hw2⟩, hInW⟩ hInv2 hy1 hy2
    set y := atlasCoord O1.phiY (h2.fInv (j, w)) i
    have hMap2Inv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h2.Vtgt h2.fInv (j, w) (i, y) :=
      ⟨(j, w), h2b1_same_refl hA2 ((hh2.2.2.2.2.1.1 j).2 hw2), hw2, h2b1_in_coord hInv2⟩
    have hMap2 := hh2.2.2.2.2.2.2.2.2.1 _ _ hMap2Inv
    have hInWy : AtlasIn O1.OY O1.phiY W (i, y) := by
      rcases hInW with ⟨q, hqS, hqW⟩
      exact ⟨q, h2b1_same_trans hA1 (h2b1_same_symm hA1 (h2b1_in_coord hInv2)) hqS, hqW⟩
    have hMap1 := (hWMaps (i, y) (j, w) hInWy).mpr hMap2
    rcases hh1.2.2.2.2.2.2.2.1 _ _ hMap1 with ⟨q0, hq0S, hq0V, hq0F⟩
    have hS1 := h2b1_same_trans hA1 (hh1.2.2.2.2.2.2.1.1 (j, w) q0 hw1 hq0V hq0S) hq0F
    have hIn1j : AtlasInChart O2.OY (h1.f (i, y)) j := by
      rcases hMap1 with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h2b1_same_trans hA2 (hh1.2.2.2.2.2.1.1 (i, y) p0 hy1 hp0V hp0S) hp0F).1
    have hIn2j : AtlasInChart O2.OY (h2.f (i, y)) j := by
      rcases hMap2 with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h2b1_same_trans hA2 (hh2.2.2.2.2.2.1.1 (i, y) p0 hy2 hp0V hp0S) hp0F).1
    have hU := (hWUnit i i j y y hy1 hy2 hInWy (h2b1_same_refl hA1 ((hh1.2.2.2.1.1 i).2 hy1)) hIn1j hIn2j).1
    have hc1 : O1.cY i i y = 1 := (h2b1_cal hO1).1.2.1.1.2.1 i y ((hh1.2.2.2.1.1 i).2 hy1)
    dsimp only [opToCalibratedAffine] at hU; rw [hc1, mul_one] at hU
    exact ⟨hS1.1, hS1.2, hU.symm⟩

/-! ### Section 3: Clause (2) — Identity-Unit 2-Isomorphism -/

private lemma h2b1_f1ZAdjoint_one (hf1 : T_f_1_local_model_v1) : f1ZAdjoint 0 f1ZOne = f1ZOne := by
  funext d y p
  unfold f1ZAdjoint f1ToDrop f1ZOne
  unfold f1OfDrop
  by_cases hd : d ≤ 0
  · simp only [hd, ↓reduceIte]
    have hTo : (fun (r : ℕ) (y' p' : F1Coord) =>
        if (0 : ℤ) - (r : ℤ) ≤ 0 then f1DropOne (0 - (0 - (r : ℤ))).toNat y' p' else 0) = f1DropOne := by
      funext r y' p'; simp
    rw [hTo]; exact hf1.2.2.2.2.2.2.2.2.2.1.2.2.2.2 (0 - d).toNat (y, p)
  · simp [hd]

private lemma h2b1_iso_same_kTF (hf1 : T_f_1_local_model_v1) (h57aff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {cA cB : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hA0 : cA.affHom.base 0 = 0) (hB0 : cB.affHom.base 0 = 0)
    (hSA : cA.spin = 1) (hSB : cB.spin = 1)
    (hk : cB.kOp = cA.kOp) (hT : cB.TOp = cA.TOp) (hF : cB.FMod = cA.FMod)
    (hcA : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id cA Cs Ct)
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) 1 (fun _ => 1) id id cB.affHom 1)
    (hCovBT : ∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ cB.affHom.Vtgt j)
    (hGerm : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) cA.affHom cB.affHom) :
    OpNormalizedCompIsoV2 O1 O2 cA cB (fun _ _ => f1ZOne) := by
  have hAffA := h2b1_phys_to_aff hA0 (hSA ▸ hcA.1)
  have hAffB := h2b1_phys_to_aff hB0 hArrB
  have hCovAT : ∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ cA.affHom.Vtgt j :=
    fun a b z j hj => by
      have h0 := (hcA.2.2.2.1 a b z j (by rwa [hA0])).1; rwa [hA0] at h0
  rcases h2b1_germ_eq_tgt_nbhd h57aff hO1 hO2 hAffA hAffB hCovAT hCovBT hGerm with ⟨W_tgt, hW_tgtO, hW_tgtCov, hW_tgtEq⟩
  let W_op : ι → κ → Set F1PhasePt := fun i j =>
    (h2b1_dgood O1 O2 cA.affHom i j ∩ h2b1_dgood O1 O2 cB.affHom i j) ∩
      f1PhaseToContact ⁻¹' W_tgt j ∩
      (fun q => atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i) ⁻¹' cA.affHom.Vsrc i
  have hWopOpen : ∀ i j, IsOpen (W_op i j) := by
    intro i j
    have hDA := h2b1_dgood_props hO1 hO2 hAffA i j
    have hDB := h2b1_dgood_props hO1 hO2 hAffB i j
    have hP2c := h2b1_contOn_p2c (fun q (hq : q ∈ h2b1_dgood O1 O2 cA.affHom i j ∩ h2b1_dgood O1 O2 cB.affHom i j) =>
      (h2b1_conic_sector hO2 j).1 hq.1.1.1)
    have hInvOC := h2b1_atlasMap_open_cont (h2b1_at hO1) (fun k => (hAffB.2.2.2.2.1.1 k).1) hAffB.2.2.2.2.2.2.1 j i
    have h1 := hP2c.isOpen_inter_preimage (hDA.1.inter hDB.1) (hW_tgtO j).1
    have hCcoord := hInvOC.2.comp
      (hP2c.mono (Set.inter_subset_left :
        h2b1_dgood O1 O2 cA.affHom i j ∩ h2b1_dgood O1 O2 cB.affHom i j ∩ f1PhaseToContact ⁻¹' W_tgt j ⊆ _))
      (fun _ hq => ⟨hq.1.2.1.2.1, hq.1.2.1.2.2.1⟩)
    exact hCcoord.isOpen_inter_preimage h1 (hAffA.2.2.2.1.1 i).1
  have hWopConic : ∀ i j, f1IsConic (W_op i j) := fun i j q hq s hs => by
    have hP2cS := h2b1_p2c_scale q hs
    exact ⟨⟨⟨(h2b1_dgood_props hO1 hO2 hAffA i j).2.1 q hq.1.1.1 s hs,
      (h2b1_dgood_props hO1 hO2 hAffB i j).2.1 q hq.1.1.2 s hs⟩,
      by show f1PhaseToContact (q.1, s • q.2) ∈ W_tgt j; rw [hP2cS]; exact hq.1.2⟩,
      by show atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact (q.1, s • q.2))) i ∈ cA.affHom.Vsrc i
         rw [hP2cS]; exact hq.2⟩
  have hWopPhase : ∀ i j, ∀ q ∈ W_op i j, opCompPhaseMap O1 cA.affHom i j q = opCompPhaseMap O1 cB.affHom i j q := by
    intro i j q hq
    rcases hW_tgtEq i j (f1PhaseToContact q) hq.1.2 hq.1.1.2.1.2.2.1 hq.2 hq.1.1.2.2 with ⟨_, hCeq, hUeq⟩
    simp only [opCompPhaseMap, hCeq, hUeq]
  have hAdj1 := h2b1_f1ZAdjoint_one hf1
  refine ⟨⟨hGerm, hSA.trans hSB.symm⟩, W_op,
    fun i j => ⟨hWopOpen i j, hWopConic i j, fun _ hq => ⟨hq.1.1.1.1, hq.1.1.2.1⟩, hWopPhase i j⟩,
    ?_, ?_, ?_⟩
  · intro i j ab1 ab2 z ab1' ab2' z' t' ht' p p' hp hp' hpA hpB hp'A hp'B hMA hMB
    dsimp only [p, p'] at hp hp' hpA hpB hp'A hp'B hMA hMB ⊢
    rw [hA0] at hp' hp'A hp'B hMA hMB ⊢
    have hDA := h2b1_mk_dgood hO1 hO2 hAffA ht' hp hp' hpA hp'A hMA
    have hDB := h2b1_mk_dgood hO1 hO2 hAffB ht' hp hp' hpB hp'B hMB
    refine ⟨⟨⟨hDA.1, hDB.1⟩, ?_⟩, ?_⟩
    · show f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j) t') ∈ W_tgt j
      rw [h2b1_p2c_c2p _ ht']; exact hW_tgtCov ab1' ab2' z' j hp'
    · show atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j) t'))) i ∈ cA.affHom.Vsrc i
      rw [h2b1_p2c_c2p _ ht', hDB.2]; exact hpA
  · intro i j
    have hOneAn : f1ZIsAnalytic 0 (W_op i j) f1ZOne :=
      hf1.2.2.2.2.2.2.2.2.2.2.1.2.1 (W_op i j) (hWopOpen i j) (hWopConic i j)
    have hOneUnit : f1FirstUnitClass (W_op i j) f1ZOne :=
      ⟨hOneAn.1, fun q _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩
    have hProd11 : f1ZEqOn (W_op i j) (f1ZProd 0 0 f1ZOne f1ZOne) f1ZOne :=
      h2b1_f1_prod_one_l hf1 (W_op i j) 0 f1ZOne hOneAn
    refine ⟨hOneAn, hOneUnit, by rw [hAdj1]; exact hProd11, by rw [hAdj1]; exact hProd11, ?_, ?_⟩
    · intro Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub hMapA _ m A hA
      have hAnK : f1ZIsAnalytic m Vt (cA.kOp i j A) :=
        ((hcA.2.2.2.2.1 i j Vs Vt hVsO hVsC hVsSub hVtO hVtC (hVtSub.trans fun _ hq => hq.1.1.1.1) hMapA).2.2.2.2.1 m A hA).1
      have h1 := h2b1_f1_prod_one_l hf1 Vt m (cA.kOp i j A) hAnK
      have h2 := h2b1_f1_prod_one_r hf1 Vt m (cA.kOp i j A) hAnK
      have h3 := h2b1_f1_prod_cong hf1 Vt hVtO m 0 _ _ f1ZOne f1ZOne h1 (fun _ _ _ => rfl)
      rw [hk, hAdj1]
      exact fun d q hq => (h2 d q hq).symm.trans (h3 d q hq).symm
    · intro Ws Wt hPairA _ hSub d v hv
      have hAnF := ((hcA.2.2.2.2.2.2.2.1 i j).1 Ws Wt hPairA).2.2.2 d v hv
      have hLift : OpModDomLiftsInto O2 (cA.affHom.base 0) j (W_op i j) Wt :=
        ⟨hWopOpen i j, hWopConic i j, fun _ hq => hq.1.1.1.1.1,
         hPairA.2.2.2.1, hPairA.2.2.2.2.1, fun pt hpt => (hPairA.2.2.2.2.2.1 hpt).1.1,
         fun pt hpt => ⟨(hPairA.2.2.2.2.2.1 hpt).1.2.1, (hSub hpt).2⟩⟩
      have hOneAct := hcA.2.1.2.2.2.2.2.2.1 j (W_op i j) Wt d (cA.FMod i j v) hLift hAnF
      rw [hF]; exact fun r pt hpt => (hOneAct r pt hpt).symm
  · intro i1 i2 j1 j2
    have hPhi1 : f1ZEqOn (O2.OOp j1 j2) (O2.phiOp j1 j2 f1ZOne) f1ZOne := (hO2.1.2.2.2.2.1 j1 j2).2.1
    have hAnT := (hcA.2.2.2.2.2.1 i1 i2 j1 j2).1
    have hL := h2b1_f1_prod_one_r hf1 _ 0 (cA.TOp i1 i2 j1 j2) hAnT
    have hR := h2b1_f1_prod_one_l hf1 _ 0 (cA.TOp i1 i2 j1 j2) hAnT
    have hCong := h2b1_f1_prod_cong hf1 (opCompDov O1 O2 cA.affHom i1 i2 j1 j2) hAnT.2.1 0 0
      (cA.TOp i1 i2 j1 j2) (cA.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 f1ZOne) f1ZOne
      (fun _ _ _ => rfl) (fun d q hq => hPhi1 d q hq.1)
    rw [hT]
    exact fun d q hq => ((hCong d q hq.1.1).trans (hL d q hq.1.1)).trans (hR d q hq.1.1).symm

/-! ### Section 4: Clause (3) — `(id, id)` Restriction of `IsRootedOpPhysicalComparisonV1` -/

private lemma h2b1_slit_transfer (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {Lam : ℂ} {m n kSE kTE : ℕ}
    {O1_E : IndependentOperatorTuple (Fin m)} {O2_E : IndependentOperatorTuple (Fin n)}
    (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSE) (fun _ => O1_E) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a))
    (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTE) (fun _ => O2_E) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom 0 b))
    {cRef cNew : OpPhysicalComparison (Fin m) (Fin n)}
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2E : IsIndependentOperatorObjectV2 Lam O2_E)
    (hRef0 : cRef.affHom.base 0 = 0) (hNew0 : cNew.affHom.base 0 = 0)
    (hcRef : IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id cRef Cs_E (hRef0.symm ▸ Ct_E))
    (hFAn : ∀ i j Ws Wt, OpCompModPair O1_E O2_E cNew.affHom i j Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (cNew.FMod i j v))
    (hIso : OpPhysicalHomEquivV2 O1_E O2_E cRef cNew) :
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := cNew.affHom) (k := cNew.kOp) Cs_E (hNew0.symm ▸ Ct_E),
      h4GluedSliceWindowSlitMarkComparisonV1 R cNew.FMod := by
  let rt : MPt → Fin n → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom 0 b
  let mkCt : ∀ {y : MPt}, y = 0 →
      H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTE) (fun _ => O2_E) (fun _ => y) rt :=
    fun {y} hy => Eq.rec (motive := fun z _ =>
      H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTE) (fun _ => O2_E) (fun _ => z) rt) Ct_E hy.symm
  have hMkEq : ∀ {y : MPt} (hy : y = 0)
      (P : ∀ r : MPt → Fin n → H3ModQ → Prop,
        H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTE) (fun _ => O2_E) (fun _ => y) r → Prop),
      P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom y b) (hy.symm ▸ Ct_E) ↔ P rt (mkCt hy) := by
    rintro _ rfl P; exact Iff.rfl
  have hSame : ∀ (y1 y2 : MPt) (h1 : y1 = 0) (h2 : y2 = 0) (h0 : y1 = y2),
      h0 ▸ mkCt h1 = mkCt h2 := by rintro _ _ rfl rfl _; rfl
  have hcRef' : IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id cRef Cs_E (mkCt hRef0) :=
    (hMkEq hRef0 (fun _ C => IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id cRef Cs_E C)).mp hcRef
  have hAll := hFaith.2.2.2 Cs_E (mkCt hRef0) (mkCt hNew0) hO1E hO2E
    (hRef0.symm ▸ h2b1_sky0 hO2E) (fun h0 => hSame _ _ hRef0 hNew0 h0) hcRef' hFAn hIso
  exact (hMkEq hNew0 (fun _ C =>
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := cNew.affHom) (k := cNew.kOp) Cs_E C,
      h4GluedSliceWindowSlitMarkComparisonV1 R cNew.FMod)).mpr hAll

private lemma h2b1_rooted_of_id_restr_and_iso
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hRefDesc : T_h_4c2c_refinement_op_module_descent_v1)
    {Lam : ℂ} {m n kS kT kSE kTE : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)}
    {O2_C O2_E : IndependentOperatorTuple (Fin n)}
    {rS : MPt → Fin m → H3ModQ → Prop} {rT : MPt → Fin n → H3ModQ → Prop}
    {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_C) (fun _ => (0 : MPt)) rS}
    {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => (0 : MPt)) rT}
    (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSE) (fun _ => O1_E) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_E.modDom 0 a))
    (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTE) (fun _ => O2_E) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom 0 b))
    {cC : OpPhysicalComparison (Fin m) (Fin n)}
    {hE : CalibratedAffineHom (Fin m) (Fin n)}
    {cRef : OpPhysicalComparison (Fin m) (Fin n)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2E : IsIndependentOperatorObjectV2 Lam O2_E)
    (hRef1 : IsOpFiniteRefinementV2 O1_C O1_E id) (hRef2 : IsOpFiniteRefinementV2 O2_C O2_E id)
    (hC0 : cC.affHom.base 0 = 0) (hE0 : hE.base 0 = 0) (hRef0 : cRef.affHom.base 0 = 0)
    (hSc : cC.spin = 1)
    (hcC : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id cC Cs_C (hC0.symm ▸ Ct_C))
    (hStdS : h4RootSliceStandardAtV1 Cs_E) (hStdT : h4RootSliceStandardAtV1 Ct_E)
    (hFlS : Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O1_E.coneFrame 0)
    (hFlT : Ct_E.flat 0 ((false, false), false) f1CalibratedConePt = O2_E.coneFrame 0)
    (hU1Sub : ∀ a, O1_E.UY a ⊆ cC.affHom.Vsrc a)
    (hEBase : hE.base = cC.affHom.base)
    (hEVsrc : ∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a)
    (hEVtgt : ∀ b, hE.Vtgt b ⊆ O2_E.UY b ∩ cC.affHom.Vtgt b)
    (hEfInv : ∀ b w, w ∈ hE.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w)))
    (hEMaps : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q)
    (hEUnit : ∀ a b, hE.unit a b = cC.affHom.unit a b)
    (hEArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) 1 (fun _ => 1) id id hE 1)
    (hECovS : ∀ a b z i, AtlasInChart O1_E.OY (O1_E.Q 0 a b z) i → atlasCoord O1_E.phiY (O1_E.Q 0 a b z) i ∈ hE.Vsrc i)
    (hECovT : ∀ a b z j, AtlasInChart O2_E.OY (O2_E.Q 0 a b z) j → atlasCoord O2_E.phiY (O2_E.Q 0 a b z) j ∈ hE.Vtgt j)
    (hcRef : IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id cRef Cs_E (hRef0.symm ▸ Ct_E))
    (hIso : OpPhysicalHomEquivV2 O1_E O2_E cRef ⟨hE, 1, cC.kOp, cC.TOp, cC.FMod⟩) :
    IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id
      ⟨hE, 1, cC.kOp, cC.TOp, cC.FMod⟩ Cs_E (hE0.symm ▸ Ct_E) := by
  have hA1C := h2b1_at hO1C; have hA2C := h2b1_at hO2C
  have hDtgt : ∀ a b q, q ∈ opCompDtgt O1_E O2_E hE a b →
      q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧
      opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q := by
    intro a b q hq
    have hInE : AtlasInChart O1_C.OY (hE.fInv (b, f1PhaseToContact q)) a := (hRef1.2.1 _ a).1 hq.2.2.1
    have hCoordE : atlasCoord O1_E.phiY (hE.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_C.phiY (hE.fInv (b, f1PhaseToContact q)) a := (h2b1_ref_phiY_id hRef1 _ a _ hq.2.2.1).1
    have hInC := h2b1_same_trans hA1C (hEfInv b _ hq.2.1) (h2b1_in_coord hInE)
    have hInCEq : atlasCoord O1_C.phiY (cC.affHom.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_C.phiY (hE.fInv (b, f1PhaseToContact q)) a := hInC.2
    have hPhEq : opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q := by
      unfold opCompPhaseMap; dsimp only; rw [hCoordE, ← hInCEq, hEUnit]
    exact ⟨⟨(hRef2.1 b).2.2 hq.1, (hEVtgt b hq.2.1).2, hInC.1, hPhEq ▸ (hRef1.1 a).2.2 hq.2.2.2⟩, hPhEq⟩
  have hSympEq2 : ∀ b1 b2 q, q ∈ O2_E.OOp b1 b2 →
      f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q =
      f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q := by
    intro b1 b2 q hq
    have hR := h2b1_ref_phiY_id hRef2 b1 b2 _ ((hO2E.2.2.2.2.2.1 b1 b2).1 hq)
    simp only [f1ContactSymplect, hR.1, hR.2]
  have hDov : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_E hE a1 a2 b1 b2 →
      q ∈ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2 ∧
      f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q =
        f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q := by
    intro a1 a2 b1 b2 q hq
    have hS := hSympEq2 b1 b2 q hq.1
    have hY12 := (hO2E.2.2.2.2.2.1 b1 b2).1 hq.1
    have hPhi2 := (h2b1_ref_phiY_id hRef2 b1 b2 _ hY12).1
    have hD1 := hDtgt a1 b1 q ⟨(hO2E.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1E.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
    have hP2cS : f1PhaseToContact (f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q) =
        O2_E.phiY b1 b2 (f1PhaseToContact q) :=
      h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h2b1_cY_ne_zero hO2E b1 b2 _ hY12))
        ((h2b1_conic_sector hO2E b1).1 ((hO2E.1.2.1 b1 b2).2.2 hq.1)))
    have hD2 := hDtgt a2 b2 (f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q)
      ⟨(hO2E.1.2.1 b2 b1).2.2 ((hO2E.2.2.2.2.2.1 b1 b2).2 hq.1), by rw [hP2cS]; exact hq.2.2.1,
        by rw [hP2cS]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
    refine ⟨⟨(hRef2.2.1 b1 b2).2 hq.1, hD1.1.2.1, by rw [← hPhi2]; exact (hEVtgt b2 hq.2.2.1).2,
      hD1.1.2.2.1, by rw [← hPhi2, ← hP2cS]; exact hD2.1.2.2.1,
      hD1.2 ▸ (hRef1.2.1 a1 a2).2 hq.2.2.2.2.2.1, by rw [← hS]; exact hD2.1.2.2.2⟩, hS⟩
  have hD3 : ∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1_E O2_E hE a1 a2 a3 b1 b2 b3 →
      q ∈ opCompD3 O1_C O2_C cC.affHom a1 a2 a3 b1 b2 b3 := by
    intro a1 a2 a3 b1 b2 b3 q hq
    have h12 := (hO2E.1.2.2.1 b1 b2 b3).2.2.1 hq.1
    have h13 := (hO2E.1.2.2.1 b1 b2 b3).2.2.2 hq.1
    have hPhi12 := (h2b1_ref_phiY_id hRef2 b1 b2 _ ((hO2E.2.2.2.2.2.1 b1 b2).1 h12)).1
    have hPhi13 := (h2b1_ref_phiY_id hRef2 b1 b3 _ ((hO2E.2.2.2.2.2.1 b1 b3).1 h13)).1
    have hD1 := hDtgt a1 b1 q ⟨(hO2E.1.2.1 b1 b2).2.2 h12, hq.2.1, hq.2.2.2.2.1,
      (hO1E.1.2.1 a1 a2).2.2 ((hO1E.1.2.2.1 a1 a2 a3).2.2.1 hq.2.2.2.2.2.2.2)⟩
    have hInC : ∀ a b w, w ∈ hE.Vtgt b → AtlasInChart O1_E.OY (hE.fInv (b, w)) a →
        AtlasInChart O1_C.OY (cC.affHom.fInv (b, w)) a := fun a b w hw hIn =>
      (h2b1_same_trans hA1C (hEfInv b w hw) (h2b1_in_coord ((hRef1.2.1 _ a).1 hIn))).1
    exact ⟨hRef2.2.2.1 b1 b2 b3 hq.1, hD1.1.2.1,
      by rw [← hPhi12]; exact (hEVtgt b2 hq.2.2.1).2, by rw [← hPhi13]; exact (hEVtgt b3 hq.2.2.2.1).2,
      hD1.1.2.2.1, by rw [← hPhi12]; exact hInC a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1,
      by rw [← hPhi13]; exact hInC a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1,
      hD1.2 ▸ hRef1.2.2.1 a1 a2 a3 hq.2.2.2.2.2.2.2⟩
  have hkOp : ∀ a b, f1IsSheafLocalOpMap (O1_E.UOp a) (opCompDtgt O1_E O2_E hE a b)
      (cC.kOp a b) (opCompPhaseMap O1_E hE a b) := by
    intro a b Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub hMap
    have hLoc := hcC.2.2.2.2.1 a b Vs Vt hVsO hVsC (hVsSub.trans (hRef1.1 a).2.2)
      hVtO hVtC (hVtSub.trans fun q hq => (hDtgt a b q hq).1)
      (fun q hq => by rw [← (hDtgt a b q (hVtSub hq)).2]; exact hMap hq)
    exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1,
      fun m P hP => ⟨(hLoc.2.2.2.2.1 m P hP).1,
        fun q hq => by dsimp only; rw [(hDtgt a b q (hVtSub hq)).2]; exact (hLoc.2.2.2.2.1 m P hP).2 q hq⟩,
      hLoc.2.2.2.2.2.1, hLoc.2.2.2.2.2.2⟩
  have hTOp := hRefDesc.1 hO1C hO2C hO1E hO2E hRef1 hRef2 hcC hEfInv hEUnit (hSc.symm ▸ hEArr) hDtgt hDov hkOp
  have hAssoc := hRefDesc.2.1 hO1C hO2C hO1E hO2E hRef1 hRef2 hU1Sub hcC hEVtgt hEfInv hEUnit (hSc.symm ▸ hEArr) hD3 hkOp
  have hLift2 : ∀ b U W, OpModDomLiftsInto O2_E (cC.affHom.base 0) b U W →
      OpModDomLiftsInto O2_C (cC.affHom.base 0) b U W := by
    intro b U W hL
    have hMP2 : O2_E.modPatch b = O2_C.modPatch b := (hRef2.1 b).1
    have hSub2 : O2_E.modDom 0 b ⊆ O2_C.modDom 0 b := ((h2b1_ref_mod hRef2).self_of_nhds).1 b
    have hQ2 := (h2b1_ref_Q hRef2).self_of_nhds
    refine ⟨hL.1, hL.2.1, hL.2.2.1.trans (hRef2.1 b).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
      fun pt hpt => by rw [hC0]; exact hSub2 (by rw [← hC0]; exact hL.2.2.2.2.2.1 hpt),
      fun pt hpt => ?_⟩
    rcases hL.2.2.2.2.2.2 pt hpt with ⟨hInE, hU⟩
    have hSym : AtlasSame O2_C.OY O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt.1)
        (b, atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt.1) b) :=
      h2b1_same_symm hA2C ((hQ2 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt.1).2 b (by rwa [hC0] at hInE)).1
    have hSymEq : atlasCoord O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt.1) b =
        atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt.1) b := hSym.2
    rw [hC0, ← hMP2]; exact ⟨hSym.1, by rw [hSymEq]; rwa [hC0] at hU⟩
  have hLift1 : ∀ a U W, OpModDomLiftsInto O1_E 0 a U W → OpModDomLiftsInto O1_C 0 a U W := by
    intro a U W hL
    have hMP1 : O1_E.modPatch a = O1_C.modPatch a := (hRef1.1 a).1
    have hSub1 : O1_E.modDom 0 a ⊆ O1_C.modDom 0 a := ((h2b1_ref_mod hRef1).self_of_nhds).1 a
    have hQ1 := (h2b1_ref_Q hRef1).self_of_nhds
    refine ⟨hL.1, hL.2.1, hL.2.2.1.trans (hRef1.1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
      fun pt hpt => hSub1 (hL.2.2.2.2.2.1 hpt), fun pt hpt => ?_⟩
    rcases hL.2.2.2.2.2.2 pt hpt with ⟨hInE, hU⟩
    have hSym : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1)
        (a, atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a) :=
      h2b1_same_symm hA1C ((hQ1 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1).2 a hInE).1
    have hSymEq : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a =
        atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a := hSym.2
    rw [← hMP1]; exact ⟨hSym.1, by rw [hSymEq]; exact hU⟩
  have hMapsQ : ∀ a b q1 q2,
      AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f
        (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1)
        (O2_E.Q (hE.base 0) (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2) →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
        (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1)
        (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) := by
    intro a b q1 q2 hM
    have hMP1 : O1_E.modPatch a = O1_C.modPatch a := (hRef1.1 a).1
    have hMP2 : O2_E.modPatch b = O2_C.modPatch b := (hRef2.1 b).1
    rcases ((h2b1_ref_Q hRef1).self_of_nhds (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1).1 with ⟨a', ha', ha'S⟩
    rcases ((h2b1_ref_Q hRef2).self_of_nhds (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2).1 with ⟨b', hb', hb'S⟩
    have hS1 : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1)
        (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) := by
      rw [← hMP1]
      have hC1 : AtlasSame O1_C.OY O1_C.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1)
          (a', atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) a') :=
        ⟨(hRef1.2.1 _ a').1 ha', (h2b1_ref_phiY_id hRef1 _ a' _ ha').1.symm⟩
      exact h2b1_same_trans hA1C (h2b1_same_symm hA1C ha'S) (h2b1_same_symm hA1C hC1)
    have hS2 : AtlasSame O2_C.OY O2_C.phiY (O2_E.Q (hE.base 0) (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2)
        (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) := by
      rw [hE0, hC0, ← hMP2]
      have hC2 : AtlasSame O2_C.OY O2_C.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2)
          (b', atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2) b') :=
        ⟨(hRef2.2.1 _ b').1 hb', (h2b1_ref_phiY_id hRef2 _ b' _ hb').1.symm⟩
      exact h2b1_same_trans hA2C hC2 hb'S
    rcases hEMaps _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨p0, h2b1_same_trans hA1C hS1 hp0S, hp0V, h2b1_same_trans hA2C hp0F hS2⟩
  have hAffC := h2b1_phys_to_aff hC0 (hSc ▸ hcC.1)
  have hModPair : ∀ a b Ws Wt, OpCompModPair O1_E O2_E hE a b Ws Wt → OpCompModPair O1_C O2_C cC.affHom a b Ws Wt := by
    intro a b Ws Wt hP
    have hMP1 : O1_E.modPatch a = O1_C.modPatch a := (hRef1.1 a).1
    have hMP2 : O2_E.modPatch b = O2_C.modPatch b := (hRef2.1 b).1
    have hSub1 : O1_E.modDom 0 a ⊆ O1_C.modDom 0 a := ((h2b1_ref_mod hRef1).self_of_nhds).1 a
    have hSub2 : O2_E.modDom 0 b ⊆ O2_C.modDom 0 b := ((h2b1_ref_mod hRef2).self_of_nhds).1 b
    have hDsrcSub : opCompModDsrc O1_E O2_E hE a b ⊆ opCompModDsrc O1_C O2_C cC.affHom a b := by
      intro pt hpt
      have hSym : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1)
          (a, atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a) :=
        h2b1_same_symm hA1C (((h2b1_ref_Q hRef1).self_of_nhds (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1).2 a hpt.2.1).1
      set yE := atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a
      have hyC : yE ∈ cC.affHom.Vsrc a := (hEVsrc a hpt.2.2.1).2
      have hMapF : AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f
          (a, yE) (b, atlasCoord O2_E.phiY (hE.f (a, yE)) b) :=
        ⟨(a, yE), h2b1_same_refl (h2b1_at hO1E) (hEVsrc a hpt.2.2.1).1, hpt.2.2.1, h2b1_in_coord hpt.2.2.2.1⟩
      rcases hEMaps _ _ hMapF with ⟨p0, hp0S, hp0V, hp0F⟩
      have hSameF : AtlasSame O2_C.OY O2_C.phiY (cC.affHom.f (a, yE)) (b, atlasCoord O2_E.phiY (hE.f (a, yE)) b) :=
        h2b1_same_trans hA2C (hAffC.2.2.2.2.2.1.1 (a, yE) p0 hyC hp0V hp0S) hp0F
      have hSymEq : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a = yE := hSym.2
      have hSameFEq : atlasCoord O2_C.phiY (cC.affHom.f (a, yE)) b = atlasCoord O2_E.phiY (hE.f (a, yE)) b := hSameF.2
      refine ⟨hSub1 hpt.1, ?_, ?_, ?_, ?_⟩
      · rw [← hMP1]; exact hSym.1
      · rw [← hMP1, hSymEq]; exact hyC
      · rw [← hMP1, hSymEq]; exact hSameF.1
      · rw [← hMP1, hSymEq, hSameFEq, ← hEUnit]; exact (hDtgt a b _ hpt.2.2.2.2).1
    have hDtgtSub : opCompModDtgt O1_E O2_E hE a b ⊆ opCompModDtgt O1_C O2_C cC.affHom a b := by
      intro pt' hpt'
      have hInE0 : AtlasInChart O2_E.OY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b := by
        have h := hpt'.2.1; rwa [hE0] at h
      have hSym : AtlasSame O2_C.OY O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1)
          (b, atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b) :=
        h2b1_same_symm hA2C (((h2b1_ref_Q hRef2).self_of_nhds (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1).2 b hInE0).1
      have hSymEq : atlasCoord O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b =
          atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b := hSym.2
      have hDt := (hDtgt a b _ (by have h := hpt'.2.2; rwa [hE0] at h)).1
      exact ⟨by rw [hC0]; exact hSub2 (by rw [← hE0]; exact hpt'.1),
        by rw [hC0, ← hMP2]; exact hSym.1, by rw [hC0, ← hMP2, hSymEq]; exact hDt⟩
    refine ⟨hP.1, hP.2.1, fun pt hpt => ?_, hP.2.2.2.1, hP.2.2.2.2.1, fun pt' hpt' => ?_,
      fun pt' hpt' => let ⟨q1, hq1, hM⟩ := hP.2.2.2.2.2.2 pt' hpt'; ⟨q1, hq1, hMapsQ a b q1 pt'.1 hM⟩⟩
    · rcases hP.2.2.1 hpt with ⟨hS1, q2, hq2, hM⟩
      exact ⟨hDsrcSub hS1, q2, hDtgtSub hq2, hMapsQ a b pt.1 q2 hM⟩
    · rcases hP.2.2.2.2.2.1 hpt' with ⟨hT1, q1, hq1, hM⟩
      exact ⟨hDtgtSub hT1, q1, hDsrcSub hq1, hMapsQ a b q1 pt'.1 hM⟩
  have hMod4 : ∀ a b,
      (∀ Ws Wt, OpCompModPair O1_E O2_E hE a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 →
          opModEqOn Wt (cC.FMod a b m1) (cC.FMod a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (cC.FMod a b (opModAdd m1 m2)) (opModAdd (cC.FMod a b m1) (cC.FMod a b m2))) ∧
        (∀ d (c0 : ℂ) v, opModIsAnalytic d Ws v →
          opModEqOn Wt (cC.FMod a b (opModSmul c0 v)) (opModSmul c0 (cC.FMod a b v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (cC.FMod a b v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair O1_E O2_E hE a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Wt m1 m2 →
          opModEqOn Ws (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 →
          opModEqOn Ws (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c0 : ℂ) v, opModIsAnalytic d Wt v →
          opModEqOn Ws (inv (opModSmul c0 v)) (opModSmul c0 (inv v))) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (cC.FMod a b v)) v) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (cC.FMod a b (inv v)) v)) ∧
      (∀ Us Ut Ws Wt, OpCompModPair O1_E O2_E hE a b Ws Wt →
        OpModDomLiftsInto O1_E 0 a Us Ws → OpModDomLiftsInto O2_E (hE.base 0) b Ut Wt →
        Ut ⊆ opCompDtgt O1_E O2_E hE a b → MapsTo (opCompPhaseMap O1_E hE a b) Ut Us →
        ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
          opModEqOn Wt (cC.FMod a b (O1_E.modAct 0 a P v))
            (O2_E.modAct (hE.base 0) b (cC.kOp a b P) (cC.FMod a b v))) := by
    intro a b
    refine ⟨fun Ws Wt hP => (hcC.2.2.2.2.2.2.2.1 a b).1 Ws Wt (hModPair a b Ws Wt hP),
      let ⟨inv, hInv⟩ := (hcC.2.2.2.2.2.2.2.1 a b).2.1
      ⟨inv, fun Ws Wt hB => hInv Ws Wt ⟨hModPair a b Ws Wt hB.1,
        fun pt hpt => let ⟨q2, hq2, hM⟩ := hB.2 pt hpt; ⟨q2, hq2, hMapsQ a b pt.1 q2 hM⟩⟩⟩,
      fun Us Ut Ws Wt hP hLs hLt hUt hMap m d P v hPAn hvAn => ?_⟩
    have hLsC := hLift1 a Us Ws hLs
    have hLtC := hLift2 b Ut Wt (hEBase ▸ hLt)
    have hAct1E : opModIsAnalytic (m + d) Ws (O1_E.modAct 0 a P v) := (h2b1_mod0 hO1E).2.2.2.2.2.1 a Us Ws m d P v hLs hPAn hvAn
    have hAct1C : opModIsAnalytic (m + d) Ws (O1_C.modAct 0 a P v) := (h2b1_mod0 hO1C).2.2.2.2.2.1 a Us Ws m d P v hLsC hPAn hvAn
    have hEq1 : opModEqOn Ws (O1_E.modAct 0 a P v) (O1_C.modAct 0 a P v) :=
      ((h2b1_ref_mod hRef1).self_of_nhds).2.1 a Us Ws m d P v hLs hPAn hvAn
    have hF1 := ((hcC.2.2.2.2.2.2.2.1 a b).1 Ws Wt (hModPair a b Ws Wt hP)).1 (m + d) _ _ hAct1E hAct1C hEq1
    have hMain := (hcC.2.2.2.2.2.2.2.1 a b).2.2 Us Ut Ws Wt (hModPair a b Ws Wt hP) hLsC hLtC
      (hUt.trans fun q hq => (hDtgt a b q hq).1)
      (fun q hq => by rw [← (hDtgt a b q (hUt hq)).2]; exact hMap hq) m d P v hPAn hvAn
    have hkP : f1ZIsAnalytic m Ut (cC.kOp a b P) :=
      ((hkOp a b Us Ut hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUt hMap).2.2.2.2.1 m P hPAn).1
    have hFv : opModIsAnalytic d Wt (cC.FMod a b v) := ((hcC.2.2.2.2.2.2.2.1 a b).1 Ws Wt (hModPair a b Ws Wt hP)).2.2.2 d v hvAn
    have hEq2 : opModEqOn Wt (O2_E.modAct (hE.base 0) b (cC.kOp a b P) (cC.FMod a b v))
        (O2_C.modAct (cC.affHom.base 0) b (cC.kOp a b P) (cC.FMod a b v)) := by
      rw [hE0, hC0]
      exact ((h2b1_ref_mod hRef2).self_of_nhds).2.1 b Ut Wt m d _ _ (by rwa [hE0] at hLt) hkP hFv
    exact fun r pt hpt => ((hF1 r pt hpt).trans (hMain r pt hpt)).trans (hEq2 r pt hpt).symm
  have hT0 : ∀ (y : MPt) (hy : y = 0),
      h4RootSliceStandardAtV1 (hy.symm ▸ Ct_E) ∧
      (hy.symm ▸ Ct_E).flat y ((false, false), false) f1CalibratedConePt = O2_E.coneFrame y := by
    rintro _ rfl; exact ⟨hStdT, hFlT⟩
  have hGl : h4HasSliceGluedModuleMapsV1 O1_E O2_E hE cC.kOp cC.TOp Cs_E (hE0.symm ▸ Ct_E) :=
    hGluing O1_E O2_E hE 1 cC.kOp hO1E hO2E hEArr hkOp hEArr.1.continuousAt
      hEArr.2.2.2.2.2.2.2.2.2.2.2.2.2 (h2b1_sky0 hO1E) (hE0.symm ▸ h2b1_sky0 hO2E)
      (h2b1_id_cover hO1E hECovS) (by rw [hE0]; exact h2b1_id_cover hO2E hECovT)
      cC.TOp hTOp Cs_E (hE0.symm ▸ Ct_E) hStdS (hT0 _ hE0).1
      (fun _ _ _ hq => by simpa using hq.1.1) (fun _ _ _ hq => by simpa using hq.1.1)
      hFlS (hT0 _ hE0).2
  have hMod5 := hRefDesc.2.2 hO1C hO2C hO1E hO2E hRef1 hRef2 (h2b1_sky0 hO1C) (h2b1_sky0 hO1E)
    (hC0.symm ▸ h2b1_sky0 hO2E) (h2b1_near0 hRef1) (hC0.symm ▸ h2b1_near0 hRef2) hcC hEBase hEMaps
    (hSc.symm ▸ hEArr) hDov hModPair hLift2 hGl (fun a b => (hMod4 a b).1)
  have hSlitAll := h2b1_slit_transfer (cNew := ⟨hE, 1, cC.kOp, cC.TOp, cC.FMod⟩) hFaith Cs_E Ct_E hO1E hO2E hRef0 hE0 hcRef
    (fun a b Ws Wt hP d v hv => ((hMod4 a b).1 Ws Wt hP).2.2.2 d v hv) hIso
  rcases hGl with ⟨cover, _, _, hCov, _⟩
  have hSky2 := (h2b1_sky0 hO2E).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b1_sky0 hO2E).choose_spec.1)
  exact ⟨hEArr, hE0.symm ▸ h2b1_mod0 hO2E, hECovS,
    fun ab1' ab2' z' j hj => by
      rw [hE0] at hj ⊢
      exact ⟨hECovT ab1' ab2' z' j hj, fun t' ht' => (hSky2.2.1 ab1' ab2' z' t' ht').1 j hj⟩,
    hkOp, hTOp, hAssoc, hMod4, hEBase.symm ▸ hMod5,
    h2b1_coneIso_of_objs hO1E hO2E hEArr.1 hE0, cover, hCov, fun R _ => hSlitAll R⟩

/-! ### Section 5: Clauses (4) & (5) — `(id, id)` Restriction of `OpPhysicalHomEquivV2` and Shadow Upgrade -/

private lemma h2b1_restrict_iso_id (hf1 : T_f_1_local_model_v1)
    {Lam : ℂ} {m n kS kT : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)}
    {O2_C O2_E : IndependentOperatorTuple (Fin n)}
    {rS : MPt → Fin m → H3ModQ → Prop} {rT : MPt → Fin n → H3ModQ → Prop}
    {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ => O1_C) (fun _ => (0 : MPt)) rS}
    {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O2_C) (fun _ => (0 : MPt)) rT}
    {c1C c2C c1E c2E : OpPhysicalComparison (Fin m) (Fin n)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2E : IsIndependentOperatorObjectV2 Lam O2_E)
    (hRef1 : IsOpFiniteRefinementV2 O1_C O1_E id) (hRef2 : IsOpFiniteRefinementV2 O2_C O2_E id)
    (h1C0 : c1C.affHom.base 0 = 0) (h1E0 : c1E.affHom.base 0 = 0) (h2E0 : c2E.affHom.base 0 = 0)
    (hc1C : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1C Cs_C (h1C0.symm ▸ Ct_C))
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) 1 (fun _ => 1) id id c1E.affHom 1)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) 1 (fun _ => 1) id id c2E.affHom 1)
    (h1S : c1E.spin = 1) (h2S : c2E.spin = 1)
    (h1k : c1E.kOp = c1C.kOp) (h1T : c1E.TOp = c1C.TOp) (h1F : c1E.FMod = c1C.FMod)
    (h2k : c2E.kOp = c2C.kOp) (h2T : c2E.TOp = c2C.TOp) (h2F : c2E.FMod = c2C.FMod)
    (hDtgt1 : ∀ a b q, q ∈ opCompDtgt O1_E O2_E c1E.affHom a b →
      q ∈ opCompDtgt O1_C O2_C c1C.affHom a b ∧ opCompPhaseMap O1_E c1E.affHom a b q = opCompPhaseMap O1_C c1C.affHom a b q)
    (hDtgt2 : ∀ a b q, q ∈ opCompDtgt O1_E O2_E c2E.affHom a b →
      q ∈ opCompDtgt O1_C O2_C c2C.affHom a b ∧ opCompPhaseMap O1_E c2E.affHom a b q = opCompPhaseMap O1_C c2C.affHom a b q)
    (hDov1 : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_E c1E.affHom a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C c1C.affHom a1 a2 b1 b2)
    (hDov2 : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_E c2E.affHom a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C c2C.affHom a1 a2 b1 b2)
    (hPair1 : ∀ a b Ws Wt, OpCompModPair O1_E O2_E c1E.affHom a b Ws Wt → OpCompModPair O1_C O2_C c1C.affHom a b Ws Wt)
    (hPair2 : ∀ a b Ws Wt, OpCompModPair O1_E O2_E c2E.affHom a b Ws Wt → OpCompModPair O1_C O2_C c2C.affHom a b Ws Wt)
    (hMaps1 : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY c1E.affHom.Vsrc c1E.affHom.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1C.affHom.Vsrc c1C.affHom.f p q)
    (hMaps2 : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY c2E.affHom.Vsrc c2E.affHom.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2C.affHom.Vsrc c2C.affHom.f p q)
    (hV1s : ∀ a, c1E.affHom.Vsrc a ⊆ c1C.affHom.Vsrc a) (hV1t : ∀ b, c1E.affHom.Vtgt b ⊆ c1C.affHom.Vtgt b)
    (hV2s : ∀ a, c2E.affHom.Vsrc a ⊆ c2C.affHom.Vsrc a) (hV2t : ∀ b, c2E.affHom.Vtgt b ⊆ c2C.affHom.Vtgt b)
    (hGermE : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_E) c1E.affHom c2E.affHom)
    (hIsoC : OpPhysicalHomEquivV2 O1_C O2_C c1C c2C) :
    OpPhysicalHomEquivV2 O1_E O2_E c1E c2E := by
  have hA1C := h2b1_at hO1C; have hA2C := h2b1_at hO2C
  have hAff1E := h2b1_phys_to_aff h1E0 h1Arr
  have hAff2E := h2b1_phys_to_aff h2E0 h2Arr
  rcases hIsoC with ⟨P, _, W_C, hWC_prop, hWC_cov, hWC_P, hWC_ov⟩
  let W_E : Fin m → Fin n → Set F1PhasePt := fun a b =>
    W_C a b ∩ h2b1_dgood O1_E O2_E c1E.affHom a b ∩ h2b1_dgood O1_E O2_E c2E.affHom a b
  have hWE_open : ∀ a b, IsOpen (W_E a b) := fun a b =>
    ((hWC_prop a b).1.inter (h2b1_dgood_props hO1E hO2E hAff1E a b).1).inter (h2b1_dgood_props hO1E hO2E hAff2E a b).1
  have hWE_conic : ∀ a b, f1IsConic (W_E a b) := fun a b q hq s hs =>
    ⟨⟨(hWC_prop a b).2.1 q hq.1.1 s hs, (h2b1_dgood_props hO1E hO2E hAff1E a b).2.1 q hq.1.2 s hs⟩,
      (h2b1_dgood_props hO1E hO2E hAff2E a b).2.1 q hq.2 s hs⟩
  refine ⟨P, ⟨hGermE, h1S.trans h2S.symm⟩, W_E,
    fun a b => ⟨hWE_open a b, hWE_conic a b, fun _ hq => ⟨hq.1.2.1, hq.2.1⟩,
      fun q hq => by rw [(hDtgt1 a b q hq.1.2.1).2, (hDtgt2 a b q hq.2.1).2]; exact (hWC_prop a b).2.2.2 q hq.1.1⟩,
    ?_, ?_, ?_⟩
  · intro a b ab1 ab2 z ab1' ab2' z' t' ht' p p' hp hp' hp1 hp2 hp'1 hp'2 hM1 hM2
    dsimp only [p, p'] at hp hp' hp1 hp2 hp'1 hp'2 hM1 hM2 ⊢
    rw [h1E0] at hp' hp'1 hp'2 hM1 hM2 ⊢
    have hQ1 := (h2b1_ref_Q hRef1).self_of_nhds ab1 ab2 z
    have hQ2 := (h2b1_ref_Q hRef2).self_of_nhds ab1' ab2' z'
    have hSym1 : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 ab1 ab2 z) (a, atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a) :=
      h2b1_same_symm hA1C (hQ1.2 a hp).1
    have hSym2 : AtlasSame O2_C.OY O2_C.phiY (O2_C.Q 0 ab1' ab2' z') (b, atlasCoord O2_E.phiY (O2_E.Q 0 ab1' ab2' z') b) :=
      h2b1_same_symm hA2C (hQ2.2 b hp').1
    have hC1 : AtlasSame O1_C.OY O1_C.phiY (O1_E.Q 0 ab1 ab2 z) (a, atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a) :=
      ⟨(hRef1.2.1 _ a).1 hp, (h2b1_ref_phiY_id hRef1 _ a _ hp).1.symm⟩
    have hC2 : AtlasSame O2_C.OY O2_C.phiY (O2_E.Q 0 ab1' ab2' z') (b, atlasCoord O2_E.phiY (O2_E.Q 0 ab1' ab2' z') b) :=
      ⟨(hRef2.2.1 _ b).1 hp', (h2b1_ref_phiY_id hRef2 _ b _ hp').1.symm⟩
    have hS1 : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 ab1 ab2 z) (O1_E.Q 0 ab1 ab2 z) :=
      h2b1_same_trans hA1C hSym1 (h2b1_same_symm hA1C hC1)
    have hS2 : AtlasSame O2_C.OY O2_C.phiY (O2_E.Q 0 ab1' ab2' z') (O2_C.Q (c1C.affHom.base 0) ab1' ab2' z') := by
      rw [h1C0]; exact h2b1_same_trans hA2C hC2 (h2b1_same_symm hA2C hSym2)
    have hMC1 : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1C.affHom.Vsrc c1C.affHom.f
        (O1_C.Q 0 ab1 ab2 z) (O2_C.Q (c1C.affHom.base 0) ab1' ab2' z') :=
      let ⟨p0, hp0S, hp0V, hp0F⟩ := hMaps1 _ _ hM1; ⟨p0, h2b1_same_trans hA1C hS1 hp0S, hp0V, h2b1_same_trans hA2C hp0F hS2⟩
    have hMC2 : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2C.affHom.Vsrc c2C.affHom.f
        (O1_C.Q 0 ab1 ab2 z) (O2_C.Q (c1C.affHom.base 0) ab1' ab2' z') :=
      let ⟨p0, hp0S, hp0V, hp0F⟩ := hMaps2 _ _ hM2; ⟨p0, h2b1_same_trans hA1C hS1 hp0S, hp0V, h2b1_same_trans hA2C hp0F hS2⟩
    have hSym1Eq : atlasCoord O1_C.phiY (O1_C.Q 0 ab1 ab2 z) a = atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a := hSym1.2
    have hSym2Eq : atlasCoord O2_C.phiY (O2_C.Q 0 ab1' ab2' z') b = atlasCoord O2_E.phiY (O2_E.Q 0 ab1' ab2' z') b := hSym2.2
    have hInWC := hWC_cov a b ab1 ab2 z ab1' ab2' z' t' ht' hSym1.1 (by rw [h1C0]; exact hSym2.1)
      (by rw [hSym1Eq]; exact hV1s a hp1) (by rw [hSym1Eq]; exact hV2s a hp2)
      (by rw [h1C0, hSym2Eq]; exact hV1t b hp'1) (by rw [h1C0, hSym2Eq]; exact hV2t b hp'2) hMC1 hMC2
    rw [h1C0, hSym2Eq] at hInWC
    exact ⟨⟨hInWC, (h2b1_mk_dgood hO1E hO2E hAff1E ht' hp hp' hp1 hp'1 hM1).1⟩,
      (h2b1_mk_dgood hO1E hO2E hAff2E ht' hp hp' hp2 hp'2 hM2).1⟩
  · intro a b
    have hP := hWC_P a b
    have hSub : W_E a b ⊆ W_C a b := fun _ hq => hq.1.1
    have hPAnE := h2b1_sym_mono hP.1 (hWE_open a b) (hWE_conic a b) hSub
    refine ⟨hPAnE, ⟨fun d hd q hq => hP.2.1.1 d hd q (hSub hq), fun q hq => hP.2.1.2 q (hSub hq)⟩,
      fun d q hq => hP.2.2.1 d q (hSub hq), fun d q hq => hP.2.2.2.1 d q (hSub hq),
      fun Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub hM1 hM2 m A hA => by
        rw [h1k, h2k]
        exact hP.2.2.2.2.1 Vs Vt hVsO hVsC (hVsSub.trans (hRef1.1 a).2.2) hVtO hVtC (hVtSub.trans hSub)
          (fun q hq => by rw [← (hDtgt1 a b q (hVtSub hq).1.2.1).2]; exact hM1 hq)
          (fun q hq => by rw [← (hDtgt2 a b q (hVtSub hq).2.1).2]; exact hM2 hq) m A hA,
      fun Ws Wt hP1 hP2 hSubMod d v hv => ?_⟩
    rw [h1F, h2F]
    have hLiftE : OpModDomLiftsInto O2_E 0 b (W_E a b) Wt :=
      ⟨hWE_open a b, hWE_conic a b, fun _ hq => hq.1.2.1.1,
       hP1.2.2.2.1, hP1.2.2.2.2.1, fun pt hpt => by have := (hP1.2.2.2.2.2.1 hpt).1.1; rwa [h1E0] at this,
       fun pt hpt => by have hM := hSubMod hpt; have hI := hM.1.1.1.2.1; rw [h1E0] at hI hM; exact ⟨hI, hM.2⟩⟩
    have hAnF := ((hc1C.2.2.2.2.2.2.2.1 a b).1 Ws Wt (hPair1 a b Ws Wt hP1)).2.2.2 d v hv
    have hEq2 : opModEqOn Wt (O2_E.modAct (c1E.affHom.base 0) b (P a b) (c1C.FMod a b v))
        (O2_C.modAct (c1C.affHom.base 0) b (P a b) (c1C.FMod a b v)) := by
      rw [h1E0, h1C0]
      exact ((h2b1_ref_mod hRef2).self_of_nhds).2.1 b (W_E a b) Wt 0 d (P a b) (c1C.FMod a b v) hLiftE hPAnE hAnF
    have hMain := hP.2.2.2.2.2 Ws Wt (hPair1 a b Ws Wt hP1) (hPair2 a b Ws Wt hP2) (fun pt' hpt' => by
      have hM := hSubMod hpt'
      have hMP2 : O2_E.modPatch b = O2_C.modPatch b := (hRef2.1 b).1
      have hInE0 : AtlasInChart O2_E.OY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b := by
        have := hM.1.1.1.2.1; rwa [h1E0] at this
      have hSym : AtlasSame O2_C.OY O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1)
          (b, atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b) :=
        h2b1_same_symm hA2C (((h2b1_ref_Q hRef2).self_of_nhds (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1).2 b hInE0).1
      have hSymEq : atlasCoord O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b =
          atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b := hSym.2
      refine ⟨⟨(hPair1 a b Ws Wt hP1).2.2.2.2.2.1 hpt', (hPair2 a b Ws Wt hP2).2.2.2.2.2.1 hpt'⟩, ?_⟩
      rw [h1C0, ← hMP2, hSymEq]; exact hSub (by rw [h1E0] at hM; exact hM.2)) d v hv
    exact fun r pt hpt => (hMain r pt hpt).trans (hEq2 r pt hpt).symm
  · intro a1 a2 b1 b2
    let Vt := O2_E.OOp b1 b2 ∩ f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) ⁻¹' W_E a2 b2
    have hVtO : IsOpen Vt := (h2b1_symp_contOn hO2E b1 b2).isOpen_inter_preimage (hO2E.1.2.1 b1 b2).1 (hWE_open a2 b2)
    have hVtC : f1IsConic Vt := fun q hq s hs => by
      have hP2cS := h2b1_p2c_scale q hs
      have hS : f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) (q.1, s • q.2) =
          ((f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q).1,
            s • (f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q).2) := by
        ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
      exact ⟨(hO2E.1.2.1 b1 b2).2.1 q hq.1 s hs,
        by show f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) (q.1, s • q.2) ∈ W_E a2 b2
           rw [hS]; exact hWE_conic a2 b2 _ hq.2 s hs⟩
    have hPhiEq : f1ZEqOn Vt (O2_E.phiOp b1 b2 (P a2 b2)) (O2_C.phiOp b1 b2 (P a2 b2)) :=
      h2b1_ref_phiOp hRef2 b1 b2 (W_E a2 b2) Vt 0 (P a2 b2) (hWE_open a2 b2) (hWE_conic a2 b2)
        (fun _ hq => hq.1.2.1.1) hVtO hVtC Set.inter_subset_left (fun _ hq => hq.2)
        (h2b1_sym_mono (hWC_P a2 b2).1 (hWE_open a2 b2) (hWE_conic a2 b2) (fun _ hq => hq.1.1))
    have hProdEq := h2b1_f1_prod_cong hf1 Vt hVtO 0 0 (c2C.TOp a1 a2 b1 b2) (c2C.TOp a1 a2 b1 b2)
      (O2_E.phiOp b1 b2 (P a2 b2)) (O2_C.phiOp b1 b2 (P a2 b2)) (fun _ _ _ => rfl) hPhiEq
    dsimp only; intro d q hq
    have hS : f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q =
        f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q := by
      have hR := h2b1_ref_phiY_id hRef2 b1 b2 _ ((hO2E.2.2.2.2.2.1 b1 b2).1 hq.1.1.1)
      simp only [f1ContactSymplect, hR.1, hR.2]
    rw [h1T, h2T]
    exact (hProdEq d q ⟨hq.1.1.1, hq.2.2⟩).trans
      (hWC_ov a1 a2 b1 b2 d q ⟨⟨hDov1 a1 a2 b1 b2 q hq.1.1, hDov2 a1 a2 b1 b2 q hq.1.2⟩,
        hq.2.1.1.1, hS.symm ▸ hq.2.2.1.1⟩)

private lemma h2b1_shadow_of_iso (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {cA cB : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rtA rtB : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rtA)
    (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cB.affHom.base 0) rtB)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hA0 : cA.affHom.base 0 = 0) (hB0 : cB.affHom.base 0 = 0)
    (hSA : cA.spin = 1) (hSB : cB.spin = 1)
    (hcA : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id cA Cs CtA)
    (hcB : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id cB Cs CtB)
    (hIso : OpPhysicalHomEquivV2 O1 O2 cA cB) :
    j6eUniqueCompIsoWithShadow O1 O2 cA cB := by
  rcases hIso with ⟨P, hP⟩
  have hUniq : j6eUniqueCompIso O1 O2 cA cB :=
    ⟨⟨P, hP⟩, fun P1 P2 h1 h2 =>
      let ⟨W_eq, hW1, hW2⟩ := hFaith.2.1 Cs CtA hO1 hO2 hcA h1 h2
      ⟨W_eq, ⟨fun i j => ⟨(hW1 i j).1, (hW1 i j).2.1, (hW1 i j).2.2.1⟩, hW2⟩, fun i j => (hW1 i j).2.2.2⟩⟩
  have hAffA := h2b1_phys_to_aff hA0 (hSA ▸ hcA.1)
  have hAffB := h2b1_phys_to_aff hB0 (hSB ▸ hcB.1)
  have hOv : ∀ i1 i2 j1 j2, ∃ W_ov : Set F1PhasePt,
      j6eSkyCoversOv O1 O2 cA cB i1 i2 j1 j2 W_ov ∧
      J6NormalizedRepComparison W_ov (O2.phiOp j1 j2) (cB.TOp i1 i2 j1 j2) (cA.TOp i1 i2 j1 j2) (P i1 j1) (P i2 j2) := by
    intro i1 i2 j1 j2
    rcases hP with ⟨_, W_op, hW_prop, hW_cov, hW_P, hW_ov⟩
    have hDA := h2b1_dgood_props hO1 hO2 hAffA i1 j1
    have hDB := h2b1_dgood_props hO1 hO2 hAffB i1 j1
    let W_ov : Set F1PhasePt :=
      (W_op i1 j1 ∩ h2b1_dgood O1 O2 cA.affHom i1 j1 ∩ h2b1_dgood O1 O2 cB.affHom i1 j1) ∩
        O2.OOp j1 j2 ∩
        f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) ⁻¹' W_op i2 j2 ∩
        opCompPhaseMap O1 cA.affHom i1 j1 ⁻¹' O1.OOp i1 i2
    have hO1' := (((hW_prop i1 j1).1.inter hDA.1).inter hDB.1).inter (hO2.1.2.1 j1 j2).1
    have hO2' := ((h2b1_symp_contOn hO2 j1 j2).mono Set.inter_subset_right).isOpen_inter_preimage hO1' (hW_prop i2 j2).1
    have hO3' := (hDA.2.2.mono
      (Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right)))).isOpen_inter_preimage
      hO2' (hO1.1.2.1 i1 i2).1
    have hConic : f1IsConic W_ov := fun q hq s hs => by
      have hP2cS := h2b1_p2c_scale q hs
      have hS1 : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, s • q.2) =
          ((f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).1,
            s • (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2) := by
        ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
      have hS2 : opCompPhaseMap O1 cA.affHom i1 j1 (q.1, s • q.2) =
          ((opCompPhaseMap O1 cA.affHom i1 j1 q).1, s • (opCompPhaseMap O1 cA.affHom i1 j1 q).2) := by
        ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
      exact ⟨⟨⟨⟨⟨(hW_prop i1 j1).2.1 q hq.1.1.1.1.1 s hs, hDA.2.1 q hq.1.1.1.1.2 s hs⟩,
        hDB.2.1 q hq.1.1.1.2 s hs⟩, (hO2.1.2.1 j1 j2).2.1 q hq.1.1.2 s hs⟩,
        by show f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, s • q.2) ∈ W_op i2 j2
           rw [hS1]; exact (hW_prop i2 j2).2.1 _ hq.1.2 s hs⟩,
        by show opCompPhaseMap O1 cA.affHom i1 j1 (q.1, s • q.2) ∈ O1.OOp i1 i2
           rw [hS2]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.2 s hs⟩
    have hSubDov : W_ov ⊆ opCompDov O1 O2 cA.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 cB.affHom i1 i2 j1 j2 := by
      intro q hq
      have hY := (hO2.2.2.2.2.2.1 j1 j2).1 hq.1.1.2
      have hP2cSymp : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          O2.phiY j1 j2 (f1PhaseToContact q) :=
        h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h2b1_cY_ne_zero hO2 j1 j2 _ hY))
          ((h2b1_conic_sector hO2 j1).1 ((hO2.1.2.1 j1 j2).2.2 hq.1.1.2)))
      have h1 := (hW_prop i1 j1).2.2.1 hq.1.1.1.1.1
      have h2 := (hW_prop i2 j2).2.2.1 hq.1.2
      have hPh := (hW_prop i1 j1).2.2.2 q hq.1.1.1.1.1
      exact ⟨⟨hq.1.1.2, h1.1.2.1, by rw [← hP2cSymp]; exact h2.1.2.1,
          h1.1.2.2.1, by rw [← hP2cSymp]; exact h2.1.2.2.1, hq.2, h2.1.2.2.2⟩,
        ⟨hq.1.1.2, h1.2.2.1, by rw [← hP2cSymp]; exact h2.2.2.1,
          h1.2.2.2.1, by rw [← hP2cSymp]; exact h2.2.2.2.1, hPh ▸ hq.2, h2.2.2.2.2⟩⟩
    have hSubW : W_ov ⊆ W_op i1 j1 := fun _ hq => hq.1.1.1.1.1
    refine ⟨W_ov, ⟨hO3', hConic, hSubDov, ?_⟩,
      ⟨h2b1_sym_mono (hW_P i1 j1).1 hO3' hConic hSubW,
       ⟨fun d hd q hq => (hW_P i1 j1).2.1.1 d hd q (hSubW hq), fun q hq => (hW_P i1 j1).2.1.2 q (hSubW hq)⟩,
       fun d q hq => (hW_P i1 j1).2.2.1 d q (hSubW hq),
       fun d q hq => (hW_P i1 j1).2.2.2.1 d q (hSubW hq)⟩,
      fun d q hq => hW_ov i1 i2 j1 j2 d q ⟨hSubDov hq, hq.1.1.1.1.1, hq.1.2⟩⟩
    intro ab1 ab2 z ab1' ab2' z' t' ht' p p' hp1 hp2 hp'1 hp'2 hMA hMB
    dsimp only [p, p'] at hp1 hp2 hp'1 hp'2 hMA hMB ⊢
    have hA1 := h2b1_at hO1; have hA2 := h2b1_at hO2
    have hSky1 := (h2b1_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b1_sky0 hO1).choose_spec.1)
    have hSky2 := (h2b1_sky0 hO2).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b1_sky0 hO2).choose_spec.1)
    have hp1A := hcA.2.2.1 ab1 ab2 z i1 hp1; have hp1B := hcB.2.2.1 ab1 ab2 z i1 hp1
    have hp2A := hcA.2.2.1 ab1 ab2 z i2 hp2; have hp2B := hcB.2.2.1 ab1 ab2 z i2 hp2
    have hp'1A := (hcA.2.2.2.1 ab1' ab2' z' j1 hp'1).1
    have hp'1B : atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1 ∈ cB.affHom.Vtgt j1 := by
      have h0 := (hcB.2.2.2.1 ab1' ab2' z' j1 (by rw [hB0]; rwa [hA0] at hp'1)).1
      rw [hA0]; rwa [hB0] at h0
    have hp'2A := (hcA.2.2.2.1 ab1' ab2' z' j2 hp'2).1
    have hp'2B : atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j2 ∈ cB.affHom.Vtgt j2 := by
      have h0 := (hcB.2.2.2.1 ab1' ab2' z' j2 (by rw [hB0]; rwa [hA0] at hp'2)).1
      rw [hA0]; rwa [hB0] at h0
    have hInW1 := hW_cov i1 j1 ab1 ab2 z ab1' ab2' z' t' ht' hp1 hp'1 hp1A hp1B hp'1A hp'1B hMA hMB
    have hSame2 := h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_in_coord hp'1)) (h2b1_in_coord hp'2)
    have hc2Nz : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) ≠ 0 :=
      h2b1_cY_ne_zero hO2 j1 j2 _ hSame2.1
    have ht2' : (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1))⁻¹ * t' ≠ 0 :=
      mul_ne_zero (inv_ne_zero hc2Nz) ht'
    have hSympEq : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) t') =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j2)
          ((O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1))⁻¹ * t') := by
      unfold f1ContactSymplect; rw [h2b1_p2c_c2p _ ht', hSame2.2]; rfl
    have hInW2 : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) t') ∈ W_op i2 j2 := by
      rw [hSympEq]; exact hW_cov i2 j2 ab1 ab2 z ab1' ab2' z' _ ht2' hp2 hp'2 hp2A hp2B hp'2A hp'2B hMA hMB
    rw [hA0] at hp'1 hp'2 hp'1A hp'1B hMA hMB hInW1 hInW2 ⊢
    have hD1A := h2b1_mk_dgood hO1 hO2 hAffA ht' hp1 hp'1 hp1A hp'1A hMA
    have hD1B := h2b1_mk_dgood hO1 hO2 hAffB ht' hp1 hp'1 hp1B hp'1B hMB
    have hInF : AtlasInChart O2.OY (cA.affHom.f (i1, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1)) j1 := by
      rcases hMA with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h2b1_same_trans hA2 (hAffA.2.2.2.2.2.1.1 _ p0 hp1A hp0V
        (h2b1_same_trans hA1 (h2b1_same_symm hA1 (h2b1_in_coord hp1)) hp0S))
        (h2b1_same_trans hA2 hp0F (h2b1_in_coord hp'1))).1
    have hUnz := (hAffA.2.2.2.2.2.2.2.2.2.2.1 i1 _ j1 hp1A hInF).1
    have hInO1 : opCompPhaseMap O1 cA.affHom i1 j1 (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j1) t') ∈ O1.OOp i1 i2 := by
      have hPhEq : opCompPhaseMap O1 cA.affHom i1 j1 (f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 ab1' ab2' z') j1) t') =
          f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1)
            (cA.affHom.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) * t') := by
        unfold opCompPhaseMap; dsimp only; rw [h2b1_p2c_c2p _ ht', hD1A.2]; rfl
      rw [hPhEq]; exact (hSky1.2.1 ab1 ab2 z _ (mul_ne_zero hUnz ht')).2.1 i1 i2 hp1 hp2
    exact ⟨⟨⟨⟨⟨hInW1, hD1A.1⟩, hD1B.1⟩, (hSky2.2.1 ab1' ab2' z' t' ht').2.1 j1 j2 hp'1 hp'2⟩, hInW2⟩, hInO1⟩
  exact ⟨P, hP, hUniq, h2b1_relLT_one cA cB hSA hSB, hOv, fun i1 i2 j1 j2 l_i U_ij V_ij hEq => by
    rcases hOv i1 i2 j1 j2 with ⟨W_ov, hCov, hN⟩; exact ⟨W_ov, hCov, hEq ▸ hN⟩⟩

/-! ### Section 6: Main Theorem -/

theorem S_j_6e_h2b1_id_restr_and_shadow_v1_v1
    (hf1 : T_f_1_local_model_v1)
    (h57aff : T_5_7_affine_recognition_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hRefDesc : T_h_4c2c_refinement_op_module_descent_v1) :
    T_j_6e_h2b1_id_restr_and_shadow_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Lam ι κ O1 O2 hO1 hO2 h1 h2; exact h2b1_germ_eq_tgt_nbhd h57aff hO1 hO2
  · intro Lam ι κ α β _ _ O1 O2 cA cB rs rt Cs Ct; exact h2b1_iso_same_kTF hf1 h57aff Cs Ct
  · intro Lam m n kS kT kSE kTE O1_C O1_E O2_C O2_E rS rT Cs_C Ct_C Cs_E Ct_E cC hE cRef
    exact h2b1_rooted_of_id_restr_and_iso hGluing hFaith hRefDesc Cs_E Ct_E
  · intro Lam m n kS kT O1_C O1_E O2_C O2_E rS rT Cs_C Ct_C c1C c2C c1E c2E
    exact h2b1_restrict_iso_id hf1
  · intro Lam ι κ α β _ _ O1 O2 cA cB rs rtA rtB Cs CtA CtB
    exact h2b1_shadow_of_iso hFaith Cs CtA CtB

end ProjectiveTwistorEinsteinGerms.Cards

end
