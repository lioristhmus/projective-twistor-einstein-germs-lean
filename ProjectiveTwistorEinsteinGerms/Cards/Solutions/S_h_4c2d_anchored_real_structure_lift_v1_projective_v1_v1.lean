module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_anchored_real_structure_lift_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_atlas_and_flat_real_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Minimal Primitives, Accessors, and Conjugation Helpers -/

section Primitives

private abbrev h4an_57_toRay (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.1
private abbrev h4an_57_equivFix (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.2.1
private abbrev h4an_57_conjTupleInvol (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.1
private abbrev h4an_57_conjObj (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.1
private abbrev h4an_57_conjComp (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.1

private lemma h4an_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := funext fun k => star_star (v k)
private lemma h4an_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := funext fun k => by simp [LorentzWavePair.sigma]
private lemma h4an_sigma_invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := funext fun k => by simp [LorentzWavePair.sigma]
private lemma h4an_base_conjId {α₁ α₂ : Type} (h : CalibratedAffineHom α₁ α₂) (hb : h.base = id) : (conjCalibratedAffineHom h).base = id :=
  funext fun x => by simp [conjCalibratedAffineHom, conjBaseMap, hb, h4an_sigma_invol]
private lemma h4an_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) := continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
private abbrev h4an_castAtlasBase {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x1 x2 : MPt} {r : MPt → ι → H3ModQ → Prop}
    (hx : x1 = x2) (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x1) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x2) r :=
  Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) C hx
private def h4an_castAtlasKeep {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x0 : MPt} {r1 r2 : MPt → ι → H3ModQ → Prop}
    (hr : ∀ s i q, r2 s i q → r1 s i q) (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r1) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r2 :=
  { C with cover := fun s i q hq => C.cover s i q (hr s i q hq) }
private def h4an_rescale_rootAtlas_flat {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r) (lam : ℂ) (hlam : lam ≠ 0) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r :=
  { C with
    flat := fun s I z => lam * C.flat s I z
    flat_iso := fun s hs =>
      let hI := C.flat_iso s hs
      ⟨fun I x hx => let ⟨r, hr, hLoc⟩ := hI.1 I x hx; ⟨r, hr, fun y hy hd => congrArg (lam * ·) (hLoc y hy hd)⟩,
       fun I x hx => mul_ne_zero hlam (hI.2.1 I x hx),
       fun I J x hx => by simpa [mul_assoc, mul_left_comm] using congrArg (lam * ·) (hI.2.2 I J x hx)⟩ }
private lemma h4an_eqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma h4an_eqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hs : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hs hq)
private lemma h4an_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec} (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d p hp => (h1 d p hp).trans (h2 d p hp)
private lemma h4an_zAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym} (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U)
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩, fun K hKc hK => hP.2.2.2.2 K hKc (hK.trans hSub)⟩
private lemma h4an_firstUnit_mono {U V : Set F1PhasePt} {P : F1ZSym} (hSub : V ⊆ U) (hU : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hU.1 d hd q (hSub hq), fun q hq => hU.2 q (hSub hq)⟩
private lemma h4an_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4an_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
private lemma h4an_locData0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    h4HasLocalSkyModuleDataV1 O 0 := by
  have hSkyInc := (h4an_calObj hO).1; obtain ⟨W1, hW1n, hW1hol⟩ := hSkyInc.2.2.1
  obtain ⟨W1', hW1'sub, hW1'o, h0W1'⟩ := mem_nhds_iff.mp (Filter.inter_mem hW1n hSkyInc.2.2.2)
  obtain ⟨W2, hW2n, hW2o, hW2ph⟩ := hO.2.2.2.2.2.2.2.2.1; obtain ⟨W3, hW3n, hW3o, hW3mod, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨W1' ∩ W2 ∩ W3, Filter.inter_mem (Filter.inter_mem (hW1'o.mem_nhds h0W1') hW2n) hW3n, (hW1'o.inter hW2o).inter hW3o,
    fun ab1 ab2 y hy => hW1hol ab1 ab2 y ⟨(hW1'sub hy.1.1.1).1, hy.2⟩, fun x hx => ⟨(hW1'sub hx.1.1).2, hW2ph x hx.1.2, hW3mod x hx.2⟩⟩
private lemma h4an_phaseToContact_conj (q : F1PhasePt) : f1PhaseToContact (g5ConjPhasePt q) = conjVec (f1PhaseToContact q) :=
  funext fun a => by fin_cases a <;> simp [f1PhaseToContact, g5ConjPhasePt, conjVec, star_div₀]
private lemma h4an_contactToPhase_smul (y : P9Pt) (t c : ℂ) : ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) :=
  Prod.ext rfl (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, mul_assoc])
private lemma h4an_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q :=
  funext fun a => by fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma h4an_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y :=
  funext fun a => by fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma h4an_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) : f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun a => by fin_cases a <;> rfl) (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h4an_cont_phaseToContact : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun a => by
    fin_cases a
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h4an_cont_contactToPhase : Continuous (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) :=
  (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop)).prodMk
    (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop))
private lemma h4an_phaseHom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (a : ι) (b : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h a b (q.1, c • q.2) = ((opCompPhaseMap O1 h a b q).1, c • (opCompPhaseMap O1 h a b q).2) := by
  simp only [opCompPhaseMap, h4an_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm, ← h4an_contactToPhase_smul]
private lemma h4an_dtgt_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (a : ι) (b : κ) : f1IsConic (opCompDtgt O1 O2 h a b) := fun q hq c hc =>
  ⟨(hO2.1.1 b).2 q hq.1 c hc, by rw [h4an_phaseToContact_smul q hc]; exact hq.2.1,
   by rw [h4an_phaseToContact_smul q hc]; exact hq.2.2.1, by rw [h4an_phaseHom O1 h a b q hc]; exact (hO1.1.1 a).2 _ hq.2.2.2 c hc⟩
private lemma h4an_compAff_f {ι₁ ι₂ ι₃ : Type} {C2 : CalibratedAffineTuple ι₂} {h12 : CalibratedAffineHom ι₁ ι₂}
    {h23 : CalibratedAffineHom ι₂ ι₃} {p : ι₁ × P9Pt}
    (h : ∃ j : ι₂, AtlasInChart C2.O (h12.f p) j ∧ atlasCoord C2.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).f p = h23.f (h.choose, atlasCoord C2.phi (h12.f p) h.choose) := by dsimp only [h4CompAffHom]; split_ifs; rfl
private lemma h4an_compAff_unit {ι₁ ι₂ ι₃ : Type} {C2 : CalibratedAffineTuple ι₂} {h12 : CalibratedAffineHom ι₁ ι₂}
    {h23 : CalibratedAffineHom ι₂ ι₃} {i : ι₁} {k : ι₃} {y : P9Pt}
    (h : ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).unit i k y = h23.unit h.choose k (atlasCoord C2.phi (h12.f (i, y)) h.choose) * h12.unit i h.choose y := by
  dsimp only [h4CompAffHom]; split_ifs; rfl
private lemma h4an_conj_atlasSame_Q {ι : Type} {O : IndependentOperatorTuple ι} {a b : Bool} {z : ℂ × ℂ} {i : ι} {w : P9Pt} :
    AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY ((conjOpTuple O).Q 0 a b z) (i, w) ↔
    AtlasSame O.OY O.phiY (O.Q 0 b a (conjAngular z)) (i, conjVec w) :=
  ⟨fun h => ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4an_sigma_zero, conjAtlasPt, h4an_conjVec_invol, conjAngular] using h.1,
     by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4an_sigma_zero, conjAtlasPt, h4an_conjVec_invol, conjAngular] using congrArg conjVec h.2⟩,
   fun h => ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4an_sigma_zero, conjAtlasPt, h4an_conjVec_invol, conjAngular] using h.1,
     by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4an_sigma_zero, conjAtlasPt, h4an_conjVec_invol, conjAngular] using congrArg conjVec h.2⟩⟩
private lemma h4an_conj_atlasSame_J {ι : Type} {O : IndependentOperatorTuple ι} {J : CalibratedAffineHom ι ι} {i j : ι} {y z : P9Pt} :
    AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY (J.f (i, y)) (j, z) ↔
    AtlasSame O.OY O.phiY ((conjCalibratedAffineHom J).f (i, conjVec y)) (j, conjVec z) :=
  ⟨fun h => ⟨by simpa [conjCalibratedAffineHom, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4an_conjVec_invol] using h.1,
     by simpa [conjCalibratedAffineHom, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4an_conjVec_invol] using congrArg conjVec h.2⟩,
   fun h => ⟨by simpa [conjCalibratedAffineHom, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4an_conjVec_invol] using h.1,
     by simpa [conjCalibratedAffineHom, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4an_conjVec_invol] using congrArg conjVec h.2⟩⟩
private lemma h4an_p1p1Same_coord {a b : Bool} {z : ℂ × ℂ} {τ : P1P1Chart} (h1 : a ≠ τ.1 → z.1 ≠ 0) (h2 : b ≠ τ.2 → z.2 ≠ 0) :
    P1P1Same a b z τ.1 τ.2 (p1p1Coord (a, b) τ z) :=
  ⟨if h : a = τ.1 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
   if h : b = τ.2 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩
private lemma h4an_cont_p1Factor {c t : Bool} {u : ℂ} (hu : c ≠ t → u ≠ 0) : ContinuousAt (p1FactorCoord c t) u := by
  by_cases h : c = t
  · exact continuousAt_id.congr (Filter.Eventually.of_forall fun v => by simp [p1FactorCoord, h])
  · exact (continuousAt_inv₀ (hu h)).congr (Filter.Eventually.of_forall fun v => by simp [p1FactorCoord, h])
private lemma h4an_nhds_p1Factor_ne {c t : Bool} {u : ℂ} (hu : c ≠ t → u ≠ 0) : {v : ℂ | c ≠ t → v ≠ 0} ∈ 𝓝 u := by
  by_cases h : c = t
  · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
  · exact Filter.mem_of_superset (isOpen_ne.mem_nhds (hu h)) fun _ hv _ => hv
private lemma h4an_conj_contactToPhase (y : P9Pt) (t : ℂ) : g5ConjPhasePt (f1ContactToPhase y t) = f1ContactToPhase (conjVec y) (star t) :=
  Prod.ext (funext fun a => by fin_cases a <;> simp [g5ConjPhasePt, f1ContactToPhase, conjVec])
    (funext fun a => by fin_cases a <;> simp [g5ConjPhasePt, f1ContactToPhase, conjVec])
private lemma h4an_conjPhase_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (funext fun k => by simp [g5ConjPhasePt, conjVec]) (funext fun k => by simp [g5ConjPhasePt, conjVec])
private lemma h4an_skyUOp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {ab1 ab2 : Bool} {z : ℂ × ℂ} {i : ι} {t : ℂ} (ht : t ≠ 0) (hIn : AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i) :
    f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.UOp i :=
  (hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.1.choose_spec.1) ab1 ab2 z t ht).1 i hIn
private lemma h4an_coneFrame_ne {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) : O.coneFrame 0 ≠ 0 :=
  let ⟨_, hW, _, _, _, _, _, _, _, _, _, _, _, _, _, hNe, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1; hNe 0 (mem_of_mem_nhds hW)
private lemma h4an_uOp_p0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) {i : ι} {q : F1PhasePt} (hq : q ∈ O.UOp i) : q.2 0 ≠ 0 :=
  (hO.2.2.2.2.1 i).1 hq
private lemma h4an_oOp_proj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {q : F1PhasePt} (hq : q ∈ O.OOp i j) : f1PhaseToContact q ∈ O.OY i j :=
  (hO.2.2.2.2.2.1 i j).1 hq
private lemma h4an_comp_vsrc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := hc.2.2.2.1
private lemma h4an_comp_vtgt {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q 0 ab1 ab2 z} := hc.2.2.2.2.1
private lemma h4an_comp_map {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f := hc.2.2.2.2.2.1
private lemma h4an_comp_inv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) : IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv := hc.2.2.2.2.2.2.1
private lemma h4an_comp_fwd {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) :
    ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q → AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p := hc.2.2.2.2.2.2.2.1
private lemma h4an_comp_bwd {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) :
    ∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p → AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q := hc.2.2.2.2.2.2.2.2.1
private lemma h4an_comp_unitHolo {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) :
    ∀ (i : ι) (j : κ), DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
      DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} := hc.2.2.2.2.2.2.2.2.2.1
private lemma h4an_comp_coc {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) :
    ∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ), y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 → AtlasSame C1.O C1.phi (i, y) (i2, y2) →
      AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
      let y' := atlasCoord C2.phi (h.f (i, y)) j
      h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
      (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 = (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y' := hc.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4an_comp_sky {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hc : IsCalibratedAffineComparison C1 C2 h) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q x ab1 ab2 z) (C2.Q (h.base x) a' b' z') ∧
      ∀ (i : ι) (j : κ), AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
        let y := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i
        y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (C2.Q (h.base x) a' b' z') j →
        C2.tau (h.base x) a' b' z' j = (h.unit i j y)⁻¹ * C1.tau x ab1 ab2 z i + h.shift i j y := hc.2.2.2.2.2.2.2.2.2.2.2.2

end Primitives

/-! ### 2. Atlas Helpers, Rigidity, and Refinement Transitivity -/

section AtlasAndRigidity

private lemma h4an_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h4an_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h4an_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r :=
  let h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma h4an_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) : AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩
private lemma h4an_atlasCoord_mem_U {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) : atlasCoord phiA p i ∈ U i :=
  (hA.2.1 i p.1).2 (hA.2.2.2.2.1 p.1 i h)
private lemma h4an_cY_ne_zero {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι} (hC : IsCalibratedAffineObject Lam C)
    {i j : ι} {y : P9Pt} (hy : y ∈ C.O i j) : C.c i j y ≠ 0 := fun h0 => by
  have h1 := hC.1.2.1.1.2.2 i j i y hy (hC.1.1.2.2.2.2.1 i j hy); rw [h0, mul_zero, hC.1.2.1.1.2.1 i y ((hC.1.1.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm
private lemma h4an_atlasNbhd_inter {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {S : Set (ι × (Fin n → ℂ))} {V1 V2 : ι → Set (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) (h1 : IsAtlasNbhd U O phiA V1 S) (h2 : IsAtlasNbhd U O phiA V2 S) :
    IsAtlasNbhd U O phiA (fun i => {y ∈ V1 i | AtlasIn O phiA V2 (i, y)}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, ⟨⟨j, w⟩, hSame, hw2⟩⟩ => ?_, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  · have hCont := (hA.2.2.2.1 i j y hSame.1).continuousWithinAt.continuousAt ((hA.2.1 i j).1.mem_nhds hSame.1)
    filter_upwards [(h1.1 i).1.mem_nhds hy1, (hA.2.1 i j).1.mem_nhds hSame.1, hCont.eventually ((h2.1 j).1.mem_nhds (hSame.2.symm ▸ hw2))] with z hz1 hzO hzw
    exact ⟨hz1, ⟨(j, phiA i j z), ⟨hzO, rfl⟩, hzw⟩⟩
  · obtain ⟨q1, hq1, hq1V⟩ := h1.2 p hp; obtain ⟨q2, hq2, hq2V⟩ := h2.2 p hp
    exact ⟨q1, hq1, hq1V, ⟨q2, h4an_atlasSame_trans hA (h4an_atlasSame_symm hA hq1) hq2, hq2V⟩⟩

private lemma h4an_id_comp {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) : IsCalibratedAffineComparison C C (idCalibratedAffineHom C) := by
  have hA := hC.1.1; have hCon := hC.1.2.1; have hTor := hC.2.2.2.1; have hLift := hC.2.2.2.2.1
  obtain ⟨W1, hW1n, hW1hol⟩ := hC.1.2.2.1
  have hNbhd : IsAtlasNbhd C.U C.O C.phi C.U {p | ∃ ab1 ab2 z, p = C.Q 0 ab1 ab2 z} :=
    ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, fun p ⟨ab1, ab2, z, hp⟩ => by
      subst hp; obtain ⟨j, hj⟩ := hW1hol ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW1n, trivial⟩
      exact ⟨(j, atlasCoord C.phi (C.Q 0 ab1 ab2 z) j), ⟨hj.1.self_of_nhds, rfl⟩, h4an_atlasCoord_mem_U hA hj.1.self_of_nhds⟩⟩
  have hMap : IsAtlasMapOn C.O C.phi C.O C.phi C.U id :=
    ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun y hy => by change y ∈ C.O p.1 p.1; rwa [(hA.2.2.1 p.1).1],
      differentiableAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun y hy => (hA.2.2.1 p.1).2 y hy)⟩⟩
  have hMapsIff : ∀ p q, AtlasMapsTo C.O C.phi C.O C.phi C.U id p q → AtlasMapsTo C.O C.phi C.O C.phi C.U id q p :=
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h4an_atlasSame_symm hA h3, h2, h4an_atlasSame_symm hA h1⟩
  have hDomEq : ∀ i j, {y | y ∈ C.U i ∧ AtlasInChart C.O (i, y) j} = C.O i j := fun i j => Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨(hA.2.1 i j).2 h, h⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd, hNbhd, hMap, hMap, hMapsIff, fun p q => hMapsIff q p,
    fun i j => by dsimp only [idCalibratedAffineHom, id_eq]; rw [hDomEq]; exact ⟨hCon.1.1 i j, hTor.1 i j⟩,
    fun i y j _ hyO => ⟨h4an_cY_ne_zero hC hyO, fun w => hCon.2.2.2.2 i j y hyO w⟩,
    fun i i2 j j2 y y2 _ _ hSame hj hj2 => by
      dsimp only [idCalibratedAffineHom, id_eq, atlasCoord]; have hy2eq : y2 = C.phi i i2 y := hSame.2.symm
      have hOij2 : y ∈ C.O i j2 := (hA.2.2.2.2.2.2.1 i i2 j2 y hSame.1 (hy2eq ▸ hj2)).1
      have hO2 : C.phi i j y ∈ C.O j j2 := (hA.2.2.2.2.2.2.1 j i j2 (C.phi i j y) (hA.2.2.2.2.1 i j hj) (by rwa [hA.2.2.2.2.2.1 i j y hj])).1
      have hc1 := hCon.1.2.2 i i2 j2 y hSame.1 (hy2eq ▸ hj2); have hc2 := hCon.1.2.2 i j j2 y hj hO2
      have ha1 := hTor.2.2 i i2 j2 y hSame.1 (hy2eq ▸ hj2); have ha2 := hTor.2.2 i j j2 y hj hO2
      rw [← hy2eq] at hc1 ha1; exact ⟨hc1.trans hc2.symm, by rw [add_comm, ← ha1, ha2, add_comm]⟩,
    by filter_upwards [hW1n, hLift] with x hxW hxL
       refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i j hi _ hj _ => ?_⟩⟩
       · obtain ⟨k, hk⟩ := hW1hol ab1 ab2 (x, z) ⟨hxW, trivial⟩
         exact ⟨(k, atlasCoord C.phi (C.Q x ab1 ab2 z) k), ⟨hk.1.self_of_nhds, rfl⟩, h4an_atlasCoord_mem_U hA hk.1.self_of_nhds, h4an_atlasSame_symm hA ⟨hk.1.self_of_nhds, rfl⟩⟩
       · exact hxL.2.2.2.1 ab1 ab2 z i j hi (h4an_atlasSame_trans hA (h4an_atlasSame_chart hi) (h4an_atlasSame_chart hj)).1⟩

private lemma h4an_comp_to_physArrow {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hc
  have hMat : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) * (1 : Matrix Index Index ℂ)) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    have hJ : ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) = 1 := by unfold ActualNonlinearMetricPullback.jacobian; rw [fderiv_id]; exact LinearMap.toMatrix'_id
    rw [hJ, mul_one, FullSpinGroup.vectorMatrix_one, mul_one, Matrix.toLin'_one]; rfl
  exact ⟨c1, by simp [c2], rfl, hMat.symm ▸ c3, c4, c2.symm ▸ c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

private lemma h4an_fixed_mark_rigidity (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ} (hh1 : IsCalibratedAffineComparison C1 C2 h1) (hh2 : IsCalibratedAffineComparison C1 C2 h2)
    (hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) : CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  have hRefl : ∀ x : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h}, CalibratedAffineComparisonGermEq C1 C2 x.1 x.1 := fun x =>
    ⟨EventuallyEq.rfl, x.1.Vsrc, h4an_comp_vsrc x.2, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl, fun i i2 j y y2 hy1 hy2 _ hSame hIn1 hIn2 => by
      have hEq := h4an_comp_coc x.2 i i2 j j y y2 hy1 hy2 hSame hIn1 hIn2
      have hy'U := h4an_atlasCoord_mem_U hC2.1.1 hIn1
      dsimp only at hEq; rw [hC2.1.2.1.1.2.1 j _ hy'U, hC2.2.2.2.1.2.1 j _ hy'U, one_mul, inv_one, one_mul, add_zero] at hEq; exact hEq⟩
  have hSymm : ∀ {x y : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h}},
      CalibratedAffineComparisonGermEq C1 C2 x.1 y.1 → CalibratedAffineComparisonGermEq C1 C2 y.1 x.1 := fun {x y} ⟨hb, W, hW, hWin, hWmap, hWus⟩ =>
    ⟨hb.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hWmap p q hp).symm, fun i i2 j y1 y2 hy2 hy1 hWp hSame hIn2 hIn1 => by
      have hSame' := h4an_atlasSame_symm hA1 hSame
      obtain ⟨hu, hs⟩ := hWus i2 i j y2 y1 hy1 hy2 (let ⟨q, hq, hqW⟩ := hWp; ⟨q, h4an_atlasSame_trans hA1 hSame' hq, hqW⟩) hSame' hIn1 hIn2
      have hc_inv : C1.c i2 i y2 * C1.c i i2 y1 = 1 := by
        have h1 := hCon1.1.2.2 i i2 i y1 hSame.1 (hSame.2.symm ▸ hSame'.1); rwa [hSame.2, hCon1.1.2.1 i y1 ((hA1.2.1 i i2).2 hSame.1)] at h1
      have ha_inv : C1.a i2 i y2 + (C1.c i2 i y2)⁻¹ * C1.a i i2 y1 = 0 := by
        have h1 := hTor1.2.2 i i2 i y1 hSame.1 (hSame.2.symm ▸ hSame'.1); rw [hSame.2, hTor1.2.1 i y1 ((hA1.2.1 i i2).2 hSame.1)] at h1; exact h1.symm
      have hc21 : C1.c i2 i y2 = (C1.c i i2 y1)⁻¹ := eq_inv_of_mul_eq_one_left hc_inv
      have ha' : C1.a i2 i y2 = -(C1.c i i2 y1 * C1.a i i2 y1) := by have := eq_neg_of_add_eq_zero_left ha_inv; rwa [hc21, inv_inv] at this
      have h1' : (x.1.unit i2 j y2)⁻¹ = (y.1.unit i j y1)⁻¹ * C1.c i i2 y1 := by rw [← hu, mul_inv, hc21, inv_inv]
      exact ⟨by calc x.1.unit i2 j y2 * C1.c i i2 y1 = y.1.unit i j y1 * (C1.c i2 i y2 * C1.c i i2 y1) := by rw [← hu]; ring
          _ = y.1.unit i j y1 := by rw [hc_inv, mul_one],
        by calc (x.1.unit i2 j y2)⁻¹ * C1.a i i2 y1 + x.1.shift i2 j y2
            = (y.1.unit i j y1)⁻¹ * (C1.c i i2 y1 * C1.a i i2 y1 + C1.a i2 i y2) + y.1.shift i j y1 := by rw [h1', ← hs]; ring
          _ = y.1.shift i j y1 := by rw [ha']; ring⟩⟩
  have hTrans : ∀ {x y z : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h}},
      CalibratedAffineComparisonGermEq C1 C2 x.1 y.1 → CalibratedAffineComparisonGermEq C1 C2 y.1 z.1 →
      CalibratedAffineComparisonGermEq C1 C2 x.1 z.1 := fun {x y z} ⟨hb12, W1, hW1, hW1in, hW1map, hW1us⟩ ⟨hb23, W2, hW2, hW2in, hW2map, hW2us⟩ => by
    let W := fun i => {u ∈ W1 i | AtlasIn C1.O C1.phi W2 (i, u)}
    have hTo1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p := fun _ ⟨q, hq, hqW⟩ => ⟨q, hq, hqW.1⟩
    have hTo2 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W2 p := fun _ ⟨q, hq, hqW⟩ => let ⟨r, hr, hr2⟩ := hqW.2; ⟨r, h4an_atlasSame_trans hA1 hq hr, hr2⟩
    refine ⟨hb12.trans hb23, W, h4an_atlasNbhd_inter hA1 hW1 hW2, fun p hp => ⟨(hW1in p (hTo1 p hp)).1, (hW2in p (hTo2 p hp)).2⟩,
      fun p q hp => (hW1map p q (hTo1 p hp)).trans (hW2map p q (hTo2 p hp)), fun i i2 j u u2 hu1 hu3 hWp hSame hIn1 hIn3 => ?_⟩
    obtain ⟨⟨i1, y1⟩, hSame01, hy2, hImg⟩ := (hW1map (i, u) (j, atlasCoord C2.phi (x.1.f (i, u)) j) (hTo1 _ hWp)).mp
      ⟨(i, u), h4an_atlasSame_refl hA1 ((hA1.2.1 i i2).2 hSame.1), hu1, ⟨hIn1, rfl⟩⟩
    have hSame12 := h4an_atlasSame_trans hA1 (h4an_atlasSame_symm hA1 hSame01) hSame
    have hWp2 : AtlasIn C1.O C1.phi W2 (i1, y1) := let ⟨q, hq, hqW⟩ := hTo2 _ hWp; ⟨q, h4an_atlasSame_trans hA1 (h4an_atlasSame_symm hA1 hSame01) hq, hqW⟩
    obtain ⟨hu12, hs12⟩ := hW1us i i1 j u y1 hu1 hy2 (hTo1 _ hWp) hSame01 hIn1 hImg.1
    obtain ⟨hu23, hs23⟩ := hW2us i1 i2 j y1 u2 hy2 hu3 hWp2 hSame12 hImg.1 hIn3
    have hc_coc : C1.c i i2 u = C1.c i1 i2 y1 * C1.c i i1 u := by have h := hCon1.1.2.2 i i1 i2 u hSame01.1 (hSame01.2.symm ▸ hSame12.1); rw [hSame01.2] at h; exact h.symm
    have ha_coc : C1.a i i2 u = C1.a i1 i2 y1 + (C1.c i1 i2 y1)⁻¹ * C1.a i i1 u := by have h := hTor1.2.2 i i1 i2 u hSame01.1 (hSame01.2.symm ▸ hSame12.1); rwa [hSame01.2] at h
    have hu2_inv : (y.1.unit i1 j y1)⁻¹ = (z.1.unit i2 j u2)⁻¹ * (C1.c i1 i2 y1)⁻¹ := by rw [← hu23, mul_inv, mul_comm]
    exact ⟨by calc z.1.unit i2 j u2 * C1.c i i2 u = (z.1.unit i2 j u2 * C1.c i1 i2 y1) * C1.c i i1 u := by rw [hc_coc]; ring
        _ = x.1.unit i j u := by rw [hu23, hu12],
      by calc (z.1.unit i2 j u2)⁻¹ * C1.a i i2 u + z.1.shift i2 j u2
          = ((z.1.unit i2 j u2)⁻¹ * (C1.c i1 i2 y1)⁻¹) * C1.a i i1 u + ((z.1.unit i2 j u2)⁻¹ * C1.a i1 i2 y1 + z.1.shift i2 j u2) := by rw [ha_coc]; ring
        _ = x.1.shift i j u := by rw [← hu2_inv, hs23, hs12]⟩
  obtain ⟨g1, ι', fι', S1, _, _, _, _, _, hRec1, _, _, _, hS1, hRS1, _⟩ := h4an_57_toRay h57 Lam ι C1 hC1
  obtain ⟨g2, κ', fκ', S2, _, _, _, _, _, hRec2, _, _, _, hS2, hRS2, _⟩ := h4an_57_toRay h57 Lam κ C2 hC2
  obtain ⟨_, eMetCal, _, _, heMetCal, _⟩ := (h4an_57_equivFix h57 Lam ι κ ι' κ' fι' fκ' C1 C2 S1 S2 g1 g2 hC1 hC2 hRec1 hRec2 hS1 hS2 hRS1 hRS2).2.2
  let a1 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h1, hh1⟩
  let a2 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h2, hh2⟩
  have hQeq : (Quot.mk (fun x y : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} =>
      CalibratedAffineComparisonGermEq C1 C2 x.1 y.1) a1) = Quot.mk _ a2 :=
    Quot.inductionOn (eMetCal.symm (Quot.mk _ a1))
      (fun F hF => hF.symm.trans ((heMetCal a2 F).mpr (((heMetCal a1 F).mp hF).trans hBase))) (eMetCal.apply_symm_apply (Quot.mk _ a1))
  let sRel : Setoid {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} :=
    ⟨fun x y => CalibratedAffineComparisonGermEq C1 C2 x.1 y.1, ⟨hRefl, hSymm, hTrans⟩⟩
  exact Quotient.exact (s := sRel) hQeq

private lemma h4an_refinement_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) : h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h4an_refinement_trans {Lam : ℂ} {ι κ μ : Type} [Fintype κ] [Fintype μ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {O3 : IndependentOperatorTuple μ}
    {r1 : κ → ι} {r2 : μ → κ} (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (h12 : IsOpFiniteRefinementV2 O1 O2 r1) (h23 : IsOpFiniteRefinementV2 O2 O3 r2) : IsOpFiniteRefinementV2 O1 O3 (r1 ∘ r2) := by
  have hA2 := (h4an_calObj hO2).1.1
  obtain ⟨a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h12
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20⟩ := h23
  refine ⟨fun a => ⟨(b1 a).1.trans (a1 (r2 a)).1, (b1 a).2.1.trans (a1 (r2 a)).2.1, (b1 a).2.2.trans (a1 (r2 a)).2.2⟩,
    fun a b => ⟨(b2 a b).1.trans (a2 (r2 a) (r2 b)).1, (b2 a b).2.trans (a2 (r2 a) (r2 b)).2⟩,
    fun a b c => (b3 a b c).trans (a3 (r2 a) (r2 b) (r2 c)), fun a b c d => (b4 a b c d).trans (a4 (r2 a) (r2 b) (r2 c) (r2 d)),
    ?_, b6,
    fun a b y hy => let h1 := b7 a b y hy; let h2 := a7 (r2 a) (r2 b) y ((b2 a b).1 hy); ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩,
    fun a y hy => (b8 a y hy).trans (a8 (r2 a) y ((b1 a).2.1 hy)),
    fun a b => h4an_eqOn_trans (b9 a b) (h4an_eqOn_mono (b2 a b).2 (a9 (r2 a) (r2 b))),
    fun a b Vs Vt m P hVso hVsc hVs hVto hVtc hVt hMap hP =>
      h4an_eqOn_trans (b10 a b Vs Vt m P hVso hVsc hVs hVto hVtc hVt hMap hP)
        (a10 (r2 a) (r2 b) Vs Vt m P hVso hVsc (hVs.trans (b1 b).2.2) hVto hVtc (hVt.trans (b2 a b).2)
          (fun q hq => by have hEq := b7 a b (f1PhaseToContact q) (h4an_oOp_proj hO3 (hVt hq)); simp only [f1ContactSymplect, ← hEq.1, ← hEq.2.1]; exact hMap hq) hP),
    fun a b c => h4an_eqOn_trans (b11 a b c) (h4an_eqOn_mono (b3 a b c) (a11 (r2 a) (r2 b) (r2 c))), ?_,
    fun a b x ab1 ab2 p => (b13 a b x ab1 ab2 p).trans (a13 (r2 a) (r2 b) x ab1 ab2 p),
    fun a b x ab1 ab2 p => (b14 a b x ab1 ab2 p).trans (a14 (r2 a) (r2 b) x ab1 ab2 p),
    fun a b x => (b15 a b x).trans (a15 (r2 a) (r2 b) x),
    fun a b x ab1 ab2 p => (b16 a b x ab1 ab2 p).trans (a16 (r2 a) (r2 b) x ab1 ab2 p),
    b17.trans a17, b18.trans a18, b19.trans a19, b20.trans a20⟩
  · filter_upwards [a5, b5] with x h1 h2 ab1 ab2 z
    have hUp : ∀ a, AtlasInChart O3.OY (O3.Q x ab1 ab2 z) a → AtlasSame O1.OY O1.phiY (r1 (r2 a), atlasCoord O3.phiY (O3.Q x ab1 ab2 z) a) (O1.Q x ab1 ab2 z) ∧ O3.tau x ab1 ab2 z a = O1.tau x ab1 ab2 z (r1 (r2 a)) := fun a ha => by
      obtain ⟨hS2, hT2⟩ := (h2 ab1 ab2 z).2 a ha; have hS2' := h4an_atlasSame_symm hA2 hS2
      obtain ⟨hS1, hT1⟩ := (h1 ab1 ab2 z).2 (r2 a) hS2'.1
      have hEq : atlasCoord O2.phiY (O2.Q x ab1 ab2 z) (r2 a) = atlasCoord O3.phiY (O3.Q x ab1 ab2 z) a := hS2'.2
      exact ⟨hEq ▸ hS1, hT2.trans hT1⟩
    obtain ⟨a, ha, _⟩ := (h2 ab1 ab2 z).1; exact ⟨⟨a, ha, (hUp a ha).1⟩, hUp⟩
  · filter_upwards [a12, b12, b5] with x h1 h2 hQ2
    refine ⟨fun a => (h2.1 a).trans (h1.1 (r2 a)), fun a U W m d P v hL hP hv => ?_, fun a b Ws Wt d v hOv hv => ?_, fun a q => (h2.2.2.2 a q).trans (h1.2.2.2 (r2 a) q)⟩
    · have hL2 : OpModDomLiftsInto O2 x (r2 a) U W :=
        ⟨hL.1, hL.2.1, hL.2.2.1.trans (b1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1.trans (h2.1 a), fun pt hpt => by
          have hpt' := hL.2.2.2.2.2.2 pt hpt; have hS2' := h4an_atlasSame_symm hA2 ((hQ2 (O3.modPatch a).1 (O3.modPatch a).2 pt.1).2 a hpt'.1).1
          have hP := (b1 a).1; have hIn : AtlasInChart O2.OY (O2.Q x (O2.modPatch (r2 a)).1 (O2.modPatch (r2 a)).2 pt.1) (r2 a) := by rw [← hP]; exact hS2'.1
          have hEqC : atlasCoord O2.phiY (O2.Q x (O2.modPatch (r2 a)).1 (O2.modPatch (r2 a)).2 pt.1) (r2 a) = atlasCoord O3.phiY (O3.Q x (O3.modPatch a).1 (O3.modPatch a).2 pt.1) a := by rw [← hP]; exact hS2'.2
          exact ⟨hIn, hEqC.symm ▸ hpt'.2⟩⟩
      exact h4an_modEq_trans (h2.2.1 a U W m d P v hL hP hv) (h1.2.1 (r2 a) U W m d P v hL2 hP hv)
    · have hDom : ∀ {c e pt}, pt ∈ opModDomOv O3 x c e → pt ∈ opModDomOv O2 x (r2 c) (r2 e) := fun {c e pt} hpt => by
        have hPc := (b1 c).1; have hPe := (b1 e).1
        have hS_c := h4an_atlasSame_symm hA2 ((hQ2 (O3.modPatch c).1 (O3.modPatch c).2 pt.1).2 c hpt.2.2.2.1).1
        have hS_e := h4an_atlasSame_symm hA2 ((hQ2 (O3.modPatch c).1 (O3.modPatch c).2 pt.1).2 e hpt.2.2.2.2.1).1
        have hEqC : atlasCoord O2.phiY (O2.Q x (O2.modPatch (r2 c)).1 (O2.modPatch (r2 c)).2 pt.1) (r2 c) = atlasCoord O3.phiY (O3.Q x (O3.modPatch c).1 (O3.modPatch c).2 pt.1) c := by rw [← hPc]; exact hS_c.2
        refine ⟨h2.1 c hpt.1, ?_, ?_, ?_, ?_, hEqC.symm ▸ (b2 c e).2 hpt.2.2.2.2.2.1, ?_⟩
        · rw [← hPc, ← hPe]; exact hpt.2.1
        · rw [← hPc, ← hPe]; exact hpt.2.2.1
        · rw [← hPc]; exact hS_c.1
        · rw [← hPc]; exact hS_e.1
        · rw [← hPc, ← hPe]; exact h2.1 e hpt.2.2.2.2.2.2
      exact h4an_modEq_trans (h2.2.2.1 a b Ws Wt d v hOv hv)
        (h1.2.2.1 (r2 a) (r2 b) Ws Wt d v ⟨hOv.1, hOv.2.1, fun _ h => hDom (hOv.2.2.1 h), hOv.2.2.2.1, hOv.2.2.2.2.1,
          fun _ h => hDom (hOv.2.2.2.2.2.1 h), fun pt h => by rw [← (b1 a).1, ← (b1 b).1]; exact hOv.2.2.2.2.2.2 pt h⟩ hv)

end AtlasAndRigidity

/-! ### 3. Hausdorff Separation & Subordinate Finite Sky Cover -/

section SubordinateSkyCover

private lemma h4an_hausdorff_sep {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phiA : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O phiA) {i j : ι} {x y : P9Pt} (hx : x ∈ U i) (hy : y ∈ U j) (hne : ¬ AtlasSame O phiA (i, x) (j, y)) :
    ∃ ε > 0, ∀ u ∈ Metric.ball x ε ∩ U i, ∀ v ∈ Metric.ball y ε ∩ U j, ¬ AtlasSame O phiA (i, u) (j, v) := by
  by_contra hAll; push Not at hAll
  choose u hu v hv hSame using fun m : ℕ => hAll (1 / ((m : ℝ) + 1)) (div_pos one_pos (by exact_mod_cast Nat.succ_pos m))
  have hLim : ∀ {a : P9Pt} {seq : ℕ → P9Pt}, (∀ m : ℕ, seq m ∈ Metric.ball a (1 / ((m : ℝ) + 1))) → Tendsto seq atTop (𝓝 a) := fun hS =>
    Metric.tendsto_atTop.mpr fun ε hε => let ⟨N, hN⟩ := exists_nat_gt (1 / ε); ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hS n)) <| by
      rw [div_lt_iff₀ (by exact_mod_cast Nat.succ_pos n : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn); rwa [div_lt_iff₀ hε, mul_comm] at h1⟩
  exact hne (hA.2.2.2.2.2.2.2 i j x hx y hy ⟨u, fun m : ℕ => (hSame m).1, hLim fun m : ℕ => (hu m).1, hLim fun m : ℕ => (hSame m).2.symm ▸ (hv m).1⟩)

private lemma h4an_rooted_atlas_fin_cover {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {r0 : MPt → ι → H3ModQ → Prop} (hO : IsIndependentOperatorObjectV2 Lam O)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (hCov0 : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ), P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) :
    ∃ (d : ℕ) (a0 : Fin d → α) (U0 : Fin d → Set P9Pt),
      (∀ k, (0 : MPt) ∈ C0.X (a0 k)) ∧ (∀ k, IsOpen (U0 k)) ∧ (∀ k, U0 k ⊆ O.UY (C0.index (a0 k))) ∧
      h4c2c_chartsCoverSky O 0 (fun k => C0.index (a0 k)) U0 ∧
      (∀ k (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O.OY (O.Q 0 a' b' z') (C0.index (a0 k)) →
        atlasCoord O.phiY (O.Q 0 a' b' z') (C0.index (a0 k)) ∈ U0 k →
        let σ := O.modPatch (C0.index (a0 k))
        (a' ≠ σ.1 → z'.1 ≠ 0) ∧ (b' ≠ σ.2 → z'.2 ≠ 0) ∧ (![(p1p1Coord (a', b') σ z').1, (p1p1Coord (a', b') σ z').2] : H3ModQ) ∈ C0.V (a0 k)) := by
  have hA := (h4an_calObj hO).1.1; have hSky0 : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 := (h4an_calObj hO).1.2.2.2.self_of_nhds
  obtain ⟨W_hol, hWhol_nhds, hWhol_at⟩ := (h4an_calObj hO).1.2.2.1
  have hP1_trans : ∀ {c1 c2 c3 : Bool} {u1 u2 u3 : ℂ}, P1Same c1 u1 c2 u2 → P1Same c2 u2 c3 u3 → P1Same c1 u1 c3 u3 := by
    rintro c1 c2 c3 u1 u2 u3 (⟨rfl, rfl⟩ | ⟨h12, hu1, rfl⟩) (⟨rfl, rfl⟩ | ⟨h23, hu2, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨h23, hu2, rfl⟩
    · exact Or.inr ⟨h12, hu1, rfl⟩
    · exact Or.inl ⟨by cases c1 <;> cases c2 <;> cases c3 <;> simp_all, (inv_inv u1).symm⟩
  have hP1_symm : ∀ {c1 c2 : Bool} {u1 u2 : ℂ}, P1Same c1 u1 c2 u2 → P1Same c2 u2 c1 u1 := by
    rintro _ _ u1 _ (⟨rfl, rfl⟩ | ⟨h12, hu1, rfl⟩); exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨h12.symm, inv_ne_zero hu1, (inv_inv u1).symm⟩
  let K_sky : Set (Bool × Bool × ℂ × ℂ) := univ ×ˢ (univ ×ˢ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1))
  have hK_comp : IsCompact K_sky := isCompact_univ.prod (isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hToK1 : ∀ (c : Bool) (u : ℂ), ∃ c' : Bool, ∃ u' ∈ Metric.closedBall (0 : ℂ) 1, P1Same c u c' u' := fun c u => by
    by_cases h : ‖u‖ ≤ 1
    · exact ⟨c, u, by rwa [Metric.mem_closedBall, dist_zero_right], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨!c, u⁻¹, by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h)),
        Or.inr ⟨by cases c <;> decide, norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h)), rfl⟩⟩
  have hToK : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ r ∈ K_sky, P1P1Same a b z r.1 r.2.1 r.2.2 := fun a b z =>
    let ⟨a', z1', h1, hs1⟩ := hToK1 a z.1; let ⟨b', z2', h2, hs2⟩ := hToK1 b z.2; ⟨(a', b', (z1', z2')), ⟨trivial, trivial, h1, h2⟩, hs1, hs2⟩
  have hP1Coord_of_same : ∀ {a1 b1 : Bool} {z1 : ℂ × ℂ} {σ : P1P1Chart} {q : ℂ × ℂ}, P1P1Same a1 b1 z1 σ.1 σ.2 q →
      (a1 ≠ σ.1 → z1.1 ≠ 0) ∧ (b1 ≠ σ.2 → z1.2 ≠ 0) ∧ p1p1Coord (a1, b1) σ z1 = q := fun hS =>
    ⟨fun hne => by rcases hS.1 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0,
     fun hne => by rcases hS.2 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0,
     Prod.ext (by rcases hS.1 with ⟨h, heq⟩ | ⟨h, _, heq⟩ <;> simp [p1p1Coord, p1FactorCoord, h, heq])
       (by rcases hS.2 with ⟨h, heq⟩ | ⟨h, _, heq⟩ <;> simp [p1p1Coord, p1FactorCoord, h, heq])⟩
  have hPt : ∀ p ∈ K_sky, ∃ (a_p : α) (U_p : Set P9Pt) (N_p : Set (Bool × Bool × ℂ × ℂ)),
      (0 : MPt) ∈ C0.X a_p ∧ IsOpen U_p ∧ U_p ⊆ O.UY (C0.index a_p) ∧ IsOpen N_p ∧ p ∈ N_p ∧
      (∀ r ∈ N_p, let σ := O.modPatch (C0.index a_p)
        (r.1 ≠ σ.1 → r.2.2.1 ≠ 0) ∧ (r.2.1 ≠ σ.2 → r.2.2.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (p1p1Coord (r.1, r.2.1) σ r.2.2)) (C0.index a_p) ∧
        atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (p1p1Coord (r.1, r.2.1) σ r.2.2)) (C0.index a_p) ∈ U_p) ∧
      (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O.OY (O.Q 0 a' b' z') (C0.index a_p) → atlasCoord O.phiY (O.Q 0 a' b' z') (C0.index a_p) ∈ U_p →
        let σ := O.modPatch (C0.index a_p)
        (a' ≠ σ.1 → z'.1 ≠ 0) ∧ (b' ≠ σ.2 → z'.2 ≠ 0) ∧ (![(p1p1Coord (a', b') σ z').1, (p1p1Coord (a', b') σ z').2] : H3ModQ) ∈ C0.V a_p) := by
    intro ⟨a, b, z⟩ _
    obtain ⟨i0, q0, hSame0, hr0⟩ := hCov0 a b z; obtain ⟨a_p, hi_p, hXa_p, hq0_V⟩ := C0.cover 0 i0 q0 hr0
    let i := C0.index a_p; let σ := O.modPatch i
    have hq0_eta : (![q0 0, q0 1] : H3ModQ) = q0 := funext fun k => by fin_cases k <;> rfl
    have hq0_dom : ((q0 0, q0 1), (1 : ℂ)) ∈ O.modDom 0 i := (C0.lift a_p 0 hXa_p).choose_spec.2.2.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, hq0_eta] using hq0_V, one_ne_zero⟩
    have hq0_in : AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) i := ((h4an_modAt0 hO).2.1 i (q0 0, q0 1) 1).mp hq0_dom |>.2
    let y0 : P9Pt := atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) i; have hy0_U : y0 ∈ O.UY i := h4an_atlasCoord_mem_U hA hq0_in
    let S_in : Set (Bool × Bool × ℂ × ℂ) := {r | (r.1 ≠ σ.1 → r.2.2.1 ≠ 0) ∧ (r.2.1 ≠ σ.2 → r.2.2.2 ≠ 0) ∧ (![(p1p1Coord (r.1, r.2.1) σ r.2.2).1, (p1p1Coord (r.1, r.2.1) σ r.2.2).2] : H3ModQ) ∈ C0.V a_p}
    have hSin_o : IsOpen S_in := isOpen_iff_mem_nhds.mpr fun ⟨c1, c2, w⟩ ⟨hw1, hw2, hwV⟩ => by
      have hCw : ContinuousAt (fun u : ℂ × ℂ => (![(p1p1Coord (c1, c2) σ u).1, (p1p1Coord (c1, c2) σ u).2] : H3ModQ)) w :=
        continuousAt_pi.mpr fun k => by fin_cases k <;> [exact (h4an_cont_p1Factor hw1).comp continuousAt_fst; exact (h4an_cont_p1Factor hw2).comp continuousAt_snd]
      have hNw : {u : ℂ × ℂ | (c1 ≠ σ.1 → u.1 ≠ 0) ∧ (c2 ≠ σ.2 → u.2 ≠ 0) ∧ (![(p1p1Coord (c1, c2) σ u).1, (p1p1Coord (c1, c2) σ u).2] : H3ModQ) ∈ C0.V a_p} ∈ 𝓝 w := by
        filter_upwards [continuousAt_fst.eventually (h4an_nhds_p1Factor_ne hw1), continuousAt_snd.eventually (h4an_nhds_p1Factor_ne hw2), hCw.eventually ((C0.open_angle a_p).mem_nhds hwV)] with u h1 h2 h3; exact ⟨h1, h2, h3⟩
      rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.mem_of_superset (Filter.prod_mem_prod ((isOpen_discrete {c1}).mem_nhds rfl) (Filter.prod_mem_prod ((isOpen_discrete {c2}).mem_nhds rfl) hNw))
        fun ⟨a', b', u⟩ ⟨ha', hb', hu⟩ => by subst ha'; subst hb'; exact hu
    have hSep : ∀ r ∈ K_sky \ S_in, ∃ (Vr : Set P9Pt) (Mr : Set (Bool × Bool × ℂ × ℂ)),
        IsOpen Vr ∧ y0 ∈ Vr ∧ Vr ⊆ O.UY i ∧ IsOpen Mr ∧ r ∈ Mr ∧ ∀ u ∈ Vr, ∀ r' ∈ Mr, ¬ AtlasSame O.OY O.phiY (i, u) (O.Q 0 r'.1 r'.2.1 r'.2.2) := by
      intro ⟨c1, c2, w⟩ ⟨_, hr_not⟩
      obtain ⟨j_r, hIn_jr, hDiff_jr⟩ := hWhol_at c1 c2 (0, w) ⟨mem_of_mem_nhds hWhol_nhds, Set.mem_univ _⟩
      let yr : P9Pt := atlasCoord O.phiY (O.Q 0 c1 c2 w) j_r; have hyr_U : yr ∈ O.UY j_r := h4an_atlasCoord_mem_U hA hIn_jr.self_of_nhds
      have hNe : ¬ AtlasSame O.OY O.phiY (i, y0) (j_r, yr) := fun hS => hr_not <| by
        have hP := hSky0.2.1.1 _ _ _ _ _ _ (h4an_atlasSame_trans hA (h4an_atlasSame_chart hq0_in) (h4an_atlasSame_trans hA hS (h4an_atlasSame_symm hA (h4an_atlasSame_chart hIn_jr.self_of_nhds))))
        obtain ⟨hw1, hw2, heq⟩ := hP1Coord_of_same ⟨hP1_symm hP.1, hP1_symm hP.2⟩; exact ⟨hw1, hw2, by rw [heq, hq0_eta]; exact hq0_V⟩
      obtain ⟨ε, hε, hDisj⟩ := h4an_hausdorff_sep hA hy0_U hyr_U hNe
      obtain ⟨N_w, hNw_sub, hNw_o, hw_Nw⟩ := eventually_nhds_iff.mp <| (continuousAt_const.prodMk continuousAt_id).eventually hIn_jr |>.and
        ((hDiff_jr.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).eventually ((Metric.isOpen_ball.inter (hA.1 j_r)).mem_nhds ⟨Metric.mem_ball_self hε, hyr_U⟩))
      refine ⟨Metric.ball y0 ε ∩ O.UY i, {c1} ×ˢ ({c2} ×ˢ N_w), Metric.isOpen_ball.inter (hA.1 i), ⟨Metric.mem_ball_self hε, hy0_U⟩, fun _ h => h.2,
        (isOpen_discrete _).prod ((isOpen_discrete _).prod hNw_o), ⟨rfl, rfl, hw_Nw⟩, fun u hu ⟨a', b', w'⟩ ⟨ha', hb', hw'⟩ hS => ?_⟩
      subst ha'; subst hb'; obtain ⟨hIn', hBall'⟩ := hNw_sub w' hw'; exact hDisj u hu _ hBall' (h4an_atlasSame_trans hA hS (h4an_atlasSame_chart hIn'))
    choose Vr Mr hVro hy0Vr hVrU hMro hrMr hDisjR using fun r : ↑(K_sky \ S_in) => hSep r.1 r.2
    obtain ⟨t, ht⟩ := (hK_comp.diff hSin_o).elim_finite_subcover (fun r : ↑(K_sky \ S_in) => Mr r) (fun r => hMro r) (fun r hr => mem_iUnion.mpr ⟨⟨r, hr⟩, hrMr ⟨r, hr⟩⟩)
    let U_p : Set P9Pt := O.UY i ∩ ⋂ r ∈ t, Vr r
    have hUp_o : IsOpen U_p := (hA.1 i).inter (isOpen_biInter_finset fun r _ => hVro r)
    have hy0_Up : y0 ∈ U_p := ⟨hy0_U, mem_iInter₂.mpr fun r _ => hy0Vr r⟩
    obtain ⟨ha_ne, hb_ne, hEqP0⟩ := hP1Coord_of_same (show P1P1Same a b z σ.1 σ.2 (q0 0, q0 1) by simpa [σ, i, hi_p] using hSame0)
    obtain ⟨j_q, hIn_jq, hDiff_jq⟩ := hWhol_at σ.1 σ.2 (0, (q0 0, q0 1)) ⟨mem_of_mem_nhds hWhol_nhds, Set.mem_univ _⟩
    have hEv_inQ : ∀ᶠ q' in 𝓝 (q0 0, q0 1), AtlasInChart O.OY (O.Q 0 σ.1 σ.2 q') i ∧ atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') i ∈ U_p := by
      have hS_jq := h4an_atlasSame_trans hA (h4an_atlasSame_symm hA (h4an_atlasSame_chart hIn_jq.self_of_nhds)) (h4an_atlasSame_chart hq0_in)
      have hEq_jq : O.phiY j_q i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q) = y0 := hS_jq.2
      have hContJ : ContinuousAt (fun q' => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') j_q) (q0 0, q0 1) := hDiff_jq.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hContPhi : ContinuousAt (O.phiY j_q i) (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q) := (hA.2.2.2.1 j_q i).continuousOn.continuousAt ((hA.2.1 j_q i).1.mem_nhds hS_jq.1)
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hIn_jq, hContJ.eventually ((hA.2.1 j_q i).1.mem_nhds hS_jq.1),
        (ContinuousAt.comp (g := O.phiY j_q i) (f := fun q' => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') j_q) hContPhi hContJ).eventually
          (hUp_o.mem_nhds (by change O.phiY j_q i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q) ∈ U_p; rw [hEq_jq]; exact hy0_Up))] with q' h1 h2 h3
      have hS := h4an_atlasSame_trans hA (h4an_atlasSame_chart h1) (h4an_atlasSame_chart h2)
      exact ⟨hS.1, by rwa [show atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') i = O.phiY j_q i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') j_q) from hS.2]⟩
    have hContP : ContinuousAt (p1p1Coord (a, b) σ) z := ((h4an_cont_p1Factor ha_ne).comp continuousAt_fst).prodMk ((h4an_cont_p1Factor hb_ne).comp continuousAt_snd)
    obtain ⟨N_z, hNz_sub, hNz_o, hz_Nz⟩ := eventually_nhds_iff.mp <|
      ((continuousAt_fst.eventually (h4an_nhds_p1Factor_ne ha_ne)).and (continuousAt_snd.eventually (h4an_nhds_p1Factor_ne hb_ne))).and (hContP.eventually (hEqP0.symm ▸ hEv_inQ))
    refine ⟨a_p, U_p, {a} ×ˢ ({b} ×ˢ N_z), hXa_p, hUp_o, fun _ h => h.1, (isOpen_discrete _).prod ((isOpen_discrete _).prod hNz_o), ⟨rfl, rfl, hz_Nz⟩,
      fun ⟨a', b', w⟩ ⟨ha', hb', hw⟩ => by subst ha'; subst hb'; exact let ⟨⟨h1, h2⟩, h3, h4⟩ := hNz_sub w hw; ⟨h1, h2, h3, h4⟩, fun a' b' z' hzIn hzUp => ?_⟩
    obtain ⟨⟨a'', b'', z''⟩, hr''_K, hSameZ⟩ := hToK a' b' z'
    have hr''_in : (a'', b'', z'') ∈ S_in := by
      by_contra hNot; obtain ⟨r, hr_t, hr_M⟩ := mem_iUnion₂.mp (ht ⟨hr''_K, hNot⟩)
      exact hDisjR r _ (mem_iInter₂.mp hzUp.2 r hr_t) _ hr_M (h4an_atlasSame_trans hA (h4an_atlasSame_symm hA (h4an_atlasSame_chart hzIn)) (hSky0.1 _ _ _ _ _ _ hSameZ))
    obtain ⟨hz1, hz2, hCoordEq⟩ := hP1Coord_of_same ⟨hP1_trans hSameZ.1 (h4an_p1p1Same_coord hr''_in.1 hr''_in.2.1).1, hP1_trans hSameZ.2 (h4an_p1p1Same_coord hr''_in.1 hr''_in.2.1).2⟩
    exact ⟨hz1, hz2, hCoordEq.symm ▸ hr''_in.2.2⟩
  choose a_p U_p N_p hXa_p hUp_o hUp_U hNp_o hp_Np hNp_cov hUp_sky using fun p : K_sky => hPt p.1 p.2
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun p : K_sky => N_p p) (fun p => hNp_o p) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hp_Np ⟨p, hp⟩⟩)
  let e := s.equivFin
  refine ⟨s.card, fun k => a_p (e.symm k).1, fun k => U_p (e.symm k).1, fun k => hXa_p (e.symm k).1, fun k => hUp_o (e.symm k).1, fun k => hUp_U (e.symm k).1, ?_, fun k => hUp_sky (e.symm k).1⟩
  intro a b z; obtain ⟨⟨a', b', z'⟩, hr_K, hSameZ⟩ := hToK a b z; obtain ⟨p, hp_s, hp_N⟩ := mem_iUnion₂.mp (hs hr_K)
  let k : Fin s.card := e ⟨p, hp_s⟩; have hk_eq : (e.symm k).1 = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hp_s⟩)
  obtain ⟨h1, h2, hIn, hU⟩ := hNp_cov p _ hp_N; let σ := O.modPatch (C0.index (a_p p))
  obtain ⟨hz1, hz2, hCoordEq⟩ := hP1Coord_of_same ⟨hP1_trans hSameZ.1 (h4an_p1p1Same_coord h1 h2).1, hP1_trans hSameZ.2 (h4an_p1p1Same_coord h1 h2).2⟩
  refine ⟨k, ?_, ?_, ?_, ?_⟩ <;> simpa [hk_eq, σ, hCoordEq] using (by first | exact hz1 | exact hz2 | exact hIn | exact hU)

end SubordinateSkyCover

/-! ### 4. Symmetric Cover, Affine Restriction, and Subset Pullback of `(kOp, TOp)` -/

section SymmetricRestriction

private lemma h4an_sym_cover_W
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {n0 : ℕ} {R0 : IndependentOperatorTuple (Fin n0)} {J_aff_R0 : CalibratedAffineHom (Fin n0) (Fin n0)}
    (hR0 : IsIndependentOperatorObjectV2 (Λ : ℂ) R0) (hJR0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R0) J_aff_R0)
    (hSky_src : ∀ a b z i, AtlasInChart (conjOpTuple R0).OY ((conjOpTuple R0).Q 0 a b z) i → atlasCoord (conjOpTuple R0).phiY ((conjOpTuple R0).Q 0 a b z) i ∈ (conjCalibratedAffineHom J_aff_R0).Vsrc i)
    (hSky_tgt : ∀ a b z j, AtlasInChart R0.OY (R0.Q 0 a b z) j → atlasCoord R0.phiY (R0.Q 0 a b z) j ∈ (conjCalibratedAffineHom J_aff_R0).Vtgt j) :
    let N := n0 * n0; let e : Fin N ≃ Fin n0 × Fin n0 := finProdFinEquiv.symm
    let ref1 : Fin N → Fin n0 := fun idx => (e idx).1; let chartSwap : Fin N → Fin N := fun idx => e.symm ((e idx).2, (e idx).1)
    ∃ W : Fin N → Set P9Pt,
      (∀ idx, IsOpen (W idx)) ∧ (∀ idx, W idx ⊆ R0.UY (ref1 idx)) ∧ h4c2c_chartsCoverSky R0 0 ref1 W ∧
      (∀ idx y, y ∈ W idx → y ∈ J_aff_R0.Vsrc (ref1 idx) ∧ y ∈ (conjCalibratedAffineHom J_aff_R0).Vtgt (ref1 idx) ∧
        f1ContactToPhase y 1 ∈ R0.UOp (ref1 idx) ∧ AtlasInChart (conjOpTuple R0).OY (J_aff_R0.f (ref1 idx, y)) (ref1 (chartSwap idx))) ∧
      (∀ idx y, y ∈ W idx →
        let R0bar := conjOpTuple R0; let J_rev_R0 := conjCalibratedAffineHom J_aff_R0
        let z := atlasCoord R0bar.phiY (J_aff_R0.f (ref1 idx, y)) (ref1 (chartSwap idx))
        conjVec z ∈ W (chartSwap idx) ∧ AtlasSame R0bar.OY R0bar.phiY (J_aff_R0.f (ref1 (chartSwap idx), conjVec z)) (ref1 idx, conjVec y) ∧
        AtlasSame R0.OY R0.phiY (J_rev_R0.f (ref1 (chartSwap idx), z)) (ref1 idx, y) ∧
        J_rev_R0.unit (ref1 (chartSwap idx)) (ref1 idx) z * J_aff_R0.unit (ref1 idx) (ref1 (chartSwap idx)) y = 1) := by
  intro N e ref1 chartSwap
  let R0bar := conjOpTuple R0; let J_rev_R0 := conjCalibratedAffineHom J_aff_R0
  have hR0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) R0bar := Complex.conj_ofReal Λ ▸ hConjAtlas.1 hR0
  have hA0 := (h4an_calObj hR0).1.1; have hA0bar := (h4an_calObj hR0bar).1.1
  have hCompJ : IsCalibratedAffineComparison (opToCalibratedAffine R0) (opToCalibratedAffine R0)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine R0)) J_aff_R0 J_rev_R0) :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR0) (Complex.conj_ofReal Λ ▸ h4an_57_conjObj h57 (Λ : ℂ) _ _ (h4an_calObj hR0)) (h4an_calObj hR0) hJR0.1 hJR0.2.1
  obtain ⟨_, Wid0, hWid0_n, _, hWid0_map, hWid0_us⟩ := h4an_fixed_mark_rigidity h57 (h4an_calObj hR0) (h4an_calObj hR0) hCompJ (h4an_id_comp (h4an_calObj hR0)) hJR0.2.2.1
  let B : Fin n0 → Set P9Pt := fun i => {y ∈ R0.UY i | y ∈ J_aff_R0.Vsrc i ∧ y ∈ J_rev_R0.Vtgt i ∧ f1ContactToPhase y 1 ∈ R0.UOp i ∧ AtlasIn R0.OY R0.phiY Wid0 (i, y)}
  have hB_o : ∀ i, IsOpen (B i) := fun i => isOpen_iff_mem_nhds.mpr fun y ⟨hyU, hyS, hyT, hyUOp, ⟨⟨j0, w0⟩, hSj0, hw0⟩⟩ => by
    have hPhiJ : ContinuousAt (R0.phiY i j0) y := (hA0.2.2.2.1 i j0).continuousOn.continuousAt ((hA0.2.1 i j0).1.mem_nhds hSj0.1)
    filter_upwards [(hA0.1 i).mem_nhds hyU, ((h4an_comp_vsrc hJR0.1).1 i).1.mem_nhds hyS, ((h4an_comp_vtgt hJR0.2.1).1 i).1.mem_nhds hyT,
      (h4an_cont_contactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually ((hR0.1.1 i).1.mem_nhds hyUOp),
      (hA0.2.1 i j0).1.mem_nhds hSj0.1, hPhiJ.eventually ((hWid0_n.1 j0).1.mem_nhds (hSj0.2.symm ▸ hw0))] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, ⟨(j0, R0.phiY i j0 z), ⟨h5, rfl⟩, h6⟩⟩
  have hB_cov : h4c2c_chartsCoverSky R0 0 id B := fun ab1 ab2 z => by
    obtain ⟨i, h1, h2, hIn⟩ := (h4an_modAt0 hR0).2.2.2.1 ab1 ab2 z; let σ := R0.modPatch i; let q := p1p1Coord (ab1, ab2) σ z
    have hSb : AtlasSame R0bar.OY R0bar.phiY (R0bar.Q 0 σ.2 σ.1 (conjAngular q)) (i, conjVec (atlasCoord R0.phiY (R0.Q 0 σ.1 σ.2 q) i)) :=
      h4an_conj_atlasSame_Q.mpr (by rw [h4an_conjVec_invol, show conjAngular (conjAngular q) = q from Prod.ext (star_star q.1) (star_star q.2)]; exact h4an_atlasSame_chart hIn)
    have hyS : atlasCoord R0.phiY (R0.Q 0 σ.1 σ.2 q) i ∈ J_aff_R0.Vsrc i := by
      have h := hSky_src σ.2 σ.1 (conjAngular q) i hSb.1; change conjVec (atlasCoord R0bar.phiY (R0bar.Q 0 σ.2 σ.1 (conjAngular q)) i) ∈ J_aff_R0.Vsrc i at h
      have hEq : atlasCoord R0bar.phiY (R0bar.Q 0 σ.2 σ.1 (conjAngular q)) i = conjVec (atlasCoord R0.phiY (R0.Q 0 σ.1 σ.2 q) i) := hSb.2
      rwa [hEq, h4an_conjVec_invol] at h
    obtain ⟨w_id, hSw, hw_id⟩ := hWid0_n.2 (R0.Q 0 σ.1 σ.2 q) ⟨σ.1, σ.2, q, rfl⟩
    exact ⟨i, h1, h2, hIn, h4an_atlasCoord_mem_U hA0 hIn, hyS, hSky_tgt σ.1 σ.2 q i hIn, h4an_skyUOp hR0 one_ne_zero hIn,
      ⟨w_id, h4an_atlasSame_trans hA0 (h4an_atlasSame_symm hA0 (h4an_atlasSame_chart hIn)) hSw, hw_id⟩⟩
  let W : Fin N → Set P9Pt := fun idx => {y ∈ B (e idx).1 | AtlasInChart R0bar.OY (J_aff_R0.f ((e idx).1, y)) (e idx).2 ∧ conjVec (atlasCoord R0bar.phiY (J_aff_R0.f ((e idx).1, y)) (e idx).2) ∈ B (e idx).2}
  refine ⟨W, fun idx => isOpen_iff_mem_nhds.mpr fun y ⟨hyB, hInJ, hCoord⟩ => ?_, fun idx _ h => h.1.1, fun ab1 ab2 z => ?_,
    fun idx y h => ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, by simpa [ref1, chartSwap] using h.2.1⟩, fun idx y ⟨hyB, hInJ, hzB⟩ => ?_⟩
  · let i := (e idx).1; let j := (e idx).2; obtain ⟨j0, hIn_j0, hDiff_j0⟩ := (h4an_comp_map hJR0.1).2 (i, y) hyB.2.1
    have hS0 := h4an_atlasSame_trans hA0bar (h4an_atlasSame_symm hA0bar (h4an_atlasSame_chart hIn_j0.self_of_nhds)) (h4an_atlasSame_chart hInJ)
    have hEq0 : R0bar.phiY j0 j (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) j0) = atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) j := hS0.2
    have hContPhi : ContinuousAt (fun z => conjVec (R0bar.phiY j0 j (atlasCoord R0bar.phiY (J_aff_R0.f (i, z)) j0))) y :=
      h4an_cont_conjVec.continuousAt.comp (ContinuousAt.comp (g := R0bar.phiY j0 j) (f := fun z => atlasCoord R0bar.phiY (J_aff_R0.f (i, z)) j0)
        ((hA0bar.2.2.2.1 j0 j).continuousOn.continuousAt ((hA0bar.2.1 j0 j).1.mem_nhds hS0.1)) hDiff_j0.continuousAt)
    filter_upwards [(hB_o i).mem_nhds hyB, hIn_j0, hDiff_j0.continuousAt.eventually ((hA0bar.2.1 j0 j).1.mem_nhds hS0.1),
      hContPhi.eventually ((hB_o j).mem_nhds (by change conjVec (R0bar.phiY j0 j (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) j0)) ∈ B j; rw [hEq0]; exact hCoord))] with z h1 h2 h3 h4
    have hSz := h4an_atlasSame_trans hA0bar (h4an_atlasSame_chart h2) (h4an_atlasSame_chart h3)
    exact ⟨h1, hSz.1, by rwa [show atlasCoord R0bar.phiY (J_aff_R0.f (i, z)) j = R0bar.phiY j0 j (atlasCoord R0bar.phiY (J_aff_R0.f (i, z)) j0) from hSz.2]⟩
  · obtain ⟨i, h1, h2, hIn_i, hBi⟩ := hB_cov ab1 ab2 z; let σ := R0.modPatch i; let q := p1p1Coord (ab1, ab2) σ z; let y := atlasCoord R0.phiY (R0.Q 0 σ.1 σ.2 q) i
    obtain ⟨r1, r2, hSkyJ⟩ := (h4an_comp_sky hJR0.1).self_of_nhds; obtain ⟨p0, hp0S, hp0V, hp0I⟩ := (hSkyJ σ.1 σ.2 q).1
    set a' := (r1 σ.1 q.1).1; set b' := (r2 σ.2 q.2).1; set z' := ((r1 σ.1 q.1).2, (r2 σ.2 q.2).2)
    have hB0 : J_aff_R0.base 0 = 0 := hJR0.1.2.1; rw [hB0] at hp0I
    have hSameImg := h4an_atlasSame_trans hA0bar ((h4an_comp_map hJR0.1).1 (i, y) p0 hBi.2.1 hp0V (h4an_atlasSame_trans hA0 (h4an_atlasSame_symm hA0 (h4an_atlasSame_chart hIn_i)) hp0S)) hp0I
    obtain ⟨j, hj1, hj2, hIn_j, hBj⟩ := hB_cov b' a' (conjAngular z'); let τ := R0.modPatch j; let q' := p1p1Coord (b', a') τ (conjAngular z')
    have hSj_orig := h4an_atlasSame_trans hA0 ((h4an_calObj hR0).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4an_p1p1Same_coord hj1 hj2)) (h4an_atlasSame_chart hIn_j)
    have hSF := h4an_atlasSame_trans hA0bar hSameImg (h4an_conj_atlasSame_Q.mpr (by rw [h4an_conjVec_invol]; exact hSj_orig))
    refine ⟨e.symm (i, j), by simpa [ref1] using h1, by simpa [ref1] using h2, by simpa [ref1] using hIn_i, ?_⟩
    dsimp only [W, ref1]; rw [Equiv.apply_symm_apply]; refine ⟨hBi, hSF.1, ?_⟩
    have hEq : atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) j = conjVec (atlasCoord R0.phiY (R0.Q 0 τ.1 τ.2 q') j) := hSF.2; rw [hEq, h4an_conjVec_invol]; exact hBj
  · let i := (e idx).1; let j := (e idx).2; let z := atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) j
    have hzSrc : z ∈ J_rev_R0.Vsrc j := hzB.2.1; have hCompM : y ∈ (h4CompAffHom (opToCalibratedAffine R0bar) J_aff_R0 J_rev_R0).Vsrc i := ⟨hyB.2.1, j, hInJ, hzSrc⟩
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := (hWid0_map _ _ hyB.2.2.2.2).mpr ⟨(i, y), h4an_atlasSame_refl hA0 hyB.1, hyB.1, h4an_atlasSame_refl hA0 hyB.1⟩
    have hComp_f : AtlasSame R0.OY R0.phiY ((h4CompAffHom (opToCalibratedAffine R0bar) J_aff_R0 J_rev_R0).f (i, y)) (J_rev_R0.f (j, z)) := by
      have hEx := hCompM.2; rw [h4an_compAff_f hEx]
      exact (h4an_comp_map hJR0.2.1).1 _ (j, z) hEx.choose_spec.2 hzSrc (h4an_atlasSame_trans hA0bar (h4an_atlasSame_symm hA0bar (h4an_atlasSame_chart hEx.choose_spec.1)) (h4an_atlasSame_chart hInJ))
    have hComp_eq : AtlasSame R0.OY R0.phiY ((h4CompAffHom (opToCalibratedAffine R0bar) J_aff_R0 J_rev_R0).f (i, y)) (i, y) :=
      h4an_atlasSame_trans hA0 ((h4an_comp_map hCompJ).1 (i, y) p1 hCompM hp1V hp1S) hp1I
    have hRevSame : AtlasSame R0.OY R0.phiY (J_rev_R0.f (j, z)) (i, y) := h4an_atlasSame_trans hA0 (h4an_atlasSame_symm hA0 hComp_f) hComp_eq
    have hAffSame : AtlasSame R0bar.OY R0bar.phiY (J_aff_R0.f (j, conjVec z)) (i, conjVec y) := h4an_conj_atlasSame_J.mpr (by rw [h4an_conjVec_invol, h4an_conjVec_invol]; exact hRevSame)
    have hUnit1 : J_rev_R0.unit j i z * J_aff_R0.unit i j y = 1 := by
      have hUs := (hWid0_us i i i y y hCompM hyB.1 hyB.2.2.2.2 (h4an_atlasSame_refl hA0 hyB.1) hComp_eq.1 (by change y ∈ (opToCalibratedAffine R0).O i i; rw [(hA0.2.2.1 i).1]; exact hyB.1)).1
      have hC1 : R0.cY i i y = 1 := (h4an_calObj hR0).1.2.1.1.2.1 i y hyB.1; have hEx := hCompM.2
      have hCu : (h4CompAffHom (opToCalibratedAffine R0bar) J_aff_R0 J_rev_R0).unit i i y = J_rev_R0.unit hEx.choose i (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose) * J_aff_R0.unit i hEx.choose y := h4an_compAff_unit hEx
      have hS1 := h4an_atlasSame_trans hA0bar (h4an_atlasSame_symm hA0bar (h4an_atlasSame_chart hEx.choose_spec.1)) (h4an_atlasSame_chart hInJ)
      have hComp_f_ex : (h4CompAffHom (opToCalibratedAffine R0bar) J_aff_R0 J_rev_R0).f (i, y) = J_rev_R0.f (hEx.choose, atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose) := h4an_compAff_f hEx
      have hIn_comp : AtlasInChart R0.OY (J_rev_R0.f (hEx.choose, atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose)) i := by rw [← hComp_f_ex]; exact hComp_eq.1
      have hCocR := (h4an_comp_coc hJR0.2.1 hEx.choose j i i _ z hEx.choose_spec.2 hzSrc hS1 hIn_comp hRevSame.1).1
      have hCocA := (h4an_comp_coc hJR0.1 i i hEx.choose j y y hyB.2.1 hyB.2.1 (h4an_atlasSame_refl hA0 hyB.1) hEx.choose_spec.1 hInJ).1
      have hC2 : R0.cY i i (atlasCoord R0.phiY (J_rev_R0.f (hEx.choose, atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose)) i) = 1 := (h4an_calObj hR0).1.2.1.1.2.1 i _ (h4an_atlasCoord_mem_U hA0 hIn_comp)
      change J_rev_R0.unit j i z * R0bar.cY hEx.choose j (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose) =
        R0.cY i i (atlasCoord R0.phiY (J_rev_R0.f (hEx.choose, atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose)) i) *
          J_rev_R0.unit hEx.choose i (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose) at hCocR
      rw [hC2, one_mul] at hCocR
      change J_aff_R0.unit i j y * R0.cY i i y = R0bar.cY hEx.choose j (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose) * J_aff_R0.unit i hEx.choose y at hCocA
      rw [hC1, mul_one] at hCocA
      have hEqU : J_rev_R0.unit hEx.choose i (atlasCoord R0bar.phiY (J_aff_R0.f (i, y)) hEx.choose) * J_aff_R0.unit i hEx.choose y = J_rev_R0.unit j i z * J_aff_R0.unit i j y := by
        rw [← hCocR, mul_assoc, ← hCocA]
      rw [← hEqU, ← hCu]; change (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine R0)) J_aff_R0 J_rev_R0).unit i i y = 1
      simpa [idCalibratedAffineHom, show (opToCalibratedAffine R0).c i i y = 1 from hC1] using hUs.symm
    refine ⟨?_, by simpa [ref1, chartSwap] using hAffSame, by simpa [ref1, chartSwap] using hRevSame, by simpa [ref1, chartSwap] using hUnit1⟩
    simp only [W, chartSwap, ref1, Equiv.apply_symm_apply]; refine ⟨hzB, hAffSame.1, ?_⟩
    have hEqC : atlasCoord R0bar.phiY (J_aff_R0.f (j, conjVec z)) i = conjVec y := hAffSame.2; rw [hEqC, h4an_conjVec_invol]; exact hyB

private lemma h4an_step5_J_aff_R
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1) (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {n0 N : ℕ} {R0 : IndependentOperatorTuple (Fin n0)} {J_aff_0 : CalibratedAffineHom (Fin n0) (Fin n0)}
    {ref1 : Fin N → Fin n0} {chartSwap : Fin N → Fin N} {W : Fin N → Set P9Pt} (QR : H4C2cChosenRefinement (Λ : ℂ) R0 ref1 W)
    (hR0 : IsIndependentOperatorObjectV2 (Λ : ℂ) R0) (hJ0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R0) J_aff_0)
    (hW_sub : ∀ idx, W idx ⊆ R0.UY (ref1 idx))
    (hW_mem : ∀ idx y, y ∈ W idx → y ∈ J_aff_0.Vsrc (ref1 idx) ∧ y ∈ (conjCalibratedAffineHom J_aff_0).Vtgt (ref1 idx) ∧ AtlasInChart (conjOpTuple R0).OY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx)))
    (hW_sym : ∀ idx y, y ∈ W idx →
      let R0bar := conjOpTuple R0; let z := atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx))
      conjVec z ∈ W (chartSwap idx) ∧ AtlasSame R0bar.OY R0bar.phiY (J_aff_0.f (ref1 (chartSwap idx), conjVec z)) (ref1 idx, conjVec y)) :
    let R := QR.object; let Rbar := conjOpTuple R; let R0bar := conjOpTuple R0
    let J_aff_R := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine R0)) (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)
    let J_rev_R := conjCalibratedAffineHom J_aff_R
    J_aff_R.base = J_aff_0.base ∧ IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
    (∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx) ∧ (∀ idx y, y ∈ W idx → y ∈ J_rev_R.Vtgt idx) ∧
    (∀ idx1 idx2 y, y ∈ W idx1 → AtlasInChart Rbar.OY (J_aff_R.f (idx1, y)) idx2 →
      AtlasInChart R0bar.OY (J_aff_0.f (ref1 idx1, y)) (ref1 idx2) ∧ atlasCoord Rbar.phiY (J_aff_R.f (idx1, y)) idx2 = atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx1, y)) (ref1 idx2) ∧ J_aff_R.unit idx1 idx2 y = J_aff_0.unit (ref1 idx1) (ref1 idx2) y) ∧
    (∀ idx y, y ∈ W idx → let z := atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx))
      AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧ AtlasSame R.OY R.phiY (J_rev_R.f (idx, conjVec y)) (chartSwap idx, conjVec z) ∧ J_aff_R.unit idx (chartSwap idx) y = J_aff_0.unit (ref1 idx) (ref1 (chartSwap idx)) y) := by
  intro R Rbar R0bar J_aff_R J_rev_R
  have hR0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) R0bar := Complex.conj_ofReal Λ ▸ hConjAtlas.1 hR0
  have hR : IsIndependentOperatorObjectV2 (Λ : ℂ) R := QR.independent; have hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar := Complex.conj_ofReal Λ ▸ hConjAtlas.1 hR
  have hA0 := (h4an_calObj hR0).1.1; have hA0bar := (h4an_calObj hR0bar).1.1; have hARbar := (h4an_calObj hRbar).1.1
  have hJR_base : J_aff_R.base = J_aff_0.base := funext fun x => by simp [J_aff_R, h4CompAffHom, QR.fromBase, h4an_base_conjId QR.toHom QR.toBase]
  have hJR_comp : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff_R :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hR0bar) (h4an_calObj hRbar)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hR0) (h4an_calObj hR0bar) QR.backward hJ0.1) (h4an_57_conjComp h57 _ _ _ _ _ QR.forward)
  have hJR_rev : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine R)) (opToCalibratedAffine R) J_rev_R := by
    have h1 : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine R))
        (conjCalibratedAffineTuple (conjCalibratedAffineTuple (opToCalibratedAffine R))) J_rev_R :=
      h4an_57_conjComp h57 _ _ (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff_R hJR_comp
    rw [h4an_57_conjTupleInvol h57 _ (opToCalibratedAffine R)] at h1; exact h1
  have hJR_real : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R :=
    ⟨hJR_comp, hJR_rev,
      by filter_upwards [hJ0.2.2.1] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJR_base] using hx,
      by filter_upwards [hJ0.2.2.2] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJR_base] using hx⟩
  have hSelf0 : ∀ k y, y ∈ R0.UY k → y ∈ R0.OY k k ∧ R0.phiY k k y = y := fun k y hy => ⟨by change y ∈ (opToCalibratedAffine R0).O k k; rwa [(hA0.2.2.1 k).1], (hA0.2.2.1 k).2 y hy⟩
  have hToSrcW : ∀ idx u, u ∈ W idx → u ∈ QR.toHom.Vsrc (ref1 idx) := fun idx u hu => by
    rw [QR.toSrc]; exact ⟨hW_sub idx hu, idx, (hSelf0 _ _ (hW_sub idx hu)).1, by rwa [(hSelf0 _ _ (hW_sub idx hu)).2]⟩
  have hStep1 : ∀ idx y (hy : y ∈ W idx),
      ∃ hMem1 : y ∈ (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).Vsrc idx,
        AtlasSame R0bar.OY R0bar.phiY ((h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).f (idx, y)) (J_aff_0.f (ref1 idx, y)) := fun idx y hy => by
    have hMem1 : y ∈ (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).Vsrc idx :=
      ⟨by rwa [QR.fromSrc], ref1 idx, by change AtlasInChart R0.OY (QR.fromHom.f (idx, y)) (ref1 idx); rw [QR.fromMap]; exact (hSelf0 _ _ (hW_sub idx hy)).1,
       by change R0.phiY (QR.fromHom.f (idx, y)).1 (ref1 idx) (QR.fromHom.f (idx, y)).2 ∈ J_aff_0.Vsrc (ref1 idx); rw [QR.fromMap]; dsimp only; rw [(hSelf0 _ _ (hW_sub idx hy)).2]; exact (hW_mem idx y hy).1⟩
    have hEx := hMem1.2; refine ⟨hMem1, ?_⟩
    have hF : (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).f (idx, y) = J_aff_0.f (hEx.choose, atlasCoord R0.phiY (ref1 idx, y) hEx.choose) := by rw [h4an_compAff_f hEx]; simp only [QR.fromMap]; rfl
    rw [hF]; exact (h4an_comp_map hJ0.1).1 _ (ref1 idx, y) (by simpa [QR.fromMap, opToCalibratedAffine] using hEx.choose_spec.2) (hW_mem idx y hy).1
      (h4an_atlasSame_symm hA0 (h4an_atlasSame_chart (by simpa [AtlasInChart, QR.fromMap] using hEx.choose_spec.1)))
  have hJR_src_all : ∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx := fun idx y hy => by
    obtain ⟨hMem1, hSame1⟩ := hStep1 idx y hy; have hS2 := h4an_atlasSame_trans hA0bar hSame1 (h4an_atlasSame_chart (hW_mem idx y hy).2.2)
    refine ⟨hMem1, ref1 (chartSwap idx), hS2.1, ?_⟩; change conjVec (atlasCoord R0bar.phiY _ (ref1 (chartSwap idx))) ∈ QR.toHom.Vsrc (ref1 (chartSwap idx))
    have hEqC : atlasCoord R0bar.phiY ((h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).f (idx, y)) (ref1 (chartSwap idx)) = atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx)) := hS2.2
    rw [hEqC]; exact hToSrcW (chartSwap idx) _ (hW_sym idx y hy).1
  have hJR_tgt_all : ∀ idx y, y ∈ W idx → y ∈ J_rev_R.Vtgt idx := fun idx y hy => by
    change conjVec y ∈ J_aff_R.Vtgt idx; have hWz := (hW_sym idx y hy).1; have hSz := (hW_sym idx y hy).2
    obtain ⟨q1, hq1S, hq1V, hq1I⟩ := h4an_comp_fwd hJ0.1 (ref1 (chartSwap idx), conjVec (atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx)))) (ref1 idx, conjVec y)
      ⟨(ref1 (chartSwap idx), _), h4an_atlasSame_refl hA0 (hW_sub (chartSwap idx) hWz), (hW_mem (chartSwap idx) _ hWz).1, hSz⟩
    have hyT' : conjVec y ∈ J_aff_0.Vtgt (ref1 idx) := by simpa [conjCalibratedAffineHom, conjAtlasSets, h4an_conjVec_invol] using (hW_mem idx y hy).2.1
    have hS_inv := h4an_atlasSame_trans hA0 ((h4an_comp_inv hJ0.1).1 (ref1 idx, conjVec y) q1 hyT' hq1V hq1S) hq1I
    have hMem_tgt : conjVec y ∈ (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).Vtgt (ref1 idx) :=
      ⟨hyT', ref1 (chartSwap idx), hS_inv.1, by rw [QR.fromTgt]; have hEq : atlasCoord (opToCalibratedAffine R0).phi (J_aff_0.fInv (ref1 idx, conjVec y)) (ref1 (chartSwap idx)) = conjVec (atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx))) := hS_inv.2; rw [hEq]; exact hToSrcW (chartSwap idx) _ hWz⟩
    have hy_U0bar : conjVec y ∈ (opToCalibratedAffine R0bar).U (ref1 idx) := by
      change conjVec (conjVec y) ∈ R0.UY (ref1 idx); rw [h4an_conjVec_invol]; exact hW_sub idx hy
    have hSelfB : conjVec y ∈ R0bar.OY (ref1 idx) (ref1 idx) ∧ R0bar.phiY (ref1 idx) (ref1 idx) (conjVec y) = conjVec y :=
      ⟨by change conjVec y ∈ (opToCalibratedAffine R0bar).O (ref1 idx) (ref1 idx); rw [(hA0bar.2.2.1 (ref1 idx)).1]; exact hy_U0bar,
       (hA0bar.2.2.1 (ref1 idx)).2 (conjVec y) hy_U0bar⟩
    refine ⟨by simpa [conjCalibratedAffineHom, conjAtlasSets, QR.toTgt, h4an_conjVec_invol] using hy, ref1 idx,
      by change AtlasInChart R0bar.OY ((conjCalibratedAffineHom QR.toHom).fInv (idx, conjVec y)) (ref1 idx); simpa [AtlasInChart, conjCalibratedAffineHom, QR.toInv, conjAtlasPt, h4an_conjVec_invol] using hSelfB.1, ?_⟩
    have hEq : atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine R0)).phi ((conjCalibratedAffineHom QR.toHom).fInv (idx, conjVec y)) (ref1 idx) = conjVec y := by
      change atlasCoord R0bar.phiY ((conjCalibratedAffineHom QR.toHom).fInv (idx, conjVec y)) (ref1 idx) = conjVec y
      simpa [conjCalibratedAffineHom, QR.toInv, conjAtlasPt, atlasCoord, h4an_conjVec_invol] using hSelfB.2
    rwa [hEq]
  have hToB : IsCalibratedAffineComparison (opToCalibratedAffine R0bar) (opToCalibratedAffine Rbar) (conjCalibratedAffineHom QR.toHom) := h4an_57_conjComp h57 _ _ _ _ _ QR.forward
  have hJR_f_agree : ∀ idx1 idx2 y, y ∈ W idx1 → AtlasInChart Rbar.OY (J_aff_R.f (idx1, y)) idx2 →
      AtlasInChart R0bar.OY (J_aff_0.f (ref1 idx1, y)) (ref1 idx2) ∧ atlasCoord Rbar.phiY (J_aff_R.f (idx1, y)) idx2 = atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx1, y)) (ref1 idx2) ∧ J_aff_R.unit idx1 idx2 y = J_aff_0.unit (ref1 idx1) (ref1 idx2) y := by
    intro idx1 idx2 y hy hIn2; have hyS := (hW_mem idx1 y hy).1; obtain ⟨hMem1, hSame1⟩ := hStep1 idx1 y hy
    have hSrc := hJR_src_all idx1 y hy; have hEx1 := hSrc.1.2; have hEx2 := hSrc.2
    have hEx1_v : atlasCoord R0.phiY (ref1 idx1, y) hEx1.choose ∈ J_aff_0.Vsrc hEx1.choose := by simpa [QR.fromMap, opToCalibratedAffine] using hEx1.choose_spec.2
    have hF1_eq : (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).f (idx1, y) = J_aff_0.f (hEx1.choose, atlasCoord R0.phiY (ref1 idx1, y) hEx1.choose) := by rw [h4an_compAff_f hEx1]; simp only [QR.fromMap]; rfl
    have hF_R : J_aff_R.f (idx1, y) = (conjCalibratedAffineHom QR.toHom).f (hEx2.choose, atlasCoord R0bar.phiY ((h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).f (idx1, y)) hEx2.choose) := h4an_compAff_f hEx2
    rw [hF_R] at hIn2 ⊢; let w2 := atlasCoord R0bar.phiY ((h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_0).f (idx1, y)) hEx2.choose
    let z2 := atlasCoord Rbar.phiY ((conjCalibratedAffineHom QR.toHom).f (hEx2.choose, w2)) idx2
    have hz2_W : conjVec z2 ∈ W idx2 := by have hU : conjVec z2 ∈ QR.object.UY idx2 := h4an_atlasCoord_mem_U hARbar hIn2; rwa [QR.chart] at hU
    obtain ⟨q2, hq2S, hq2V, hq2I⟩ := h4an_comp_fwd hToB (hEx2.choose, w2) (idx2, z2) ⟨(hEx2.choose, w2), h4an_atlasSame_refl hA0bar (((h4an_comp_vsrc hToB).1 hEx2.choose).2 hEx2.choose_spec.2), hEx2.choose_spec.2, h4an_atlasSame_chart hIn2⟩
    have hSameTo : AtlasSame R0bar.OY R0bar.phiY (ref1 idx2, z2) (hEx2.choose, w2) := by
      have h1 : AtlasSame R0bar.OY R0bar.phiY ((conjCalibratedAffineHom QR.toHom).fInv (idx2, z2)) (hEx2.choose, w2) :=
        h4an_atlasSame_trans hA0bar ((h4an_comp_inv hToB).1 (idx2, z2) q2 (by simpa [conjCalibratedAffineHom, conjAtlasSets, QR.toTgt] using hz2_W) hq2V hq2S) hq2I
      simpa [conjCalibratedAffineHom, QR.toInv, conjAtlasPt, h4an_conjVec_invol] using h1
    have hS_w2 := h4an_atlasSame_trans hA0bar (h4an_atlasSame_symm hA0bar hSame1) (h4an_atlasSame_chart hEx2.choose_spec.1)
    have hS_fin := h4an_atlasSame_trans hA0bar hS_w2 (h4an_atlasSame_symm hA0bar hSameTo)
    refine ⟨hS_fin.1, hS_fin.2.symm, ?_⟩
    have hU_R : J_aff_R.unit idx1 idx2 y = (conjCalibratedAffineHom QR.toHom).unit hEx2.choose idx2 w2 * (J_aff_0.unit hEx1.choose hEx2.choose (atlasCoord R0.phiY (ref1 idx1, y) hEx1.choose) * QR.fromHom.unit idx1 hEx1.choose y) := by
      dsimp only [J_aff_R]; rw [h4an_compAff_unit hEx2, h4an_compAff_unit hEx1]; simp only [QR.fromMap]; rfl
    have hEx2_in1 : AtlasInChart R0bar.OY (J_aff_0.f (hEx1.choose, atlasCoord R0.phiY (ref1 idx1, y) hEx1.choose)) hEx2.choose := by rw [← hF1_eq]; exact hEx2.choose_spec.1
    have hCoc1 := (h4an_comp_coc hJ0.1 (ref1 idx1) hEx1.choose hEx2.choose hEx2.choose y (atlasCoord R0.phiY (ref1 idx1, y) hEx1.choose) hyS hEx1_v (h4an_atlasSame_chart (by simpa [AtlasInChart, QR.fromMap] using hEx1.choose_spec.1)) hS_w2.1 hEx2_in1).1
    have hCoc2 := (h4an_comp_coc hJ0.1 (ref1 idx1) (ref1 idx1) hEx2.choose (ref1 idx2) y y hyS hyS (h4an_atlasSame_refl hA0 (hW_sub idx1 hy)) hS_w2.1 hS_fin.1).1
    have hC1_id : R0bar.cY hEx2.choose hEx2.choose (atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx1, y)) hEx2.choose) = 1 := (h4an_calObj hR0bar).1.2.1.1.2.1 hEx2.choose _ (h4an_atlasCoord_mem_U hA0bar hS_w2.1)
    have hC2_id : R0.cY (ref1 idx1) (ref1 idx1) y = 1 := (h4an_calObj hR0).1.2.1.1.2.1 (ref1 idx1) y (hW_sub idx1 hy)
    change _ = R0bar.cY hEx2.choose hEx2.choose (atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx1, y)) hEx2.choose) * _ at hCoc1; rw [hC1_id, one_mul] at hCoc1
    change _ * R0.cY (ref1 idx1) (ref1 idx1) y = _ at hCoc2; rw [hC2_id, mul_one] at hCoc2
    have hToU : (conjCalibratedAffineHom QR.toHom).unit hEx2.choose idx2 w2 = R0bar.cY hEx2.choose (ref1 idx2) w2 := by
      simp [conjCalibratedAffineHom, QR.toUnit, R0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
    have hCoc1' : J_aff_0.unit hEx1.choose hEx2.choose (atlasCoord R0.phiY (ref1 idx1, y) hEx1.choose) * R0.cY (ref1 idx1) hEx1.choose y = J_aff_0.unit (ref1 idx1) hEx2.choose y := hCoc1
    have hCoc2' : J_aff_0.unit (ref1 idx1) (ref1 idx2) y = R0bar.cY hEx2.choose (ref1 idx2) (atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx1, y)) hEx2.choose) * J_aff_0.unit (ref1 idx1) hEx2.choose y := hCoc2
    have hw2_eq : w2 = atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx1, y)) hEx2.choose := hS_w2.2.symm
    rw [hU_R, QR.fromUnit, hCoc1', hToU, hw2_eq, ← hCoc2']
  refine ⟨hJR_base, hJR_real, hJR_src_all, hJR_tgt_all, hJR_f_agree, fun idx y hy => ?_⟩
  let z := atlasCoord R0bar.phiY (J_aff_0.f (ref1 idx, y)) (ref1 (chartSwap idx)); have hWz := (hW_sym idx y hy).1
  obtain ⟨_, hSame1⟩ := hStep1 idx y hy; have hEx2 := (hJR_src_all idx y hy).2
  have hF1 := h4an_atlasSame_trans hA0bar hSame1 (h4an_atlasSame_chart (hW_mem idx y hy).2.2)
  have hz_RbarU : z ∈ Rbar.UY (chartSwap idx) := by show conjVec z ∈ QR.object.UY (chartSwap idx); rw [QR.chart]; exact hWz
  obtain ⟨p2, hp2S, hp2V, hp2I⟩ := h4an_comp_bwd hToB (ref1 (chartSwap idx), z) (chartSwap idx, z)
    ⟨(chartSwap idx, z), h4an_atlasSame_refl hARbar hz_RbarU, by simpa [conjCalibratedAffineHom, conjAtlasSets, QR.toTgt] using hWz,
      by simpa [conjCalibratedAffineHom, QR.toInv, conjAtlasPt, h4an_conjVec_invol] using h4an_atlasSame_refl hA0bar (show z ∈ (opToCalibratedAffine R0bar).U (ref1 (chartSwap idx)) from hW_sub (chartSwap idx) hWz)⟩
  have hIn0 : AtlasInChart Rbar.OY (J_aff_R.f (idx, y)) (chartSwap idx) := by
    rw [h4an_compAff_f hEx2]; exact (h4an_atlasSame_trans hARbar ((h4an_comp_map hToB).1 _ p2 hEx2.choose_spec.2 hp2V (h4an_atlasSame_trans hA0bar (h4an_atlasSame_symm hA0bar (h4an_atlasSame_chart hEx2.choose_spec.1)) (h4an_atlasSame_trans hA0bar hF1 hp2S))) hp2I).1
  have hAg := hJR_f_agree idx (chartSwap idx) y hy hIn0; have hAffSame : AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) := ⟨hIn0, hAg.2.1⟩
  exact ⟨hAffSame, h4an_conj_atlasSame_J.mp hAffSame, hAg.2.2⟩

private lemma h4an_restrict_quant
    {Λ : ℝ} {n0 N : ℕ} {R0 : IndependentOperatorTuple (Fin n0)} {J_aff_R0 : CalibratedAffineHom (Fin n0) (Fin n0)}
    {comp_R0 : OpPhysicalComparison (Fin n0) (Fin n0)} {ref1 : Fin N → Fin n0} {W : Fin N → Set P9Pt}
    (QR : H4C2cChosenRefinement (Λ : ℂ) R0 ref1 W)
    (hR0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple R0))
    (hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple QR.object))
    (hJR0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R0) J_aff_R0) (hW_sub : ∀ idx, W idx ⊆ R0.UY (ref1 idx))
    (hW_v : ∀ idx y, y ∈ W idx → y ∈ J_aff_R0.Vsrc (ref1 idx) ∧ y ∈ (conjCalibratedAffineHom J_aff_R0).Vtgt (ref1 idx))
    (hQR_OY : ∀ a b, QR.object.OY a b = {y | y ∈ R0.OY (ref1 a) (ref1 b) ∧ y ∈ W a ∧ R0.phiY (ref1 a) (ref1 b) y ∈ W b})
    (hQR_OOp : ∀ a b, QR.object.OOp a b = {q | q ∈ R0.OOp (ref1 a) (ref1 b) ∧ f1PhaseToContact q ∈ QR.object.OY a b})
    (hQR_O3Op : ∀ a b c, QR.object.O3Op a b c = {q | q ∈ R0.O3Op (ref1 a) (ref1 b) (ref1 c) ∧ q ∈ QR.object.OOp a b ∧ f1ContactSymplect (QR.object.phiY a b) (QR.object.cY a b) q ∈ QR.object.OOp b c ∧ q ∈ QR.object.OOp a c})
    (hQR_cY : ∀ a b, QR.object.cY a b = R0.cY (ref1 a) (ref1 b)) (hQR_phiOp : ∀ a b, QR.object.phiOp a b = R0.phiOp (ref1 a) (ref1 b))
    (hQR_COp : ∀ a b c, QR.object.COp a b c = R0.COp (ref1 a) (ref1 b) (ref1 c))
    (J_aff_R : CalibratedAffineHom (Fin N) (Fin N)) (hJR : IsCalibratedAffineRealityInvolution (opToCalibratedAffine QR.object) J_aff_R)
    (hJR_src_all : ∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx) (hJR_tgt_all : ∀ idx y, y ∈ W idx → y ∈ (conjCalibratedAffineHom J_aff_R).Vtgt idx)
    (hJR_f_agree : ∀ idx1 idx2 y, y ∈ W idx1 → AtlasInChart (conjOpTuple QR.object).OY (J_aff_R.f (idx1, y)) idx2 →
      AtlasInChart (conjOpTuple R0).OY (J_aff_R0.f (ref1 idx1, y)) (ref1 idx2) ∧
      atlasCoord (conjOpTuple QR.object).phiY (J_aff_R.f (idx1, y)) idx2 = atlasCoord (conjOpTuple R0).phiY (J_aff_R0.f (ref1 idx1, y)) (ref1 idx2) ∧
      J_aff_R.unit idx1 idx2 y = J_aff_R0.unit (ref1 idx1) (ref1 idx2) y)
    (hComp0_k : ∀ i j, f1IsSheafLocalOpMap ((conjOpTuple R0).UOp i) (opCompDtgt (conjOpTuple R0) R0 (conjCalibratedAffineHom J_aff_R0) i j)
      (comp_R0.kOp i j) (opCompPhaseMap (conjOpTuple R0) (conjCalibratedAffineHom J_aff_R0) i j))
    (hComp0_ov : ∀ i1 i2 j1 j2, let D := opCompDov (conjOpTuple R0) R0 (conjCalibratedAffineHom J_aff_R0) i1 i2 j1 j2
      f1ZIsAnalytic 0 D (comp_R0.TOp i1 i2 j1 j2) ∧ f1FirstUnitClass D (comp_R0.TOp i1 i2 j1 j2) ∧
      f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 (comp_R0.TOp i1 i2 j1 j2)) (comp_R0.TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn D (f1ZProd 0 0 (comp_R0.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp_R0.TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple R0).UOp i2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ D →
        MapsTo (fun q => opCompPhaseMap (conjOpTuple R0) (conjCalibratedAffineHom J_aff_R0) i2 j2 (f1ContactSymplect (R0.phiY j1 j2) (R0.cY j1 j2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (comp_R0.kOp i1 j1 ((conjOpTuple R0).phiOp i1 i2 P))
          (f1ZProd m 0 (f1ZProd 0 m (comp_R0.TOp i1 i2 j1 j2) (R0.phiOp j1 j2 (comp_R0.kOp i2 j2 P))) (f1ZAdjoint 0 (comp_R0.TOp i1 i2 j1 j2))))
    (hComp0_d3 : ∀ i1 i2 i3 j1 j2 j3, g5SatisfiesBothAssocDescent (opCompD3 (conjOpTuple R0) R0 (conjCalibratedAffineHom J_aff_R0) i1 i2 i3 j1 j2 j3)
      (comp_R0.kOp i1 j1) (R0.phiOp j1 j2) (comp_R0.TOp i1 i2 j1 j2) (comp_R0.TOp i2 i3 j2 j3) (comp_R0.TOp i1 i3 j1 j3) (R0.COp j1 j2 j3) ((conjOpTuple R0).COp i1 i2 i3)) :
    let R := QR.object; let Rbar := conjOpTuple R; let J_rev_R := conjCalibratedAffineHom J_aff_R
    h4c2cIsQuantizedOperatorArrow Rbar R 1 (fun _ => 1) id id J_rev_R 1 (fun a b => comp_R0.kOp (ref1 a) (ref1 b)) ∧
    h4c2cHasOperatorOverlapUnits Rbar R J_rev_R (fun a b => comp_R0.kOp (ref1 a) (ref1 b)) (fun a b c d => comp_R0.TOp (ref1 a) (ref1 b) (ref1 c) (ref1 d)) := by
  intro R Rbar J_rev_R; let R0bar := conjOpTuple R0; let J_rev_R0 := conjCalibratedAffineHom J_aff_R0
  have hR := QR.independent; have hA0bar := (h4an_calObj hR0bar).1.1; have hAR := (h4an_calObj hR).1.1; have hARbar := (h4an_calObj hRbar).1.1
  have hR_phi : ∀ a b, R.phiY a b = R0.phiY (ref1 a) (ref1 b) := QR.phi
  have hR_cY : ∀ a b, R.cY a b = R0.cY (ref1 a) (ref1 b) := hQR_cY
  have hR_phiOp : ∀ a b, R.phiOp a b = R0.phiOp (ref1 a) (ref1 b) := hQR_phiOp
  have hR_COp : ∀ a b c, R.COp a b c = R0.COp (ref1 a) (ref1 b) (ref1 c) := hQR_COp
  have hPhase_eq : ∀ idx1 idx2 q, f1PhaseToContact q ∈ W idx2 → AtlasInChart Rbar.OY (J_rev_R.fInv (idx2, f1PhaseToContact q)) idx1 →
      AtlasInChart R0bar.OY (J_rev_R0.fInv (ref1 idx2, f1PhaseToContact q)) (ref1 idx1) ∧
      opCompPhaseMap Rbar J_rev_R idx1 idx2 q = opCompPhaseMap R0bar J_rev_R0 (ref1 idx1) (ref1 idx2) q := by
    intro idx1 idx2 q hyW hInInv; let y := f1PhaseToContact q; let z1 := atlasCoord Rbar.phiY (J_rev_R.fInv (idx2, y)) idx1
    have hz1W : conjVec z1 ∈ W idx1 := by have hU : conjVec z1 ∈ QR.object.UY idx1 := h4an_atlasCoord_mem_U hARbar hInInv; rwa [QR.chart] at hU
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := h4an_comp_bwd hJR.2.1 (idx1, z1) (idx2, y)
      ⟨(idx2, y), h4an_atlasSame_refl hAR (show y ∈ R.UY idx2 by rw [QR.chart]; exact hyW), hJR_tgt_all idx2 y hyW, h4an_atlasSame_chart hInInv⟩
    have hSameFwd : AtlasSame R.OY R.phiY (J_rev_R.f (idx1, z1)) (idx2, y) := h4an_atlasSame_trans hAR ((h4an_comp_map hJR.2.1).1 (idx1, z1) p1 (hJR_src_all idx1 _ hz1W) hp1V hp1S) hp1I
    have hSameFwd_aff : AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx1, conjVec z1)) (idx2, conjVec y) := h4an_conj_atlasSame_J.mpr (by rw [h4an_conjVec_invol, h4an_conjVec_invol]; exact hSameFwd)
    obtain ⟨hIn0_aff, hCoord0_aff, hUnit0_aff⟩ := hJR_f_agree idx1 idx2 (conjVec z1) hz1W hSameFwd_aff.1
    have hSame0_fwd : AtlasSame R0.OY R0.phiY (J_rev_R0.f (ref1 idx1, z1)) (ref1 idx2, y) := by
      have h1 : AtlasSame R0bar.OY R0bar.phiY (J_aff_R0.f (ref1 idx1, conjVec z1)) (ref1 idx2, conjVec y) := ⟨hIn0_aff, hCoord0_aff.symm.trans hSameFwd_aff.2⟩
      have h2 := h4an_conj_atlasSame_J.mp h1; rwa [h4an_conjVec_invol, h4an_conjVec_invol] at h2
    obtain ⟨r0, hr0S, hr0V, hr0I⟩ := h4an_comp_fwd hJR0.2.1 (ref1 idx1, z1) (ref1 idx2, y)
      ⟨(ref1 idx1, z1), h4an_atlasSame_refl hA0bar (show z1 ∈ (opToCalibratedAffine R0bar).U (ref1 idx1) from hW_sub idx1 hz1W), (hW_v idx1 _ hz1W).1, hSame0_fwd⟩
    have hSame0_inv := h4an_atlasSame_trans hA0bar ((h4an_comp_inv hJR0.2.1).1 (ref1 idx2, y) r0 (hW_v idx2 y hyW).2 hr0V hr0S) hr0I
    have hCoord0 : atlasCoord R0bar.phiY (J_rev_R0.fInv (ref1 idx2, y)) (ref1 idx1) = z1 := hSame0_inv.2
    refine ⟨hSame0_inv.1, ?_⟩
    change f1ContactToPhase z1 (J_rev_R.unit idx1 idx2 z1 * q.2 0) = f1ContactToPhase (atlasCoord R0bar.phiY (J_rev_R0.fInv (ref1 idx2, y)) (ref1 idx1)) (J_rev_R0.unit (ref1 idx1) (ref1 idx2) _ * q.2 0)
    rw [hCoord0, show J_rev_R.unit idx1 idx2 z1 = J_rev_R0.unit (ref1 idx1) (ref1 idx2) z1 from congrArg star hUnit0_aff]
  have hRbar_UOp_sub : ∀ a, Rbar.UOp a ⊆ R0bar.UOp (ref1 a) := fun a q hq => by change g5ConjPhasePt q ∈ QR.object.UOp a at hq; rw [QR.phase] at hq; exact hq.1
  have hRbar_OOp_sub : ∀ a b, Rbar.OOp a b ⊆ R0bar.OOp (ref1 a) (ref1 b) := fun a b q hq => by change g5ConjPhasePt q ∈ QR.object.OOp a b at hq; rw [hQR_OOp] at hq; exact hq.1
  have hRbar_O3Op_sub : ∀ a b c, Rbar.O3Op a b c ⊆ R0bar.O3Op (ref1 a) (ref1 b) (ref1 c) := fun a b c q hq => by change g5ConjPhasePt q ∈ QR.object.O3Op a b c at hq; rw [hQR_O3Op] at hq; exact hq.1
  have hDtgt_sub : ∀ a b, opCompDtgt Rbar R J_rev_R a b ⊆ opCompDtgt R0bar R0 J_rev_R0 (ref1 a) (ref1 b) := fun a b q hq =>
    let hqR := QR.phase b ▸ hq.1; let ⟨hIn0, hPh⟩ := hPhase_eq a b q hqR.2 hq.2.2.1; ⟨hqR.1, (hW_v b _ hqR.2).2, hIn0, hPh ▸ hRbar_UOp_sub a hq.2.2.2⟩
  have hOpen_fInv : ∀ a b q0, q0.2 0 ≠ 0 → f1PhaseToContact q0 ∈ W b → AtlasInChart Rbar.OY (J_rev_R.fInv (b, f1PhaseToContact q0)) a →
      (∀ᶠ q in 𝓝 q0, AtlasInChart Rbar.OY (J_rev_R.fInv (b, f1PhaseToContact q)) a) ∧ ContinuousAt (opCompPhaseMap Rbar J_rev_R a b) q0 := by
    intro a b q0 hp0 hy0W hIn0; have hPc := h4an_cont_phaseToContact.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hp0)
    obtain ⟨k0, hIn_k0, hDiff_k0⟩ := (h4an_comp_inv hJR.2.1).2 (b, f1PhaseToContact q0) (hJR_tgt_all b _ hy0W)
    have hSk := h4an_atlasSame_trans hARbar (h4an_atlasSame_symm hARbar (h4an_atlasSame_chart hIn_k0.self_of_nhds)) (h4an_atlasSame_chart hIn0)
    have hEvY : ∀ᶠ y in 𝓝 (f1PhaseToContact q0), AtlasInChart Rbar.OY (J_rev_R.fInv (b, y)) a := by
      filter_upwards [hIn_k0, hDiff_k0.continuousAt.eventually ((hARbar.2.1 k0 a).1.mem_nhds hSk.1)] with y h1 h2; exact (h4an_atlasSame_trans hARbar (h4an_atlasSame_chart h1) (h4an_atlasSame_chart h2)).1
    have hContY : ContinuousAt (fun y => atlasCoord Rbar.phiY (J_rev_R.fInv (b, y)) a) (f1PhaseToContact q0) :=
      (ContinuousAt.comp (g := Rbar.phiY k0 a) (f := fun y => atlasCoord Rbar.phiY (J_rev_R.fInv (b, y)) k0) ((hARbar.2.2.2.1 k0 a).continuousOn.continuousAt ((hARbar.2.1 k0 a).1.mem_nhds hSk.1)) hDiff_k0.continuousAt).congr <| by
        filter_upwards [hIn_k0, hDiff_k0.continuousAt.eventually ((hARbar.2.1 k0 a).1.mem_nhds hSk.1)] with y h1 h2; exact (h4an_atlasSame_trans hARbar (h4an_atlasSame_chart h1) (h4an_atlasSame_chart h2)).2.symm
    let z0 := atlasCoord Rbar.phiY (J_rev_R.fInv (b, f1PhaseToContact q0)) a
    have hz0W : conjVec z0 ∈ W a := by have hU : conjVec z0 ∈ QR.object.UY a := h4an_atlasCoord_mem_U hARbar hIn0; rwa [QR.chart] at hU
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := h4an_comp_bwd hJR.2.1 (a, z0) (b, f1PhaseToContact q0) ⟨(b, f1PhaseToContact q0), h4an_atlasSame_refl hAR (show f1PhaseToContact q0 ∈ R.UY b by rw [QR.chart]; exact hy0W), hJR_tgt_all b _ hy0W, h4an_atlasSame_chart hIn0⟩
    have hInFwd : AtlasInChart R.OY (J_rev_R.f (a, z0)) b := (h4an_atlasSame_trans hAR ((h4an_comp_map hJR.2.1).1 (a, z0) p1 (hJR_src_all a _ hz0W) hp1V hp1S) hp1I).1
    obtain ⟨f', hf'⟩ := (h4an_comp_unitHolo hJR.2.1 a b).1 z0 ⟨hJR_src_all a _ hz0W, hInFwd⟩
    obtain ⟨k1, hIn_k1, hDiff_k1⟩ := (h4an_comp_map hJR.2.1).2 (a, z0) (hJR_src_all a _ hz0W)
    have hSk1 := h4an_atlasSame_trans hAR (h4an_atlasSame_symm hAR (h4an_atlasSame_chart hIn_k1.self_of_nhds)) (h4an_atlasSame_chart hInFwd)
    have hContUnit : ContinuousAt (J_rev_R.unit a b) z0 := hf'.continuousWithinAt.continuousAt <| by
      filter_upwards [((h4an_comp_vsrc hJR.2.1).1 a).1.mem_nhds (hJR_src_all a _ hz0W), hIn_k1, hDiff_k1.continuousAt.eventually ((hAR.2.1 k1 b).1.mem_nhds hSk1.1)] with y h1 h2 h3
      exact ⟨h1, (h4an_atlasSame_trans hAR (h4an_atlasSame_chart h2) (h4an_atlasSame_chart h3)).1⟩
    exact ⟨hPc.eventually hEvY, h4an_cont_contactToPhase.continuousAt.comp ((hContY.comp hPc).prodMk ((hContUnit.comp (hContY.comp hPc)).mul ((continuous_apply 0).comp continuous_snd).continuousAt))⟩
  have hDov_open : ∀ a1 a2 b1 b2, IsOpen (opCompDov Rbar R J_rev_R a1 a2 b1 b2) := fun a1 a2 b1 b2 =>
    isOpen_iff_mem_nhds.mpr fun q ⟨hqO, hy1T, hy2T, hIn1, hIn2, hPh1, hPh2⟩ => by
      have hO : f1PhaseToContact q ∈ R.OY b1 b2 := h4an_oOp_proj hR hqO; have hOY := hQR_OY b1 b2 ▸ hO
      have hp0 : q.2 0 ≠ 0 := h4an_uOp_p0 hR ((hR.1.2.1 b1 b2).2.2 hqO)
      have hPc := h4an_cont_phaseToContact.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hp0)
      have hPhiC : ContinuousAt (fun z => R.phiY b1 b2 (f1PhaseToContact z)) q := ((hAR.2.2.2.1 b1 b2).continuousOn.continuousAt ((hAR.2.1 b1 b2).1.mem_nhds hO)).comp hPc
      have hCc : ContinuousAt (fun z => R.cY b1 b2 (f1PhaseToContact z)) q := (((h4an_calObj hR).1.2.1.1.1 b1 b2).continuousOn.continuousAt ((hAR.2.1 b1 b2).1.mem_nhds hO)).comp hPc
      have hCne := h4an_cY_ne_zero (h4an_calObj hR) hO
      have hSympC : ContinuousAt (f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2)) q := h4an_cont_contactToPhase.continuousAt.comp (hPhiC.prodMk ((hCc.inv₀ hCne).mul ((continuous_apply 0).comp continuous_snd).continuousAt))
      have hq2_pc : f1PhaseToContact (f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) q) = R.phiY b1 b2 (f1PhaseToContact q) := h4an_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hCne) hp0)
      obtain ⟨hEv1, hCont1⟩ := hOpen_fInv a1 b1 q hp0 hOY.2.1 hIn1
      obtain ⟨hEv2, hCont2⟩ := hOpen_fInv a2 b2 _ (mul_ne_zero (inv_ne_zero hCne) hp0) (by rw [hq2_pc, hR_phi]; exact hOY.2.2) (by rw [hq2_pc]; exact hIn2)
      filter_upwards [(hR.1.2.1 b1 b2).1.mem_nhds hqO, hPc.eventually (((h4an_comp_vtgt hJR.2.1).1 b1).1.mem_nhds hy1T),
        hPhiC.eventually (((h4an_comp_vtgt hJR.2.1).1 b2).1.mem_nhds hy2T), hEv1, hSympC.eventually hEv2,
        hCont1.eventually ((hRbar.1.2.1 a1 a2).1.mem_nhds hPh1), (hCont2.comp hSympC).eventually ((hRbar.1.1 a2).1.mem_nhds hPh2)] with z hzO hz1 hz2 hzIn1 hzIn2 hzPh1 hzPh2
      have hzpc : f1PhaseToContact (f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) z) = R.phiY b1 b2 (f1PhaseToContact z) :=
        h4an_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero (h4an_cY_ne_zero (h4an_calObj hR) (h4an_oOp_proj hR hzO))) (h4an_uOp_p0 hR ((hR.1.2.1 b1 b2).2.2 hzO)))
      exact ⟨hzO, hz1, hz2, hzIn1, by rwa [← hzpc], hzPh1, hzPh2⟩
  have hDov_conic : ∀ a1 a2 b1 b2, f1IsConic (opCompDov Rbar R J_rev_R a1 a2 b1 b2) := fun a1 a2 b1 b2 q hq c hc => by
    have hSympSm : f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) (q.1, c • q.2) = ((f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) q).1, c • (f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) q).2) := by
      simp only [f1ContactSymplect, h4an_phaseToContact_smul _ hc, Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc, mul_comm _ c, mul_assoc, h4an_contactToPhase_smul]
    exact ⟨(hR.1.2.1 b1 b2).2.1 q hq.1 c hc, by rw [h4an_phaseToContact_smul _ hc]; exact hq.2.1, by rw [h4an_phaseToContact_smul _ hc]; exact hq.2.2.1,
      by rw [h4an_phaseToContact_smul _ hc]; exact hq.2.2.2.1, by rw [h4an_phaseToContact_smul _ hc]; exact hq.2.2.2.2.1,
      by rw [h4an_phaseHom Rbar J_rev_R a1 b1 q hc]; exact (hRbar.1.2.1 a1 a2).2.1 _ hq.2.2.2.2.2.1 c hc,
      by rw [hSympSm, h4an_phaseHom Rbar J_rev_R a2 b2 _ hc]; exact (hRbar.1.1 a2).2 _ hq.2.2.2.2.2.2 c hc⟩
  have hDov_sub : ∀ a1 a2 b1 b2, opCompDov Rbar R J_rev_R a1 a2 b1 b2 ⊆ opCompDov R0bar R0 J_rev_R0 (ref1 a1) (ref1 a2) (ref1 b1) (ref1 b2) := fun a1 a2 b1 b2 q hq => by
    have hqO := hQR_OOp b1 b2 ▸ hq.1; have hOY := hQR_OY b1 b2 ▸ hqO.2
    have hq2_pc : f1PhaseToContact (f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) q) = R.phiY b1 b2 (f1PhaseToContact q) :=
      h4an_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero (h4an_cY_ne_zero (h4an_calObj hR) hqO.2)) (h4an_uOp_p0 hR ((hR.1.2.1 b1 b2).2.2 hq.1)))
    obtain ⟨hIn1, hPh1⟩ := hPhase_eq a1 b1 q hOY.2.1 hq.2.2.2.1
    obtain ⟨hIn2, hPh2⟩ := hPhase_eq a2 b2 _ (by rw [hq2_pc, hR_phi]; exact hOY.2.2) (by rw [hq2_pc]; exact hq.2.2.2.2.1)
    exact ⟨hqO.1, (hW_v b1 _ hOY.2.1).2, (hW_v b2 _ hOY.2.2).2, hIn1, by rw [hq2_pc, hR_phi] at hIn2; exact hIn2,
      hPh1 ▸ hRbar_OOp_sub a1 a2 hq.2.2.2.2.2.1, by rw [← hR_phi b1 b2, ← hR_cY b1 b2, ← hPh2]; exact hRbar_UOp_sub a2 hq.2.2.2.2.2.2⟩
  have hD3_sub : ∀ a1 a2 a3 b1 b2 b3, opCompD3 Rbar R J_rev_R a1 a2 a3 b1 b2 b3 ⊆ opCompD3 R0bar R0 J_rev_R0 (ref1 a1) (ref1 a2) (ref1 a3) (ref1 b1) (ref1 b2) (ref1 b3) :=
    fun a1 a2 a3 b1 b2 b3 q ⟨hq1, _, _, _, hqIn1, hqIn2, hqIn3, hqO3⟩ => by
      have hq3 := hQR_O3Op b1 b2 b3 ▸ hq1; have hOY12 := hQR_OY b1 b2 ▸ (hQR_OOp b1 b2 ▸ hq3.2.1).2; have hOY13 := hQR_OY b1 b3 ▸ (hQR_OOp b1 b3 ▸ hq3.2.2.2).2
      obtain ⟨hIn1, hPh1⟩ := hPhase_eq a1 b1 q hOY12.2.1 hqIn1
      obtain ⟨hIn2, _⟩ := hPhase_eq a2 b2 (f1ContactToPhase (R.phiY b1 b2 (f1PhaseToContact q)) 1) (by rw [h4an_phaseToContact_contactToPhase _ one_ne_zero, hR_phi]; exact hOY12.2.2) (by rw [h4an_phaseToContact_contactToPhase _ one_ne_zero]; exact hqIn2)
      obtain ⟨hIn3, _⟩ := hPhase_eq a3 b3 (f1ContactToPhase (R.phiY b1 b3 (f1PhaseToContact q)) 1) (by rw [h4an_phaseToContact_contactToPhase _ one_ne_zero, hR_phi]; exact hOY13.2.2) (by rw [h4an_phaseToContact_contactToPhase _ one_ne_zero]; exact hqIn3)
      rw [h4an_phaseToContact_contactToPhase _ one_ne_zero, hR_phi] at hIn2 hIn3
      exact ⟨hq3.1, (hW_v b1 _ hOY12.2.1).2, (hW_v b2 _ hOY12.2.2).2, (hW_v b3 _ hOY13.2.2).2, hIn1, hIn2, hIn3, hPh1 ▸ hRbar_O3Op_sub a1 a2 a3 hqO3⟩
  have hRbar_phiOp : ∀ a b, Rbar.phiOp a b = R0bar.phiOp (ref1 a) (ref1 b) := fun a b => funext fun P => by simp [Rbar, R0bar, conjOpTuple, hR_phiOp a b]
  have hRbar_COp : ∀ a b c, Rbar.COp a b c = R0bar.COp (ref1 a) (ref1 b) (ref1 c) := fun a b c => by simp [Rbar, R0bar, conjOpTuple, hR_COp a b c]
  refine ⟨⟨h4an_comp_to_physArrow hJR.2.1,
      fun _ _ _ i hIn => hJR_src_all i _ (by have hU : conjVec (atlasCoord Rbar.phiY _ i) ∈ QR.object.UY i := h4an_atlasCoord_mem_U hARbar hIn; rwa [QR.chart] at hU),
      fun _ _ _ j hIn => by rw [hJR.2.1.2.1] at hIn ⊢; have hU : atlasCoord R.phiY _ j ∈ QR.object.UY j := h4an_atlasCoord_mem_U hAR hIn; exact hJR_tgt_all j _ (by rwa [QR.chart] at hU),
      fun i1 i2 y y' _ hS => hJR_src_all i2 _ (by have hU : atlasCoord Rbar.phiY (i1, y) i2 ∈ Rbar.UY i2 := h4an_atlasCoord_mem_U hARbar hS.1; have hEq : atlasCoord Rbar.phiY (i1, y) i2 = y' := hS.2; rw [hEq] at hU; change conjVec y' ∈ QR.object.UY i2 at hU; rwa [QR.chart] at hU),
      fun i j q hq => hJR_src_all i _ (by have hU : conjVec (atlasCoord Rbar.phiY (J_rev_R.fInv (j, f1PhaseToContact q)) i) ∈ QR.object.UY i := h4an_atlasCoord_mem_U hARbar hq.2.2.1; rwa [QR.chart] at hU),
      fun a b Vs Vt hVso hVsc hVs hVto hVtc hVt hM => ?_⟩,
    ⟨fun a1 a2 b1 b2 => ?_, fun a1 a2 a3 b1 b2 b3 => by rw [hR_phiOp b1 b2, hR_COp b1 b2 b3, hRbar_COp a1 a2 a3]; exact h4an_eqOn_mono (hD3_sub a1 a2 a3 b1 b2 b3) (hComp0_d3 (ref1 a1) (ref1 a2) (ref1 a3) (ref1 b1) (ref1 b2) (ref1 b3))⟩⟩
  · have hPhEq : ∀ q ∈ Vt, opCompPhaseMap Rbar J_rev_R a b q = opCompPhaseMap R0bar J_rev_R0 (ref1 a) (ref1 b) q := fun q hq => (hPhase_eq a b q (QR.phase b ▸ (hVt hq).1).2 (hVt hq).2.2.1).2
    have hLoc := hComp0_k (ref1 a) (ref1 b) Vs Vt hVso hVsc (hVs.trans (hRbar_UOp_sub a)) hVto hVtc (hVt.trans (hDtgt_sub a b)) (fun q hq => by rw [← hPhEq q hq]; exact hM hq)
    exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, fun m P hP => ⟨(hLoc.2.2.2.2.1 m P hP).1, fun q hq => ((hLoc.2.2.2.2.1 m P hP).2 q hq).trans (by dsimp only; rw [← hPhEq q hq])⟩, hLoc.2.2.2.2.2.1, hLoc.2.2.2.2.2.2⟩
  · have h0 := hComp0_ov (ref1 a1) (ref1 a2) (ref1 b1) (ref1 b2); have hSub := hDov_sub a1 a2 b1 b2
    refine ⟨h4an_zAnalytic_mono (hDov_open a1 a2 b1 b2) (hDov_conic a1 a2 b1 b2) hSub h0.1, h4an_firstUnit_mono hSub h0.2.1, h4an_eqOn_mono hSub h0.2.2.1, h4an_eqOn_mono hSub h0.2.2.2.1, fun Vs Vt hVso hVsc hVs hVto hVtc hVt hM m P hP => ?_⟩
    have hM0 : MapsTo (fun q => opCompPhaseMap R0bar J_rev_R0 (ref1 a2) (ref1 b2) (f1ContactSymplect (R0.phiY (ref1 b1) (ref1 b2)) (R0.cY (ref1 b1) (ref1 b2)) q)) Vt Vs := fun q hq => by
      have hqD := hVt hq; have hOY := hQR_OY b1 b2 ▸ (hQR_OOp b1 b2 ▸ hqD.1).2
      have hq2_pc : f1PhaseToContact (f1ContactSymplect (R.phiY b1 b2) (R.cY b1 b2) q) = R.phiY b1 b2 (f1PhaseToContact q) :=
        h4an_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero (h4an_cY_ne_zero (h4an_calObj hR) (hQR_OOp b1 b2 ▸ hqD.1).2)) (h4an_uOp_p0 hR ((hR.1.2.1 b1 b2).2.2 hqD.1)))
      have hPh := (hPhase_eq a2 b2 _ (by rw [hq2_pc, hR_phi]; exact hOY.2.2) (by rw [hq2_pc]; exact hqD.2.2.2.2.1)).2
      dsimp only; rw [← hR_phi b1 b2, ← hR_cY b1 b2, ← hPh]; exact hM hq
    rw [hRbar_phiOp a1 a2, hR_phiOp b1 b2]; exact h0.2.2.2.2 Vs Vt hVso hVsc (hVs.trans (hRbar_UOp_sub a2)) hVto hVtc (hVt.trans hSub) hM0 m P hP

private lemma h4an_dsq_and_swap
    {Λ : ℝ} {n0 N : ℕ} {R0 : IndependentOperatorTuple (Fin n0)} {J_aff_R0 : CalibratedAffineHom (Fin n0) (Fin n0)}
    {ref1 : Fin N → Fin n0} {chartSwap : Fin N → Fin N} {W : Fin N → Set P9Pt} (QR : H4C2cChosenRefinement (Λ : ℂ) R0 ref1 W)
    (hR0 : IsIndependentOperatorObjectV2 (Λ : ℂ) R0) (hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple QR.object))
    (hSwap_invol : ∀ idx, chartSwap (chartSwap idx) = idx)
    (hW_uop : ∀ idx y, y ∈ W idx → f1ContactToPhase y 1 ∈ R0.UOp (ref1 idx))
    (hW_sym : ∀ idx y, y ∈ W idx → let R0bar := conjOpTuple R0; let J_rev_R0 := conjCalibratedAffineHom J_aff_R0
      let z := atlasCoord R0bar.phiY (J_aff_R0.f (ref1 idx, y)) (ref1 (chartSwap idx))
      conjVec z ∈ W (chartSwap idx) ∧ AtlasSame R0bar.OY R0bar.phiY (J_aff_R0.f (ref1 (chartSwap idx), conjVec z)) (ref1 idx, conjVec y) ∧
      J_rev_R0.unit (ref1 (chartSwap idx)) (ref1 idx) z * J_aff_R0.unit (ref1 idx) (ref1 (chartSwap idx)) y = 1)
    (J_aff_R : CalibratedAffineHom (Fin N) (Fin N)) (hJR : IsCalibratedAffineRealityInvolution (opToCalibratedAffine QR.object) J_aff_R)
    (hJR_src_all : ∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx) (hJR_tgt_all : ∀ idx y, y ∈ W idx → y ∈ (conjCalibratedAffineHom J_aff_R).Vtgt idx)
    (hJR_f_swap : ∀ idx y, y ∈ W idx → let z := atlasCoord (conjOpTuple R0).phiY (J_aff_R0.f (ref1 idx, y)) (ref1 (chartSwap idx))
      AtlasSame (conjOpTuple QR.object).OY (conjOpTuple QR.object).phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
      AtlasSame QR.object.OY QR.object.phiY ((conjCalibratedAffineHom J_aff_R).f (idx, conjVec y)) (chartSwap idx, conjVec z) ∧
      J_aff_R.unit idx (chartSwap idx) y = J_aff_R0.unit (ref1 idx) (ref1 (chartSwap idx)) y) :
    let R := QR.object; let Rbar := conjOpTuple R; let J_rev_R := conjCalibratedAffineHom J_aff_R
    (∀ idx, R.UOp idx ⊆ opRealDsqV2 R J_aff_R chartSwap idx) ∧
    (∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx ∧ y ∈ J_rev_R.Vtgt idx ∧
      ∃ z : P9Pt, conjVec z ∈ W (chartSwap idx) ∧ AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
        AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, z)) (idx, y) ∧ J_rev_R.unit (chartSwap idx) idx z ≠ 0) := by
  intro R Rbar J_rev_R; let R0bar := conjOpTuple R0; let J_rev_R0 := conjCalibratedAffineHom J_aff_R0
  have hR := QR.independent; have hAR := (h4an_calObj hR).1.1; have hARbar := (h4an_calObj hRbar).1.1
  have hSwap : ∀ idx y, y ∈ W idx → let z := atlasCoord R0bar.phiY (J_aff_R0.f (ref1 idx, y)) (ref1 (chartSwap idx))
      conjVec z ∈ W (chartSwap idx) ∧ AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
      AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, z)) (idx, y) ∧
      J_rev_R.unit (chartSwap idx) idx z * J_aff_R.unit idx (chartSwap idx) y = 1 := fun idx y hy => by
    let z := atlasCoord R0bar.phiY (J_aff_R0.f (ref1 idx, y)) (ref1 (chartSwap idx)); obtain ⟨hzW, hAffS, hUnit1⟩ := hW_sym idx y hy
    have hSw1 := hJR_f_swap idx y hy; have hSw2 := hJR_f_swap (chartSwap idx) (conjVec z) hzW
    have hRev2 : AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, z)) (idx, y) := by
      have h : AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, conjVec (conjVec z))) (chartSwap (chartSwap idx), conjVec (atlasCoord R0bar.phiY (J_aff_R0.f (ref1 (chartSwap idx), conjVec z)) (ref1 (chartSwap (chartSwap idx))))) := hSw2.2.1
      have hAffEq : atlasCoord R0bar.phiY (J_aff_R0.f (ref1 (chartSwap idx), conjVec z)) (ref1 idx) = conjVec y := hAffS.2
      rw [hSwap_invol, hAffEq, h4an_conjVec_invol, h4an_conjVec_invol] at h; exact h
    have hUe : J_rev_R.unit (chartSwap idx) idx z = J_rev_R0.unit (ref1 (chartSwap idx)) (ref1 idx) z := by
      have h : star (J_aff_R.unit (chartSwap idx) (chartSwap (chartSwap idx)) (conjVec z)) = star (J_aff_R0.unit (ref1 (chartSwap idx)) (ref1 (chartSwap (chartSwap idx))) (conjVec z)) := congrArg star hSw2.2.2
      rw [hSwap_invol] at h; exact h
    exact ⟨hzW, hSw1.1, hRev2, by rw [hUe, hSw1.2.2]; exact hUnit1⟩
  refine ⟨fun idx => interior_maximal (fun q hq => ?_) (hR.1.1 idx).1, fun idx y hy => let ⟨hzW, hS1, hS2, hU1⟩ := hSwap idx y hy; ⟨hJR_src_all idx y hy, hJR_tgt_all idx y hy, _, hzW, hS1, hS2, left_ne_zero_of_mul_eq_one hU1⟩⟩
  have hyW : f1PhaseToContact q ∈ W idx := (QR.phase idx ▸ hq).2; have hp0 : q.2 0 ≠ 0 := h4an_uOp_p0 hR hq
  let z := atlasCoord R0bar.phiY (J_aff_R0.f (ref1 idx, f1PhaseToContact q)) (ref1 (chartSwap idx))
  obtain ⟨hzW, hAff1, hRev2, hUnit1⟩ := hSwap idx (f1PhaseToContact q) hyW
  have hz_RbarU : z ∈ Rbar.UY (chartSwap idx) := by show conjVec z ∈ QR.object.UY (chartSwap idx); rw [QR.chart]; exact hzW
  obtain ⟨r0, hr0S, hr0V, hr0I⟩ := h4an_comp_fwd hJR.2.1 (chartSwap idx, z) (idx, f1PhaseToContact q) ⟨(chartSwap idx, z), h4an_atlasSame_refl hARbar hz_RbarU, hJR_src_all (chartSwap idx) (conjVec z) hzW, hRev2⟩
  have hIn_b : AtlasInChart Rbar.OY (J_rev_R.fInv (idx, f1PhaseToContact q)) (chartSwap idx) ∧ atlasCoord Rbar.phiY (J_rev_R.fInv (idx, f1PhaseToContact q)) (chartSwap idx) = z :=
    h4an_atlasSame_trans hARbar ((h4an_comp_inv hJR.2.1).1 (idx, f1PhaseToContact q) r0 (hJR_tgt_all idx _ hyW) hr0V hr0S) hr0I
  have hU_ne : J_rev_R.unit (chartSwap idx) idx z ≠ 0 := left_ne_zero_of_mul_eq_one hUnit1
  have hqbar_UOp : opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q ∈ Rbar.UOp (chartSwap idx) := by
    have hEq : opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q = f1ContactToPhase z (J_rev_R.unit (chartSwap idx) idx z * q.2 0) := by simp only [opCompPhaseMap, hIn_b.2]
    rw [hEq]; change g5ConjPhasePt _ ∈ QR.object.UOp (chartSwap idx); rw [QR.phase, h4an_conj_contactToPhase]
    refine ⟨?_, by rw [h4an_phaseToContact_contactToPhase _ (star_ne_zero.mpr (mul_ne_zero hU_ne hp0))]; exact hzW⟩
    have hSm := (hR0.1.1 (ref1 (chartSwap idx))).2 (f1ContactToPhase (conjVec z) 1) (hW_uop (chartSwap idx) _ hzW) (star (J_rev_R.unit (chartSwap idx) idx z * q.2 0)) (star_ne_zero.mpr (mul_ne_zero hU_ne hp0))
    rwa [h4an_contactToPhase_smul, mul_one] at hSm
  let q' := g5ConjPhasePt (opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q)
  have hq'_p0 : q'.2 0 = star (J_rev_R.unit (chartSwap idx) idx z * q.2 0) := by simp [q', g5ConjPhasePt, opCompPhaseMap, hIn_b.2, f1ContactToPhase, conjVec]
  have hq'_pc : f1PhaseToContact q' = conjVec z := by rw [h4an_phaseToContact_conj]; simp only [opCompPhaseMap, hIn_b.2]; rw [h4an_phaseToContact_contactToPhase _ (mul_ne_zero hU_ne hp0)]
  have hy_RbarU : conjVec (f1PhaseToContact q) ∈ Rbar.UY idx := by show conjVec (conjVec (f1PhaseToContact q)) ∈ QR.object.UY idx; rw [h4an_conjVec_invol, QR.chart]; exact hyW
  obtain ⟨r1, hr1S, hr1V, hr1I⟩ := h4an_comp_fwd hJR.2.1 (idx, conjVec (f1PhaseToContact q)) (chartSwap idx, conjVec z)
    ⟨(idx, conjVec (f1PhaseToContact q)), h4an_atlasSame_refl hARbar hy_RbarU,
      show conjVec (conjVec (f1PhaseToContact q)) ∈ J_aff_R.Vsrc idx by rw [h4an_conjVec_invol]; exact hJR_src_all idx _ hyW, h4an_conj_atlasSame_J.mp hAff1⟩
  have hIn_b2 : AtlasInChart Rbar.OY (J_rev_R.fInv (chartSwap idx, conjVec z)) idx ∧ atlasCoord Rbar.phiY (J_rev_R.fInv (chartSwap idx, conjVec z)) idx = conjVec (f1PhaseToContact q) :=
    h4an_atlasSame_trans hARbar ((h4an_comp_inv hJR.2.1).1 (chartSwap idx, conjVec z) r1 (hJR_tgt_all (chartSwap idx) _ hzW) hr1V hr1S) hr1I
  have hSqEq : opCompPhaseMap Rbar J_rev_R idx (chartSwap idx) q' = g5ConjPhasePt q := by
    simp only [opCompPhaseMap, hq'_pc, hIn_b2.2, hq'_p0]
    have hUnitProd : J_rev_R.unit idx (chartSwap idx) (conjVec (f1PhaseToContact q)) * star (J_rev_R.unit (chartSwap idx) idx z) = 1 := by
      have h1 : star (J_aff_R.unit idx (chartSwap idx) (f1PhaseToContact q)) * star (J_rev_R.unit (chartSwap idx) idx z) = 1 := by rw [← star_mul, hUnit1, star_one]
      simpa [J_rev_R, conjCalibratedAffineHom, h4an_conjVec_invol] using h1
    rw [star_mul', ← mul_assoc, hUnitProd, one_mul, ← h4an_conj_contactToPhase, h4an_contactToPhase_phaseToContact hp0]
  have hq_conj_UOp : g5ConjPhasePt q ∈ Rbar.UOp idx := by change g5ConjPhasePt (g5ConjPhasePt q) ∈ R.UOp idx; rwa [h4an_conjPhase_invol]
  exact ⟨⟨hq, hJR_tgt_all idx _ hyW, hIn_b.1, hqbar_UOp⟩, ⟨hqbar_UOp, hq'_pc.symm ▸ hJR_tgt_all (chartSwap idx) _ hzW, hq'_pc.symm ▸ hIn_b2.1, hSqEq.symm ▸ hq_conj_UOp⟩, hSqEq⟩

private lemma h4an_pair_cov
    {Λ : ℝ} {ι : Type} {d N : ℕ} {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple (Fin N)}
    {ref0 : Fin d → ι} {ref0R : Fin N → Fin d} {chartSwap : Fin N → Fin N} {U0 : Fin d → Set P9Pt} {W : Fin N → Set P9Pt}
    {J_aff_R : CalibratedAffineHom (Fin N) (Fin N)}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hR : IsIndependentOperatorObjectV2 (Λ : ℂ) R) (hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple R))
    (hRef_OR : IsOpFiniteRefinementV2 O R (ref0 ∘ ref0R)) (hSwap_invol : ∀ i, chartSwap (chartSwap i) = i)
    (hJR : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R)
    (hR_UY : ∀ i, R.UY i = W i) (hW_U0 : ∀ i, W i ⊆ U0 (ref0R i))
    (hU0_sky : ∀ k (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O.OY (O.Q 0 a' b' z') (ref0 k) → atlasCoord O.phiY (O.Q 0 a' b' z') (ref0 k) ∈ U0 k →
      (a' ≠ (O.modPatch (ref0 k)).1 → z'.1 ≠ 0) ∧ (b' ≠ (O.modPatch (ref0 k)).2 → z'.2 ≠ 0))
    (hRUOp_Dsq : ∀ idx, R.UOp idx ⊆ opRealDsqV2 R J_aff_R chartSwap idx)
    (hSwapPt : ∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx ∧ y ∈ (conjCalibratedAffineHom J_aff_R).Vtgt idx ∧
      ∃ z : P9Pt, conjVec z ∈ W (chartSwap idx) ∧ AtlasSame (conjOpTuple R).OY (conjOpTuple R).phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
        AtlasSame R.OY R.phiY ((conjCalibratedAffineHom J_aff_R).f (chartSwap idx, z)) (idx, y) ∧ (conjCalibratedAffineHom J_aff_R).unit (chartSwap idx) idx z ≠ 0) :
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin N, let σ := R.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple R) R (conjCalibratedAffineHom J_aff_R) 0 i (chartSwap i) := by
  intro ab1 ab2 z; let Rbar := conjOpTuple R; let J_rev_R := conjCalibratedAffineHom J_aff_R
  have hA := (h4an_calObj hO).1.1; have hAR := (h4an_calObj hR).1.1; have hARbar := (h4an_calObj hRbar).1.1
  obtain ⟨j, hj1, hj2, hIn0⟩ := (h4an_modAt0 hR).2.2.2.1 ab1 ab2 z
  let i := chartSwap j; let σ := R.modPatch j; let q0 : ℂ × ℂ := p1p1Coord (ab1, ab2) σ z
  have hDom : (q0, (1 : ℂ)) ∈ R.modDom 0 j := ((h4an_modAt0 hR).2.1 j q0 1).mpr ⟨one_ne_zero, hIn0⟩
  have hIn : AtlasInChart R.OY (R.Q 0 σ.1 σ.2 q0) j := ((h4an_modAt0 hR).2.1 j q0 1).mp hDom |>.2
  have hDt : f1ContactToPhase (atlasCoord R.phiY (R.Q 0 σ.1 σ.2 q0) j) 1 ∈ opCompDtgt Rbar R J_rev_R i j := (interior_subset (hRUOp_Dsq j ((h4an_modAt0 hR).2.2.1 j (q0, 1) hDom))).1
  let y : P9Pt := atlasCoord R.phiY (R.Q 0 σ.1 σ.2 q0) j; have hyW : y ∈ W j := (hR_UY j) ▸ h4an_atlasCoord_mem_U hAR hIn
  obtain ⟨hySrc, _, z_s, hzW, hAffSame, hRevSame, hUne⟩ := hSwapPt j y hyW
  obtain ⟨r1, r2, hSkyJ⟩ := (h4an_comp_sky hJR.1).self_of_nhds; obtain ⟨p0, hp0S, hp0V, hp0I⟩ := (hSkyJ σ.1 σ.2 q0).1
  set a' := (r1 σ.1 q0.1).1; set b' := (r2 σ.2 q0.2).1; set w' := ((r1 σ.1 q0.1).2, (r2 σ.2 q0.2).2)
  have hB0 : J_aff_R.base 0 = 0 := hJR.1.2.1; rw [hB0] at hp0I
  have hSameImg : AtlasSame Rbar.OY Rbar.phiY (Rbar.Q 0 a' b' w') (i, z_s) :=
    h4an_atlasSame_trans hARbar (h4an_atlasSame_symm hARbar (h4an_atlasSame_trans hARbar ((h4an_comp_map hJR.1).1 (j, y) p0 hySrc hp0V (h4an_atlasSame_trans hAR (h4an_atlasSame_symm hAR (h4an_atlasSame_chart hIn)) hp0S)) hp0I)) hAffSame
  have hSameOrigR : AtlasSame R.OY R.phiY (R.Q 0 b' a' (conjAngular w')) (i, conjVec z_s) := h4an_conj_atlasSame_Q.mp hSameImg
  have hSameOrigO : AtlasSame O.OY O.phiY (ref0 (ref0R i), conjVec z_s) (O.Q 0 b' a' (conjAngular w')) := by
    have h := ((hRef_OR.2.2.2.2.1.self_of_nhds b' a' (conjAngular w')).2 i hSameOrigR.1).1; simpa [atlasCoord, hSameOrigR.2] using h
  have hEqOrigO : atlasCoord O.phiY (O.Q 0 b' a' (conjAngular w')) (ref0 (ref0R i)) = conjVec z_s := (h4an_atlasSame_symm hA hSameOrigO).2
  have hFinO := hU0_sky (ref0R i) b' a' (conjAngular w') (h4an_atlasSame_symm hA hSameOrigO).1 (hEqOrigO.symm ▸ hW_U0 i hzW)
  have hPatchI : R.modPatch i = O.modPatch (ref0 (ref0R i)) := (hRef_OR.1 i).1
  have hw1 : a' ≠ (Rbar.modPatch i).1 → w'.1 ≠ 0 := fun hne => star_ne_zero.mp (by simpa [conjAngular] using hFinO.2 (by simpa [Rbar, conjOpTuple, hPatchI] using hne))
  have hw2 : b' ≠ (Rbar.modPatch i).2 → w'.2 ≠ 0 := fun hne => star_ne_zero.mp (by simpa [conjAngular] using hFinO.1 (by simpa [Rbar, conjOpTuple, hPatchI] using hne))
  let q_src : ℂ × ℂ := p1p1Coord (a', b') (Rbar.modPatch i) w'
  have hS_src := h4an_atlasSame_trans hARbar (h4an_atlasSame_symm hARbar ((h4an_calObj hRbar).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4an_p1p1Same_coord hw1 hw2))) hSameImg
  have hMod_src : (q_src, (1 : ℂ)) ∈ Rbar.modDom 0 i := ((h4an_modAt0 hRbar).2.1 i q_src 1).mpr ⟨one_ne_zero, hS_src.1⟩
  have hVsrc_s : z_s ∈ J_rev_R.Vsrc i := (hSwapPt i (conjVec z_s) hzW).1
  have hDt_s : f1ContactToPhase (atlasCoord R.phiY (J_rev_R.f (i, z_s)) j) ((J_rev_R.unit i j z_s)⁻¹ * 1) ∈ opCompDtgt Rbar R J_rev_R i j := by
    have hC : atlasCoord R.phiY (J_rev_R.f (i, z_s)) j = y := hRevSame.2; rw [hC, ← h4an_contactToPhase_smul]; exact h4an_dtgt_conic hRbar hR J_rev_R i j _ hDt _ (inv_ne_zero hUne)
  have hSw : chartSwap i = j := hSwap_invol j
  have hCoord_src : atlasCoord Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 q_src) i = z_s := hS_src.2
  refine ⟨i, by rw [hSw]; exact hj1, by rw [hSw]; exact hj2, ?_⟩
  simp only [h4ModTgtAtV1, h4ModTgtPhaseAtV1, h4ModSrcPhaseAtV1, Set.mem_ofPred_eq, hJR.2.1.2.1, hSw]
  exact ⟨⟨hDom, hIn, hDt⟩, q_src, ⟨hMod_src, hS_src.1, hCoord_src.symm ▸ hVsrc_s, hCoord_src.symm ▸ hRevSame.1, hCoord_src.symm ▸ hDt_s⟩,
    ⟨(i, z_s), hS_src, hVsrc_s, h4an_atlasSame_trans hAR hRevSame (h4an_atlasSame_symm hAR (h4an_atlasSame_chart hIn))⟩⟩

end SymmetricRestriction

/-! ### 5. Compact Predicate Wrappers & Modular Assembly of Parts 1, 2, 3 -/

section AnchoredLiftAssembly

private lemma h4an_and4_map {A B C D E F : Prop} (f : E → F) (h : A ∧ B ∧ C ∧ D ∧ E) : A ∧ B ∧ C ∧ D ∧ F :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, f h.2.2.2.2⟩

private lemma h4an_cast_atlas_props {ι α γ : Type} [Fintype α] [Fintype γ] {n : ℕ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple (Fin n)} {r0 : MPt → ι → H3ModQ → Prop}
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0}
    {C0_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)}
    {old : γ → α} (hStd : h4RootSliceStandardAtV1 C0_R) (hSame : h4SameOriginalRootSliceV1 C0 C0_R old)
    {x0 : MPt} (hx : x0 = 0) :
    let C' := h4an_castAtlasBase hx.symm C0_R
    h4RootSliceStandardAtV1 C' ∧ (∀ g, C'.index g = C0_R.index g ∧ C'.X g = C0_R.X g ∧ C'.V g = C0_R.V g) ∧ h4SameOriginalRootSliceV1 C0 C' old ∧
    (∀ g s q, (C'.line g).frame.line (s, q) = (C0_R.line g).frame.line (s, q)) ∧ (∀ s, C'.flat s = C0_R.flat s) ∧ (∀ g s v, C'.standard g s v = C0_R.standard g s v) := by
  subst hx; exact ⟨hStd, fun _ => ⟨rfl, rfl, rfl⟩, hSame, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private lemma h4an_eqrec_std {ι γ : Type} [Fintype γ] {R : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    {x0 x1 : MPt} (hx : x1 = x0) (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x0) r)
    (h : h4RootSliceStandardAtV1 C) :
    h4RootSliceStandardAtV1 (hx.symm ▸ C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x1) r) := by
  subst hx; exact h

private lemma h4an_eqrec_trans {ι γ : Type} [Fintype γ] {R : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    {x0 x1 x2 y2 : MPt} (h1 : x1 = x0) (h2 : x2 = y2) (h12 : x1 = x2)
    (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x0) r)
    (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => y2) r)
    (heq : ∀ h : x0 = y2, h ▸ C1 = C2) :
    h12 ▸ (h1.symm ▸ C1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x1) r) =
      (h2.symm ▸ C2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x2) r) := by
  subst h1; subst h2; exact heq h12

private lemma h4an_eqrec_cancel {ι γ : Type} [Fintype γ] {R : IndependentOperatorTuple ι} {r : MPt → ι → H3ModQ → Prop}
    {x0 x1 : MPt} (h1 h2 : x1 = x0) (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x0) r) :
    h2 ▸ (h1.symm ▸ C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x1) r) = C := by
  subst h1; rfl

private def H4AnGeomBlock (Λ : ℝ) {ι : Type} {n : ℕ} (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple (Fin n))
    (ref : Fin n → ι) (chartSwap : Fin n → Fin n) (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
    (J_aff : CalibratedAffineHom ι ι) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n)) (Rest : Prop) : Prop :=
  (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
  IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple R) ∧
  IsOpFiniteRefinementV2 O R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧
  h_to.base = id ∧ h_from.base = id ∧
  IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
  IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
  CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O) (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
  CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
  IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
  CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
    (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O)) (h4CompAffHom (opToCalibratedAffine O) h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
  Rest

private def H4AnConjRealBlock {n : ℕ} {γ : Type} [Fintype γ] (R : IndependentOperatorTuple (Fin n))
    (J_aff_R : CalibratedAffineHom (Fin n) (Fin n)) (chartSwap : Fin n → Fin n)
    (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
    (comp_R : OpPhysicalComparison (Fin n) (Fin n))
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a))
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a))
    (Tail : Prop) : Prop :=
  Cbar.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple R).coneFrame 0 ∧
  C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
  (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
  (∀ (a : γ) (q : H3ModQ), (Cbar.line a).frame.line (0, q) 1 = star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
  (∀ (a : γ) (s : MPt) (v : OpModSec), Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
  (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (Cbar.V a))
    (v : H1RootGermRepV1 (conjOpTuple R) 0 (Cbar.index a) p), v.W ⊆ h1SymbolCone (Cbar.V a) →
    h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
      star ((C.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
        opModPrincipal 0 (C.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2))) ∧
  IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
  comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
  (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
  (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
  (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
    IsRootedOpPhysicalComparisonV1 (conjOpTuple R) R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
  Tail

private def H4AnPart1Body (Λ : ℝ) {ι α : Type} [Fintype α] {r0 : MPt → ι → H3ModQ → Prop}
    (O : IndependentOperatorTuple ι) (J_aff : CalibratedAffineHom ι ι)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
    (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
    (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
    (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) [Fintype γ]
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a))
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a))
    (old : γ → α) (Tail : Prop) : Prop :=
  (∀ a : γ, (0 : MPt) ∈ C0.X (old a)) ∧
  H4AnGeomBlock Λ O R ref chartSwap h_to h_from J_aff J_aff_R
    (h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
      (∀ a : γ, Cbar.index a = C.index a ∧ C0.index (old a) = ref (C.index a) ∧ Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧ Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
      h4SameOriginalRootSliceV1 C0 C old ∧
      (∀ (a : γ) (s : MPt) (q : H3ModQ), (C.line a).frame.line (s, q) = (C0.line (old a)).frame.line (0, q)) ∧
      (∃ lam : ℂ, lam ≠ 0 ∧ ∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), C.flat s I z = lam * C0.flat 0 I z) ∧
      (C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 → ∀ (s : MPt), C.flat s = C0.flat 0) ∧
      H4AnConjRealBlock R J_aff_R chartSwap JOp TOp ZOp jMod comp_R Cbar C Tail)

private def H4AnPart2Uniq {n : ℕ} {γ : Type} [Fintype γ] (R2 : IndependentOperatorTuple (Fin n))
    (chartSwap2 : Fin n → Fin n) (J_aff_R2 : CalibratedAffineHom (Fin n) (Fin n))
    (JOp2 : Fin n → F1ZSym → F1ZSym) (TOp2 : Fin n → Fin n → F1ZSym) (ZOp2 : Fin n → F1ZSym) (jMod2 : Fin n → OpModSec → OpModSec)
    (Cbar_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R2) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R2).modDom 0 a))
    (C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R2) (fun _ => (conjCalibratedAffineHom J_aff_R2).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.modDom 0 a)) : Prop :=
  ∀ {J_aff_R2' : CalibratedAffineHom (Fin n) (Fin n)} {JOp2' : Fin n → F1ZSym → F1ZSym} {TOp2' : Fin n → Fin n → F1ZSym}
    {ZOp2' : Fin n → F1ZSym} {jMod2' : Fin n → OpModSec → OpModSec} {comp_R2' : OpPhysicalComparison (Fin n) (Fin n)}
    (C_R2' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R2) (fun _ => (conjCalibratedAffineHom J_aff_R2').base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.modDom 0 a)),
    (∀ h0 : (conjCalibratedAffineHom J_aff_R2).base 0 = (conjCalibratedAffineHom J_aff_R2').base 0, h0 ▸ C_R2 = C_R2') →
    IsRootedOpRealStructureV1 R2 J_aff_R2' chartSwap2 JOp2' TOp2' ZOp2' jMod2' Cbar_R2 C_R2' →
    comp_R2'.affHom = conjCalibratedAffineHom J_aff_R2' → comp_R2'.spin = 1 →
    (∀ i, comp_R2'.kOp i (chartSwap2 i) = JOp2' i ∧ comp_R2'.FMod i (chartSwap2 i) = jMod2' i) →
    (∀ i j, comp_R2'.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2' i j) →
    (∀ h_eq' : comp_R2'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2').base 0,
      IsRootedOpPhysicalComparisonV1 (conjOpTuple R2) R2 1 (fun _ => 1) id id comp_R2' Cbar_R2 (h_eq'.symm ▸ C_R2')) →
    CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2 J_aff_R2' →
    ∃ P : Fin n → F1ZSym,
      RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P ∧
      ∀ P' : Fin n → F1ZSym,
        RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P' →
        let J_rev := conjCalibratedAffineHom J_aff_R2; let J_rev' := conjCalibratedAffineHom J_aff_R2'
        ∃ W_eq : Fin n → Set F1PhasePt,
          (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
            W_eq i ⊆ opCompDtgt (conjOpTuple R2) R2 J_rev i (chartSwap2 i) ∩ opCompDtgt (conjOpTuple R2) R2 J_rev' i (chartSwap2 i) ∧ f1ZEqOn (W_eq i) (P' i) (P i)) ∧
          (∀ (i : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
            AtlasInChart (conjOpTuple R2).OY ((conjOpTuple R2).Q 0 ab1 ab2 z) i → AtlasInChart R2.OY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) →
            atlasCoord (conjOpTuple R2).phiY ((conjOpTuple R2).Q 0 ab1 ab2 z) i ∈ J_rev.Vsrc i →
            atlasCoord (conjOpTuple R2).phiY ((conjOpTuple R2).Q 0 ab1 ab2 z) i ∈ J_rev'.Vsrc i →
            atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev.Vtgt (chartSwap2 i) →
            atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev'.Vtgt (chartSwap2 i) →
            AtlasMapsTo (conjOpTuple R2).OY (conjOpTuple R2).phiY R2.OY R2.phiY J_rev.Vsrc J_rev.f ((conjOpTuple R2).Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
            AtlasMapsTo (conjOpTuple R2).OY (conjOpTuple R2).phiY R2.OY R2.phiY J_rev'.Vsrc J_rev'.f ((conjOpTuple R2).Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
            f1ContactToPhase (atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i)) t' ∈ W_eq i)

private def H4AnPart3Body {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites) (p : H1PassiveParameterV1 k) (Λ_r : ℝ)
    (J_p : CalibratedAffineHom ι ι) (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι) (chartSwap_p : Fin n → Fin n)
    (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι) (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
    (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym) (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec)
    (comp_p : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) [Fintype γ]
    (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R_p) (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R_p).modDom 0 c))
    (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_p) (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c))
    (old_p : γ → α) : Prop :=
  h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
  H4AnGeomBlock Λ_r (O p.1 p.2) R_p ref_p chartSwap_p h_to_p h_from_p J_p J_aff_p
    ((∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
      h4RootSliceStandardAtV1 Cbar_p ∧ h4RootSliceStandardAtV1 C_p ∧
      (∀ c : γ, Cbar_p.index c = C_p.index c ∧ K_ep.atlas.index (old_p c) = ref_p (C_p.index c) ∧ Cbar_p.X c = Set.univ ∧ C_p.X c = Set.univ ∧ Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_p.V c}) ∧
      h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
      (∀ (c : γ) (s : MPt) (q : H3ModQ), (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
      (∀ (s : MPt), C_p.flat s = K_ep.atlas.flat 0) ∧
      H4AnConjRealBlock R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p jMod_p comp_p Cbar_p C_p
        (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p))

private def H4An2CB2bBody (Λ : ℝ) {ι α : Type} [Fintype α] {r0 : MPt → ι → H3ModQ → Prop}
    (O : IndependentOperatorTuple ι) (J_aff : CalibratedAffineHom ι ι)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
    (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
    (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
    (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) [Fintype γ]
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a))
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a))
    (old : γ → α) : Prop :=
  (∀ a : γ, (0 : MPt) ∈ C0.X (old a)) ∧
  H4AnGeomBlock Λ O R ref chartSwap h_to h_from J_aff J_aff_R
    (h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
      (∀ a : γ, Cbar.index a = C.index a ∧ C0.index (old a) = ref (C.index a) ∧ Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧ Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
      Cbar.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple R).coneFrame 0 ∧
      C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
      (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
      (∀ (a : γ) (q : H3ModQ), (Cbar.line a).frame.line (0, q) 1 = star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
      (∀ (a : γ) (s : MPt) (v : OpModSec), Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
      IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
      comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
      (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
      (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
      (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
        IsRootedOpPhysicalComparisonV1 (conjOpTuple R) R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
      (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C))

private lemma h4an_geom_map {Λ : ℝ} {ι : Type} {n : ℕ} {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple (Fin n)}
    {ref : Fin n → ι} {chartSwap : Fin n → Fin n} {h_to : CalibratedAffineHom ι (Fin n)} {h_from : CalibratedAffineHom (Fin n) ι}
    {J_aff : CalibratedAffineHom ι ι} {J_aff_R : CalibratedAffineHom (Fin n) (Fin n)} {R1 R2 : Prop}
    (f : R1 → R2) (h : H4AnGeomBlock Λ O R ref chartSwap h_to h_from J_aff J_aff_R R1) :
    H4AnGeomBlock Λ O R ref chartSwap h_to h_from J_aff J_aff_R R2 :=
  h4an_and4_map (h4an_and4_map (h4an_and4_map (And.imp_right f))) h

private lemma h4an_conjReal_map {n : ℕ} {γ : Type} [Fintype γ] {R : IndependentOperatorTuple (Fin n)}
    {J_aff_R : CalibratedAffineHom (Fin n) (Fin n)} {chartSwap : Fin n → Fin n}
    {JOp : Fin n → F1ZSym → F1ZSym} {TOp : Fin n → Fin n → F1ZSym} {ZOp : Fin n → F1ZSym} {jMod : Fin n → OpModSec → OpModSec}
    {comp_R : OpPhysicalComparison (Fin n) (Fin n)}
    {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a)}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)}
    {T1 T2 : Prop} (f : T1 → T2) (h : H4AnConjRealBlock R J_aff_R chartSwap JOp TOp ZOp jMod comp_R Cbar C T1) :
    H4AnConjRealBlock R J_aff_R chartSwap JOp TOp ZOp jMod comp_R Cbar C T2 :=
  h4an_and4_map (h4an_and4_map (h4an_and4_map f)) h

private lemma h4an_part1Body_map_tail {Λ : ℝ} {ι α : Type} [Fintype α] {r0 : MPt → ι → H3ModQ → Prop}
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0}
    {n : ℕ} {R : IndependentOperatorTuple (Fin n)} {ref : Fin n → ι} {chartSwap : Fin n → Fin n}
    {h_to : CalibratedAffineHom ι (Fin n)} {h_from : CalibratedAffineHom (Fin n) ι} {J_aff_R : CalibratedAffineHom (Fin n) (Fin n)}
    {JOp : Fin n → F1ZSym → F1ZSym} {TOp : Fin n → Fin n → F1ZSym} {ZOp : Fin n → F1ZSym} {jMod : Fin n → OpModSec → OpModSec}
    {comp_R : OpPhysicalComparison (Fin n) (Fin n)} {γ : Type} [Fintype γ]
    {Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a)}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)}
    {old : γ → α} {T1 T2 : Prop} (f : T1 → T2)
    (h : H4AnPart1Body Λ O J_aff C0 n R ref chartSwap h_to h_from J_aff_R JOp TOp ZOp jMod comp_R γ Cbar C old T1) :
    H4AnPart1Body Λ O J_aff C0 n R ref chartSwap h_to h_from J_aff_R JOp TOp ZOp jMod comp_R γ Cbar C old T2 :=
  ⟨h.1, h4an_geom_map (h4an_and4_map (fun m => ⟨m.1, m.2.1, m.2.2.1, h4an_conjReal_map f m.2.2.2⟩)) h.2⟩

private lemma h4an_from_2C (h2C : T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1)
    {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {r0 : MPt → ι → H3ModQ → Prop} (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hStd : h4RootSliceStandardAtV1 C0)
    (hCov : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ), P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) :
    ∃ (n0 : ℕ) (R0 : IndependentOperatorTuple (Fin n0)) (refR0 : Fin n0 → ι)
      (h_toR0 : CalibratedAffineHom ι (Fin n0)) (h_fromR0 : CalibratedAffineHom (Fin n0) ι)
      (J_aff_R0 : CalibratedAffineHom (Fin n0) (Fin n0)) (comp_R0 : OpPhysicalComparison (Fin n0) (Fin n0)),
      IsIndependentOperatorObjectV2 (Λ : ℂ) R0 ∧ IsOpFiniteRefinementV2 O R0 refR0 ∧
      h_toR0.base = id ∧ h_fromR0.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R0) h_toR0 ∧
      IsCalibratedAffineComparison (opToCalibratedAffine R0) (opToCalibratedAffine O) h_fromR0 ∧
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine R0) J_aff_R0 ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine R0) (conjCalibratedAffineTuple (opToCalibratedAffine R0)) J_aff_R0
        (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O)) (h4CompAffHom (opToCalibratedAffine O) h_fromR0 J_aff) (conjCalibratedAffineHom h_toR0)) ∧
      (∀ a b z i, AtlasInChart (conjOpTuple R0).OY ((conjOpTuple R0).Q 0 a b z) i → atlasCoord (conjOpTuple R0).phiY ((conjOpTuple R0).Q 0 a b z) i ∈ (conjCalibratedAffineHom J_aff_R0).Vsrc i) ∧
      (∀ a b z j, AtlasInChart R0.OY (R0.Q 0 a b z) j → atlasCoord R0.phiY (R0.Q 0 a b z) j ∈ (conjCalibratedAffineHom J_aff_R0).Vtgt j) ∧
      (∀ i j, f1IsSheafLocalOpMap ((conjOpTuple R0).UOp i) (opCompDtgt (conjOpTuple R0) R0 (conjCalibratedAffineHom J_aff_R0) i j) (comp_R0.kOp i j) (opCompPhaseMap (conjOpTuple R0) (conjCalibratedAffineHom J_aff_R0) i j)) ∧
      (∀ i1 i2 j1 j2, let D := opCompDov (conjOpTuple R0) R0 (conjCalibratedAffineHom J_aff_R0) i1 i2 j1 j2
        f1ZIsAnalytic 0 D (comp_R0.TOp i1 i2 j1 j2) ∧ f1FirstUnitClass D (comp_R0.TOp i1 i2 j1 j2) ∧
        f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 (comp_R0.TOp i1 i2 j1 j2)) (comp_R0.TOp i1 i2 j1 j2)) f1ZOne ∧
        f1ZEqOn D (f1ZProd 0 0 (comp_R0.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp_R0.TOp i1 i2 j1 j2))) f1ZOne ∧
        ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ (conjOpTuple R0).UOp i2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ D →
          MapsTo (fun q => opCompPhaseMap (conjOpTuple R0) (conjCalibratedAffineHom J_aff_R0) i2 j2 (f1ContactSymplect (R0.phiY j1 j2) (R0.cY j1 j2) q)) Vt Vs →
          ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (comp_R0.kOp i1 j1 ((conjOpTuple R0).phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (comp_R0.TOp i1 i2 j1 j2) (R0.phiOp j1 j2 (comp_R0.kOp i2 j2 P))) (f1ZAdjoint 0 (comp_R0.TOp i1 i2 j1 j2)))) ∧
      (∀ i1 i2 i3 j1 j2 j3, g5SatisfiesBothAssocDescent (opCompD3 (conjOpTuple R0) R0 (conjCalibratedAffineHom J_aff_R0) i1 i2 i3 j1 j2 j3)
        (comp_R0.kOp i1 j1) (R0.phiOp j1 j2) (comp_R0.TOp i1 i2 j1 j2) (comp_R0.TOp i2 i3 j2 j3) (comp_R0.TOp i1 i3 j1 j3) (R0.COp j1 j2 j3) ((conjOpTuple R0).COp i1 i2 i3)) := by
  have hEx : ∃ n0 R0 refR0 chartSwap0 h_toR0 h_fromR0 J_aff_R0 JOp0 TOp0 ZOp0 jMod0 comp_R0, ∃ (γ : Type) (fγ : Fintype γ),
      letI := fγ; ∃ Cbar C old, H4An2CB2bBody Λ O J_aff C0 n0 R0 refR0 chartSwap0 h_toR0 h_fromR0 J_aff_R0 JOp0 TOp0 ZOp0 jMod0 comp_R0 γ Cbar C old :=
    h2C.2.1.2.2.1 C0 hO hJ hStd hCov
  rcases hEx with ⟨n0, R0, refR0, _, h_toR0, h_fromR0, J_aff_R0, _, _, _, _, comp_R0, _, fγ, Cbar, C, old, hB⟩
  let _ := fγ
  have hG := hB.2; have hM := hG.2.2.2.2.2.2.2.2.2.2.2.2.2; have hR := hM.2.2.2.2.2.2.2.2
  have hAff0 := hR.2.1; have hComp0 := hR.2.2.2.2.2.1 (by rw [hAff0])
  exact ⟨n0, R0, refR0, h_toR0, h_fromR0, J_aff_R0, comp_R0, hG.2.1, hG.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1,
    hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hR.1.2.2.1, hR.1.2.2.2.1, by simpa only [hAff0] using hComp0.2.2.2.2.1,
    by simpa only [hAff0] using hComp0.2.2.2.2.2.1, by simpa only [g5SatisfiesBothAssocDescent, hAff0] using hComp0.2.2.2.2.2.2.1⟩

private lemma h4an_part1
    (h2C : T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1) (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1) (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1) (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {r0 : MPt → ι → H3ModQ → Prop} (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hC0_std : h4RootSliceStandardAtV1 C0)
    (hCov0 : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ), P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) :
    ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
      (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
      (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
      letI := fγ
      ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 a))
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a))
        (old : γ → α),
        H4AnPart1Body Λ O J_aff C0 n R ref chartSwap h_to h_from J_aff_R JOp TOp ZOp jMod comp_R γ Cbar C old
          (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar C) := by
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  let Obar := conjOpTuple O; have hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) Obar := hStarLam ▸ hConjAtlas.1 hO; have hA := (h4an_calObj hO).1.1
  obtain ⟨d, a0, U0, hXa0, hU0_o, hU0_sub, hU0_cov, hU0_sky_all⟩ := h4an_rooted_atlas_fin_cover hO C0 hCov0
  let ref0 : Fin d → ι := fun k => C0.index (a0 k)
  obtain ⟨Q0, _, _, _, _, _, _, _, _, _⟩ := hRestr (Λ : ℂ) ι d O ref0 U0 hO hU0_o hU0_sub hU0_cov
  let O_0 := Q0.object; let O_0bar := conjOpTuple O_0; have hO_0 := Q0.independent; have hO_0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0bar := hStarLam ▸ hConjAtlas.1 hO_0
  let J_aff_0 := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O)) (h4CompAffHom (opToCalibratedAffine O) Q0.fromHom J_aff) (conjCalibratedAffineHom Q0.toHom)
  have hJ0_base : J_aff_0.base = J_aff.base := funext fun x => by simp [J_aff_0, h4CompAffHom, Q0.fromBase, h4an_base_conjId Q0.toHom Q0.toBase]
  have hJ0_comp : IsCalibratedAffineComparison (opToCalibratedAffine O_0) (opToCalibratedAffine O_0bar) J_aff_0 :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hO_0) (h4an_calObj hObar) (h4an_calObj hO_0bar)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hO_0) (h4an_calObj hO) (h4an_calObj hObar) Q0.backward hJ.1) (h4an_57_conjComp h57 _ _ _ _ _ Q0.forward)
  have hJ0_rev : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine O_0)) (opToCalibratedAffine O_0) (conjCalibratedAffineHom J_aff_0) := by
    have h1 : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine O_0)) (conjCalibratedAffineTuple (conjCalibratedAffineTuple (opToCalibratedAffine O_0))) (conjCalibratedAffineHom J_aff_0) :=
      h4an_57_conjComp h57 _ _ (opToCalibratedAffine O_0) (opToCalibratedAffine O_0bar) J_aff_0 hJ0_comp
    rw [h4an_57_conjTupleInvol h57 _ (opToCalibratedAffine O_0)] at h1; exact h1
  have hJ0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_0) J_aff_0 :=
    ⟨hJ0_comp, hJ0_rev, by filter_upwards [hJ.2.2.1] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJ0_base] using hx,
      by filter_upwards [hJ.2.2.2] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJ0_base] using hx⟩
  let r0_open : MPt → ι → H3ModQ → Prop := fun x i q => ∃ a_c : α, C0.index a_c = i ∧ x ∈ C0.X a_c ∧ q ∈ C0.V a_c
  let C0_open : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0_open := { C0 with cover := fun _ _ _ h => h }
  have hSubord : ∀ {κ : Type} [Fintype κ] {T : IndependentOperatorTuple κ} {rT : κ → Fin d}
      (hT : IsIndependentOperatorObjectV2 (Λ : ℂ) T) (hRefOT : IsOpFiniteRefinementV2 O T (ref0 ∘ rT)) (hSub : ∀ a, T.UY a ⊆ U0 (rT a)),
      ∀ (a : κ) (q : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ T.modDom 0 a → ((q 0, q 1), (1 : ℂ)) ∈ T.modDom 0 a ∧ r0_open 0 (ref0 (rT a)) q := by
    intro κ _ T rT hT hRefOT hSub a q hq; refine ⟨hq, ?_⟩
    have hInT := ((h4an_modAt0 hT).2.1 a (q 0, q 1) 1).mp hq |>.2
    have hS' := h4an_atlasSame_symm hA ((hRefOT.2.2.2.2.1.self_of_nhds (T.modPatch a).1 (T.modPatch a).2 (q 0, q 1)).2 a hInT).1
    have hPatch : T.modPatch a = O.modPatch (ref0 (rT a)) := (hRefOT.1 a).1
    have hInO : AtlasInChart O.OY (O.Q 0 (O.modPatch (ref0 (rT a))).1 (O.modPatch (ref0 (rT a))).2 (q 0, q 1)) (ref0 (rT a)) := by rw [← hPatch]; exact hS'.1
    have hEqO : atlasCoord O.phiY (O.Q 0 (O.modPatch (ref0 (rT a))).1 (O.modPatch (ref0 (rT a))).2 (q 0, q 1)) (ref0 (rT a)) = atlasCoord T.phiY (T.Q 0 (T.modPatch a).1 (T.modPatch a).2 (q 0, q 1)) a := by rw [← hPatch]; exact hS'.2
    have hV := (hU0_sky_all (rT a) (O.modPatch (ref0 (rT a))).1 (O.modPatch (ref0 (rT a))).2 (q 0, q 1) hInO (hEqO.symm ▸ hSub a (h4an_atlasCoord_mem_U (h4an_calObj hT).1.1 hInT))).2.2
    have hQeq : (![(p1p1Coord (O.modPatch (ref0 (rT a))) (O.modPatch (ref0 (rT a))) (q 0, q 1)).1, (p1p1Coord (O.modPatch (ref0 (rT a))) (O.modPatch (ref0 (rT a))) (q 0, q 1)).2] : H3ModQ) = q := funext fun k => by fin_cases k <;> simp [p1p1Coord, p1FactorCoord]
    exact ⟨a0 (rT a), rfl, hXa0 (rT a), hQeq ▸ hV⟩
  obtain ⟨γ0, fγ0, N0, old0, _, hN0_X0, hN0_V, _, hN0_std, _, _, _, _, _, _, _⟩ :=
    hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) C0_open 0 O_0 ref0 (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ O_0.modDom 0 a)
      hA Q0.finite (h4an_refinement_near0 Q0.finite) (h4an_modAt0 hO) (h4an_modAt0 hO_0) hO_0.1.1 (hSubord (rT := id) hO_0 Q0.finite fun a _ h => congrFun Q0.chart a ▸ h)
  let _ := fγ0
  have hN0_stdAt : h4RootSliceStandardAtV1 N0 := fun g _ W' hW'o hW'sub => by rw [hN0_std g 0]; exact hC0_std (old0 g) (hN0_X0 g) W' hW'o (hW'sub.trans (by rw [hN0_V g]; exact fun _ h => h.1))
  have hN0_cov : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : Fin d) (q : H3ModQ), P1P1Same a b z (O_0.modPatch i).1 (O_0.modPatch i).2 (q 0, q 1) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O_0.modDom 0 i := fun a b z =>
    let ⟨i, h1, h2, hIn⟩ := (h4an_modAt0 hO_0).2.2.2.1 a b z; ⟨i, ![(p1p1Coord (a, b) (O_0.modPatch i) z).1, (p1p1Coord (a, b) (O_0.modPatch i) z).2], h4an_p1p1Same_coord h1 h2, ((h4an_modAt0 hO_0).2.1 i _ 1).mpr ⟨one_ne_zero, hIn⟩⟩
  obtain ⟨n0, R0, refR0, h_toR0, h_fromR0, J_aff_R0, comp_R0, hR0, hRefR0, hToR0_b, hFromR0_b, hToR0, hFromR0, hJR0, hJR0_germ, hSky_src0, hSky_tgt0, hComp0_k, hComp0_ov, hComp0_d3⟩ :=
    h4an_from_2C h2C N0 hO_0 hJ0 hN0_stdAt hN0_cov
  let N := n0 * n0; let e : Fin N ≃ Fin n0 × Fin n0 := finProdFinEquiv.symm
  let ref1 : Fin N → Fin n0 := fun idx => (e idx).1; let chartSwap : Fin N → Fin N := fun idx => e.symm ((e idx).2, (e idx).1)
  have hSwap_invol : ∀ idx, chartSwap (chartSwap idx) = idx := fun idx => by simp [chartSwap]
  obtain ⟨W, hW_o, hW_sub, hW_cov, hW_mem, hW_sym⟩ := h4an_sym_cover_W hConjAtlas hAffComp h57 hR0 hJR0 hSky_src0 hSky_tgt0
  obtain ⟨QR, hQR_OY, hQR_OOp, hQR_O3Op, _, hQR_cY, hQR_phiOp, hQR_COp, _, _⟩ := hRestr (Λ : ℂ) (Fin n0) N R0 ref1 W hR0 hW_o hW_sub hW_cov
  obtain ⟨hJR_base0_eq, hJR, hJR_src_all, hJR_tgt_all, hJR_f_agree, hJR_f_swap⟩ :=
    h4an_step5_J_aff_R (chartSwap := chartSwap) hConjAtlas hAffComp h57 QR hR0 hJR0 hW_sub (fun i y hy => ⟨(hW_mem i y hy).1, (hW_mem i y hy).2.1, (hW_mem i y hy).2.2.2⟩) (fun i y hy => ⟨(hW_sym i y hy).1, (hW_sym i y hy).2.1⟩)
  let R := QR.object; let Rbar := conjOpTuple R; have hR := QR.independent; have hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar := hStarLam ▸ hConjAtlas.1 hR; have hR0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple R0) := hStarLam ▸ hConjAtlas.1 hR0
  let J_aff_R := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine R0)) (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom J_aff_R0) (conjCalibratedAffineHom QR.toHom)
  let J_rev_R := conjCalibratedAffineHom J_aff_R; have hJR_base0 : J_rev_R.base 0 = 0 := hJR.2.1.2.1
  obtain ⟨hQuant_R, hOv_R⟩ := h4an_restrict_quant QR hR0bar hRbar hJR0 hW_sub (fun i y hy => ⟨(hW_mem i y hy).1, (hW_mem i y hy).2.1⟩)
    hQR_OY hQR_OOp hQR_O3Op (fun a b => (hQR_cY a b).1) hQR_phiOp hQR_COp J_aff_R hJR hJR_src_all hJR_tgt_all hJR_f_agree hComp0_k hComp0_ov hComp0_d3
  obtain ⟨hRUOp_Dsq, hSwapPt⟩ := h4an_dsq_and_swap QR hR0 hRbar hSwap_invol (fun i y hy => (hW_mem i y hy).2.2.1) (fun i y hy => ⟨(hW_sym i y hy).1, (hW_sym i y hy).2.1, (hW_sym i y hy).2.2.2⟩) J_aff_R hJR hJR_src_all hJR_tgt_all hJR_f_swap
  let ref0R : Fin N → Fin d := refR0 ∘ ref1; let ref : Fin N → ι := ref0 ∘ ref0R
  have hRef_O0R : IsOpFiniteRefinementV2 O_0 R ref0R := h4an_refinement_trans hR0 hR hRefR0 QR.finite
  have hRef_OR : IsOpFiniteRefinementV2 O R ref := h4an_refinement_trans hO_0 hR Q0.finite hRef_O0R
  have hW_U0 : ∀ i, W i ⊆ U0 (ref0R i) := fun i y hy => congrFun Q0.chart (ref0R i) ▸ (hRef_O0R.1 i).2.1 ((congrFun QR.chart i).symm ▸ hy)
  obtain ⟨γ, fγ, N_atl, old, hN_idx, hN_X0, hN_V, hN_X, hN_std, hN_flat, hN_line, hN_relSq, hN_baseFrame, _, hN_cone, hN_germ⟩ :=
    hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) C0_open 0 R ref (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a)
      hA hRef_OR (h4an_refinement_near0 hRef_OR) (h4an_modAt0 hO) (h4an_modAt0 hR) hR.1.1 (hSubord hR hRef_OR fun a y hy => hW_U0 a (congrFun QR.chart a ▸ hy))
  let _ := fγ
  have hN_stdAt : h4RootSliceStandardAtV1 N_atl := fun g _ W' hW'o hW'sub => by rw [hN_std g 0]; exact hC0_std (old g) (hN_X0 g) W' hW'o (hW'sub.trans (by rw [hN_V g]; exact fun _ h => h.1))
  have hSame_N : h4SameOriginalRootSliceV1 C0 N_atl old :=
    ⟨fun g => ⟨hN_X0 g, by rw [hN_V g]; exact fun _ h => h.1⟩, hN_std, hN_relSq, hN_baseFrame, fun g s hs p hp =>
      let ⟨eG, hRead, hFwd, hBwd⟩ := hN_germ g s hs p hp; ⟨hN_X0 g, ⟨by have hq := hp.1; change h1ProjectiveAngleV1 p ∈ N_atl.V g at hq; rw [hN_V g] at hq; exact hq.1, hp.2⟩, eG, hRead, hFwd, hBwd⟩⟩
  have hConeR_ne : R.coneFrame 0 ≠ 0 := h4an_coneFrame_ne hR
  have hN_nonempty : ∃ g : γ, (0 : MPt) ∈ N_atl.X g := by
    obtain ⟨idx, _, _, hIn⟩ := (h4an_modAt0 hR).2.2.2.1 false false (0, 0)
    obtain ⟨g, _, hXg, _⟩ := N_atl.cover 0 idx ![(p1p1Coord (false, false) (R.modPatch idx) (0, 0)).1, (p1p1Coord (false, false) (R.modPatch idx) (0, 0)).2] (((h4an_modAt0 hR).2.1 idx _ 1).mpr ⟨one_ne_zero, hIn⟩); exact ⟨g, hXg⟩
  have hN_fl0_ne : N_atl.flat 0 ((false, false), false) f1CalibratedConePt ≠ 0 :=
    (N_atl.flat_iso 0 hN_nonempty).2.1 ((false, false), false) f1CalibratedConePt ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩
  let lam : ℂ := R.coneFrame 0 / N_atl.flat 0 ((false, false), false) f1CalibratedConePt; have hlam_ne : lam ≠ 0 := div_ne_zero hConeR_ne hN_fl0_ne
  let C0_R := h4an_rescale_rootAtlas_flat N_atl lam hlam_ne
  have hC0R_flat0 : C0_R.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 := by simp [C0_R, lam, h4an_rescale_rootAtlas_flat, div_mul_cancel₀ _ hN_fl0_ne]
  have hC0R_flat_scale : ∀ s I z, C0_R.flat s I z = lam * C0.flat 0 I z := fun s I z => by simp [C0_R, C0_open, h4an_rescale_rootAtlas_flat, hN_flat s]
  have hC0R_flat_eq : C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 → ∀ s, C0_R.flat s = C0.flat 0 := fun hFlEq s => by
    have hLam1 : lam = 1 := by dsimp only [lam]; rw [hN_flat 0, hFlEq, hN_cone, div_self (hN_cone ▸ hConeR_ne)]
    funext I z; rw [hC0R_flat_scale, hLam1, one_mul]
  obtain ⟨Cbar_R0, hCbar_std, hCbar_idx, hCbar_flat_conj, hCbar_flat0, hCbar_line, hCbar_std_eq, hCbar_read⟩ :=
    hConjAtlas.2.1 C0_R hN_stdAt (fun g => by simp [C0_R, h4an_rescale_rootAtlas_flat, hN_X g])
  let Cbar_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a) :=
    h4an_castAtlasKeep (fun _ a q hq => by simpa [Rbar, conjOpTuple, opConjModDom, conjAngular, h4an_sigma_zero] using hq) Cbar_R0
  let C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => J_rev_R.base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a) := h4an_castAtlasBase hJR_base0.symm C0_R
  obtain ⟨ZOp, jMod, comp_R, hReal, hAff, hSpin, hKF, hT, hComp, hScale⟩ :=
    hConjAtlas.2.2.1 Cbar_R C0_R C_R hR hRbar hJR hSwap_invol hQuant_R hOv_R hCbar_std hN_stdAt (fun _ => rfl) (hCbar_flat0 hC0R_flat0) hC0R_flat0 hCbar_flat_conj hCbar_read
      (fun g => ⟨(hCbar_idx g).1, (hCbar_idx g).2.1, hN_X g, (hCbar_idx g).2.2⟩)
      (fun ab1 ab2 z t ht => by
        obtain ⟨idx, h1, h2, hIn1⟩ := (h4an_modAt0 hR).2.2.2.1 ab1 ab2 z
        have hIn : AtlasInChart R.OY (R.Q 0 ab1 ab2 z) idx := (h4an_atlasSame_trans (h4an_calObj hR).1.1 ((h4an_calObj hR).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ (h4an_p1p1Same_coord h1 h2)) (h4an_atlasSame_chart hIn1)).1
        exact ⟨idx, hIn, hRUOp_Dsq idx (h4an_skyUOp hR ht hIn)⟩)
      (h4an_pair_cov hO hR hRbar hRef_OR hSwap_invol hJR (congrFun QR.chart) hW_U0 (fun k a' b' z' h1 h2 => ⟨(hU0_sky_all k a' b' z' h1 h2).1, (hU0_sky_all k a' b' z' h1 h2).2.1⟩) hRUOp_Dsq hSwapPt)
  let h_to := h4CompAffHom (opToCalibratedAffine R0) (h4CompAffHom (opToCalibratedAffine O_0) Q0.toHom h_toR0) QR.toHom
  let h_from := h4CompAffHom (opToCalibratedAffine O_0) (h4CompAffHom (opToCalibratedAffine R0) QR.fromHom h_fromR0) Q0.fromHom
  have hTo_b : h_to.base = id := funext fun x => by simp [h_to, h4CompAffHom, Q0.toBase, hToR0_b, QR.toBase]
  have hFrom_b : h_from.base = id := funext fun x => by simp [h_from, h4CompAffHom, Q0.fromBase, hFromR0_b, QR.fromBase]
  have hTo_c : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hO) (h4an_calObj hR0) (h4an_calObj hR) (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hO) (h4an_calObj hO_0) (h4an_calObj hR0) Q0.forward hToR0) QR.forward
  have hFrom_c : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hO_0) (h4an_calObj hO) (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hR0) (h4an_calObj hO_0) QR.backward hFromR0) Q0.backward
  have hJR_base_ev : J_aff_R.base =ᶠ[𝓝 (0 : MPt)] J_aff.base := by
    have hJR_base : J_aff_R.base = J_aff_R0.base := hJR_base0_eq
    filter_upwards [hJR0_germ.1] with x hx; rw [hJR_base]; simpa [h4CompAffHom, hFromR0_b, h4an_base_conjId h_toR0 hToR0_b, hJ0_base] using hx
  have hCR := h4an_cast_atlas_props (C0 := C0) (C0_R := C0_R) hN_stdAt hSame_N hJR_base0
  have hBody : H4AnPart1Body Λ O J_aff C0 N R ref chartSwap h_to h_from J_aff_R
      (fun i => comp_R0.kOp (ref1 i) (ref1 (chartSwap i))) (fun i j => comp_R0.TOp (ref1 i) (ref1 j) (ref1 (chartSwap i)) (ref1 (chartSwap j)))
      ZOp jMod comp_R γ Cbar_R C_R old
      (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap (fun i => comp_R0.kOp (ref1 i) (ref1 (chartSwap i)))
        (fun i j => comp_R0.TOp (ref1 i) (ref1 j) (ref1 (chartSwap i)) (ref1 (chartSwap j))) ZOp (fun i v => opModSmul s (jMod i v)) Cbar_R C_R) :=
    ⟨hN_X0, hJR_base0, hR, hRbar, hRef_OR, hSwap_invol, hTo_b, hFrom_b, hTo_c, hFrom_c,
      h4an_fixed_mark_rigidity h57 (h4an_calObj hO) (h4an_calObj hO) (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hO) (h4an_calObj hR) (h4an_calObj hO) hTo_c hFrom_c) (h4an_id_comp (h4an_calObj hO))
        (Eventually.of_forall fun x => by change h_from.base (h_to.base x) = x; rw [hTo_b, hFrom_b]; rfl),
      h4an_fixed_mark_rigidity h57 (h4an_calObj hR) (h4an_calObj hR) (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hO) (h4an_calObj hR) hFrom_c hTo_c) (h4an_id_comp (h4an_calObj hR))
        (Eventually.of_forall fun x => by change h_to.base (h_from.base x) = x; rw [hFrom_b, hTo_b]; rfl),
      hJR, h4an_fixed_mark_rigidity h57 (h4an_calObj hR) (h4an_calObj hRbar) hJR.1
        (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hObar) (h4an_calObj hRbar) (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4an_calObj hR) (h4an_calObj hO) (h4an_calObj hObar) hFrom_c hJ.1) (h4an_57_conjComp h57 _ _ _ _ _ hTo_c))
        (hJR_base_ev.trans (Eventually.of_forall fun x => by change J_aff.base x = (conjCalibratedAffineHom h_to).base (J_aff.base (h_from.base x)); rw [hFrom_b, h4an_base_conjId h_to hTo_b]; rfl)),
      hCbar_std, hCR.1, fun g => ⟨(hCbar_idx g).1.trans (hCR.2.1 g).1.symm, (hN_idx g).trans (congrArg ref (hCR.2.1 g).1.symm), (hCbar_idx g).2.1, (hCR.2.1 g).2.1.trans (hN_X g), (hCR.2.1 g).2.2.symm ▸ (hCbar_idx g).2.2⟩,
      hCR.2.2.1, fun g s q => (hCR.2.2.2.1 g s q).trans (hN_line g s q), ⟨lam, hlam_ne, fun s I z => by rw [hCR.2.2.2.2.1 s]; exact hC0R_flat_scale s I z⟩,
      fun hFlEq s => (hCR.2.2.2.2.1 s).trans (hC0R_flat_eq hFlEq s), hCbar_flat0 hC0R_flat0, by rw [hCR.2.2.2.2.1 0]; exact hC0R_flat0,
      fun I z => by rw [hCR.2.2.2.2.1 0]; exact hCbar_flat_conj I z, fun g q => by rw [hCR.2.2.2.1 g 0]; exact hCbar_line g q,
      fun g s v => by rw [hCR.2.2.2.2.2 g 0]; exact hCbar_std_eq g s v, fun g s hs p hp v hv => by rw [hCR.2.2.2.1 g 0, hCR.2.2.2.2.2 g 0]; exact hCbar_read g s hs p hp v hv,
      hReal, hAff, hSpin, hKF, hT, hComp, hScale⟩
  exact ⟨N, R, ref, chartSwap, h_to, h_from, J_aff_R, fun i => comp_R0.kOp (ref1 i) (ref1 (chartSwap i)), fun i j => comp_R0.TOp (ref1 i) (ref1 j) (ref1 (chartSwap i)) (ref1 (chartSwap j)),
    ZOp, jMod, comp_R, γ, fγ, Cbar_R, C_R, old, hBody⟩

private lemma h4an_part2_uniq (hEqv : T_h_4c2d_rooted_real_structure_equivalence_v1)
    {Λ : ℝ} {κ β₂ : Type} [Fintype β₂] {r2_0 : MPt → κ → H3ModQ → Prop}
    {O2 : IndependentOperatorTuple κ} {J_aff2 : CalibratedAffineHom κ κ}
    {C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2) (fun _ => (0 : MPt)) r2_0}
    {n : ℕ} {R2 : IndependentOperatorTuple (Fin n)} {ref2 : Fin n → κ} {chartSwap2 : Fin n → Fin n}
    {h_to2 : CalibratedAffineHom κ (Fin n)} {h_from2 : CalibratedAffineHom (Fin n) κ} {J_aff_R2 : CalibratedAffineHom (Fin n) (Fin n)}
    {JOp2 : Fin n → F1ZSym → F1ZSym} {TOp2 : Fin n → Fin n → F1ZSym} {ZOp2 : Fin n → F1ZSym} {jMod2 : Fin n → OpModSec → OpModSec}
    {comp_R2 : OpPhysicalComparison (Fin n) (Fin n)} {γ : Type} [Fintype γ]
    {Cbar_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R2) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R2).modDom 0 a)}
    {C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R2) (fun _ => (conjCalibratedAffineHom J_aff_R2).base 0) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.modDom 0 a)}
    {old2 : γ → β₂} {Tail : Prop}
    (hBody : H4AnPart1Body Λ O2 J_aff2 C2_0 n R2 ref2 chartSwap2 h_to2 h_from2 J_aff_R2 JOp2 TOp2 ZOp2 jMod2 comp_R2 γ Cbar_R2 C_R2 old2 Tail) :
    H4AnPart2Uniq R2 chartSwap2 J_aff_R2 JOp2 TOp2 ZOp2 jMod2 Cbar_R2 C_R2 := by
  have hG := hBody.2; have hJR2_b0 := hG.1; have hR2 := hG.2.1; have hR2bar := hG.2.2.1
  have hMid := hG.2.2.2.2.2.2.2.2.2.2.2.2.2; have hC_R2_std := hMid.2.1
  have hCR := hMid.2.2.2.2.2.2.2.2.2.2.2.2.2; have hReal_R2 := hCR.1; have hAff_R2 := hCR.2.1; have hSpin_R2 := hCR.2.2.1
  have hKF_R2 := hCR.2.2.2.1; have hT_R2 := hCR.2.2.2.2.1; have hComp_R2 := hCR.2.2.2.2.2.1
  intro J_aff_R2' JOp2' TOp2' ZOp2' jMod2' comp_R2' C_R2' hC_eq hReal_R2' hAff_R2' hSpin_R2' hKF_R2' hT_R2' hComp_R2' hGerm
  have hBaseEq1 : comp_R2.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2).base 0 := by rw [hAff_R2]
  have hBaseEq2 : comp_R2'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2').base 0 := by rw [hAff_R2']
  obtain ⟨P, hIsoP⟩ := (hEqv.2.2.1.1 Cbar_R2 (hBaseEq1.symm ▸ C_R2) (hBaseEq2.symm ▸ C_R2') hR2 hR2bar
    (by rw [hBaseEq1, hJR2_b0]; exact h4an_locData0 hR2) (h4an_eqrec_std hBaseEq1 C_R2 hC_R2_std)
    (fun h0 => h4an_eqrec_trans hBaseEq1 hBaseEq2 h0 C_R2 C_R2' hC_eq)
    hAff_R2 hAff_R2' (hSpin_R2.trans hSpin_R2'.symm) (fun i => ⟨(hKF_R2 i).1, (hKF_R2' i).1, (hKF_R2 i).2, (hKF_R2' i).2⟩) (fun i j => ⟨hT_R2 i j, hT_R2' i j⟩)
    (hComp_R2 hBaseEq1) (hComp_R2' hBaseEq2)
    (fun h1 => by rw [h4an_eqrec_cancel hBaseEq1 h1 C_R2]; exact hReal_R2)
    (fun h2 => by rw [h4an_eqrec_cancel hBaseEq2 h2 C_R2']; exact hReal_R2')).mpr hGerm
  exact ⟨P, hIsoP, fun P' hIsoP' => ((hEqv.1 (chartSwap := chartSwap2) Cbar_R2 hR2).2.1 C_R2 C_R2' hReal_R2 hReal_R2' hIsoP).2 hIsoP'⟩

private lemma h4an_part1Body_to_part3Body {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites} {p : H1PassiveParameterV1 k} {Λ_r : ℝ}
    {J_p : CalibratedAffineHom ι ι} (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (hK_ep : h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep)
    {n : ℕ} {R_p : IndependentOperatorTuple (Fin n)} {ref_p : Fin n → ι} {chartSwap_p : Fin n → Fin n}
    {h_to_p : CalibratedAffineHom ι (Fin n)} {h_from_p : CalibratedAffineHom (Fin n) ι} {J_aff_p : CalibratedAffineHom (Fin n) (Fin n)}
    {JOp_p : Fin n → F1ZSym → F1ZSym} {TOp_p : Fin n → Fin n → F1ZSym} {ZOp_p : Fin n → F1ZSym} {jMod_p : Fin n → OpModSec → OpModSec}
    {comp_p : OpPhysicalComparison (Fin n) (Fin n)} {γ : Type} [Fintype γ]
    {Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => conjOpTuple R_p) (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R_p).modDom 0 c)}
    {C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_p) (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c)}
    {old_p : γ → α}
    (hBody : H4AnPart1Body Λ_r (O p.1 p.2) J_p ({ K_ep.atlas with cover := fun _ _ _ h => h } : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O p.1 p.2) (fun _ => (0 : MPt)) (fun s i q => ∃ c : α, K_ep.atlas.index c = i ∧ s ∈ K_ep.atlas.X c ∧ q ∈ K_ep.atlas.V c))
      n R_p ref_p chartSwap_p h_to_p h_from_p J_aff_p JOp_p TOp_p ZOp_p jMod_p comp_p γ Cbar_p C_p old_p
      (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p)) :
    H4AnPart3Body F p Λ_r J_p K_ep n R_p ref_p chartSwap_p h_to_p h_from_p J_aff_p JOp_p TOp_p ZOp_p jMod_p comp_p γ Cbar_p C_p old_p :=
  have ⟨hK_idx, hK_X, _⟩ := hK_ep
  ⟨hK_ep, h4an_geom_map (fun m =>
    ⟨fun c => ⟨(hK_idx (old_p c)).symm.trans (m.2.2.1 c).2.1, (hK_X (old_p c) 0).mp (hBody.1 c)⟩,
      m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.2.1 K_ep.reference, m.2.2.2.2.2.2.2⟩) hBody.2⟩

end AnchoredLiftAssembly

/-! ### 6. Main Public Theorem (`S_h_4c2d_anchored_real_structure_lift_v1_projective_v1_v1`) -/

theorem S_h_4c2d_anchored_real_structure_lift_v1_projective_v1_v1
    (h2C : T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1)
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hEqv : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hRetEp : T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1) :
    T_h_4c2d_anchored_real_structure_lift_v1_projective_v1 := by
  refine ⟨fun C0 hO hJ hStd hCov => h4an_part1 h2C hConjAtlas hRestr hAffComp hRefSlice h57 C0 hO hJ hStd hCov, ?_, ?_⟩
  · intro Λ ι κ α₁ β₁ β₂ _ _ _ O1 O2 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 c12 c21 rbar1 r1 r2_0 Cbar1 C1 C2_0 hO1 hO2 hReal1 hc12_aff hc21_aff hInv12 hInv21 hC2_std hC2_cov
    obtain ⟨hJ2, hc12_real, hc21_real, _⟩ := h2C.2.2.1 Cbar1 C1 C2_0 hO1 hO2 hReal1 hc12_aff hc21_aff hInv12 hInv21 hC2_std hC2_cov
    let J_aff2 := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O1)) (h4CompAffHom (opToCalibratedAffine O1) c21.affHom J_aff1) (conjCalibratedAffineHom c12.affHom)
    refine ⟨hJ2, hc12_real, hc21_real, ?_⟩
    change ∃ n R2 ref2 chartSwap2 h_to2 h_from2 J_aff_R2 JOp2 TOp2 ZOp2 jMod2 comp_R2, ∃ (γ : Type) (fγ : Fintype γ), letI := fγ
      ∃ Cbar_R2 C_R2 old2, H4AnPart1Body Λ O2 J_aff2 C2_0 n R2 ref2 chartSwap2 h_to2 h_from2 J_aff_R2 JOp2 TOp2 ZOp2 jMod2 comp_R2 γ Cbar_R2 C_R2 old2
        ((∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2 (fun i v => opModSmul s (jMod2 i v)) Cbar_R2 C_R2) ∧
          H4AnPart2Uniq R2 chartSwap2 J_aff_R2 JOp2 TOp2 ZOp2 jMod2 Cbar_R2 C_R2)
    rcases h4an_part1 h2C hConjAtlas hRestr hAffComp hRefSlice h57 C2_0 hO2 hJ2 hC2_std hC2_cov with
      ⟨n, R2, ref2, chartSwap2, h_to2, h_from2, J_aff_R2, JOp2, TOp2, ZOp2, jMod2, comp_R2, γ, fγ, Cbar_R2, C_R2, old2, hBody⟩
    exact ⟨n, R2, ref2, chartSwap2, h_to2, h_from2, J_aff_R2, JOp2, TOp2, ZOp2, jMod2, comp_R2, γ, fγ, Cbar_R2, C_R2, old2,
      h4an_part1Body_map_tail (fun hRig => ⟨hRig, h4an_part2_uniq hEqv hBody⟩) hBody⟩
  · intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F p Λ_r hp hL
    have hOp : IsIndependentOperatorObjectV2 (Λ_r : ℂ) (O p.1 p.2) := hL ▸ F.base.fibre p ⟨F.base.parameter_retained hp.1, Metric.closedBall_subset_ball F.base.amplitude_upper hp.2⟩
    refine ⟨fun J_p hJp => ?_, (h2C.2.2.2.2.2 F p Λ_r hp hL).2⟩
    obtain ⟨K_ep, hK_ep⟩ := hRetEp.2 F.base (p, (0 : MPt)) (F.base.pointCore_center p hp) (h4an_locData0 hOp) (Or.inl (hRetEp.1 (O p.1 p.2) hOp).self_of_nhds)
    change ∃ K_ep n R_p ref_p chartSwap_p h_to_p h_from_p J_aff_p JOp_p TOp_p ZOp_p jMod_p comp_p, ∃ (γ : Type) (fγ : Fintype γ), letI := fγ
      ∃ Cbar_p C_p old_p, H4AnPart3Body F p Λ_r J_p K_ep n R_p ref_p chartSwap_p h_to_p h_from_p J_aff_p JOp_p TOp_p ZOp_p jMod_p comp_p γ Cbar_p C_p old_p
    let C_ep : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O p.1 p.2) (fun _ => (0 : MPt)) (fun s i q => ∃ c : α, K_ep.atlas.index c = i ∧ s ∈ K_ep.atlas.X c ∧ q ∈ K_ep.atlas.V c) :=
      { K_ep.atlas with cover := fun _ _ _ h => h }
    rcases h4an_part1 h2C hConjAtlas hRestr hAffComp hRefSlice h57 C_ep hOp hJp
      (fun c hc W hWo hWsub => ⟨(K_ep.standard c hc W hWo hWsub).1, (K_ep.standard c hc W hWo hWsub).2.1⟩)
      (fun l m z => let ⟨c, q, hcX, hqV, hSame⟩ := K_ep.cover l m z; ⟨K_ep.atlas.index c, q, hSame, c, rfl, hcX, hqV⟩) with
      ⟨n, R_p, ref_p, chartSwap_p, h_to_p, h_from_p, J_aff_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p, γ, fγ, Cbar_p, C_p, old_p, hBody⟩
    exact ⟨K_ep, n, R_p, ref_p, chartSwap_p, h_to_p, h_from_p, J_aff_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p, γ, fγ, Cbar_p, C_p, old_p,
      h4an_part1Body_to_part3Body K_ep hK_ep hBody⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
