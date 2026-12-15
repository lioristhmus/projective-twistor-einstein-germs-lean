module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_general_rooted_real_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_atlas_and_flat_real_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantize_prescribed_moving_cells_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Minimal Primitives & Accessors -/

section Primitives

private abbrev h4el_sheaf_comp (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.1
private abbrev h4el_57_toRay (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.1
private abbrev h4el_57_equivFix (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.2.1
private abbrev h4el_57_conjTupleInvol (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.1
private abbrev h4el_57_conjObj (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.1
private abbrev h4el_57_conjComp (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.1
private abbrev h4el_57_conjGermEq (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.2.1
private abbrev h4el_57_lorentzReal (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.2.2.2

private lemma h4el_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)
private lemma h4el_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext k; simp [LorentzWavePair.sigma]
private lemma h4el_sigma_invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext k; simp [LorentzWavePair.sigma]
private abbrev h4el_castAtlasBase {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x1 x2 : MPt} {r : MPt → ι → H3ModQ → Prop} (hx : x1 = x2)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x1) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x2) r :=
  Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) C hx
private def h4el_castAtlasKeep {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x0 : MPt} {r1 r2 : MPt → ι → H3ModQ → Prop}
    (hr : ∀ s i q, r2 s i q → r1 s i q)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r1) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r2 :=
  { C with cover := fun s i q hq => C.cover s i q (hr s i q hq) }
private lemma h4el_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
private lemma h4el_eqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym} (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) :
    f1ZEqOn U P R := fun d q hq => (h1 d q hq).trans (h2 d q hq)
private lemma h4el_eqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym} (hs : V ⊆ U) (h : f1ZEqOn U P Q) :
    f1ZEqOn V P Q := fun d q hq => h d q (hs hq)
private lemma h4el_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma h4el_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec} (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) :
    opModEqOn W u w := fun d p hp => (h1 d p hp).trans (h2 d p hp)
private lemma h4el_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4el_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
private lemma h4el_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (g5ConjPhasePt q) = conjVec (f1PhaseToContact q) := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, g5ConjPhasePt, conjVec, star_div₀]
private lemma h4el_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, mul_assoc])
private lemma h4el_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma h4el_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma h4el_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun a => by fin_cases a <;> rfl)
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h4el_cont_phaseToContact : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun a => by
    fin_cases a
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h4el_cont_contactToPhase : Continuous (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) :=
  (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop)).prodMk
    (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop))

private def h4el_rescale_rootAtlas_flat {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r)
    (lam : ℂ) (hlam : lam ≠ 0) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r :=
  { C with
    flat := fun s I z => lam * C.flat s I z
    flat_iso := fun s hs => by
      have hI := C.flat_iso s hs
      exact ⟨fun I x hx => let ⟨r, hr, hLoc⟩ := hI.1 I x hx; ⟨r, hr, fun y hy hd => congrArg (lam * ·) (hLoc y hy hd)⟩,
        fun I x hx => mul_ne_zero hlam (hI.2.1 I x hx),
        fun I J x hx => by simpa [mul_assoc, mul_left_comm] using congrArg (lam * ·) (hI.2.2 I J x hx)⟩ }

end Primitives

/-! ### 2. Atlas Helpers, Rigidity, and Refinement Transitivity -/

section AtlasAndRigidity

private lemma h4el_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h4el_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4el_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma h4el_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩

private lemma h4el_atlasCoord_mem_U {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    atlasCoord phiA p i ∈ U i := (hA.2.1 i p.1).2 (hA.2.2.2.2.1 p.1 i h)

private lemma h4el_cY_ne_zero {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) {i j : ι} {y : P9Pt} (hy : y ∈ C.O i j) : C.c i j y ≠ 0 := fun h0 => by
  have h1 := hC.1.2.1.1.2.2 i j i y hy (hC.1.1.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hC.1.2.1.1.2.1 i y ((hC.1.1.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm

private lemma h4el_atlasNbhd_inter {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {S : Set (ι × (Fin n → ℂ))} {V1 V2 : ι → Set (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) (h1 : IsAtlasNbhd U O phiA V1 S) (h2 : IsAtlasNbhd U O phiA V2 S) :
    IsAtlasNbhd U O phiA (fun i => {y ∈ V1 i | AtlasIn O phiA V2 (i, y)}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, ⟨⟨j, w⟩, hSame, hw2⟩⟩ => ?_, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  · have hCont := (hA.2.2.2.1 i j y hSame.1).continuousWithinAt.continuousAt ((hA.2.1 i j).1.mem_nhds hSame.1)
    filter_upwards [(h1.1 i).1.mem_nhds hy1, (hA.2.1 i j).1.mem_nhds hSame.1,
      hCont.eventually ((h2.1 j).1.mem_nhds (hSame.2.symm ▸ hw2))] with z hz1 hzO hzw
    exact ⟨hz1, ⟨(j, phiA i j z), ⟨hzO, rfl⟩, hzw⟩⟩
  · obtain ⟨q1, hq1, hq1V⟩ := h1.2 p hp; obtain ⟨q2, hq2, hq2V⟩ := h2.2 p hp
    exact ⟨q1, hq1, hq1V, ⟨q2, h4el_atlasSame_trans hA (h4el_atlasSame_symm hA hq1) hq2, hq2V⟩⟩

private lemma h4el_locData0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  have hSkyInc := (h4el_calObj hO).1
  obtain ⟨W1, hW1n, hW1hol⟩ := hSkyInc.2.2.1
  obtain ⟨W1', hW1'sub, hW1'o, h0W1'⟩ := mem_nhds_iff.mp (Filter.inter_mem hW1n hSkyInc.2.2.2)
  obtain ⟨W2, hW2n, hW2o, hW2ph⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨W3, hW3n, hW3o, hW3mod, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨W1' ∩ W2 ∩ W3, Filter.inter_mem (Filter.inter_mem (hW1'o.mem_nhds h0W1') hW2n) hW3n,
    (hW1'o.inter hW2o).inter hW3o, fun ab1 ab2 y hy => hW1hol ab1 ab2 y ⟨(hW1'sub hy.1.1.1).1, hy.2⟩,
    fun x hx => ⟨(hW1'sub hx.1.1).2, hW2ph x hx.1.2, hW3mod x hx.2⟩⟩

private lemma h4el_id_comp {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) : IsCalibratedAffineComparison C C (idCalibratedAffineHom C) := by
  have hA := hC.1.1; have hCon := hC.1.2.1; have hTor := hC.2.2.2.1; have hLift := hC.2.2.2.2.1
  obtain ⟨W1, hW1n, hW1hol⟩ := hC.1.2.2.1
  have hNbhd : IsAtlasNbhd C.U C.O C.phi C.U {p | ∃ ab1 ab2 z, p = C.Q 0 ab1 ab2 z} :=
    ⟨fun i => ⟨hA.1 i, Set.Subset.rfl⟩, fun p ⟨ab1, ab2, z, hp⟩ => by
      subst hp
      obtain ⟨j, hj⟩ := hW1hol ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW1n, trivial⟩
      exact ⟨(j, atlasCoord C.phi (C.Q 0 ab1 ab2 z) j), ⟨hj.1.self_of_nhds, rfl⟩,
        (hA.2.1 j _).2 (hA.2.2.2.2.1 _ j hj.1.self_of_nhds)⟩⟩
  have hMap : IsAtlasMapOn C.O C.phi C.O C.phi C.U id :=
    ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun y hy =>
        by simpa [AtlasInChart, (hA.2.2.1 p.1).1] using hy,
      differentiableAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun y hy =>
        (hA.2.2.1 p.1).2 y hy)⟩⟩
  have hMapsIff : ∀ p q, AtlasMapsTo C.O C.phi C.O C.phi C.U id p q → AtlasMapsTo C.O C.phi C.O C.phi C.U id q p :=
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h4el_atlasSame_symm hA h3, h2, h4el_atlasSame_symm hA h1⟩
  have hDomEq : ∀ i j, {y | y ∈ C.U i ∧ AtlasInChart C.O (i, y) j} = C.O i j := fun i j => by
    ext y; exact ⟨fun h => h.2, fun h => ⟨(hA.2.1 i j).2 h, h⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd, hNbhd, hMap, hMap, hMapsIff, fun p q => hMapsIff q p,
    fun i j => by dsimp only [idCalibratedAffineHom, id_eq]; rw [hDomEq]; exact ⟨hCon.1.1 i j, hTor.1 i j⟩,
    fun i y j hyU hyO => by
      dsimp only [idCalibratedAffineHom, id_eq]
      exact ⟨fun h0 => by
          have h1 := hCon.1.2.2 i j i y hyO (hA.2.2.2.2.1 i j hyO)
          rw [h0, mul_zero, hCon.1.2.1 i y hyU] at h1; exact one_ne_zero h1.symm,
        fun w => hCon.2.2.2.2 i j y hyO w⟩,
    fun i i2 j j2 y y2 _ _ hSame hj hj2 => by
      dsimp only [idCalibratedAffineHom, id_eq, atlasCoord]
      have hy2eq : y2 = C.phi i i2 y := hSame.2.symm
      have hO1 : y ∈ C.O i j2 := (hA.2.2.2.2.2.2.1 i i2 j2 y hSame.1 (hy2eq ▸ hj2)).1
      have hO2 : C.phi i j y ∈ C.O j j2 := (hA.2.2.2.2.2.2.1 j i j2 (C.phi i j y) (hA.2.2.2.2.1 i j hj)
        (by rwa [hA.2.2.2.2.2.1 i j y hj])).1
      have hc1 := hCon.1.2.2 i i2 j2 y hSame.1 (hy2eq ▸ hj2)
      have hc2 := hCon.1.2.2 i j j2 y hj hO2
      have ha1 := hTor.2.2 i i2 j2 y hSame.1 (hy2eq ▸ hj2)
      have ha2 := hTor.2.2 i j j2 y hj hO2
      rw [← hy2eq] at hc1 ha1
      exact ⟨hc1.trans hc2.symm, by rw [add_comm, ← ha1, ha2, add_comm]⟩,
    by filter_upwards [hW1n, hLift] with x hxW hxL
       refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i j hi _ hj _ => ?_⟩⟩
       · obtain ⟨k, hk⟩ := hW1hol ab1 ab2 (x, z) ⟨hxW, trivial⟩
         exact ⟨(k, atlasCoord C.phi (C.Q x ab1 ab2 z) k), ⟨hk.1.self_of_nhds, rfl⟩,
           (hA.2.1 k _).2 (hA.2.2.2.2.1 _ k hk.1.self_of_nhds), h4el_atlasSame_symm hA ⟨hk.1.self_of_nhds, rfl⟩⟩
       · have hj' : AtlasInChart C.O (C.Q x ab1 ab2 z) j := (h4el_atlasSame_trans hA (h4el_atlasSame_chart hi) (h4el_atlasSame_chart hj)).1
         exact hxL.2.2.2.1 ab1 ab2 z i j hi hj'⟩

private lemma h4el_comp_to_physArrow {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hMat : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) * (1 : Matrix Index Index ℂ)) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    have hJ : ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) = 1 := by
      unfold ActualNonlinearMetricPullback.jacobian; rw [fderiv_id]; exact LinearMap.toMatrix'_id
    rw [hJ, mul_one, FullSpinGroup.vectorMatrix_one, mul_one, Matrix.toLin'_one]; rfl
  exact ⟨hc.1, by simp [hc.2.1], rfl, hMat.symm ▸ hc.2.2.1, hc.2.2.2.1, hc.2.1.symm ▸ hc.2.2.2.2.1,
    hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma h4el_phaseHom {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (a : ι) (b : κ) (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h a b (q.1, c • q.2) = ((opCompPhaseMap O1 h a b q).1, c • (opCompPhaseMap O1 h a b q).2) := by
  simp only [opCompPhaseMap, h4el_phaseToContact_smul q hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← h4el_contactToPhase_smul]

private lemma h4el_dtgt_conic {Lam : ℂ} {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h : CalibratedAffineHom ι κ) (a : ι) (b : κ) : f1IsConic (opCompDtgt O1 O2 h a b) := fun q hq c hc =>
  ⟨(hO2.1.1 b).2 q hq.1 c hc, by simpa [h4el_phaseToContact_smul q hc] using hq.2.1,
   by simpa [h4el_phaseToContact_smul q hc] using hq.2.2.1, by rw [h4el_phaseHom O1 h a b q hc]; exact (hO1.1.1 a).2 _ hq.2.2.2 c hc⟩

private lemma h4el_germEq_refl {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (_hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    CalibratedAffineComparisonGermEq C1 C2 h h := by
  refine ⟨Filter.EventuallyEq.rfl, h.Vsrc, hh.2.2.2.1, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl, fun i i2 j y y2 hy1 hy2 _ hSame hIn1 hIn2 => ?_⟩
  have hEq := hh.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j j y y2 hy1 hy2 hSame hIn1 hIn2
  have hy'U : atlasCoord C2.phi (h.f (i, y)) j ∈ C2.U j := (hC2.1.1.2.1 j _).2 (hC2.1.1.2.2.2.2.1 _ j hIn1)
  dsimp only at hEq
  rw [hC2.1.2.1.1.2.1 j _ hy'U, hC2.2.2.2.1.2.1 j _ hy'U, one_mul, inv_one, one_mul, add_zero] at hEq; exact hEq

private lemma h4el_germEq_symm {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 : CalibratedAffineHom ι κ}
    (heq : CalibratedAffineComparisonGermEq C1 C2 h1 h2) : CalibratedAffineComparisonGermEq C1 C2 h2 h1 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  obtain ⟨hb, W, hW, hWin, hWmap, hWus⟩ := heq
  refine ⟨hb.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hWmap p q hp).symm,
    fun i i2 j y y2 hy2 hy1 hWp hSame hIn2 hIn1 => ?_⟩
  have hSame' := h4el_atlasSame_symm hA1 hSame
  have hWp' : AtlasIn C1.O C1.phi W (i2, y2) := let ⟨q, hq, hqW⟩ := hWp; ⟨q, h4el_atlasSame_trans hA1 hSame' hq, hqW⟩
  obtain ⟨hu, hs⟩ := hWus i2 i j y2 y hy1 hy2 hWp' hSame' hIn1 hIn2
  have hc_inv : C1.c i2 i y2 * C1.c i i2 y = 1 := by
    have h1 := hCon1.1.2.2 i i2 i y hSame.1 (hSame.2.symm ▸ hSame'.1)
    rwa [hSame.2, hCon1.1.2.1 i y ((hA1.2.1 i i2).2 hSame.1)] at h1
  have ha_inv : C1.a i2 i y2 + (C1.c i2 i y2)⁻¹ * C1.a i i2 y = 0 := by
    have h1 := hTor1.2.2 i i2 i y hSame.1 (hSame.2.symm ▸ hSame'.1)
    rw [hSame.2, hTor1.2.1 i y ((hA1.2.1 i i2).2 hSame.1)] at h1; exact h1.symm
  have hc21 : C1.c i2 i y2 = (C1.c i i2 y)⁻¹ := eq_inv_of_mul_eq_one_left hc_inv
  have ha' : C1.a i2 i y2 = -(C1.c i i2 y * C1.a i i2 y) := by have := eq_neg_of_add_eq_zero_left ha_inv; rwa [hc21, inv_inv] at this
  refine ⟨by calc h1.unit i2 j y2 * C1.c i i2 y = h2.unit i j y * (C1.c i2 i y2 * C1.c i i2 y) := by rw [← hu]; ring
      _ = h2.unit i j y := by rw [hc_inv, mul_one], ?_⟩
  have h1' : (h1.unit i2 j y2)⁻¹ = (h2.unit i j y)⁻¹ * C1.c i i2 y := by rw [← hu, mul_inv, hc21, inv_inv]
  calc (h1.unit i2 j y2)⁻¹ * C1.a i i2 y + h1.shift i2 j y2
      = (h2.unit i j y)⁻¹ * (C1.c i i2 y * C1.a i i2 y + C1.a i2 i y2) + h2.shift i j y := by rw [h1', ← hs]; ring
    _ = h2.shift i j y := by rw [ha']; ring

private lemma h4el_germEq_trans {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 h3 : CalibratedAffineHom ι κ}
    (heq12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) (heq23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  obtain ⟨hb12, W1, hW1, hW1in, hW1map, hW1us⟩ := heq12; obtain ⟨hb23, W2, hW2, hW2in, hW2map, hW2us⟩ := heq23
  let W := fun i => {y ∈ W1 i | AtlasIn C1.O C1.phi W2 (i, y)}
  have hW_to1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p := fun _ ⟨q, hq, hqW⟩ => ⟨q, hq, hqW.1⟩
  have hW_to2 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W2 p := fun _ ⟨q, hq, hqW⟩ => let ⟨r, hr, hr2⟩ := hqW.2; ⟨r, h4el_atlasSame_trans hA1 hq hr, hr2⟩
  refine ⟨hb12.trans hb23, W, h4el_atlasNbhd_inter hA1 hW1 hW2,
    fun p hp => ⟨(hW1in p (hW_to1 p hp)).1, (hW2in p (hW_to2 p hp)).2⟩,
    fun p q hp => (hW1map p q (hW_to1 p hp)).trans (hW2map p q (hW_to2 p hp)),
    fun i i2 j y y2 hy1 hy3 hWp hSame hIn1 hIn3 => ?_⟩
  obtain ⟨⟨i1, y1⟩, hSame01, hy2, hImg⟩ := (hW1map (i, y) (j, atlasCoord C2.phi (h1.f (i, y)) j) (hW_to1 _ hWp)).mp
    ⟨(i, y), h4el_atlasSame_refl hA1 ((hA1.2.1 i i2).2 hSame.1), hy1, ⟨hIn1, rfl⟩⟩
  have hSame12 := h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSame01) hSame
  have hWp2 : AtlasIn C1.O C1.phi W2 (i1, y1) := let ⟨q, hq, hqW⟩ := hW_to2 _ hWp; ⟨q, h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSame01) hq, hqW⟩
  obtain ⟨hu12, hs12⟩ := hW1us i i1 j y y1 hy1 hy2 (hW_to1 _ hWp) hSame01 hIn1 hImg.1
  obtain ⟨hu23, hs23⟩ := hW2us i1 i2 j y1 y2 hy2 hy3 hWp2 hSame12 hImg.1 hIn3
  have hc_coc : C1.c i i2 y = C1.c i1 i2 y1 * C1.c i i1 y := by have h := hCon1.1.2.2 i i1 i2 y hSame01.1 (hSame01.2.symm ▸ hSame12.1); rw [hSame01.2] at h; exact h.symm
  have ha_coc : C1.a i i2 y = C1.a i1 i2 y1 + (C1.c i1 i2 y1)⁻¹ * C1.a i i1 y := by have h := hTor1.2.2 i i1 i2 y hSame01.1 (hSame01.2.symm ▸ hSame12.1); rwa [hSame01.2] at h
  have hu2_inv : (h2.unit i1 j y1)⁻¹ = (h3.unit i2 j y2)⁻¹ * (C1.c i1 i2 y1)⁻¹ := by rw [← hu23, mul_inv, mul_comm]
  exact ⟨by calc h3.unit i2 j y2 * C1.c i i2 y = (h3.unit i2 j y2 * C1.c i1 i2 y1) * C1.c i i1 y := by rw [hc_coc]; ring
      _ = h1.unit i j y := by rw [hu23, hu12],
    by calc (h3.unit i2 j y2)⁻¹ * C1.a i i2 y + h3.shift i2 j y2
        = ((h3.unit i2 j y2)⁻¹ * (C1.c i1 i2 y1)⁻¹) * C1.a i i1 y + ((h3.unit i2 j y2)⁻¹ * C1.a i1 i2 y1 + h3.shift i2 j y2) := by rw [ha_coc]; ring
      _ = h1.shift i j y := by rw [← hu2_inv, hs23, hs12]⟩

private lemma h4el_fixed_mark_rigidity (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ}
    (hh1 : IsCalibratedAffineComparison C1 C2 h1) (hh2 : IsCalibratedAffineComparison C1 C2 h2)
    (hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) : CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, ι', fι', S1, _, _, _, _, _, hRec1, _, _, _, hS1, hRS1, _⟩ := h4el_57_toRay h57 Lam ι C1 hC1
  obtain ⟨g2, κ', fκ', S2, _, _, _, _, _, hRec2, _, _, _, hS2, hRS2, _⟩ := h4el_57_toRay h57 Lam κ C2 hC2
  obtain ⟨_, eMetCal, _, _, heMetCal, _⟩ := (h4el_57_equivFix h57 Lam ι κ ι' κ' fι' fκ' C1 C2 S1 S2 g1 g2 hC1 hC2 hRec1 hRec2 hS1 hS2 hRS1 hRS2).2.2
  let a1 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h1, hh1⟩
  let a2 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h2, hh2⟩
  have hQeq : (Quot.mk (fun x y : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} =>
      CalibratedAffineComparisonGermEq C1 C2 x.1 y.1) a1) = Quot.mk _ a2 :=
    Quot.inductionOn (eMetCal.symm (Quot.mk _ a1))
      (fun F hF => hF.symm.trans ((heMetCal a2 F).mpr (((heMetCal a1 F).mp hF).trans hBase)))
      (eMetCal.apply_symm_apply (Quot.mk _ a1))
  let sRel : Setoid {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} :=
    ⟨fun x y => CalibratedAffineComparisonGermEq C1 C2 x.1 y.1,
      ⟨fun x => h4el_germEq_refl hC1 hC2 x.2, fun {_ _} h => h4el_germEq_symm hC1 h, fun {_ _ _} h12 h23 => h4el_germEq_trans hC1 h12 h23⟩⟩
  exact Quotient.exact (s := sRel) hQeq

private lemma h4el_realInv_sq_germEq (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℝ} {ι : Type} {C : CalibratedAffineTuple ι} {J : CalibratedAffineHom ι ι}
    (hC : IsCalibratedAffineObject (Λ : ℂ) C) (hJ : IsCalibratedAffineRealityInvolution C J) :
    CalibratedAffineComparisonGermEq C C
      (h4CompAffHom (conjCalibratedAffineTuple C) J (conjCalibratedAffineHom J))
      (idCalibratedAffineHom C) := by
  have hCbar : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple C) :=
    Complex.conj_ofReal Λ ▸ h4el_57_conjObj h57 (Λ : ℂ) ι C hC
  exact h4el_fixed_mark_rigidity h57 hC hC
    (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ hC hCbar hC hJ.1 hJ.2.1)
    (h4el_id_comp hC) hJ.2.2.1

private lemma h4el_realInv_rev_sq_germEq (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℝ} {ι : Type} {C : CalibratedAffineTuple ι} {J : CalibratedAffineHom ι ι}
    (hC : IsCalibratedAffineObject (Λ : ℂ) C) (hJ : IsCalibratedAffineRealityInvolution C J) :
    CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple C) (conjCalibratedAffineTuple C)
      (h4CompAffHom C (conjCalibratedAffineHom J) J)
      (idCalibratedAffineHom (conjCalibratedAffineTuple C)) := by
  have hCbar : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple C) :=
    Complex.conj_ofReal Λ ▸ h4el_57_conjObj h57 (Λ : ℂ) ι C hC
  exact h4el_fixed_mark_rigidity h57 hCbar hCbar
    (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ hCbar hC hCbar hJ.2.1 hJ.1)
    (h4el_id_comp hCbar) hJ.2.2.2

private lemma h4el_refinement_near0 {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) : h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h4el_refinement_trans {Lam : ℂ} {ι κ μ : Type} [Fintype κ] [Fintype μ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {O3 : IndependentOperatorTuple μ}
    {r1 : κ → ι} {r2 : μ → κ}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (h12 : IsOpFiniteRefinementV2 O1 O2 r1) (h23 : IsOpFiniteRefinementV2 O2 O3 r2) :
    IsOpFiniteRefinementV2 O1 O3 (r1 ∘ r2) := by
  have hA2 := (h4el_calObj hO2).1.1
  refine ⟨fun a => ⟨(h23.1 a).1.trans (h12.1 (r2 a)).1, (h23.1 a).2.1.trans (h12.1 (r2 a)).2.1, (h23.1 a).2.2.trans (h12.1 (r2 a)).2.2⟩,
    fun a b => ⟨(h23.2.1 a b).1.trans (h12.2.1 (r2 a) (r2 b)).1, (h23.2.1 a b).2.trans (h12.2.1 (r2 a) (r2 b)).2⟩,
    fun a b c => (h23.2.2.1 a b c).trans (h12.2.2.1 (r2 a) (r2 b) (r2 c)),
    fun a b c d => (h23.2.2.2.1 a b c d).trans (h12.2.2.2.1 (r2 a) (r2 b) (r2 c) (r2 d)),
    ?_, h23.2.2.2.2.2.1,
    fun a b y hy => let h1 := h23.2.2.2.2.2.2.1 a b y hy; let h2 := h12.2.2.2.2.2.2.1 (r2 a) (r2 b) y ((h23.2.1 a b).1 hy)
      ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩,
    fun a y hy => (h23.2.2.2.2.2.2.2.1 a y hy).trans (h12.2.2.2.2.2.2.2.1 (r2 a) y ((h23.1 a).2.1 hy)),
    fun a b => h4el_eqOn_trans (h23.2.2.2.2.2.2.2.2.1 a b) (h4el_eqOn_mono (h23.2.1 a b).2 (h12.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b))),
    fun a b Vs Vt m P hVso hVsc hVs hVto hVtc hVt hMap hP =>
      h4el_eqOn_trans (h23.2.2.2.2.2.2.2.2.2.1 a b Vs Vt m P hVso hVsc hVs hVto hVtc hVt hMap hP)
        (h12.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) Vs Vt m P hVso hVsc (hVs.trans (h23.1 b).2.2) hVto hVtc (hVt.trans (h23.2.1 a b).2)
          (fun q hq => by have hEq := h23.2.2.2.2.2.2.1 a b (f1PhaseToContact q) ((hO3.2.2.2.2.2.1 a b).1 (hVt hq)); simpa [f1ContactSymplect, hEq.1, hEq.2.1] using hMap hq) hP),
    fun a b c => h4el_eqOn_trans (h23.2.2.2.2.2.2.2.2.2.2.1 a b c) (h4el_eqOn_mono (h23.2.2.1 a b c) (h12.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) (r2 c))),
    ?_,
    fun a b x ab1 ab2 p => (h23.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x ab1 ab2 p).trans (h12.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x ab1 ab2 p),
    fun a b x ab1 ab2 p => (h23.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x ab1 ab2 p).trans (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x ab1 ab2 p),
    fun a b x => (h23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x).trans (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x),
    fun a b x ab1 ab2 p => (h23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x ab1 ab2 p).trans (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x ab1 ab2 p),
    h23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · filter_upwards [h12.2.2.2.2.1, h23.2.2.2.2.1] with x h1 h2 ab1 ab2 z
    have hSameUp : ∀ a, AtlasInChart O3.OY (O3.Q x ab1 ab2 z) a →
        AtlasSame O1.OY O1.phiY (r1 (r2 a), atlasCoord O3.phiY (O3.Q x ab1 ab2 z) a) (O1.Q x ab1 ab2 z) ∧ O3.tau x ab1 ab2 z a = O1.tau x ab1 ab2 z (r1 (r2 a)) := fun a ha => by
      obtain ⟨hS2, hT2⟩ := (h2 ab1 ab2 z).2 a ha; have hS2' := h4el_atlasSame_symm hA2 hS2
      obtain ⟨hS1, hT1⟩ := (h1 ab1 ab2 z).2 (r2 a) hS2'.1
      have hEq : O2.phiY (O2.Q x ab1 ab2 z).1 (r2 a) (O2.Q x ab1 ab2 z).2 = O3.phiY (O3.Q x ab1 ab2 z).1 a (O3.Q x ab1 ab2 z).2 := hS2'.2
      exact ⟨by simpa [atlasCoord, hEq] using hS1, hT2.trans hT1⟩
    obtain ⟨a, ha, _⟩ := (h2 ab1 ab2 z).1; exact ⟨⟨a, ha, (hSameUp a ha).1⟩, hSameUp⟩
  · filter_upwards [h12.2.2.2.2.2.2.2.2.2.2.2.1, h23.2.2.2.2.2.2.2.2.2.2.2.1, h23.2.2.2.2.1] with x h1 h2 hQ2
    refine ⟨fun a => (h2.1 a).trans (h1.1 (r2 a)), fun a U W m d P v hL hP hv => ?_, fun a b Ws Wt d v hOv hv => ?_, fun a q => (h2.2.2.2 a q).trans (h1.2.2.2 (r2 a) q)⟩
    · have hL2 : OpModDomLiftsInto O2 x (r2 a) U W :=
        ⟨hL.1, hL.2.1, hL.2.2.1.trans (h23.1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1.trans (h2.1 a), fun pt hpt => by
          have hpt' := hL.2.2.2.2.2.2 pt hpt; have hS2' := h4el_atlasSame_symm hA2 ((hQ2 (O3.modPatch a).1 (O3.modPatch a).2 pt.1).2 a hpt'.1).1
          exact ⟨by simpa [AtlasInChart, opToCalibratedAffine, (h23.1 a).1] using hS2'.1, by
            have hEqC : atlasCoord O2.phiY (O2.Q x (O2.modPatch (r2 a)).1 (O2.modPatch (r2 a)).2 pt.1) (r2 a) =
                atlasCoord O3.phiY (O3.Q x (O3.modPatch a).1 (O3.modPatch a).2 pt.1) a := by simpa [opToCalibratedAffine, (h23.1 a).1, atlasCoord] using hS2'.2
            rw [hEqC]; exact hpt'.2⟩⟩
      exact h4el_modEq_trans (h2.2.1 a U W m d P v hL hP hv) (h1.2.1 (r2 a) U W m d P v hL2 hP hv)
    · have hDom : ∀ {c e pt}, pt ∈ opModDomOv O3 x c e → pt ∈ opModDomOv O2 x (r2 c) (r2 e) := fun {c e pt} hpt => by
        have hS_c := h4el_atlasSame_symm hA2 ((hQ2 (O3.modPatch c).1 (O3.modPatch c).2 pt.1).2 c hpt.2.2.2.1).1
        have hS_e := h4el_atlasSame_symm hA2 ((hQ2 (O3.modPatch c).1 (O3.modPatch c).2 pt.1).2 e hpt.2.2.2.2.1).1
        have hEqC : atlasCoord O2.phiY (O2.Q x (O2.modPatch (r2 c)).1 (O2.modPatch (r2 c)).2 pt.1) (r2 c) =
            atlasCoord O3.phiY (O3.Q x (O3.modPatch c).1 (O3.modPatch c).2 pt.1) c := by simpa [opToCalibratedAffine, (h23.1 c).1, atlasCoord] using hS_c.2
        exact ⟨h2.1 c hpt.1, by simpa [(h23.1 c).1, (h23.1 e).1] using hpt.2.1, by simpa [(h23.1 c).1, (h23.1 e).1] using hpt.2.2.1,
          by simpa [AtlasInChart, opToCalibratedAffine, (h23.1 c).1] using hS_c.1, by simpa [AtlasInChart, opToCalibratedAffine, (h23.1 c).1] using hS_e.1, by rw [hEqC]; exact (h23.2.1 c e).2 hpt.2.2.2.2.2.1,
          by simpa [(h23.1 c).1, (h23.1 e).1] using h2.1 e hpt.2.2.2.2.2.2⟩
      exact h4el_modEq_trans (h2.2.2.1 a b Ws Wt d v hOv hv)
        (h1.2.2.1 (r2 a) (r2 b) Ws Wt d v ⟨hOv.1, hOv.2.1, fun _ h => hDom (hOv.2.2.1 h), hOv.2.2.2.1, hOv.2.2.2.2.1, fun _ h => hDom (hOv.2.2.2.2.2.1 h),
          fun pt h => by simpa [(h23.1 a).1, (h23.1 b).1] using hOv.2.2.2.2.2.2 pt h⟩ hv)

end AtlasAndRigidity

/-! ### 3. Hausdorff Separation & Subordinate Finite Sky Cover -/

section SubordinateSkyCover

/-- Hausdorff separation in a 5D holomorphic atlas (`IsHoloAtlas` Clause 8). -/
private lemma h4el_hausdorff_sep {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phiA : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phiA) {i j : ι} {x y : P9Pt}
    (hx : x ∈ U i) (hy : y ∈ U j) (hne : ¬ AtlasSame O phiA (i, x) (j, y)) :
    ∃ ε > 0, ∀ u ∈ Metric.ball x ε ∩ U i, ∀ v ∈ Metric.ball y ε ∩ U j, ¬ AtlasSame O phiA (i, u) (j, v) := by
  by_contra hAll; push Not at hAll
  have hSeq : ∀ m : ℕ, ∃ u ∈ Metric.ball x (1 / ((m : ℝ) + 1)) ∩ U i,
      ∃ v ∈ Metric.ball y (1 / ((m : ℝ) + 1)) ∩ U j, AtlasSame O phiA (i, u) (j, v) :=
    fun m => hAll (1 / ((m : ℝ) + 1)) (div_pos one_pos (by exact_mod_cast Nat.succ_pos m))
  choose u hu v hv hSame using hSeq
  have hu_t : Filter.Tendsto u Filter.atTop (𝓝 x) :=
    Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hu n).1) ?_⟩
      rw [div_lt_iff₀ (by exact_mod_cast Nat.succ_pos n : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      rwa [div_lt_iff₀ hε, mul_comm] at h1
  have hv_t : Filter.Tendsto (fun m => phiA i j (u m)) Filter.atTop (𝓝 y) :=
    Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [(hSame n).2]
      refine lt_trans (Metric.mem_ball.mp (hv n).1) ?_
      rw [div_lt_iff₀ (by exact_mod_cast Nat.succ_pos n : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      rwa [div_lt_iff₀ hε, mul_comm] at h1
  exact hne (hA.2.2.2.2.2.2.2 i j x hx y hy ⟨u, fun m => (hSame m).1, hu_t, hv_t⟩)

/-- Finite open subchart cover of `O.Q 0` subordinate to a sky-covering root atlas `C0`:
every sky point `(a', b', z')` lying in `U_0 k` is finite in `O.modPatch (C0.index (a_0 k))` and
maps into `C0.V (a_0 k)`. -/
private lemma h4el_rooted_atlas_fin_cover {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {r0 : MPt → ι → H3ModQ → Prop}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (hCov0 : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
      P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) :
    ∃ (d : ℕ) (a0 : Fin d → α) (U0 : Fin d → Set P9Pt),
      (∀ k, (0 : MPt) ∈ C0.X (a0 k)) ∧ (∀ k, IsOpen (U0 k)) ∧ (∀ k, U0 k ⊆ O.UY (C0.index (a0 k))) ∧
      h4c2c_chartsCoverSky O 0 (fun k => C0.index (a0 k)) U0 ∧
      (∀ k (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasInChart O.OY (O.Q 0 a' b' z') (C0.index (a0 k)) →
        atlasCoord O.phiY (O.Q 0 a' b' z') (C0.index (a0 k)) ∈ U0 k →
        let σ := O.modPatch (C0.index (a0 k))
        (a' ≠ σ.1 → z'.1 ≠ 0) ∧ (b' ≠ σ.2 → z'.2 ≠ 0) ∧
        (![(p1p1Coord (a', b') σ z').1, (p1p1Coord (a', b') σ z').2] : H3ModQ) ∈ C0.V (a0 k)) := by
  have hA := (h4el_calObj hO).1.1
  have hSky0 : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 := (h4el_calObj hO).1.2.2.2.self_of_nhds
  obtain ⟨W_hol, hWhol_nhds, hWhol_at⟩ := (h4el_calObj hO).1.2.2.1
  have hP1P1_trans : ∀ {a1 b1 a2 b2 a3 b3 z1 z2 z3},
      P1P1Same a1 b1 z1 a2 b2 z2 → P1P1Same a2 b2 z2 a3 b3 z3 → P1P1Same a1 b1 z1 a3 b3 z3 := by
    have hP1 : ∀ {c1 c2 c3 : Bool} {u1 u2 u3 : ℂ}, P1Same c1 u1 c2 u2 → P1Same c2 u2 c3 u3 → P1Same c1 u1 c3 u3 := by
      intro c1 c2 c3 u1 u2 u3 h1 h2; rcases h1 with ⟨rfl, rfl⟩ | ⟨h12, hu1, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨h23, hu2, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨h23, hu2, rfl⟩
      · exact Or.inr ⟨h12, hu1, rfl⟩
      · exact Or.inl ⟨by cases c1 <;> cases c2 <;> cases c3 <;> simp_all, (inv_inv u1).symm⟩
    intro _ _ _ _ _ _ _ _ _ h1 h2; exact ⟨hP1 h1.1 h2.1, hP1 h1.2 h2.2⟩
  have hP1P1_symm : ∀ {a1 b1 a2 b2 z1 z2}, P1P1Same a1 b1 z1 a2 b2 z2 → P1P1Same a2 b2 z2 a1 b1 z1 := by
    have hP1 : ∀ {c1 c2 : Bool} {u1 u2 : ℂ}, P1Same c1 u1 c2 u2 → P1Same c2 u2 c1 u1 := by
      rintro c1 c2 u1 u2 (⟨rfl, rfl⟩ | ⟨h12, hu1, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨h12.symm, inv_ne_zero hu1, (inv_inv u1).symm⟩
    intro _ _ _ _ _ _ h; exact ⟨hP1 h.1, hP1 h.2⟩
  let K_sky : Set (Bool × Bool × ℂ × ℂ) := Set.univ ×ˢ (Set.univ ×ˢ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1))
  have hK_comp : IsCompact K_sky := isCompact_univ.prod (isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hPt : ∀ p ∈ K_sky, ∃ (a_p : α) (U_p : Set P9Pt) (N_p : Set (Bool × Bool × ℂ × ℂ)),
      (0 : MPt) ∈ C0.X a_p ∧ IsOpen U_p ∧ U_p ⊆ O.UY (C0.index a_p) ∧ IsOpen N_p ∧ p ∈ N_p ∧
      (∀ r ∈ N_p, let σ := O.modPatch (C0.index a_p)
        (r.1 ≠ σ.1 → r.2.2.1 ≠ 0) ∧ (r.2.1 ≠ σ.2 → r.2.2.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (p1p1Coord (r.1, r.2.1) σ r.2.2)) (C0.index a_p) ∧
        atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (p1p1Coord (r.1, r.2.1) σ r.2.2)) (C0.index a_p) ∈ U_p) ∧
      (∀ (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasInChart O.OY (O.Q 0 a' b' z') (C0.index a_p) →
        atlasCoord O.phiY (O.Q 0 a' b' z') (C0.index a_p) ∈ U_p →
        let σ := O.modPatch (C0.index a_p)
        (a' ≠ σ.1 → z'.1 ≠ 0) ∧ (b' ≠ σ.2 → z'.2 ≠ 0) ∧
        (![(p1p1Coord (a', b') σ z').1, (p1p1Coord (a', b') σ z').2] : H3ModQ) ∈ C0.V a_p) := by
    intro ⟨a, b, z⟩ _
    obtain ⟨i0, q0, hSame0, hr0⟩ := hCov0 a b z
    obtain ⟨a_p, hi_p, hXa_p, hq0_V⟩ := C0.cover 0 i0 q0 hr0
    let i := C0.index a_p; let σ := O.modPatch i
    have hq0_eta : (![q0 0, q0 1] : H3ModQ) = q0 := by funext k; fin_cases k <;> rfl
    have hq0_dom : ((q0 0, q0 1), (1 : ℂ)) ∈ O.modDom 0 i :=
      (C0.lift a_p 0 hXa_p).choose_spec.2.2.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, hq0_eta] using hq0_V, one_ne_zero⟩
    have hq0_in : AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) i := ((h4el_modAt0 hO).2.1 i (q0 0, q0 1) 1).mp hq0_dom |>.2
    let y0 : P9Pt := atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) i
    have hy0_U : y0 ∈ O.UY i := h4el_atlasCoord_mem_U hA hq0_in
    let S_in : Set (Bool × Bool × ℂ × ℂ) := {r | (r.1 ≠ σ.1 → r.2.2.1 ≠ 0) ∧ (r.2.1 ≠ σ.2 → r.2.2.2 ≠ 0) ∧
      (![(p1p1Coord (r.1, r.2.1) σ r.2.2).1, (p1p1Coord (r.1, r.2.1) σ r.2.2).2] : H3ModQ) ∈ C0.V a_p}
    have hSin_o : IsOpen S_in := isOpen_iff_mem_nhds.mpr fun ⟨c1, c2, w⟩ ⟨hw1, hw2, hwV⟩ => by
      have hC1 : ContinuousAt (p1FactorCoord c1 σ.1) w.1 := by
        by_cases h : c1 = σ.1
        · have hf : p1FactorCoord c1 σ.1 = id := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_id
        · have hf : p1FactorCoord c1 σ.1 = Inv.inv := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_inv₀ (hw1 h)
      have hC2 : ContinuousAt (p1FactorCoord c2 σ.2) w.2 := by
        by_cases h : c2 = σ.2
        · have hf : p1FactorCoord c2 σ.2 = id := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_id
        · have hf : p1FactorCoord c2 σ.2 = Inv.inv := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_inv₀ (hw2 h)
      have hCw : ContinuousAt (fun u : ℂ × ℂ => (![(p1p1Coord (c1, c2) σ u).1, (p1p1Coord (c1, c2) σ u).2] : H3ModQ)) w :=
        continuousAt_pi.mpr fun k => by fin_cases k <;> [exact hC1.comp continuousAt_fst; exact hC2.comp continuousAt_snd]
      have hN1 : {u : ℂ × ℂ | c1 ≠ σ.1 → u.1 ≠ 0} ∈ 𝓝 w := by
        by_cases h : c1 = σ.1
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · exact Filter.mem_of_superset ((isOpen_ne.preimage continuous_fst).mem_nhds (hw1 h)) fun _ hu _ => hu
      have hN2 : {u : ℂ × ℂ | c2 ≠ σ.2 → u.2 ≠ 0} ∈ 𝓝 w := by
        by_cases h : c2 = σ.2
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · exact Filter.mem_of_superset ((isOpen_ne.preimage continuous_snd).mem_nhds (hw2 h)) fun _ hu _ => hu
      have hNw : {u : ℂ × ℂ | (c1 ≠ σ.1 → u.1 ≠ 0) ∧ (c2 ≠ σ.2 → u.2 ≠ 0) ∧
          (![(p1p1Coord (c1, c2) σ u).1, (p1p1Coord (c1, c2) σ u).2] : H3ModQ) ∈ C0.V a_p} ∈ 𝓝 w := by
        filter_upwards [hN1, hN2, hCw.eventually ((C0.open_angle a_p).mem_nhds hwV)] with u hu1 hu2 hu3; exact ⟨hu1, hu2, hu3⟩
      rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.mem_of_superset (Filter.prod_mem_prod ((isOpen_discrete {c1}).mem_nhds rfl)
        (Filter.prod_mem_prod ((isOpen_discrete {c2}).mem_nhds rfl) hNw)) fun ⟨a', b', u⟩ ⟨ha', hb', hu⟩ => by
        subst ha'; subst hb'; exact hu
    have hKout_comp : IsCompact (K_sky \ S_in) := hK_comp.diff hSin_o
    have hSep : ∀ r ∈ K_sky \ S_in, ∃ (Vr : Set P9Pt) (Mr : Set (Bool × Bool × ℂ × ℂ)),
        IsOpen Vr ∧ y0 ∈ Vr ∧ Vr ⊆ O.UY i ∧ IsOpen Mr ∧ r ∈ Mr ∧
        ∀ u ∈ Vr, ∀ r' ∈ Mr, ¬ AtlasSame O.OY O.phiY (i, u) (O.Q 0 r'.1 r'.2.1 r'.2.2) := by
      intro ⟨c1, c2, w⟩ ⟨_, hr_not⟩
      obtain ⟨j_r, hIn_jr, hDiff_jr⟩ := hWhol_at c1 c2 (0, w) ⟨mem_of_mem_nhds hWhol_nhds, Set.mem_univ _⟩
      have hIn_r : AtlasInChart O.OY (O.Q 0 c1 c2 w) j_r := hIn_jr.self_of_nhds
      let yr : P9Pt := atlasCoord O.phiY (O.Q 0 c1 c2 w) j_r
      have hyr_U : yr ∈ O.UY j_r := h4el_atlasCoord_mem_U hA hIn_r
      have hNe : ¬ AtlasSame O.OY O.phiY (i, y0) (j_r, yr) := fun hS => hr_not <| by
        have hSameQ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) (O.Q 0 c1 c2 w) :=
          h4el_atlasSame_trans hA (h4el_atlasSame_chart hq0_in) (h4el_atlasSame_trans hA hS (h4el_atlasSame_symm hA (h4el_atlasSame_chart hIn_r)))
        have hP := hP1P1_symm (hSky0.2.1.1 _ _ _ _ _ _ hSameQ)
        have hw1 : c1 ≠ σ.1 → w.1 ≠ 0 := fun hne => by rcases hP.1 with ⟨h, _⟩ | ⟨_, hw0, _⟩; exact (hne h).elim; exact hw0
        have hw2 : c2 ≠ σ.2 → w.2 ≠ 0 := fun hne => by rcases hP.2 with ⟨h, _⟩ | ⟨_, hw0, _⟩; exact (hne h).elim; exact hw0
        have hEqQ : (![(p1p1Coord (c1, c2) σ w).1, (p1p1Coord (c1, c2) σ w).2] : H3ModQ) = q0 := by
          funext k; fin_cases k
          · rcases hP.1 with ⟨h, heq⟩ | ⟨h, _, heq⟩
            · simp [p1p1Coord, p1FactorCoord, h, heq]
            · simp [p1p1Coord, p1FactorCoord, h, heq.symm]
          · rcases hP.2 with ⟨h, heq⟩ | ⟨h, _, heq⟩
            · simp [p1p1Coord, p1FactorCoord, h, heq]
            · simp [p1p1Coord, p1FactorCoord, h, heq.symm]
        exact ⟨hw1, hw2, hEqQ.symm ▸ hq0_V⟩
      obtain ⟨ε, hε, hDisj⟩ := h4el_hausdorff_sep hA hy0_U hyr_U hNe
      have hEv_in : ∀ᶠ w' in 𝓝 w, AtlasInChart O.OY (O.Q 0 c1 c2 w') j_r :=
        (continuousAt_const.prodMk continuousAt_id).eventually hIn_jr
      have hCont_w : ContinuousAt (fun w' => atlasCoord O.phiY (O.Q 0 c1 c2 w') j_r) w :=
        hDiff_jr.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hEv_w : ∀ᶠ w' in 𝓝 w, AtlasInChart O.OY (O.Q 0 c1 c2 w') j_r ∧
          atlasCoord O.phiY (O.Q 0 c1 c2 w') j_r ∈ Metric.ball yr ε ∩ O.UY j_r := by
        filter_upwards [hEv_in, hCont_w.eventually ((Metric.isOpen_ball.inter (hA.1 j_r)).mem_nhds ⟨Metric.mem_ball_self hε, hyr_U⟩)] with w' h1 h2
        exact ⟨h1, h2⟩
      obtain ⟨N_w, hNw_sub, hNw_o, hw_Nw⟩ := eventually_nhds_iff.mp hEv_w
      refine ⟨Metric.ball y0 ε ∩ O.UY i, {c1} ×ˢ ({c2} ×ˢ N_w), Metric.isOpen_ball.inter (hA.1 i), ⟨Metric.mem_ball_self hε, hy0_U⟩,
        fun _ h => h.2, (isOpen_discrete _).prod ((isOpen_discrete _).prod hNw_o), ⟨rfl, rfl, hw_Nw⟩, fun u hu ⟨a', b', w'⟩ ⟨ha', hb', hw'⟩ hS => ?_⟩
      subst ha'; subst hb'; obtain ⟨hIn', hBall'⟩ := hNw_sub w' hw'
      exact hDisj u hu _ hBall' (h4el_atlasSame_trans hA hS (h4el_atlasSame_chart hIn'))
    choose Vr Mr hVro hy0Vr hVrU hMro hrMr hDisjR using fun r : ↑(K_sky \ S_in) => hSep r.1 r.2
    obtain ⟨t, ht⟩ := hKout_comp.elim_finite_subcover (fun r : ↑(K_sky \ S_in) => Mr r) (fun r => hMro r)
      (fun r hr => Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hrMr ⟨r, hr⟩⟩)
    let U_p : Set P9Pt := O.UY i ∩ ⋂ r ∈ t, Vr r
    have hUp_o : IsOpen U_p := (hA.1 i).inter (isOpen_biInter_finset fun r _ => hVro r)
    have hy0_Up : y0 ∈ U_p := ⟨hy0_U, Set.mem_iInter₂.mpr fun r _ => hy0Vr r⟩
    have hSame0' : P1P1Same a b z σ.1 σ.2 (q0 0, q0 1) := by simpa [σ, i, hi_p] using hSame0
    have hP_in : (a, b, z) ∈ S_in := by
      have hw1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne => by rcases hSame0'.1 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0
      have hw2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne => by rcases hSame0'.2 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0
      have hEqQ : (![(p1p1Coord (a, b) σ z).1, (p1p1Coord (a, b) σ z).2] : H3ModQ) = q0 := by
        funext k; fin_cases k
        · rcases hSame0'.1 with ⟨h, heq⟩ | ⟨h, _, heq⟩
          · simp [p1p1Coord, p1FactorCoord, h, heq]
          · simp [p1p1Coord, p1FactorCoord, h, heq.symm]
        · rcases hSame0'.2 with ⟨h, heq⟩ | ⟨h, _, heq⟩
          · simp [p1p1Coord, p1FactorCoord, h, heq]
          · simp [p1p1Coord, p1FactorCoord, h, heq.symm]
      exact ⟨hw1, hw2, hEqQ.symm ▸ hq0_V⟩
    obtain ⟨j_q, hIn_jq, hDiff_jq⟩ := hWhol_at σ.1 σ.2 (0, (q0 0, q0 1)) ⟨mem_of_mem_nhds hWhol_nhds, Set.mem_univ _⟩
    have hEv_inQ : ∀ᶠ q' in 𝓝 (q0 0, q0 1), AtlasInChart O.OY (O.Q 0 σ.1 σ.2 q') i ∧ atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') i ∈ U_p := by
      have hIn_j : AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q := hIn_jq.self_of_nhds
      have hOji : atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q ∈ O.OY j_q i :=
        (h4el_atlasSame_trans hA (h4el_atlasSame_symm hA (h4el_atlasSame_chart hIn_j)) (h4el_atlasSame_chart hq0_in)).1
      have hContJ : ContinuousAt (fun q' => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') j_q) (q0 0, q0 1) :=
        hDiff_jq.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hContPhi : ContinuousAt (O.phiY j_q i) (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q) :=
        (hA.2.2.2.1 j_q i).continuousOn.continuousAt ((hA.2.1 j_q i).1.mem_nhds hOji)
      have hEqAt : O.phiY j_q i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q) = y0 :=
        (h4el_atlasSame_trans hA (h4el_atlasSame_symm hA (h4el_atlasSame_chart hIn_j)) (h4el_atlasSame_chart hq0_in)).2
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hIn_jq,
        hContJ.eventually ((hA.2.1 j_q i).1.mem_nhds hOji),
        (ContinuousAt.comp (g := O.phiY j_q i) (f := fun q' => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') j_q) hContPhi hContJ).eventually
          (hUp_o.mem_nhds (by change O.phiY j_q i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q0 0, q0 1)) j_q) ∈ U_p; rwa [hEqAt]))] with q' h1 h2 h3
      have hS := h4el_atlasSame_trans hA (h4el_atlasSame_chart h1) (h4el_atlasSame_chart h2)
      exact ⟨hS.1, by rwa [show atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') i = O.phiY j_q i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q') j_q) from hS.2]⟩
    have hEqP0 : p1p1Coord (a, b) σ z = (q0 0, q0 1) :=
      Prod.ext
        (by rcases hSame0'.1 with ⟨h, heq⟩ | ⟨h, _, heq⟩
            · simp [p1p1Coord, p1FactorCoord, h, heq]
            · simp [p1p1Coord, p1FactorCoord, h, heq.symm])
        (by rcases hSame0'.2 with ⟨h, heq⟩ | ⟨h, _, heq⟩
            · simp [p1p1Coord, p1FactorCoord, h, heq]
            · simp [p1p1Coord, p1FactorCoord, h, heq.symm])
    have hContP : ContinuousAt (p1p1Coord (a, b) σ) z := by
      have h1 : ContinuousAt (p1FactorCoord a σ.1) z.1 := by
        by_cases h : a = σ.1
        · have hf : p1FactorCoord a σ.1 = id := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_id
        · have hf : p1FactorCoord a σ.1 = Inv.inv := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_inv₀ (hP_in.1 h)
      have h2 : ContinuousAt (p1FactorCoord b σ.2) z.2 := by
        by_cases h : b = σ.2
        · have hf : p1FactorCoord b σ.2 = id := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_id
        · have hf : p1FactorCoord b σ.2 = Inv.inv := by funext u; simp [p1FactorCoord, h]
          rw [hf]; exact continuousAt_inv₀ (hP_in.2.1 h)
      exact (h1.comp continuousAt_fst).prodMk (h2.comp continuousAt_snd)
    have hEv_z : ∀ᶠ w in 𝓝 z, (a ≠ σ.1 → w.1 ≠ 0) ∧ (b ≠ σ.2 → w.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (p1p1Coord (a, b) σ w)) i ∧
        atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (p1p1Coord (a, b) σ w)) i ∈ U_p := by
      have hN1 : {w : ℂ × ℂ | a ≠ σ.1 → w.1 ≠ 0} ∈ 𝓝 z := by
        by_cases h : a = σ.1
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · exact Filter.mem_of_superset ((isOpen_ne.preimage continuous_fst).mem_nhds (hP_in.1 h)) fun _ hu _ => hu
      have hN2 : {w : ℂ × ℂ | b ≠ σ.2 → w.2 ≠ 0} ∈ 𝓝 z := by
        by_cases h : b = σ.2
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · exact Filter.mem_of_superset ((isOpen_ne.preimage continuous_snd).mem_nhds (hP_in.2.1 h)) fun _ hu _ => hu
      filter_upwards [hN1, hN2, hContP.eventually (hEqP0.symm ▸ hEv_inQ)] with w hw1 hw2 hw3; exact ⟨hw1, hw2, hw3.1, hw3.2⟩
    obtain ⟨N_z, hNz_sub, hNz_o, hz_Nz⟩ := eventually_nhds_iff.mp hEv_z
    refine ⟨a_p, U_p, {a} ×ˢ ({b} ×ˢ N_z), hXa_p, hUp_o, fun _ h => h.1,
      (isOpen_discrete _).prod ((isOpen_discrete _).prod hNz_o), ⟨rfl, rfl, hz_Nz⟩,
      fun ⟨a', b', w⟩ ⟨ha', hb', hw⟩ => by subst ha'; subst hb'; exact hNz_sub w hw, fun a' b' z' hzIn hzUp => ?_⟩
    -- Convert `(a', b', z')` to `K_sky` representative `r''`; cannot lie in `K_sky \ S_in`, so `r'' ∈ S_in`!
    let a'' : Bool := if ‖z'.1‖ ≤ 1 then a' else !a'
    let b'' : Bool := if ‖z'.2‖ ≤ 1 then b' else !b'
    let z1'' : ℂ := if ‖z'.1‖ ≤ 1 then z'.1 else z'.1⁻¹
    let z2'' : ℂ := if ‖z'.2‖ ≤ 1 then z'.2 else z'.2⁻¹
    have hr''_K : (a'', b'', (z1'', z2'')) ∈ K_sky := by
      refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        by_cases h : ‖z'.1‖ ≤ 1
        · simp [z1'', h]
        · have hgt : 1 < ‖z'.1‖ := not_le.mp h; simp only [z1'', h, ↓reduceIte, norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ hgt)
      · simp only [Metric.mem_closedBall, dist_zero_right]
        by_cases h : ‖z'.2‖ ≤ 1
        · simp [z2'', h]
        · have hgt : 1 < ‖z'.2‖ := not_le.mp h; simp only [z2'', h, ↓reduceIte, norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ hgt)
    have hSameZ : P1P1Same a' b' z' a'' b'' (z1'', z2'') :=
      ⟨by by_cases h : ‖z'.1‖ ≤ 1; exact Or.inl ⟨by simp [a'', h], by simp [z1'', h]⟩
          exact Or.inr ⟨by cases a' <;> simp [a'', h], norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h)), by simp [z1'', h]⟩,
       by by_cases h : ‖z'.2‖ ≤ 1; exact Or.inl ⟨by simp [b'', h], by simp [z2'', h]⟩
          exact Or.inr ⟨by cases b' <;> simp [b'', h], norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h)), by simp [z2'', h]⟩⟩
    have hr''_in : (a'', b'', (z1'', z2'')) ∈ S_in := by
      by_contra hNot
      have hMem := ht ⟨hr''_K, hNot⟩; simp only [Set.mem_iUnion] at hMem
      obtain ⟨r, hr_t, hr_M⟩ := hMem
      have hSameU : AtlasSame O.OY O.phiY (i, atlasCoord O.phiY (O.Q 0 a' b' z') i) (O.Q 0 a'' b'' (z1'', z2'')) :=
        h4el_atlasSame_trans hA (h4el_atlasSame_symm hA (h4el_atlasSame_chart hzIn)) (hSky0.1 _ _ _ _ _ _ hSameZ)
      exact hDisjR r _ (Set.mem_iInter₂.mp hzUp.2 r hr_t) _ hr_M hSameU
    have hSto : P1P1Same a'' b'' (z1'', z2'') σ.1 σ.2 (p1p1Coord (a'', b'') σ (z1'', z2'')) :=
      ⟨by by_cases h : a'' = σ.1; exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
          exact Or.inr ⟨h, hr''_in.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
       by by_cases h : b'' = σ.2; exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
          exact Or.inr ⟨h, hr''_in.2.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩
    have hSall := hP1P1_trans hSameZ hSto
    have hz1 : a' ≠ σ.1 → z'.1 ≠ 0 := fun hne => by rcases hSall.1 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0
    have hz2 : b' ≠ σ.2 → z'.2 ≠ 0 := fun hne => by rcases hSall.2 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0
    have hCoordEq : p1p1Coord (a', b') σ z' = p1p1Coord (a'', b'') σ (z1'', z2'') :=
      Prod.ext
        (by change p1FactorCoord a' σ.1 z'.1 = (p1p1Coord (a'', b'') σ (z1'', z2'')).1
            rcases hSall.1 with ⟨h, heq⟩ | ⟨h, _, heq⟩
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq.symm)
        (by change p1FactorCoord b' σ.2 z'.2 = (p1p1Coord (a'', b'') σ (z1'', z2'')).2
            rcases hSall.2 with ⟨h, heq⟩ | ⟨h, _, heq⟩
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq.symm)
    exact ⟨hz1, hz2, hCoordEq.symm ▸ hr''_in.2.2⟩
  choose a_p U_p N_p hXa_p hUp_o hUp_U hNp_o hp_Np hNp_cov hUp_sky using fun p : K_sky => hPt p.1 p.2
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun p : K_sky => N_p p) (fun p => hNp_o p)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp_Np ⟨p, hp⟩⟩)
  let e := s.equivFin
  refine ⟨s.card, fun k => a_p (e.symm k).1, fun k => U_p (e.symm k).1,
    fun k => hXa_p (e.symm k).1, fun k => hUp_o (e.symm k).1, fun k => hUp_U (e.symm k).1, ?_, fun k => hUp_sky (e.symm k).1⟩
  intro a b z
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let z1' : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let z2' : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  have hr_K : (a', b', (z1', z2')) ∈ K_sky := by
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      by_cases h : ‖z.1‖ ≤ 1
      · simp [z1', h]
      · simp only [z1', h, ↓reduceIte, norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h))
    · simp only [Metric.mem_closedBall, dist_zero_right]
      by_cases h : ‖z.2‖ ≤ 1
      · simp [z2', h]
      · simp only [z2', h, ↓reduceIte, norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h))
  have hMem := hs hr_K; simp only [Set.mem_iUnion] at hMem
  obtain ⟨p, hp_s, hp_N⟩ := hMem
  let k : Fin s.card := e ⟨p, hp_s⟩
  have hk_eq : (e.symm k).1 = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hp_s⟩)
  obtain ⟨h1, h2, hIn, hU⟩ := hNp_cov p _ hp_N
  let σ := O.modPatch (C0.index (a_p p))
  have hS1 : P1Same a z.1 a' z1' := by
    by_cases h : ‖z.1‖ ≤ 1; exact Or.inl ⟨by simp [a', h], by simp [z1', h]⟩
    exact Or.inr ⟨by cases a <;> simp [a', h], norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h)), by simp [z1', h]⟩
  have hS2 : P1Same b z.2 b' z2' := by
    by_cases h : ‖z.2‖ ≤ 1; exact Or.inl ⟨by simp [b', h], by simp [z2', h]⟩
    exact Or.inr ⟨by cases b <;> simp [b', h], norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h)), by simp [z2', h]⟩
  have hS_to : P1P1Same a' b' (z1', z2') σ.1 σ.2 (p1p1Coord (a', b') σ (z1', z2')) :=
    ⟨by by_cases h : a' = σ.1; exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
        exact Or.inr ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
     by by_cases h : b' = σ.2; exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
        exact Or.inr ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩
  have hS_all := hP1P1_trans ⟨hS1, hS2⟩ hS_to
  have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne => by rcases hS_all.1 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0
  have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne => by rcases hS_all.2 with ⟨h, _⟩ | ⟨_, hz0, _⟩; exact (hne h).elim; exact hz0
  have hCoordEq : p1p1Coord (a, b) σ z = p1p1Coord (a', b') σ (z1', z2') :=
    Prod.ext
      (by change p1FactorCoord a σ.1 z.1 = (p1p1Coord (a', b') σ (z1', z2')).1
          rcases hS_all.1 with ⟨h, heq⟩ | ⟨h, _, heq⟩
          · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq
          · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq.symm)
      (by change p1FactorCoord b σ.2 z.2 = (p1p1Coord (a', b') σ (z1', z2')).2
          rcases hS_all.2 with ⟨h, heq⟩ | ⟨h, _, heq⟩
          · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq
          · simp only [p1FactorCoord, h, ↓reduceIte]; exact heq.symm)
  refine ⟨k, ?_, ?_, ?_, ?_⟩ <;> simpa [hk_eq, σ, hCoordEq] using (by first | exact hz1 | exact hz2 | exact hIn | exact hU)

end SubordinateSkyCover

/-! ### 4. Symmetric Finite Refinement, Quantized Arrow, and `opRealDsqV2` Coverage -/

section SymmetricRefinement

private lemma h4el_compAff_f {ι₁ ι₂ ι₃ : Type} {C2 : CalibratedAffineTuple ι₂}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃} {p : ι₁ × P9Pt}
    (h : ∃ j : ι₂, AtlasInChart C2.O (h12.f p) j ∧ atlasCoord C2.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).f p = h23.f (h.choose, atlasCoord C2.phi (h12.f p) h.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h4el_compAff_unit {ι₁ ι₂ ι₃ : Type} {C2 : CalibratedAffineTuple ι₂}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃} {i : ι₁} {k : ι₃} {y : P9Pt}
    (h : ∃ j : ι₂, AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).unit i k y =
      h23.unit h.choose k (atlasCoord C2.phi (h12.f (i, y)) h.choose) * h12.unit i h.choose y := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

/-- Steps 1–2: restrict `O` to the subordinate cover `(ref0, U0)` via `hRestr`, transport `J_aff`
to `J_aff_0` on `Q0.object`, and verify full sky membership in `J_rev_0.Vsrc` / `J_rev_0.Vtgt`. -/
private lemma h4el_step12_lift_to_O0
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {d : ℕ} {ref0 : Fin d → ι} {U0 : Fin d → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O)
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hU0_o : ∀ k, IsOpen (U0 k)) (hU0_sub : ∀ k, U0 k ⊆ O.UY (ref0 k))
    (hU0_cov : h4c2c_chartsCoverSky O 0 ref0 U0) :
    ∃ (Q0 : H4C2cChosenRefinement (Λ : ℂ) O ref0 U0) (J_aff_0 : CalibratedAffineHom (Fin d) (Fin d)),
      let O_0 := Q0.object
      let O_0bar := conjOpTuple O_0
      let J_rev_0 := conjCalibratedAffineHom J_aff_0
      J_aff_0.base = J_aff.base ∧
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_0) J_aff_0 ∧
      (∀ a b z k, AtlasInChart O_0bar.OY (O_0bar.Q 0 a b z) k →
        atlasCoord O_0bar.phiY (O_0bar.Q 0 a b z) k ∈ J_rev_0.Vsrc k) ∧
      (∀ a b z k, AtlasInChart O_0.OY (O_0.Q 0 a b z) k →
        atlasCoord O_0.phiY (O_0.Q 0 a b z) k ∈ J_rev_0.Vtgt k) := by
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  let Obar := conjOpTuple O
  have hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) Obar := hStarLam ▸ hConjAtlas.1 hO
  have hA := (h4el_calObj hO).1.1; have hAbar := (h4el_calObj hObar).1.1
  obtain ⟨Q0, _, _, _, _, _, _, _, _, _⟩ := hRestr (Λ : ℂ) ι d O ref0 U0 hO hU0_o hU0_sub hU0_cov
  let O_0 := Q0.object; let O_0bar := conjOpTuple O_0
  have hO_0 : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0 := Q0.independent
  have hO_0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0bar := hStarLam ▸ hConjAtlas.1 hO_0
  have hA0 := (h4el_calObj hO_0).1.1
  have hQ0_toSrc : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ Q0.toHom.Vsrc i := by
    intro a b z i hi
    obtain ⟨j, hj1, hj2, hInJ, hUJ⟩ := hU0_cov a b z
    let τ := O.modPatch (ref0 j)
    have hSky0 : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 := (h4el_calObj hO).1.2.2.2.self_of_nhds
    have hSameQ : AtlasSame O.OY O.phiY (O.Q 0 a b z) (O.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)) :=
      hSky0.1 _ _ _ _ _ _
        ⟨if h : a = τ.1 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, hj1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
         if h : b = τ.2 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, hj2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩
    have hS := h4el_atlasSame_trans hA (h4el_atlasSame_symm hA (h4el_atlasSame_chart hi)) (h4el_atlasSame_trans hA hSameQ (h4el_atlasSame_chart hInJ))
    have hEqS : O.phiY i (ref0 j) (atlasCoord O.phiY (O.Q 0 a b z) i) = atlasCoord O.phiY (O.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)) (ref0 j) := hS.2
    rw [Q0.toSrc i]; exact ⟨(hA.2.1 i _).2 hS.1, j, hS.1, hEqS.symm ▸ hUJ⟩
  let J_aff_0 : CalibratedAffineHom (Fin d) (Fin d) :=
    h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
      (h4CompAffHom (opToCalibratedAffine O) Q0.fromHom J_aff) (conjCalibratedAffineHom Q0.toHom)
  let J_rev_0 := conjCalibratedAffineHom J_aff_0
  have hBase_conjId : ∀ {α₁ α₂ : Type} (h : CalibratedAffineHom α₁ α₂), h.base = id → (conjCalibratedAffineHom h).base = id := fun h hb => by
    funext x; simp [conjCalibratedAffineHom, conjBaseMap, hb, h4el_sigma_invol]
  have hJ0_base : J_aff_0.base = J_aff.base := by
    funext x; simp [J_aff_0, h4CompAffHom, Q0.fromBase, hBase_conjId Q0.toHom Q0.toBase]
  have hJ0_comp : IsCalibratedAffineComparison (opToCalibratedAffine O_0) (opToCalibratedAffine O_0bar) J_aff_0 :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO_0) (h4el_calObj hObar) (h4el_calObj hO_0bar)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO_0) (h4el_calObj hO) (h4el_calObj hObar) Q0.backward hJ.1)
      (h4el_57_conjComp h57 _ _ _ _ _ Q0.forward)
  have hJ0_rev : IsCalibratedAffineComparison (opToCalibratedAffine O_0bar) (opToCalibratedAffine O_0) J_rev_0 :=
    h4el_57_conjTupleInvol h57 _ (opToCalibratedAffine O_0) ▸ h4el_57_conjComp h57 _ _ _ _ _ hJ0_comp
  have hJ0_real : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_0) J_aff_0 :=
    ⟨hJ0_comp, hJ0_rev,
      by filter_upwards [hJ.2.2.1] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJ0_base] using hx,
      by filter_upwards [hJ.2.2.2] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJ0_base] using hx⟩
  have hSky_Jrev0_src : ∀ a b z k, AtlasInChart O_0bar.OY (O_0bar.Q 0 a b z) k →
      atlasCoord O_0bar.phiY (O_0bar.Q 0 a b z) k ∈ J_rev_0.Vsrc k := fun a b z k hIn => by
    have hIn0 : AtlasInChart O_0.OY (O_0.Q 0 b a (conjAngular z)) k := by
      simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hIn
    let y : P9Pt := atlasCoord O_0.phiY (O_0.Q 0 b a (conjAngular z)) k
    have hy_eq : conjVec (atlasCoord O_0bar.phiY (O_0bar.Q 0 a b z) k) = y := by
      simp [y, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
    change conjVec (atlasCoord O_0bar.phiY (O_0bar.Q 0 a b z) k) ∈ J_aff_0.Vsrc k; rw [hy_eq]
    have hy_U : y ∈ U0 k := by
      have hU : y ∈ Q0.object.UY k := h4el_atlasCoord_mem_U hA0 hIn0
      rwa [Q0.chart] at hU
    have hSameO : AtlasSame O.OY O.phiY (ref0 k, y) (O.Q 0 b a (conjAngular z)) :=
      (Q0.finite.2.2.2.2.1.self_of_nhds b a (conjAngular z)).2 k hIn0 |>.1
    obtain ⟨⟨j1, w1⟩, hS1, hw1⟩ := hJ.1.2.2.2.1.2 _ ⟨b, a, conjAngular z, rfl⟩
    have hS1' := h4el_atlasSame_trans hA hSameO hS1
    have hMem1 : y ∈ (h4CompAffHom (opToCalibratedAffine O) Q0.fromHom J_aff).Vsrc k :=
      ⟨by rwa [Q0.fromSrc], j1, by simpa [AtlasInChart, Q0.fromMap] using hS1'.1, by simpa [Q0.fromMap, atlasCoord, hS1'.2] using hw1⟩
    obtain ⟨r1, r2, hSkyJ⟩ := hJ.1.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := (hSkyJ b a (conjAngular z)).1
    set a' := (r1 b (conjAngular z).1).1; set b' := (r2 a (conjAngular z).2).1
    set z' := ((r1 b (conjAngular z).1).2, (r2 a (conjAngular z).2).2)
    have hCh : ∃ j, AtlasInChart (opToCalibratedAffine O).O (Q0.fromHom.f (k, y)) j ∧ atlasCoord (opToCalibratedAffine O).phi (Q0.fromHom.f (k, y)) j ∈ J_aff.Vsrc j := hMem1.2
    have hSameF : AtlasSame Obar.OY Obar.phiY ((h4CompAffHom (opToCalibratedAffine O) Q0.fromHom J_aff).f (k, y)) (Obar.Q (J_aff.base 0) a' b' z') := by
      have hF : (h4CompAffHom (opToCalibratedAffine O) Q0.fromHom J_aff).f (k, y) = J_aff.f (hCh.choose, atlasCoord O.phiY (ref0 k, y) hCh.choose) := by
        rw [h4el_compAff_f hCh]; simp only [Q0.fromMap]; rfl
      have hCh_v : atlasCoord O.phiY (ref0 k, y) hCh.choose ∈ J_aff.Vsrc hCh.choose := by simpa [Q0.fromMap, opToCalibratedAffine] using hCh.choose_spec.2
      rw [hF]
      exact h4el_atlasSame_trans hAbar (hJ.1.2.2.2.2.2.1.1 (hCh.choose, atlasCoord O.phiY (ref0 k, y) hCh.choose) p0 hCh_v hp0V
        (h4el_atlasSame_trans hA (h4el_atlasSame_symm hA (h4el_atlasSame_chart (by simpa [AtlasInChart, Q0.fromMap] using hCh.choose_spec.1)))
          (h4el_atlasSame_trans hA hSameO hp0S))) hp0I
    have hB0 : J_aff.base 0 = 0 := hJ.1.2.1; rw [hB0] at hSameF
    let q_bar := Obar.Q 0 a' b' z'
    have hSelf : AtlasInChart Obar.OY q_bar q_bar.1 := by
      have hSkyBar : IsSkyAt Obar.OY Obar.phiY Obar.alphaY Obar.cY Obar.Q 0 := (h4el_calObj hObar).1.2.2.2.self_of_nhds
      exact (hSkyBar.1 a' b' z' a' b' z' ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    have hS_bar := h4el_atlasSame_trans hAbar hSameF (h4el_atlasSame_chart hSelf)
    have hIn_orig : AtlasInChart O.OY (O.Q 0 b' a' (conjAngular z')) q_bar.1 := by
      simpa [q_bar, Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hSelf
    have hToV : conjVec (atlasCoord Obar.phiY ((h4CompAffHom (opToCalibratedAffine O) Q0.fromHom J_aff).f (k, y)) q_bar.1) ∈ Q0.toHom.Vsrc q_bar.1 := by
      have hEq := hS_bar.2; change atlasCoord Obar.phiY _ q_bar.1 = atlasCoord Obar.phiY q_bar q_bar.1 at hEq; rw [hEq]
      simpa [q_bar, Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, h4el_conjVec_invol] using hQ0_toSrc b' a' (conjAngular z') q_bar.1 hIn_orig
    exact ⟨hMem1, q_bar.1, hS_bar.1, hToV⟩
  have hSky_Jrev0_tgt : ∀ a b z k, AtlasInChart O_0.OY (O_0.Q 0 a b z) k →
      atlasCoord O_0.phiY (O_0.Q 0 a b z) k ∈ J_rev_0.Vtgt k := fun a b z k hIn => by
    let y : P9Pt := atlasCoord O_0.phiY (O_0.Q 0 a b z) k
    have hy_U : y ∈ U0 k := by
      have hU : y ∈ Q0.object.UY k := h4el_atlasCoord_mem_U hA0 hIn
      rwa [Q0.chart] at hU
    change conjVec y ∈ J_aff_0.Vtgt k
    have h1 : conjVec y ∈ (conjCalibratedAffineHom Q0.toHom).Vtgt k := by
      simpa [conjCalibratedAffineHom, conjAtlasSets, Q0.toTgt, h4el_conjVec_invol] using hy_U
    have hSameO : AtlasSame Obar.OY Obar.phiY (ref0 k, conjVec y) (Obar.Q 0 b a (conjAngular z)) := by
      have h := (Q0.finite.2.2.2.2.1.self_of_nhds a b z).2 k hIn |>.1
      have hCA : conjAngular (conjAngular z) = z := by simp [conjAngular]
      exact ⟨by simpa [y, O_0, Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAtlasPt, h4el_conjVec_invol, hCA] using h.1,
        by simpa [y, O_0, Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAtlasPt, h4el_conjVec_invol, hCA] using congrArg conjVec h.2⟩
    obtain ⟨⟨j', w'⟩, hS', hw'⟩ := hJ.1.2.2.2.2.1.2 _ ⟨b, a, conjAngular z, rfl⟩
    have hS'' := h4el_atlasSame_trans hAbar hSameO hS'
    obtain ⟨r1', r2', hSkyR⟩ := hJ.2.1.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    obtain ⟨q0, hq0S, hq0V, hq0I⟩ := (hSkyR b a (conjAngular z)).1
    set a' := (r1' b (conjAngular z).1).1; set b' := (r2' a (conjAngular z).2).1
    set z' := ((r1' b (conjAngular z).1).2, (r2' a (conjAngular z).2).2)
    have hB0 : (conjCalibratedAffineHom J_aff).base 0 = 0 := hJ.2.1.2.1; rw [hB0] at hq0I
    have hSameInv : AtlasSame O.OY O.phiY (J_aff.fInv (j', w')) (O.Q 0 a' b' z') := by
      obtain ⟨_, Wid, hWid_n, _, hWid_map, _⟩ := h4el_realInv_rev_sq_germEq h57 hAffComp (h4el_calObj hO) hJ
      have hSkU : (Obar.Q 0 b a (conjAngular z)).2 ∈ Obar.UY (Obar.Q 0 b a (conjAngular z)).1 := by
        have hSk : IsSkyAt Obar.OY Obar.phiY Obar.alphaY Obar.cY Obar.Q 0 := (h4el_calObj hObar).1.2.2.2.self_of_nhds
        exact (hAbar.2.1 _ _).2 (hSk.1 b a (conjAngular z) b a (conjAngular z) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
      obtain ⟨p_c, hpcS, hpcV, hpcI⟩ := (hWid_map _ _ (hWid_n.2 _ ⟨b, a, conjAngular z, rfl⟩)).mpr
        ⟨Obar.Q 0 b a (conjAngular z), h4el_atlasSame_refl hAbar hSkU, hSkU, h4el_atlasSame_refl hAbar hSkU⟩
      have hEx : ∃ j, AtlasInChart (opToCalibratedAffine O).O ((conjCalibratedAffineHom J_aff).f p_c) j ∧
          atlasCoord (opToCalibratedAffine O).phi ((conjCalibratedAffineHom J_aff).f p_c) j ∈ J_aff.Vsrc j := hpcV.2
      have hF_c : (h4CompAffHom (opToCalibratedAffine O) (conjCalibratedAffineHom J_aff) J_aff).f p_c =
          J_aff.f (hEx.choose, atlasCoord O.phiY ((conjCalibratedAffineHom J_aff).f p_c) hEx.choose) :=
        h4el_compAff_f hEx
      rw [hF_c] at hpcI
      have hSameMid : AtlasSame O.OY O.phiY (hEx.choose, atlasCoord O.phiY ((conjCalibratedAffineHom J_aff).f p_c) hEx.choose) (O.Q 0 a' b' z') :=
        h4el_atlasSame_trans hA (h4el_atlasSame_symm hA (h4el_atlasSame_chart hEx.choose_spec.1))
          (h4el_atlasSame_trans hA (hJ.2.1.2.2.2.2.2.1.1 p_c q0 hpcV.1 hq0V
            (h4el_atlasSame_trans hAbar (h4el_atlasSame_symm hAbar hpcS) hq0S)) hq0I)
      have hMapsJ : AtlasMapsTo O.OY O.phiY Obar.OY Obar.phiY J_aff.Vsrc J_aff.f (O.Q 0 a' b' z') (Obar.Q 0 b a (conjAngular z)) :=
        ⟨_, h4el_atlasSame_symm hA hSameMid, hEx.choose_spec.2, hpcI⟩
      obtain ⟨r_b, hrbS, hrbV, hrbI⟩ := hJ.1.2.2.2.2.2.2.2.1 _ _ hMapsJ
      exact h4el_atlasSame_trans hA (hJ.1.2.2.2.2.2.2.1.1 (j', w') r_b hw' hrbV (h4el_atlasSame_trans hAbar (h4el_atlasSame_symm hAbar hS') hrbS)) hrbI
    let q_o := O.Q 0 a' b' z'
    have hSelf : AtlasInChart O.OY q_o q_o.1 :=
      ((h4el_calObj hO).1.2.2.2.self_of_nhds.1 a' b' z' a' b' z' ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    have hS_o := h4el_atlasSame_trans hA hSameInv (h4el_atlasSame_chart hSelf)
    have hIn_fromTgt : atlasCoord O.phiY (J_aff.fInv (j', w')) q_o.1 ∈ Q0.fromHom.Vtgt q_o.1 := by
      rw [Q0.fromTgt]; have hEq := hS_o.2; change atlasCoord O.phiY _ q_o.1 = atlasCoord O.phiY q_o q_o.1 at hEq; rw [hEq]
      exact hQ0_toSrc a' b' z' q_o.1 hSelf
    refine ⟨h1, j', ?_, ?_⟩
    · change AtlasInChart Obar.OY ((conjCalibratedAffineHom Q0.toHom).fInv (k, conjVec y)) j'
      simpa [AtlasInChart, conjCalibratedAffineHom, Q0.toInv, conjAtlasPt, h4el_conjVec_invol, opToCalibratedAffine] using hS''.1
    · have hEq : atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi ((conjCalibratedAffineHom Q0.toHom).fInv (k, conjVec y)) j' = w' := by
        change atlasCoord Obar.phiY ((conjCalibratedAffineHom Q0.toHom).fInv (k, conjVec y)) j' = w'
        simpa [conjCalibratedAffineHom, Q0.toInv, conjAtlasPt, h4el_conjVec_invol, atlasCoord, opToCalibratedAffine] using hS''.2
      rw [hEq]; exact ⟨hw', q_o.1, hS_o.1, hIn_fromTgt⟩
  exact ⟨Q0, J_aff_0, hJ0_base, hJ0_real, hSky_Jrev0_src, hSky_Jrev0_tgt⟩

/-- Step 5 helper: given the symmetric open subchart cover `(W, QR)` of `O_0`, establish all
calibrated-affine reality involution, domain, chart-swap agreement, and unit properties of `J_aff_R`. -/
private lemma h4el_step5_J_aff_R
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {d N : ℕ} {O_0 : IndependentOperatorTuple (Fin d)}
    {J_aff_0 : CalibratedAffineHom (Fin d) (Fin d)}
    {refR : Fin N → Fin d} {chartSwap : Fin N → Fin N}
    {W : Fin N → Set P9Pt} (QR : H4C2cChosenRefinement (Λ : ℂ) O_0 refR W)
    (hO_0 : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0)
    (hJ0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_0) J_aff_0)
    (hW_sub : ∀ idx, W idx ⊆ O_0.UY (refR idx))
    (hW_mem : ∀ idx y, y ∈ W idx → y ∈ J_aff_0.Vsrc (refR idx) ∧ y ∈ (conjCalibratedAffineHom J_aff_0).Vtgt (refR idx) ∧
      AtlasInChart (conjOpTuple O_0).OY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx)))
    (hW_sym : ∀ idx y, y ∈ W idx →
      let O_0bar := conjOpTuple O_0; let J_rev_0 := conjCalibratedAffineHom J_aff_0
      let z := atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))
      conjVec z ∈ W (chartSwap idx) ∧
      AtlasSame O_0bar.OY O_0bar.phiY (J_aff_0.f (refR (chartSwap idx), conjVec z)) (refR idx, conjVec y) ∧
      AtlasSame O_0.OY O_0.phiY (J_rev_0.f (refR (chartSwap idx), z)) (refR idx, y) ∧
      J_rev_0.unit (refR (chartSwap idx)) (refR idx) z * J_aff_0.unit (refR idx) (refR (chartSwap idx)) y = 1) :
    let R := QR.object; let Rbar := conjOpTuple R
    let O_0bar := conjOpTuple O_0
    let J_aff_R : CalibratedAffineHom (Fin N) (Fin N) :=
      h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
        (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)
    let J_rev_R := conjCalibratedAffineHom J_aff_R
    J_aff_R.base = J_aff_0.base ∧
    IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
    (∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx) ∧
    (∀ idx y, y ∈ W idx → y ∈ J_rev_R.Vtgt idx) ∧
    (∀ idx1 idx2 y, y ∈ W idx1 → AtlasInChart Rbar.OY (J_aff_R.f (idx1, y)) idx2 →
      AtlasInChart O_0bar.OY (J_aff_0.f (refR idx1, y)) (refR idx2) ∧
      atlasCoord Rbar.phiY (J_aff_R.f (idx1, y)) idx2 = atlasCoord O_0bar.phiY (J_aff_0.f (refR idx1, y)) (refR idx2) ∧
      J_aff_R.unit idx1 idx2 y = J_aff_0.unit (refR idx1) (refR idx2) y) ∧
    (∀ idx y, y ∈ W idx →
      let z := atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))
      AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
      AtlasSame R.OY R.phiY (J_rev_R.f (idx, conjVec y)) (chartSwap idx, conjVec z) ∧
      J_aff_R.unit idx (chartSwap idx) y = J_aff_0.unit (refR idx) (refR (chartSwap idx)) y) := by
  intro R Rbar O_0bar J_aff_R J_rev_R
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  have hO_0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0bar := hStarLam ▸ hConjAtlas.1 hO_0
  have hR : IsIndependentOperatorObjectV2 (Λ : ℂ) R := QR.independent
  have hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar := hStarLam ▸ hConjAtlas.1 hR
  have hA0 := (h4el_calObj hO_0).1.1; have hA0bar := (h4el_calObj hO_0bar).1.1
  have hARbar := (h4el_calObj hRbar).1.1
  have hBase_conjId : ∀ {α₁ α₂ : Type} (h : CalibratedAffineHom α₁ α₂), h.base = id → (conjCalibratedAffineHom h).base = id := fun h hb => by
    funext x; simp [conjCalibratedAffineHom, conjBaseMap, hb, h4el_sigma_invol]
  have hJR_base : J_aff_R.base = J_aff_0.base := by
    funext x; simp [J_aff_R, h4CompAffHom, QR.fromBase, hBase_conjId QR.toHom QR.toBase]
  have hJR_comp : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff_R :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hO_0bar) (h4el_calObj hRbar)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hO_0) (h4el_calObj hO_0bar) QR.backward hJ0.1)
      (h4el_57_conjComp h57 _ _ _ _ _ QR.forward)
  have hJR_rev : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev_R :=
    h4el_57_conjTupleInvol h57 _ (opToCalibratedAffine R) ▸ h4el_57_conjComp h57 _ _ _ _ _ hJR_comp
  have hJR_real : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R :=
    ⟨hJR_comp, hJR_rev,
      by filter_upwards [hJ0.2.2.1] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJR_base] using hx,
      by filter_upwards [hJ0.2.2.2] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJR_base] using hx⟩
  have hSelf0 : ∀ k y, y ∈ O_0.UY k → y ∈ O_0.OY k k ∧ O_0.phiY k k y = y := fun k y hy =>
    ⟨by change y ∈ (opToCalibratedAffine O_0).O k k; rwa [(hA0.2.2.1 k).1], (hA0.2.2.1 k).2 y hy⟩
  have hSelf0bar : ∀ k y, y ∈ O_0bar.UY k → y ∈ O_0bar.OY k k ∧ O_0bar.phiY k k y = y := fun k y hy =>
    ⟨by change y ∈ (opToCalibratedAffine O_0bar).O k k; rwa [(hA0bar.2.2.1 k).1], (hA0bar.2.2.1 k).2 y hy⟩
  have hJR_src_all : ∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx := fun idx y hy => by
    obtain ⟨hyS, _, hInJ⟩ := hW_mem idx y hy
    have hMem1 : y ∈ (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).Vsrc idx :=
      ⟨by rwa [QR.fromSrc], refR idx,
       by change AtlasInChart O_0.OY (QR.fromHom.f (idx, y)) (refR idx); rw [QR.fromMap]; exact (hSelf0 (refR idx) y (hW_sub idx hy)).1,
       by change O_0.phiY (QR.fromHom.f (idx, y)).1 (refR idx) (QR.fromHom.f (idx, y)).2 ∈ J_aff_0.Vsrc (refR idx)
          rw [QR.fromMap]; dsimp only; rw [(hSelf0 (refR idx) y (hW_sub idx hy)).2]; exact hyS⟩
    have hEx : ∃ j, AtlasInChart (opToCalibratedAffine O_0).O (QR.fromHom.f (idx, y)) j ∧
        atlasCoord (opToCalibratedAffine O_0).phi (QR.fromHom.f (idx, y)) j ∈ J_aff_0.Vsrc j := hMem1.2
    have hSame1 : AtlasSame O_0bar.OY O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y)) (J_aff_0.f (refR idx, y)) := by
      have hF : (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y) = J_aff_0.f (hEx.choose, atlasCoord O_0.phiY (refR idx, y) hEx.choose) := by
        rw [h4el_compAff_f hEx]; simp only [QR.fromMap]; rfl
      have hEx_v : atlasCoord O_0.phiY (refR idx, y) hEx.choose ∈ J_aff_0.Vsrc hEx.choose := by simpa [QR.fromMap, opToCalibratedAffine] using hEx.choose_spec.2
      rw [hF]; exact hJ0.1.2.2.2.2.2.1.1 (hEx.choose, atlasCoord O_0.phiY (refR idx, y) hEx.choose) (refR idx, y) hEx_v hyS
        (h4el_atlasSame_symm hA0 (h4el_atlasSame_chart (by simpa [AtlasInChart, QR.fromMap] using hEx.choose_spec.1)))
    have hS2 := h4el_atlasSame_trans hA0bar hSame1 (h4el_atlasSame_chart hInJ)
    refine ⟨hMem1, refR (chartSwap idx), hS2.1, ?_⟩
    change conjVec (atlasCoord O_0bar.phiY _ (refR (chartSwap idx))) ∈ QR.toHom.Vsrc (refR (chartSwap idx))
    have hEqC : atlasCoord O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y)) (refR (chartSwap idx)) =
        atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx)) := hS2.2
    rw [hEqC, QR.toSrc]
    have hWz := (hW_sym idx y hy).1
    exact ⟨hW_sub (chartSwap idx) hWz, chartSwap idx, (hSelf0 _ _ (hW_sub (chartSwap idx) hWz)).1,
      by rwa [(hSelf0 _ _ (hW_sub (chartSwap idx) hWz)).2]⟩
  have hJR_tgt_all : ∀ idx y, y ∈ W idx → y ∈ J_rev_R.Vtgt idx := fun idx y hy => by
    obtain ⟨_, hyT, _⟩ := hW_mem idx y hy
    change conjVec y ∈ J_aff_R.Vtgt idx
    have h1 : conjVec y ∈ (conjCalibratedAffineHom QR.toHom).Vtgt idx := by
      simpa [conjCalibratedAffineHom, conjAtlasSets, QR.toTgt, h4el_conjVec_invol] using hy
    have hWz := (hW_sym idx y hy).1
    have hSz := (hW_sym idx y hy).2.1
    have hMaps := hJ0.1.2.2.2.2.2.2.2.1 (refR (chartSwap idx), conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx)))) (refR idx, conjVec y)
      ⟨(refR (chartSwap idx), conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx)))),
        h4el_atlasSame_refl hA0 (hW_sub (chartSwap idx) hWz), (hW_mem (chartSwap idx) _ hWz).1, hSz⟩
    obtain ⟨q1, hq1S, hq1V, hq1I⟩ := hMaps
    have hy_U0bar : conjVec y ∈ O_0bar.UY (refR idx) := by
      simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasSets, h4el_conjVec_invol] using hW_sub idx hy
    have hSelf : AtlasInChart O_0bar.OY (refR idx, conjVec y) (refR idx) := (hSelf0bar (refR idx) (conjVec y) hy_U0bar).1
    have hyT' : conjVec y ∈ J_aff_0.Vtgt (refR idx) := by
      simpa [conjCalibratedAffineHom, conjAtlasSets, h4el_conjVec_invol] using hyT
    have hS_inv := h4el_atlasSame_trans hA0 (hJ0.1.2.2.2.2.2.2.1.1 (refR idx, conjVec y) q1 hyT' hq1V hq1S) hq1I
    have hMem_tgt : conjVec y ∈ (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).Vtgt (refR idx) :=
      ⟨hyT', refR (chartSwap idx), hS_inv.1, by
        rw [QR.fromTgt, QR.toSrc]
        have hEq : atlasCoord (opToCalibratedAffine O_0).phi (J_aff_0.fInv (refR idx, conjVec y)) (refR (chartSwap idx)) =
          conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))) := hS_inv.2
        rw [hEq]; exact ⟨hW_sub (chartSwap idx) hWz, chartSwap idx, (hSelf0 _ _ (hW_sub (chartSwap idx) hWz)).1,
          by rwa [(hSelf0 _ _ (hW_sub (chartSwap idx) hWz)).2]⟩⟩
    refine ⟨h1, refR idx, ?_, ?_⟩
    · change AtlasInChart O_0bar.OY ((conjCalibratedAffineHom QR.toHom).fInv (idx, conjVec y)) (refR idx)
      simpa [AtlasInChart, conjCalibratedAffineHom, QR.toInv, conjAtlasPt, h4el_conjVec_invol] using hSelf
    · have hEq : atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine O_0)).phi ((conjCalibratedAffineHom QR.toHom).fInv (idx, conjVec y)) (refR idx) = conjVec y := by
        change atlasCoord O_0bar.phiY ((conjCalibratedAffineHom QR.toHom).fInv (idx, conjVec y)) (refR idx) = conjVec y
        simpa [conjCalibratedAffineHom, QR.toInv, conjAtlasPt, atlasCoord, h4el_conjVec_invol] using (hSelf0bar (refR idx) (conjVec y) hy_U0bar).2
      rwa [hEq]
  have hToB : IsCalibratedAffineComparison (opToCalibratedAffine O_0bar) (opToCalibratedAffine Rbar) (conjCalibratedAffineHom QR.toHom) :=
    h4el_57_conjComp h57 _ _ _ _ _ QR.forward
  have hJR_f_agree : ∀ idx1 idx2 y, y ∈ W idx1 → AtlasInChart Rbar.OY (J_aff_R.f (idx1, y)) idx2 →
      AtlasInChart O_0bar.OY (J_aff_0.f (refR idx1, y)) (refR idx2) ∧
      atlasCoord Rbar.phiY (J_aff_R.f (idx1, y)) idx2 = atlasCoord O_0bar.phiY (J_aff_0.f (refR idx1, y)) (refR idx2) ∧
      J_aff_R.unit idx1 idx2 y = J_aff_0.unit (refR idx1) (refR idx2) y := by
    intro idx1 idx2 y hy hIn2
    obtain ⟨hyS, _, _⟩ := hW_mem idx1 y hy
    have hSrc := hJR_src_all idx1 y hy
    have hEx1 : ∃ j, AtlasInChart (opToCalibratedAffine O_0).O (QR.fromHom.f (idx1, y)) j ∧
        atlasCoord (opToCalibratedAffine O_0).phi (QR.fromHom.f (idx1, y)) j ∈ J_aff_0.Vsrc j := hSrc.1.2
    have hEx2 : ∃ j, AtlasInChart (conjCalibratedAffineTuple (opToCalibratedAffine O_0)).O ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx1, y)) j ∧
        atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine O_0)).phi ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx1, y)) j ∈ (conjCalibratedAffineHom QR.toHom).Vsrc j := hSrc.2
    have hEx1_v : atlasCoord O_0.phiY (refR idx1, y) hEx1.choose ∈ J_aff_0.Vsrc hEx1.choose := by simpa [QR.fromMap, opToCalibratedAffine] using hEx1.choose_spec.2
    have hF1_eq : (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx1, y) = J_aff_0.f (hEx1.choose, atlasCoord O_0.phiY (refR idx1, y) hEx1.choose) := by
      rw [h4el_compAff_f hEx1]; simp only [QR.fromMap]; rfl
    have hSame1 : AtlasSame O_0bar.OY O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx1, y)) (J_aff_0.f (refR idx1, y)) := by
      rw [hF1_eq]; exact hJ0.1.2.2.2.2.2.1.1 (hEx1.choose, atlasCoord O_0.phiY (refR idx1, y) hEx1.choose) (refR idx1, y) hEx1_v hyS
        (h4el_atlasSame_symm hA0 (h4el_atlasSame_chart (by simpa [AtlasInChart, QR.fromMap] using hEx1.choose_spec.1)))
    have hF_R : J_aff_R.f (idx1, y) = (conjCalibratedAffineHom QR.toHom).f (hEx2.choose, atlasCoord O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx1, y)) hEx2.choose) :=
      h4el_compAff_f hEx2
    rw [hF_R] at hIn2 ⊢
    let w2 := atlasCoord O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx1, y)) hEx2.choose
    let z2 := atlasCoord Rbar.phiY ((conjCalibratedAffineHom QR.toHom).f (hEx2.choose, w2)) idx2
    have hz2_W : conjVec z2 ∈ W idx2 := by
      have hU : conjVec z2 ∈ QR.object.UY idx2 := h4el_atlasCoord_mem_U hARbar hIn2
      rwa [QR.chart] at hU
    obtain ⟨q2, hq2S, hq2V, hq2I⟩ := hToB.2.2.2.2.2.2.2.1 (hEx2.choose, w2) (idx2, z2)
      ⟨(hEx2.choose, w2), h4el_atlasSame_refl hA0bar ((hToB.2.2.2.1.1 hEx2.choose).2 hEx2.choose_spec.2), hEx2.choose_spec.2, h4el_atlasSame_chart hIn2⟩
    have hSameTo : AtlasSame O_0bar.OY O_0bar.phiY (refR idx2, z2) (hEx2.choose, w2) := by
      have h1 : AtlasSame O_0bar.OY O_0bar.phiY ((conjCalibratedAffineHom QR.toHom).fInv (idx2, z2)) (hEx2.choose, w2) :=
        h4el_atlasSame_trans hA0bar (hToB.2.2.2.2.2.2.1.1 (idx2, z2) q2 (by simpa [conjCalibratedAffineHom, conjAtlasSets, QR.toTgt] using hz2_W) hq2V hq2S) hq2I
      simpa [conjCalibratedAffineHom, QR.toInv, conjAtlasPt, h4el_conjVec_invol] using h1
    have hS_fin := h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar hSame1) (h4el_atlasSame_trans hA0bar (h4el_atlasSame_chart hEx2.choose_spec.1) (h4el_atlasSame_symm hA0bar hSameTo))
    refine ⟨hS_fin.1, hS_fin.2.symm, ?_⟩
    have hU_R : J_aff_R.unit idx1 idx2 y = (conjCalibratedAffineHom QR.toHom).unit hEx2.choose idx2 w2 *
        (J_aff_0.unit hEx1.choose hEx2.choose (atlasCoord O_0.phiY (refR idx1, y) hEx1.choose) * QR.fromHom.unit idx1 hEx1.choose y) := by
      dsimp only [J_aff_R]; rw [h4el_compAff_unit hEx2, h4el_compAff_unit hEx1]; simp only [QR.fromMap]; rfl
    have hEx2_in1 : AtlasInChart O_0bar.OY (J_aff_0.f (hEx1.choose, atlasCoord O_0.phiY (refR idx1, y) hEx1.choose)) hEx2.choose := by
      rw [← hF1_eq]; exact hEx2.choose_spec.1
    have hCoc1 := (hJ0.1.2.2.2.2.2.2.2.2.2.2.2.1 (refR idx1) hEx1.choose hEx2.choose hEx2.choose y (atlasCoord O_0.phiY (refR idx1, y) hEx1.choose)
      hyS hEx1_v (h4el_atlasSame_chart (by simpa [AtlasInChart, QR.fromMap] using hEx1.choose_spec.1))
      (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar hSame1) (h4el_atlasSame_chart hEx2.choose_spec.1)).1 hEx2_in1).1
    have hC1_id : O_0bar.cY hEx2.choose hEx2.choose (atlasCoord O_0bar.phiY (J_aff_0.f (refR idx1, y)) hEx2.choose) = 1 :=
      (h4el_calObj hO_0bar).1.2.1.1.2.1 hEx2.choose _ (h4el_atlasCoord_mem_U hA0bar (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar hSame1) (h4el_atlasSame_chart hEx2.choose_spec.1)).1)
    change _ = O_0bar.cY hEx2.choose hEx2.choose (atlasCoord O_0bar.phiY (J_aff_0.f (refR idx1, y)) hEx2.choose) * _ at hCoc1
    rw [hC1_id, one_mul] at hCoc1
    have hCoc2 := (hJ0.1.2.2.2.2.2.2.2.2.2.2.2.1 (refR idx1) (refR idx1) hEx2.choose (refR idx2) y y hyS hyS
      (h4el_atlasSame_refl hA0 (hW_sub idx1 hy))
      (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar hSame1) (h4el_atlasSame_chart hEx2.choose_spec.1)).1 hS_fin.1).1
    have hC2_id : O_0.cY (refR idx1) (refR idx1) y = 1 := (h4el_calObj hO_0).1.2.1.1.2.1 (refR idx1) y (hW_sub idx1 hy)
    change _ * O_0.cY (refR idx1) (refR idx1) y = _ at hCoc2
    rw [hC2_id, mul_one] at hCoc2
    have hw2_eq : w2 = atlasCoord O_0bar.phiY (J_aff_0.f (refR idx1, y)) hEx2.choose :=
      (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar hSame1) (h4el_atlasSame_chart hEx2.choose_spec.1)).2.symm
    have hToU : (conjCalibratedAffineHom QR.toHom).unit hEx2.choose idx2 w2 = O_0bar.cY hEx2.choose (refR idx2) w2 := by
      simp [conjCalibratedAffineHom, QR.toUnit, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
    have hCoc1' : J_aff_0.unit hEx1.choose hEx2.choose (atlasCoord O_0.phiY (refR idx1, y) hEx1.choose) *
        O_0.cY (refR idx1) hEx1.choose y = J_aff_0.unit (refR idx1) hEx2.choose y := hCoc1
    have hCoc2' : J_aff_0.unit (refR idx1) (refR idx2) y =
        O_0bar.cY hEx2.choose (refR idx2) (atlasCoord O_0bar.phiY (J_aff_0.f (refR idx1, y)) hEx2.choose) *
          J_aff_0.unit (refR idx1) hEx2.choose y := hCoc2
    rw [hU_R, QR.fromUnit, hCoc1', hToU, hw2_eq, ← hCoc2']
  have hJR_f_swap : ∀ idx y, y ∈ W idx →
      let z := atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))
      AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
      AtlasSame R.OY R.phiY (J_rev_R.f (idx, conjVec y)) (chartSwap idx, conjVec z) ∧
      J_aff_R.unit idx (chartSwap idx) y = J_aff_0.unit (refR idx) (refR (chartSwap idx)) y := by
    intro idx y hy
    let z := atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))
    obtain ⟨hyS, _, hInJ⟩ := hW_mem idx y hy
    have hWz := (hW_sym idx y hy).1
    have hSrc := hJR_src_all idx y hy
    have hEx1 : ∃ j, AtlasInChart (opToCalibratedAffine O_0).O (QR.fromHom.f (idx, y)) j ∧
        atlasCoord (opToCalibratedAffine O_0).phi (QR.fromHom.f (idx, y)) j ∈ J_aff_0.Vsrc j := hSrc.1.2
    have hEx2 : ∃ j, AtlasInChart (conjCalibratedAffineTuple (opToCalibratedAffine O_0)).O ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y)) j ∧
        atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine O_0)).phi ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y)) j ∈ (conjCalibratedAffineHom QR.toHom).Vsrc j := hSrc.2
    have hEx1_v : atlasCoord O_0.phiY (refR idx, y) hEx1.choose ∈ J_aff_0.Vsrc hEx1.choose := by simpa [QR.fromMap, opToCalibratedAffine] using hEx1.choose_spec.2
    have hF1 : AtlasSame O_0bar.OY O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y)) (refR (chartSwap idx), z) :=
      h4el_atlasSame_trans hA0bar (by
        have hF : (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y) = J_aff_0.f (hEx1.choose, atlasCoord O_0.phiY (refR idx, y) hEx1.choose) := by
          rw [h4el_compAff_f hEx1]; simp only [QR.fromMap]; rfl
        rw [hF]; exact hJ0.1.2.2.2.2.2.1.1 (hEx1.choose, atlasCoord O_0.phiY (refR idx, y) hEx1.choose) (refR idx, y) hEx1_v hyS
          (h4el_atlasSame_symm hA0 (h4el_atlasSame_chart (by simpa [AtlasInChart, QR.fromMap] using hEx1.choose_spec.1)))) (h4el_atlasSame_chart hInJ)
    have hz_RbarU : z ∈ Rbar.UY (chartSwap idx) := by
      show conjVec z ∈ QR.object.UY (chartSwap idx); rw [QR.chart]; exact hWz
    obtain ⟨p2, hp2S, hp2V, hp2I⟩ := hToB.2.2.2.2.2.2.2.2.1 (refR (chartSwap idx), z) (chartSwap idx, z)
      ⟨(chartSwap idx, z),
        h4el_atlasSame_refl hARbar hz_RbarU,
        by simpa [conjCalibratedAffineHom, conjAtlasSets, QR.toTgt] using hWz,
        by simpa [conjCalibratedAffineHom, QR.toInv, conjAtlasPt, h4el_conjVec_invol] using
          h4el_atlasSame_refl hA0bar (show z ∈ (opToCalibratedAffine O_0bar).U (refR (chartSwap idx)) from hW_sub (chartSwap idx) hWz)⟩
    have hIn0 : AtlasInChart Rbar.OY (J_aff_R.f (idx, y)) (chartSwap idx) := by
      have hF2 : J_aff_R.f (idx, y) = (conjCalibratedAffineHom QR.toHom).f (hEx2.choose, atlasCoord O_0bar.phiY ((h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0).f (idx, y)) hEx2.choose) :=
        h4el_compAff_f hEx2
      rw [hF2]
      exact (h4el_atlasSame_trans hARbar (hToB.2.2.2.2.2.1.1 _ p2 hEx2.choose_spec.2 hp2V
        (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hEx2.choose_spec.1)) (h4el_atlasSame_trans hA0bar hF1 hp2S))) hp2I).1
    have hAg := hJR_f_agree idx (chartSwap idx) y hy hIn0
    have hAffSame : AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) := ⟨hIn0, hAg.2.1⟩
    have hRevSame : AtlasSame R.OY R.phiY (J_rev_R.f (idx, conjVec y)) (chartSwap idx, conjVec z) :=
      ⟨by simpa [J_rev_R, conjCalibratedAffineHom, Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4el_conjVec_invol] using hAffSame.1,
       by simpa [J_rev_R, conjCalibratedAffineHom, Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4el_conjVec_invol] using congrArg conjVec hAffSame.2⟩
    exact ⟨hAffSame, hRevSame, hAg.2.2⟩
  exact ⟨hJR_base, hJR_real, hJR_src_all, hJR_tgt_all, hJR_f_agree, hJR_f_swap⟩

/-- Steps 6–7 helper: build the quantized arrow `k_R` on `Rbar → R` and prove `R.UOp idx ⊆ opRealDsqV2 R J_aff_R chartSwap idx`. -/
private lemma h4el_step67_quant_and_dsq
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Λ : ℝ} {d m n : ℕ} {O_0 : IndependentOperatorTuple (Fin d)}
    {J_aff_0 : CalibratedAffineHom (Fin d) (Fin d)}
    {p₁ : Fin m → Fin d} {p₂ : Fin n → Fin d}
    {U₁ : Fin m → Set P9Pt} {U₂ : Fin n → Set P9Pt}
    {k_cell : Fin m → Fin n → F1ZSym → F1ZSym}
    (e : Fin ((m * n) * (m * n)) ≃ (Fin m × Fin n) × (Fin m × Fin n))
    {W : Fin ((m * n) * (m * n)) → Set P9Pt}
    (QR : H4C2cChosenRefinement (Λ : ℂ) O_0 (fun idx => p₂ (e idx).1.2) W)
    (hO_0 : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0)
    (hJ0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_0) J_aff_0)
    (hU1_Vsrc : ∀ a, U₁ a ⊆ (conjCalibratedAffineHom J_aff_0).Vsrc (p₁ a))
    (hk_cell : ∀ a b, f1IsSheafLocalOpMap ((conjOpTuple O_0).UOp (p₁ a))
      (h4c2c_cellPhase (conjOpTuple O_0) O_0 (conjCalibratedAffineHom J_aff_0) (p₁ a) (p₂ b) (U₁ a) (U₂ b))
      (k_cell a b) (opCompPhaseMap (conjOpTuple O_0) (conjCalibratedAffineHom J_aff_0) (p₁ a) (p₂ b)))
    (hW_sub : ∀ idx, W idx ⊆ O_0.UY (p₂ (e idx).1.2))
    (hW_prop : ∀ idx y, y ∈ W idx →
      let u := (e idx).1
      y ∈ U₂ u.2 ∧ y ∈ O_0.OY (p₂ u.2) (p₁ u.1) ∧ O_0.phiY (p₂ u.2) (p₁ u.1) y ∈ conjVec ⁻¹' U₁ u.1 ∧
      f1ContactToPhase y 1 ∈ O_0.UOp (p₂ u.2) ∧
      f1ContactToPhase (O_0.phiY (p₂ u.2) (p₁ u.1) y) 1 ∈ O_0.OOp (p₁ u.1) (p₂ u.2) ∧
      y ∈ J_aff_0.Vsrc (p₂ u.2) ∧ y ∈ (conjCalibratedAffineHom J_aff_0).Vtgt (p₂ u.2))
    (hW_sym : ∀ idx y, y ∈ W idx →
      let chartSwap : Fin ((m * n) * (m * n)) → Fin ((m * n) * (m * n)) := fun j => e.symm ((e j).2, (e j).1)
      let O_0bar := conjOpTuple O_0; let J_rev_0 := conjCalibratedAffineHom J_aff_0
      let z := atlasCoord O_0bar.phiY (J_aff_0.f (p₂ (e idx).1.2, y)) (p₂ (e (chartSwap idx)).1.2)
      conjVec z ∈ W (chartSwap idx) ∧
      AtlasSame O_0bar.OY O_0bar.phiY (J_aff_0.f (p₂ (e (chartSwap idx)).1.2, conjVec z)) (p₂ (e idx).1.2, conjVec y) ∧
      AtlasSame O_0.OY O_0.phiY (J_rev_0.f (p₂ (e (chartSwap idx)).1.2, z)) (p₂ (e idx).1.2, y) ∧
      J_rev_0.unit (p₂ (e (chartSwap idx)).1.2) (p₂ (e idx).1.2) z * J_aff_0.unit (p₂ (e idx).1.2) (p₂ (e (chartSwap idx)).1.2) y = 1)
    (hJR : IsCalibratedAffineRealityInvolution (opToCalibratedAffine QR.object)
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
        (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)))
    (hJR_src_all : ∀ idx y, y ∈ W idx → y ∈
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
        (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)).Vsrc idx)
    (hJR_tgt_all : ∀ idx y, y ∈ W idx → y ∈
      (conjCalibratedAffineHom (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
        (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom))).Vtgt idx)
    (hJR_f_agree : ∀ idx1 idx2 y, y ∈ W idx1 →
      AtlasInChart (conjOpTuple QR.object).OY
        ((h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
          (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)).f (idx1, y)) idx2 →
      AtlasInChart (conjOpTuple O_0).OY (J_aff_0.f (p₂ (e idx1).1.2, y)) (p₂ (e idx2).1.2) ∧
      atlasCoord (conjOpTuple QR.object).phiY
        ((h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
          (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)).f (idx1, y)) idx2 =
        atlasCoord (conjOpTuple O_0).phiY (J_aff_0.f (p₂ (e idx1).1.2, y)) (p₂ (e idx2).1.2) ∧
      (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
        (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)).unit idx1 idx2 y =
        J_aff_0.unit (p₂ (e idx1).1.2) (p₂ (e idx2).1.2) y)
    (hJR_f_swap : ∀ idx y, y ∈ W idx →
      let chartSwap : Fin ((m * n) * (m * n)) → Fin ((m * n) * (m * n)) := fun j => e.symm ((e j).2, (e j).1)
      let J_aff_R := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
        (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)
      let z := atlasCoord (conjOpTuple O_0).phiY (J_aff_0.f (p₂ (e idx).1.2, y)) (p₂ (e (chartSwap idx)).1.2)
      AtlasSame (conjOpTuple QR.object).OY (conjOpTuple QR.object).phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
      AtlasSame QR.object.OY QR.object.phiY ((conjCalibratedAffineHom J_aff_R).f (idx, conjVec y)) (chartSwap idx, conjVec z) ∧
      J_aff_R.unit idx (chartSwap idx) y = J_aff_0.unit (p₂ (e idx).1.2) (p₂ (e (chartSwap idx)).1.2) y) :
    let R := QR.object; let Rbar := conjOpTuple R
    let O_0bar := conjOpTuple O_0
    let chartSwap : Fin ((m * n) * (m * n)) → Fin ((m * n) * (m * n)) := fun j => e.symm ((e j).2, (e j).1)
    let J_aff_R := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
      (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)
    let J_rev_R := conjCalibratedAffineHom J_aff_R
    let k_R : Fin ((m * n) * (m * n)) → Fin ((m * n) * (m * n)) → F1ZSym → F1ZSym :=
      fun idx1 idx2 P => k_cell (e idx1).1.1 (e idx2).1.2 (O_0bar.phiOp (p₁ (e idx1).1.1) (p₂ (e idx1).1.2) P)
    h4c2cIsQuantizedOperatorArrow Rbar R 1 (fun _ => 1) id id J_rev_R 1 k_R ∧
    (∀ idx, R.UOp idx ⊆ opRealDsqV2 R J_aff_R chartSwap idx) := by
  intro R Rbar O_0bar chartSwap J_aff_R J_rev_R k_R
  let J_rev_0 := conjCalibratedAffineHom J_aff_0
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  have hO_0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0bar := hStarLam ▸ hConjAtlas.1 hO_0
  have hR : IsIndependentOperatorObjectV2 (Λ : ℂ) R := QR.independent
  have hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar := hStarLam ▸ hConjAtlas.1 hR
  have hA0 := (h4el_calObj hO_0).1.1; have hA0bar := (h4el_calObj hO_0bar).1.1
  have hAR := (h4el_calObj hR).1.1; have hARbar := (h4el_calObj hRbar).1.1
  have hSwap_invol : ∀ idx, chartSwap (chartSwap idx) = idx := fun idx => by simp [chartSwap]
  have hPhaseR_eq : ∀ idx1 idx2 q, q ∈ opCompDtgt Rbar R J_rev_R idx1 idx2 →
      q ∈ opCompDtgt O_0bar O_0 J_rev_0 (p₁ (e idx1).1.1) (p₂ (e idx2).1.2) ∧
      q ∈ h4c2c_cellPhase O_0bar O_0 J_rev_0 (p₁ (e idx1).1.1) (p₂ (e idx2).1.2) (U₁ (e idx1).1.1) (U₂ (e idx2).1.2) ∧
      opCompPhaseMap O_0bar J_rev_0 (p₁ (e idx1).1.1) (p₂ (e idx2).1.2) q ∈ O_0bar.OOp (p₁ (e idx1).1.1) (p₂ (e idx1).1.2) ∧
      opCompPhaseMap Rbar J_rev_R idx1 idx2 q =
        f1ContactSymplect (O_0bar.phiY (p₁ (e idx1).1.1) (p₂ (e idx1).1.2)) (O_0bar.cY (p₁ (e idx1).1.1) (p₂ (e idx1).1.2))
          (opCompPhaseMap O_0bar J_rev_0 (p₁ (e idx1).1.1) (p₂ (e idx2).1.2) q) := by
    intro idx1 idx2 q hq
    let u1 := (e idx1).1; let u2 := (e idx2).1
    let y := f1PhaseToContact q; let z1 := atlasCoord Rbar.phiY (J_rev_R.fInv (idx2, y)) idx1
    have hyW : y ∈ W idx2 := (QR.phase idx2 ▸ hq.1).2
    have hz1W : conjVec z1 ∈ W idx1 := by
      have hU : conjVec z1 ∈ QR.object.UY idx1 := h4el_atlasCoord_mem_U hARbar hq.2.2.1
      rwa [QR.chart] at hU
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := hJR.2.1.2.2.2.2.2.2.2.2.1 (idx1, z1) (idx2, y)
      ⟨(idx2, y), h4el_atlasSame_refl hAR (show y ∈ (opToCalibratedAffine R).U idx2 by change y ∈ R.UY idx2; rw [QR.chart]; exact hyW),
        hJR_tgt_all idx2 y hyW, h4el_atlasSame_chart hq.2.2.1⟩
    have hSameFwd : AtlasSame R.OY R.phiY (J_rev_R.f (idx1, z1)) (idx2, y) :=
      h4el_atlasSame_trans hAR (hJR.2.1.2.2.2.2.2.1.1 (idx1, z1) p1
        (show conjVec z1 ∈ J_aff_R.Vsrc idx1 from hJR_src_all idx1 _ hz1W) hp1V hp1S) hp1I
    have hInFwd_aff : AtlasInChart Rbar.OY (J_aff_R.f (idx1, conjVec z1)) idx2 := by
      simpa [J_rev_R, conjCalibratedAffineHom, Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hSameFwd.1
    obtain ⟨hIn0_aff, hCoord0_aff, hUnit0_aff⟩ := hJR_f_agree idx1 idx2 (conjVec z1) hz1W hInFwd_aff
    have hSame0_fwd : AtlasSame O_0.OY O_0.phiY (J_rev_0.f (p₂ u1.2, z1)) (p₂ u2.2, y) := by
      have hEq : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u1.2, conjVec z1)) (p₂ u2.2) = conjVec y := by
        rw [← hCoord0_aff]
        have h2 : conjVec (R.phiY (J_rev_R.f (idx1, z1)).1 idx2 (J_rev_R.f (idx1, z1)).2) = conjVec y := congrArg conjVec hSameFwd.2
        change conjVec (R.phiY (J_aff_R.f (idx1, conjVec z1)).1 idx2 (conjVec (J_aff_R.f (idx1, conjVec z1)).2)) = conjVec y
        simpa [J_rev_R, conjCalibratedAffineHom, conjAtlasPt, h4el_conjVec_invol] using h2
      have h1 : AtlasSame O_0bar.OY O_0bar.phiY (J_aff_0.f (p₂ u1.2, conjVec z1)) (p₂ u2.2, conjVec y) := ⟨hIn0_aff, hEq⟩
      exact ⟨by simpa [J_rev_0, conjCalibratedAffineHom, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4el_conjVec_invol] using h1.1,
        by simpa [J_rev_0, conjCalibratedAffineHom, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4el_conjVec_invol] using congrArg conjVec h1.2⟩
    have hUnitR_eq : J_rev_R.unit idx1 idx2 z1 = J_rev_0.unit (p₂ u1.2) (p₂ u2.2) z1 := by
      change star (J_aff_R.unit idx1 idx2 (conjVec z1)) = star (J_aff_0.unit (p₂ u1.2) (p₂ u2.2) (conjVec z1))
      exact congrArg star hUnit0_aff
    have hz1P := hW_prop idx1 (conjVec z1) hz1W
    have hyP := hW_prop idx2 y hyW
    have hz1_O : z1 ∈ O_0bar.OY (p₂ u1.2) (p₁ u1.1) := by simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine] using hz1P.2.1
    let za := O_0bar.phiY (p₂ u1.2) (p₁ u1.1) z1
    have hza_U1 : za ∈ U₁ u1.1 := by simpa [za, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_conjVec_invol] using hz1P.2.2.1
    have hza_Vsrc : za ∈ J_rev_0.Vsrc (p₁ u1.1) := hU1_Vsrc u1.1 hza_U1
    have hSame0_inv : AtlasSame O_0bar.OY O_0bar.phiY (J_rev_0.fInv (p₂ u2.2, y)) (p₂ u1.2, z1) := by
      obtain ⟨r0, hr0S, hr0V, hr0I⟩ := hJ0.2.1.2.2.2.2.2.2.2.1 (p₂ u1.2, z1) (p₂ u2.2, y)
        ⟨(p₂ u1.2, z1), h4el_atlasSame_refl hA0bar (show z1 ∈ (opToCalibratedAffine O_0bar).U (p₂ u1.2) from hW_sub idx1 hz1W),
          show conjVec z1 ∈ J_aff_0.Vsrc (p₂ u1.2) from hz1P.2.2.2.2.2.1, hSame0_fwd⟩
      exact h4el_atlasSame_trans hA0bar (hJ0.2.1.2.2.2.2.2.2.1.1 (p₂ u2.2, y) r0 hyP.2.2.2.2.2.2 hr0V hr0S) hr0I
    have hSa_inv := h4el_atlasSame_trans hA0bar hSame0_inv (h4el_atlasSame_chart hz1_O)
    have hza_OOp : f1ContactToPhase za 1 ∈ O_0bar.OOp (p₁ u1.1) (p₂ u1.2) := by
      have hEq : g5ConjPhasePt (f1ContactToPhase za 1) = f1ContactToPhase (O_0.phiY (p₂ u1.2) (p₁ u1.1) (conjVec z1)) 1 :=
        Prod.ext (funext fun k => by fin_cases k <;> simp [za, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, g5ConjPhasePt, f1ContactToPhase, conjVec])
          (funext fun k => by fin_cases k <;> simp [za, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, g5ConjPhasePt, f1ContactToPhase, conjVec])
      change g5ConjPhasePt (f1ContactToPhase za 1) ∈ O_0.OOp (p₁ u1.1) (p₂ u1.2)
      rw [hEq]; exact hz1P.2.2.2.2.1
    have hp0_ne : q.2 0 ≠ 0 := (hR.2.2.2.2.1 idx2).1 hq.1
    have hza_u_ne : J_rev_0.unit (p₁ u1.1) (p₂ u2.2) za ≠ 0 := by
      have hF := h4el_atlasSame_trans hA0 (hJ0.2.1.2.2.2.2.2.1.1 (p₁ u1.1, za) (p₂ u1.2, z1) hza_Vsrc
        (show conjVec z1 ∈ J_aff_0.Vsrc (p₂ u1.2) from hz1P.2.2.2.2.2.1)
        (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hz1_O))) hSame0_fwd
      exact (hJ0.2.1.2.2.2.2.2.2.2.2.2.2.1 (p₁ u1.1) za (p₂ u2.2) hza_Vsrc hF.1).1
    have hq_mid_OOp : opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q ∈ O_0bar.OOp (p₁ u1.1) (p₂ u1.2) := by
      have hEqZa : atlasCoord O_0bar.phiY (J_rev_0.fInv (p₂ u2.2, f1PhaseToContact q)) (p₁ u1.1) = za := hSa_inv.2
      have hEq : opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q =
          ((f1ContactToPhase za 1).1, (J_rev_0.unit (p₁ u1.1) (p₂ u2.2) za * q.2 0) • (f1ContactToPhase za 1).2) := by
        unfold opCompPhaseMap; dsimp only
        rw [hEqZa, h4el_contactToPhase_smul, mul_one]
      rw [hEq]; exact (hO_0bar.1.2.1 (p₁ u1.1) (p₂ u1.2)).2.1 _ hza_OOp _ (mul_ne_zero hza_u_ne hp0_ne)
    have hDt0 : q ∈ opCompDtgt O_0bar O_0 J_rev_0 (p₁ u1.1) (p₂ u2.2) :=
      ⟨(QR.phase idx2 ▸ hq.1).1, hyP.2.2.2.2.2.2, hSa_inv.1, (hO_0bar.1.2.1 (p₁ u1.1) (p₂ u1.2)).2.2 hq_mid_OOp⟩
    have hCell : q ∈ h4c2c_cellPhase O_0bar O_0 J_rev_0 (p₁ u1.1) (p₂ u2.2) (U₁ u1.1) (U₂ u2.2) := by
      have hEqZa : atlasCoord O_0bar.phiY (J_rev_0.fInv (p₂ u2.2, y)) (p₁ u1.1) = za := hSa_inv.2
      exact ⟨hDt0, hyP.1, by change atlasCoord O_0bar.phiY (J_rev_0.fInv (p₂ u2.2, y)) (p₁ u1.1) ∈ U₁ u1.1; rwa [hEqZa]⟩
    have hPhaseEq : opCompPhaseMap Rbar J_rev_R idx1 idx2 q =
        f1ContactSymplect (O_0bar.phiY (p₁ u1.1) (p₂ u1.2)) (O_0bar.cY (p₁ u1.1) (p₂ u1.2)) (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q) := by
      have hF := h4el_atlasSame_trans hA0 (hJ0.2.1.2.2.2.2.2.1.1 (p₁ u1.1, za) (p₂ u1.2, z1) hza_Vsrc
        (show conjVec z1 ∈ J_aff_0.Vsrc (p₂ u1.2) from hz1P.2.2.2.2.2.1)
        (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hz1_O))) hSame0_fwd
      have hCoc := (hJ0.2.1.2.2.2.2.2.2.2.2.2.2.2.1 (p₁ u1.1) (p₂ u1.2) (p₂ u2.2) (p₂ u2.2) za z1 hza_Vsrc
        (show conjVec z1 ∈ J_aff_0.Vsrc (p₂ u1.2) from hz1P.2.2.2.2.2.1) (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hz1_O)) hF.1 hSame0_fwd.1).1
      have hC1 : O_0.cY (p₂ u2.2) (p₂ u2.2) (atlasCoord O_0.phiY (J_rev_0.f (p₁ u1.1, za)) (p₂ u2.2)) = 1 :=
        (h4el_calObj hO_0).1.2.1.1.2.1 (p₂ u2.2) _ (h4el_atlasCoord_mem_U hA0 hF.1)
      change J_rev_0.unit (p₂ u1.2) (p₂ u2.2) z1 * O_0bar.cY (p₁ u1.1) (p₂ u1.2) za =
        O_0.cY (p₂ u2.2) (p₂ u2.2) (atlasCoord O_0.phiY (J_rev_0.f (p₁ u1.1, za)) (p₂ u2.2)) * J_rev_0.unit (p₁ u1.1) (p₂ u2.2) za at hCoc
      rw [hC1, one_mul] at hCoc
      have hCne : O_0bar.cY (p₁ u1.1) (p₂ u1.2) za ≠ 0 := h4el_cY_ne_zero (h4el_calObj hO_0bar) (hA0bar.2.2.2.2.1 _ _ hz1_O)
      have hU_rel : J_rev_0.unit (p₂ u1.2) (p₂ u2.2) z1 = (O_0bar.cY (p₁ u1.1) (p₂ u1.2) za)⁻¹ * J_rev_0.unit (p₁ u1.1) (p₂ u2.2) za := by
        rw [← hCoc, mul_comm (J_rev_0.unit (p₂ u1.2) (p₂ u2.2) z1), ← mul_assoc, inv_mul_cancel₀ hCne, one_mul]
      have hEqZa : atlasCoord O_0bar.phiY (J_rev_0.fInv (p₂ u2.2, f1PhaseToContact q)) (p₁ u1.1) = za := hSa_inv.2
      have hPC : f1PhaseToContact (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q) = za := by
        unfold opCompPhaseMap; dsimp only; rw [hEqZa]
        exact h4el_phaseToContact_contactToPhase za (mul_ne_zero hza_u_ne hp0_ne)
      have hMom : (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q).2 0 = J_rev_0.unit (p₁ u1.1) (p₂ u2.2) za * q.2 0 := by
        unfold opCompPhaseMap; dsimp only; rw [hEqZa]; rfl
      have hPhi_back : O_0bar.phiY (p₁ u1.1) (p₂ u1.2) za = z1 := hA0bar.2.2.2.2.2.1 (p₂ u1.2) (p₁ u1.1) z1 hz1_O
      unfold f1ContactSymplect; rw [hPC, hPhi_back, hMom]
      change f1ContactToPhase z1 (J_rev_R.unit idx1 idx2 z1 * q.2 0) =
        f1ContactToPhase z1 ((O_0bar.cY (p₁ u1.1) (p₂ u1.2) za)⁻¹ * (J_rev_0.unit (p₁ u1.1) (p₂ u2.2) za * q.2 0))
      rw [hUnitR_eq, hU_rel, mul_assoc]
    exact ⟨hDt0, hCell, hq_mid_OOp, hPhaseEq⟩
  have hQuant_R : h4c2cIsQuantizedOperatorArrow Rbar R 1 (fun _ => 1) id id J_rev_R 1 k_R := by
    refine ⟨h4el_comp_to_physArrow hJR.2.1,
      fun a b z i hIn => hJR_src_all i _ (by
        have hU : conjVec (atlasCoord Rbar.phiY (Rbar.Q 0 a b z) i) ∈ QR.object.UY i := h4el_atlasCoord_mem_U hARbar hIn
        rwa [QR.chart] at hU),
      fun a b z j hIn => by
        have hB0 : J_rev_R.base 0 = 0 := hJR.2.1.2.1
        rw [hB0] at hIn ⊢
        have hU : atlasCoord R.phiY (R.Q 0 a b z) j ∈ QR.object.UY j := h4el_atlasCoord_mem_U hAR hIn
        exact hJR_tgt_all j _ (by rwa [QR.chart] at hU),
      fun i1 i2 y y' _ hS => hJR_src_all i2 _ (by
        have hU : atlasCoord Rbar.phiY (i1, y) i2 ∈ Rbar.UY i2 := h4el_atlasCoord_mem_U hARbar hS.1
        have hEq : atlasCoord Rbar.phiY (i1, y) i2 = y' := hS.2
        rw [hEq] at hU
        change conjVec y' ∈ QR.object.UY i2 at hU
        rwa [QR.chart] at hU),
      fun i j q hq => hJR_src_all i _ (by
        have hU : conjVec (atlasCoord Rbar.phiY (J_rev_R.fInv (j, f1PhaseToContact q)) i) ∈ QR.object.UY i := h4el_atlasCoord_mem_U hARbar hq.2.2.1
        rwa [QR.chart] at hU),
      fun idx1 idx2 => ?_⟩
    let u1 := (e idx1).1; let u2 := (e idx2).1
    have hComp := h4el_sheaf_comp hB2a (O_0bar.UOp (p₂ u1.2)) (O_0bar.OOp (p₁ u1.1) (p₂ u1.2)) (opCompDtgt Rbar R J_rev_R idx1 idx2)
      (O_0bar.phiOp (p₁ u1.1) (p₂ u1.2)) (k_cell u1.1 u2.2)
      (f1ContactSymplect (O_0bar.phiY (p₁ u1.1) (p₂ u1.2)) (O_0bar.cY (p₁ u1.1) (p₂ u1.2)))
      (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2))
      (hO_0bar.1.2.1 (p₁ u1.1) (p₂ u1.2)).1 (hO_0bar.1.2.1 (p₁ u1.1) (p₂ u1.2)).2.1
      (fun q hq => by
        have hO : f1PhaseToContact q ∈ O_0bar.OY (p₁ u1.1) (p₂ u1.2) := (hO_0bar.2.2.2.2.2.1 (p₁ u1.1) (p₂ u1.2)).1 hq
        have hp0 : q.2 0 ≠ 0 := (hO_0bar.2.2.2.2.1 (p₁ u1.1)).1 ((hO_0bar.1.2.1 (p₁ u1.1) (p₂ u1.2)).2.2 hq)
        have hPc := h4el_cont_phaseToContact.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hp0)
        have hPhiC := ((hA0bar.2.2.2.1 (p₁ u1.1) (p₂ u1.2)).continuousOn.continuousAt ((hA0bar.2.1 (p₁ u1.1) (p₂ u1.2)).1.mem_nhds hO)).comp hPc
        have hCc := (((h4el_calObj hO_0bar).1.2.1.1.1 (p₁ u1.1) (p₂ u1.2)).continuousOn.continuousAt ((hA0bar.2.1 (p₁ u1.1) (p₂ u1.2)).1.mem_nhds hO)).comp hPc
        have hCne := h4el_cY_ne_zero (h4el_calObj hO_0bar) hO
        exact (h4el_cont_contactToPhase.continuousAt.comp (hPhiC.prodMk ((hCc.inv₀ hCne).mul ((continuous_apply 0).comp continuous_snd).continuousAt))).continuousWithinAt)
      (fun q _ c hc => by
        simp only [f1ContactSymplect, h4el_phaseToContact_smul _ hc, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm _ c, mul_assoc, h4el_contactToPhase_smul])
      (fun q hq => (hPhaseR_eq idx1 idx2 q hq).2.2.1)
      (hO_0bar.2.1 (p₁ u1.1) (p₂ u1.2))
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hM =>
        hk_cell u1.1 u2.2 Vs Vt hVso hVsc (hVs.trans (hO_0bar.1.2.1 (p₁ u1.1) (p₂ u1.2)).2.2) hVto hVtc (fun q hq => (hPhaseR_eq idx1 idx2 q (hVt hq)).2.1) hM)
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hM
    have hM' : Set.MapsTo (fun q => f1ContactSymplect (O_0bar.phiY (p₁ u1.1) (p₂ u1.2)) (O_0bar.cY (p₁ u1.1) (p₂ u1.2))
        (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q)) Vt Vs :=
      fun q hq => by
        have hEq := (hPhaseR_eq idx1 idx2 q (hVt hq)).2.2.2
        change opCompPhaseMap Rbar J_rev_R idx1 idx2 q = f1ContactSymplect (O_0bar.phiY (p₁ u1.1) (p₂ u1.2)) (O_0bar.cY (p₁ u1.1) (p₂ u1.2))
          (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q) at hEq
        dsimp only; rw [← hEq]; exact hM hq
    have hSub : Rbar.UOp idx1 ⊆ O_0bar.UOp (p₂ u1.2) := fun q hq => by
      have hq' : g5ConjPhasePt q ∈ QR.object.UOp idx1 := hq
      rw [QR.phase idx1] at hq'
      exact hq'.1
    have hC := hComp Vs Vt hVso hVsc (hVs.trans hSub) hVto hVtc hVt hM'
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1,
      fun m P hP => ⟨(hC.2.2.2.2.1 m P hP).1, fun q hq => by
        have hEq := (hPhaseR_eq idx1 idx2 q (hVt hq)).2.2.2
        change opCompPhaseMap Rbar J_rev_R idx1 idx2 q = f1ContactSymplect (O_0bar.phiY (p₁ u1.1) (p₂ u1.2)) (O_0bar.cY (p₁ u1.1) (p₂ u1.2))
          (opCompPhaseMap O_0bar J_rev_0 (p₁ u1.1) (p₂ u2.2) q) at hEq
        exact ((hC.2.2.2.2.1 m P hP).2 q hq).trans (by dsimp only; rw [← hEq])⟩,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩
  have hRUOp_Dsq : ∀ idx, R.UOp idx ⊆ opRealDsqV2 R J_aff_R chartSwap idx := fun idx =>
    interior_maximal (fun q hq => by
      have hyW : f1PhaseToContact q ∈ W idx := (QR.phase idx ▸ hq).2
      have hp0 : q.2 0 ≠ 0 := (hR.2.2.2.2.1 idx).1 hq
      obtain ⟨hzW, hAffS, _, hUnit1⟩ := hW_sym idx (f1PhaseToContact q) hyW
      let z := atlasCoord O_0bar.phiY (J_aff_0.f (p₂ (e idx).1.2, f1PhaseToContact q)) (p₂ (e (chartSwap idx)).1.2)
      -- Forward/backward swap images via `hJR_f_swap` on `(idx, y)` and `(chartSwap idx, conjVec z)`!
      have hSw1 := hJR_f_swap idx (f1PhaseToContact q) hyW
      have hSw2 := hJR_f_swap (chartSwap idx) (conjVec z) hzW
      have hZ2_eq : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ (e (chartSwap idx)).1.2, conjVec z)) (p₂ (e idx).1.2) = conjVec (f1PhaseToContact q) := hAffS.2
      have hRev2 : AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, z)) (idx, f1PhaseToContact q) := by
        have h : AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, conjVec (conjVec z)))
            (chartSwap (chartSwap idx), conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ (e (chartSwap idx)).1.2, conjVec z)) (p₂ (e (chartSwap (chartSwap idx))).1.2))) := hSw2.2.1
        rw [hSwap_invol, hZ2_eq, h4el_conjVec_invol, h4el_conjVec_invol] at h
        exact h
      have hIn_b : AtlasInChart Rbar.OY (J_rev_R.fInv (idx, f1PhaseToContact q)) (chartSwap idx) ∧
          atlasCoord Rbar.phiY (J_rev_R.fInv (idx, f1PhaseToContact q)) (chartSwap idx) = z := by
        have hz_RbarU : z ∈ Rbar.UY (chartSwap idx) := by
          show conjVec z ∈ QR.object.UY (chartSwap idx); rw [QR.chart]; exact hzW
        obtain ⟨r0, hr0S, hr0V, hr0I⟩ := hJR.2.1.2.2.2.2.2.2.2.1 (chartSwap idx, z) (idx, f1PhaseToContact q)
          ⟨(chartSwap idx, z),
            h4el_atlasSame_refl hARbar hz_RbarU,
            show conjVec z ∈ J_aff_R.Vsrc (chartSwap idx) from hJR_src_all (chartSwap idx) (conjVec z) hzW, hRev2⟩
        exact h4el_atlasSame_trans hARbar (hJR.2.1.2.2.2.2.2.2.1.1 (idx, f1PhaseToContact q) r0 (hJR_tgt_all idx _ hyW) hr0V hr0S) hr0I
      have hU_eq : J_rev_R.unit (chartSwap idx) idx z = J_rev_0.unit (p₂ (e (chartSwap idx)).1.2) (p₂ (e idx).1.2) z := by
        have h : star (J_aff_R.unit (chartSwap idx) (chartSwap (chartSwap idx)) (conjVec z)) =
            star (J_aff_0.unit (p₂ (e (chartSwap idx)).1.2) (p₂ (e (chartSwap (chartSwap idx))).1.2) (conjVec z)) := congrArg star hSw2.2.2
        rw [hSwap_invol] at h; exact h
      have hU_ne : J_rev_R.unit (chartSwap idx) idx z ≠ 0 := by rw [hU_eq]; exact left_ne_zero_of_mul_eq_one hUnit1
      have hqbar_UOp : opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q ∈ Rbar.UOp (chartSwap idx) := by
        have hEq : opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q = f1ContactToPhase z (J_rev_R.unit (chartSwap idx) idx z * q.2 0) := by
          simp only [opCompPhaseMap, hIn_b.2]
        rw [hEq]; change g5ConjPhasePt _ ∈ R.UOp (chartSwap idx)
        have hEqC : g5ConjPhasePt (f1ContactToPhase z (J_rev_R.unit (chartSwap idx) idx z * q.2 0)) =
            ((f1ContactToPhase (conjVec z) 1).1, star (J_rev_R.unit (chartSwap idx) idx z * q.2 0) • (f1ContactToPhase (conjVec z) 1).2) := by
          rw [h4el_contactToPhase_smul, mul_one]; refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;> simp [g5ConjPhasePt, f1ContactToPhase, conjVec])
        rw [hEqC, QR.phase]
        refine ⟨(hO_0.1.1 (p₂ (e (chartSwap idx)).1.2)).2 _ (hW_prop (chartSwap idx) _ hzW).2.2.2.1 _ (star_ne_zero.mpr (mul_ne_zero hU_ne hp0)), ?_⟩
        rw [h4el_phaseToContact_smul _ (star_ne_zero.mpr (mul_ne_zero hU_ne hp0)), h4el_phaseToContact_contactToPhase _ one_ne_zero]
        exact hzW
      have hDt1 : q ∈ opCompDtgt Rbar R J_rev_R (chartSwap idx) idx := ⟨hq, hJR_tgt_all idx _ hyW, hIn_b.1, hqbar_UOp⟩
      let q' := g5ConjPhasePt (opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q)
      have hq'_pc : f1PhaseToContact q' = conjVec z := by
        have hEq : opCompPhaseMap Rbar J_rev_R (chartSwap idx) idx q = f1ContactToPhase z (J_rev_R.unit (chartSwap idx) idx z * q.2 0) := by
          simp only [opCompPhaseMap, hIn_b.2]
        rw [show q' = g5ConjPhasePt _ from rfl, hEq, h4el_phaseToContact_conj, h4el_phaseToContact_contactToPhase _ (mul_ne_zero hU_ne hp0)]
      have hIn_b2 : AtlasInChart Rbar.OY (J_rev_R.fInv (chartSwap idx, conjVec z)) idx ∧
          atlasCoord Rbar.phiY (J_rev_R.fInv (chartSwap idx, conjVec z)) idx = conjVec (f1PhaseToContact q) := by
        have hy_RbarU : conjVec (f1PhaseToContact q) ∈ Rbar.UY idx := by
          show conjVec (conjVec (f1PhaseToContact q)) ∈ QR.object.UY idx; rw [h4el_conjVec_invol, QR.chart]; exact hyW
        obtain ⟨r0, hr0S, hr0V, hr0I⟩ := hJR.2.1.2.2.2.2.2.2.2.1 (idx, conjVec (f1PhaseToContact q)) (chartSwap idx, conjVec z)
          ⟨(idx, conjVec (f1PhaseToContact q)),
            h4el_atlasSame_refl hARbar hy_RbarU,
            by simpa [J_rev_R, conjCalibratedAffineHom, conjAtlasSets, h4el_conjVec_invol] using hJR_src_all idx _ hyW, hSw1.2.1⟩
        exact h4el_atlasSame_trans hARbar (hJR.2.1.2.2.2.2.2.2.1.1 (chartSwap idx, conjVec z) r0 (hJR_tgt_all (chartSwap idx) _ hzW) hr0V hr0S) hr0I
      have hU2_eq : J_rev_R.unit idx (chartSwap idx) (conjVec (f1PhaseToContact q)) = star (J_aff_0.unit (p₂ (e idx).1.2) (p₂ (e (chartSwap idx)).1.2) (f1PhaseToContact q)) := by
        change star (J_aff_R.unit idx (chartSwap idx) (conjVec (conjVec (f1PhaseToContact q)))) = _
        rw [h4el_conjVec_invol]; exact congrArg star hSw1.2.2
      have hSqEq : opCompPhaseMap Rbar J_rev_R idx (chartSwap idx) q' = g5ConjPhasePt q := by
        have hq'2 : q'.2 0 = star (J_rev_R.unit (chartSwap idx) idx z * q.2 0) := by
          simp [q', opCompPhaseMap, hIn_b.2, g5ConjPhasePt, f1ContactToPhase, conjVec]
        simp only [opCompPhaseMap, hq'_pc, hIn_b2.2, hq'2, hU2_eq, hU_eq, star_mul']
        have hProd : star (J_aff_0.unit (p₂ (e idx).1.2) (p₂ (e (chartSwap idx)).1.2) (f1PhaseToContact q)) *
            star (J_rev_0.unit (p₂ (e (chartSwap idx)).1.2) (p₂ (e idx).1.2) z) = 1 := by
          rw [← star_mul', mul_comm, hUnit1, star_one]
        rw [← mul_assoc, hProd, one_mul]
        have hEqC : f1ContactToPhase (conjVec (f1PhaseToContact q)) (star (q.2 0)) = g5ConjPhasePt (f1ContactToPhase (f1PhaseToContact q) (q.2 0)) := by
          refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;> simp [g5ConjPhasePt, f1ContactToPhase, conjVec])
        rw [hEqC, h4el_contactToPhase_phaseToContact hp0]
      have hq_conj_UOp : g5ConjPhasePt q ∈ Rbar.UOp idx := by
        change g5ConjPhasePt (g5ConjPhasePt q) ∈ R.UOp idx
        have hCI : g5ConjPhasePt (g5ConjPhasePt q) = q :=
          Prod.ext (funext fun k => by simp [g5ConjPhasePt, conjVec]) (funext fun k => by simp [g5ConjPhasePt, conjVec])
        rwa [hCI]
      refine ⟨hDt1, ⟨hqbar_UOp, hq'_pc.symm ▸ hJR_tgt_all (chartSwap idx) _ hzW, hq'_pc.symm ▸ hIn_b2.1, hSqEq.symm ▸ hq_conj_UOp⟩, hSqEq⟩) (hR.1.1 idx).1
  exact ⟨hQuant_R, hRUOp_Dsq⟩

/-- Steps 3–7 master builder: starting from `(O_0, J_aff_0)` on `Fin d`, construct the symmetric
finite refinement `(N, QR, refR, chartSwap, J_aff_R, k_R)` together with `hQuant_R`, `hRUOp_Dsq`,
and the chart-swap map/unit agreement needed for `hPairCov`. -/
private lemma h4el_step3_to_7_sym_lift
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hQCell : T_h_4c2c_quantize_prescribed_moving_cells_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {d : ℕ} {O_0 : IndependentOperatorTuple (Fin d)}
    {J_aff_0 : CalibratedAffineHom (Fin d) (Fin d)}
    (hO_0 : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0)
    (hJ0 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_0) J_aff_0)
    (hSky_Jrev0_src : ∀ a b z k, AtlasInChart (conjOpTuple O_0).OY ((conjOpTuple O_0).Q 0 a b z) k →
      atlasCoord (conjOpTuple O_0).phiY ((conjOpTuple O_0).Q 0 a b z) k ∈ (conjCalibratedAffineHom J_aff_0).Vsrc k)
    (hSky_Jrev0_tgt : ∀ a b z k, AtlasInChart O_0.OY (O_0.Q 0 a b z) k →
      atlasCoord O_0.phiY (O_0.Q 0 a b z) k ∈ (conjCalibratedAffineHom J_aff_0).Vtgt k) :
    ∃ (N : ℕ) (refR : Fin N → Fin d) (W : Fin N → Set P9Pt)
      (QR : H4C2cChosenRefinement (Λ : ℂ) O_0 refR W)
      (chartSwap : Fin N → Fin N)
      (J_aff_R : CalibratedAffineHom (Fin N) (Fin N))
      (k_R : Fin N → Fin N → F1ZSym → F1ZSym),
      let R := QR.object; let Rbar := conjOpTuple R; let J_rev_R := conjCalibratedAffineHom J_aff_R
      (∀ idx, W idx ⊆ O_0.UY (refR idx)) ∧
      (∀ idx, chartSwap (chartSwap idx) = idx) ∧
      J_aff_R.base = J_aff_0.base ∧
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
      h4c2cIsQuantizedOperatorArrow Rbar R 1 (fun _ => 1) id id J_rev_R 1 k_R ∧
      (∀ idx, R.UOp idx ⊆ opRealDsqV2 R J_aff_R chartSwap idx) ∧
      (∀ idx y, y ∈ W idx → y ∈ J_aff_R.Vsrc idx ∧ y ∈ J_rev_R.Vtgt idx ∧
        ∃ z : P9Pt, conjVec z ∈ W (chartSwap idx) ∧
          AtlasSame Rbar.OY Rbar.phiY (J_aff_R.f (idx, y)) (chartSwap idx, z) ∧
          AtlasSame R.OY R.phiY (J_rev_R.f (chartSwap idx, z)) (idx, y) ∧
          J_rev_R.unit (chartSwap idx) idx z ≠ 0) := by
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  let O_0bar := conjOpTuple O_0; let J_rev_0 := conjCalibratedAffineHom J_aff_0
  have hO_0bar : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0bar := hStarLam ▸ hConjAtlas.1 hO_0
  have hA0 := (h4el_calObj hO_0).1.1; have hA0bar := (h4el_calObj hO_0bar).1.1
  have hJ0_base0 : J_rev_0.base 0 = 0 := hJ0.2.1.2.1
  have hCov_O0 : h4c2c_chartsCoverSky O_0 0 id O_0.UY := fun a b z => by
    obtain ⟨k, h1, h2, hIn⟩ := (h4el_modAt0 hO_0).2.2.2.1 a b z
    exact ⟨k, h1, h2, hIn, h4el_atlasCoord_mem_U hA0 hIn⟩
  have hCov_O0bar : h4c2c_chartsCoverSky O_0bar 0 id O_0bar.UY := fun a b z => by
    obtain ⟨k, h1, h2, hIn⟩ := (h4el_modAt0 hO_0bar).2.2.2.1 a b z
    exact ⟨k, h1, h2, hIn, h4el_atlasCoord_mem_U hA0bar hIn⟩
  obtain ⟨m, n, p₁, p₂, c₁, c₂, r₁, r₂, k_cell, hU1_prop, hU2_prop, hU1_cov, hU2_cov, _, hk_cell⟩ :=
    hQCell (Λ : ℂ) (Fin d) (Fin d) (Fin d) (Fin d) O_0bar O_0 1 (fun _ => 1) id id J_rev_0 1 hO_0bar hO_0
      (h4el_comp_to_physArrow hJ0.2.1) (h4el_locData0 hO_0bar) (h4el_locData0 hO_0) (hJ0_base0.symm ▸ h4el_locData0 hO_0)
      hSky_Jrev0_src (hJ0_base0.symm ▸ hSky_Jrev0_tgt) id O_0bar.UY hA0bar.1 hCov_O0bar id O_0.UY hA0.1 (fun _ => Set.Subset.rfl) hCov_O0 (hJ0_base0.symm ▸ hCov_O0)
  let U₁ : Fin m → Set P9Pt := fun a => Metric.ball (c₁ a) (r₁ a)
  let U₂ : Fin n → Set P9Pt := fun b => Metric.ball (c₂ b) (r₂ b)
  obtain ⟨_, Wid0, hWid0_n, _, hWid0_map, hWid0_us⟩ := h4el_realInv_sq_germEq h57 hAffComp (h4el_calObj hO_0) hJ0
  let B : Fin m × Fin n → Set P9Pt := fun u =>
    {y ∈ U₂ u.2 | y ∈ O_0.OY (p₂ u.2) (p₁ u.1) ∧ O_0.phiY (p₂ u.2) (p₁ u.1) y ∈ conjVec ⁻¹' U₁ u.1 ∧
      f1ContactToPhase y 1 ∈ O_0.UOp (p₂ u.2) ∧
      f1ContactToPhase (O_0.phiY (p₂ u.2) (p₁ u.1) y) 1 ∈ O_0.OOp (p₁ u.1) (p₂ u.2) ∧
      AtlasIn O_0.OY O_0.phiY Wid0 (p₂ u.2, y)}
  have hB_o : ∀ u, IsOpen (B u) := fun ⟨a, b⟩ => isOpen_iff_mem_nhds.mpr fun y ⟨hyU2, hyO, hyU1, hyUOp, hyOOp, ⟨⟨j0, w0⟩, hSj0, hw0⟩⟩ => by
    have hPhiC : ContinuousAt (O_0.phiY (p₂ b) (p₁ a)) y := (hA0.2.2.2.1 (p₂ b) (p₁ a)).continuousOn.continuousAt ((hA0.2.1 (p₂ b) (p₁ a)).1.mem_nhds hyO)
    have hPhiJ : ContinuousAt (O_0.phiY (p₂ b) j0) y := (hA0.2.2.2.1 (p₂ b) j0).continuousOn.continuousAt ((hA0.2.1 (p₂ b) j0).1.mem_nhds hSj0.1)
    have hC2P : Continuous (fun z : P9Pt => f1ContactToPhase z 1) := h4el_cont_contactToPhase.comp (continuous_id.prodMk continuous_const)
    filter_upwards [Metric.isOpen_ball.mem_nhds hyU2, (hA0.2.1 (p₂ b) (p₁ a)).1.mem_nhds hyO,
      hPhiC.eventually ((Metric.isOpen_ball.preimage h4el_cont_conjVec).mem_nhds hyU1),
      (hC2P.continuousAt).eventually ((hO_0.1.1 (p₂ b)).1.mem_nhds hyUOp),
      (hC2P.continuousAt.comp hPhiC).eventually ((hO_0.1.2.1 (p₁ a) (p₂ b)).1.mem_nhds hyOOp),
      (hA0.2.1 (p₂ b) j0).1.mem_nhds hSj0.1,
      hPhiJ.eventually ((hWid0_n.1 j0).1.mem_nhds (hSj0.2.symm ▸ hw0))] with z h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, ⟨(j0, O_0.phiY (p₂ b) j0 z), ⟨h6, rfl⟩, h7⟩⟩
  let e : Fin ((m * n) * (m * n)) ≃ (Fin m × Fin n) × (Fin m × Fin n) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm)
  let refR : Fin ((m * n) * (m * n)) → Fin d := fun idx => p₂ (e idx).1.2
  let chartSwap : Fin ((m * n) * (m * n)) → Fin ((m * n) * (m * n)) := fun idx => e.symm ((e idx).2, (e idx).1)
  have hSwap_invol : ∀ idx, chartSwap (chartSwap idx) = idx := fun idx => by simp [chartSwap]
  let W : Fin ((m * n) * (m * n)) → Set P9Pt := fun idx =>
    let u := (e idx).1; let v := (e idx).2
    {y ∈ B u | y ∈ J_aff_0.Vsrc (p₂ u.2) ∧ y ∈ J_rev_0.Vtgt (p₂ u.2) ∧
      AtlasInChart O_0bar.OY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) ∧
      atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) ∈ conjVec ⁻¹' B v ∩ J_rev_0.Vsrc (p₂ v.2) ∩ J_aff_0.Vtgt (p₂ v.2)}
  have hW_o : ∀ idx, IsOpen (W idx) := fun idx => isOpen_iff_mem_nhds.mpr fun y ⟨hyB, hyS, hyT, hInJ, hCoord⟩ => by
    let u := (e idx).1; let v := (e idx).2
    obtain ⟨j0, hIn_j0, hDiff_j0⟩ := hJ0.1.2.2.2.2.2.1.2 (p₂ u.2, y) hyS
    have hIn0 : AtlasInChart O_0bar.OY (J_aff_0.f (p₂ u.2, y)) j0 := hIn_j0.self_of_nhds
    have hOj : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) j0 ∈ O_0bar.OY j0 (p₂ v.2) :=
      (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hIn0)) (h4el_atlasSame_chart hInJ)).1
    have hEqAt : O_0bar.phiY j0 (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) j0) = atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) :=
      (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hIn0)) (h4el_atlasSame_chart hInJ)).2
    have hContPhi : ContinuousAt (fun z => O_0bar.phiY j0 (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, z)) j0)) y :=
      ContinuousAt.comp (g := O_0bar.phiY j0 (p₂ v.2)) (f := fun z => atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, z)) j0)
        ((hA0bar.2.2.2.1 j0 (p₂ v.2)).continuousOn.continuousAt ((hA0bar.2.1 j0 (p₂ v.2)).1.mem_nhds hOj)) hDiff_j0.continuousAt
    have hTgt_o : IsOpen (conjVec ⁻¹' B v ∩ J_rev_0.Vsrc (p₂ v.2) ∩ J_aff_0.Vtgt (p₂ v.2)) :=
      (((hB_o v).preimage h4el_cont_conjVec).inter (hJ0.2.1.2.2.2.1.1 (p₂ v.2)).1).inter (hJ0.1.2.2.2.2.1.1 (p₂ v.2)).1
    filter_upwards [(hB_o u).mem_nhds hyB, (hJ0.1.2.2.2.1.1 (p₂ u.2)).1.mem_nhds hyS, (hJ0.2.1.2.2.2.2.1.1 (p₂ u.2)).1.mem_nhds hyT,
      hIn_j0, hDiff_j0.continuousAt.eventually ((hA0bar.2.1 j0 (p₂ v.2)).1.mem_nhds hOj),
      hContPhi.eventually (hTgt_o.mem_nhds (by change O_0bar.phiY j0 (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) j0) ∈ _; rwa [hEqAt]))] with z h1 h2 h3 h4 h5 h6
    have hSz := h4el_atlasSame_trans hA0bar (h4el_atlasSame_chart h4) (h4el_atlasSame_chart h5)
    exact ⟨h1, h2, h3, hSz.1, by rwa [show atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, z)) (p₂ v.2) = O_0bar.phiY j0 (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, z)) j0) from hSz.2]⟩
  have hW_sub : ∀ idx, W idx ⊆ O_0.UY (refR idx) := fun idx _ h => (hU2_prop (e idx).1.2).2 (Metric.ball_subset_closedBall h.1.1)
  have hB_cov : h4c2c_chartsCoverSky O_0 0 (fun u : Fin m × Fin n => p₂ u.2) B := fun ab1 ab2 z => by
    obtain ⟨b, h1, h2, hIn2, hU2⟩ := hU2_cov ab1 ab2 z
    let σ := O_0.modPatch (p₂ b); let q := p1p1Coord (ab1, ab2) σ z
    obtain ⟨a, ha1, ha2, hIn1bar, hU1bar⟩ := hU1_cov σ.2 σ.1 (conjAngular q)
    let τ := O_0bar.modPatch (p₁ a)
    have hSkyB0 : IsSkyAt O_0bar.OY O_0bar.phiY O_0bar.alphaY O_0bar.cY O_0bar.Q 0 := (h4el_calObj hO_0bar).1.2.2.2.self_of_nhds
    have hSameBar : AtlasSame O_0bar.OY O_0bar.phiY (O_0bar.Q 0 σ.2 σ.1 (conjAngular q)) (O_0bar.Q 0 τ.1 τ.2 (p1p1Coord (σ.2, σ.1) τ (conjAngular q))) :=
      hSkyB0.1 _ _ _ _ _ _
        ⟨if h : σ.2 = τ.1 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, ha1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
         if h : σ.1 = τ.2 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, ha2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩
    have hS1bar := h4el_atlasSame_trans hA0bar hSameBar (h4el_atlasSame_chart hIn1bar)
    have hIn1 : AtlasInChart O_0.OY (O_0.Q 0 σ.1 σ.2 q) (p₁ a) := by
      simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, AtlasInChart, conjAtlasPt, h4el_conjVec_invol, conjAngular] using hS1bar.1
    have hCoord1 : atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₁ a) ∈ conjVec ⁻¹' U₁ a := by
      change conjVec (atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₁ a)) ∈ U₁ a
      have hEq : conjVec (atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₁ a)) = atlasCoord O_0bar.phiY (O_0bar.Q 0 σ.2 σ.1 (conjAngular q)) (p₁ a) := by
        simp [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, h4el_conjVec_invol, conjAngular]
      have hEq2 : atlasCoord O_0bar.phiY (O_0bar.Q 0 σ.2 σ.1 (conjAngular q)) (p₁ a) =
          atlasCoord O_0bar.phiY (O_0bar.Q 0 τ.1 τ.2 (p1p1Coord (σ.2, σ.1) τ (conjAngular q))) (p₁ a) := hS1bar.2
      rw [hEq, hEq2]; exact hU1bar
    have hS21 := h4el_atlasSame_trans hA0 (h4el_atlasSame_symm hA0 (h4el_atlasSame_chart hIn2)) (h4el_atlasSame_chart hIn1)
    have hOOp : f1ContactToPhase (atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₁ a)) 1 ∈ O_0.OOp (p₁ a) (p₂ b) :=
      (hO_0.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO_0.2.2.2.2.2.2.2.2.1.choose_spec.1) σ.1 σ.2 q 1 one_ne_zero).2.1 (p₁ a) (p₂ b) hIn1 hIn2
    have hUOp : f1ContactToPhase (atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₂ b)) 1 ∈ O_0.UOp (p₂ b) :=
      (hO_0.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO_0.2.2.2.2.2.2.2.2.1.choose_spec.1) σ.1 σ.2 q 1 one_ne_zero).1 (p₂ b) hIn2
    obtain ⟨w_id, hSw, hw_id⟩ := hWid0_n.2 _ ⟨σ.1, σ.2, q, rfl⟩
    have hEq21 : O_0.phiY (p₂ b) (p₁ a) (atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₂ b)) = atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₁ a) := hS21.2
    refine ⟨(a, b), h1, h2, hIn2, hU2, hS21.1, by rw [hEq21]; exact hCoord1, hUOp, by rw [hEq21]; exact hOOp,
      ⟨w_id, h4el_atlasSame_trans hA0 (h4el_atlasSame_symm hA0 (h4el_atlasSame_chart hIn2)) hSw, hw_id⟩⟩
  have hW_cov : h4c2c_chartsCoverSky O_0 0 refR W := fun ab1 ab2 z => by
    obtain ⟨u, h1, h2, hIn_u, hBu⟩ := hB_cov ab1 ab2 z
    let σ := O_0.modPatch (p₂ u.2); let q := p1p1Coord (ab1, ab2) σ z
    let y := atlasCoord O_0.phiY (O_0.Q 0 σ.1 σ.2 q) (p₂ u.2)
    have hyS : y ∈ J_aff_0.Vsrc (p₂ u.2) := by
      have hInB : AtlasInChart O_0bar.OY (O_0bar.Q 0 σ.2 σ.1 (conjAngular q)) (p₂ u.2) := by
        simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, AtlasInChart, conjAtlasPt, h4el_conjVec_invol, conjAngular] using hIn_u
      have h := hSky_Jrev0_src σ.2 σ.1 (conjAngular q) (p₂ u.2) hInB
      simpa [y, J_rev_0, conjCalibratedAffineHom, conjAtlasSets, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, atlasCoord, conjAtlasPt, h4el_conjVec_invol, conjAngular] using h
    have hyT : y ∈ J_rev_0.Vtgt (p₂ u.2) := hSky_Jrev0_tgt σ.1 σ.2 q (p₂ u.2) hIn_u
    obtain ⟨r1, r2, hSkyJ⟩ := hJ0.1.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := (hSkyJ σ.1 σ.2 q).1
    set a' := (r1 σ.1 q.1).1; set b' := (r2 σ.2 q.2).1; set z' := ((r1 σ.1 q.1).2, (r2 σ.2 q.2).2)
    have hB0 : J_aff_0.base 0 = 0 := hJ0.1.2.1; rw [hB0] at hp0I
    have hSameImg : AtlasSame O_0bar.OY O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (O_0bar.Q 0 a' b' z') :=
      h4el_atlasSame_trans hA0bar (hJ0.1.2.2.2.2.2.1.1 (p₂ u.2, y) p0 hyS hp0V
        (h4el_atlasSame_trans hA0 (h4el_atlasSame_symm hA0 (h4el_atlasSame_chart hIn_u)) hp0S)) hp0I
    obtain ⟨v, hv1, hv2, hIn_v, hBv⟩ := hB_cov b' a' (conjAngular z')
    let τ := O_0.modPatch (p₂ v.2); let q' := p1p1Coord (b', a') τ (conjAngular z')
    have hSky0 : IsSkyAt O_0.OY O_0.phiY O_0.alphaY O_0.cY O_0.Q 0 := (h4el_calObj hO_0).1.2.2.2.self_of_nhds
    have hSameQ' : AtlasSame O_0.OY O_0.phiY (O_0.Q 0 b' a' (conjAngular z')) (O_0.Q 0 τ.1 τ.2 q') :=
      hSky0.1 _ _ _ _ _ _
        ⟨if h : b' = τ.1 then Or.inl ⟨h, by simp [q', p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, hv1 h, by simp [q', p1p1Coord, p1FactorCoord, h]⟩,
         if h : a' = τ.2 then Or.inl ⟨h, by simp [q', p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, hv2 h, by simp [q', p1p1Coord, p1FactorCoord, h]⟩⟩
    have hSv_orig := h4el_atlasSame_trans hA0 hSameQ' (h4el_atlasSame_chart hIn_v)
    have hSv_bar : AtlasSame O_0bar.OY O_0bar.phiY (O_0bar.Q 0 a' b' z') (p₂ v.2, conjVec (atlasCoord O_0.phiY (O_0.Q 0 τ.1 τ.2 q') (p₂ v.2))) :=
      ⟨by simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAtlasPt, h4el_conjVec_invol, conjAngular] using hSv_orig.1,
       by simpa [O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAtlasPt, h4el_conjVec_invol, conjAngular] using congrArg conjVec hSv_orig.2⟩
    have hSF := h4el_atlasSame_trans hA0bar hSameImg hSv_bar
    have hz_inB : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) ∈ conjVec ⁻¹' B v := by
      change conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2)) ∈ B v
      have hEq : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) = conjVec (atlasCoord O_0.phiY (O_0.Q 0 τ.1 τ.2 q') (p₂ v.2)) := hSF.2
      rw [hEq, h4el_conjVec_invol]; exact hBv
    have hz_src : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) ∈ J_rev_0.Vsrc (p₂ v.2) := by
      have hEq : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) = atlasCoord O_0bar.phiY (O_0bar.Q 0 a' b' z') (p₂ v.2) :=
        hSF.2.trans hSv_bar.2.symm
      rw [hEq]; exact hSky_Jrev0_src a' b' z' (p₂ v.2) hSv_bar.1
    have hz_tgt : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) ∈ J_aff_0.Vtgt (p₂ v.2) := by
      have hEq : conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2)) = atlasCoord O_0.phiY (O_0.Q 0 τ.1 τ.2 q') (p₂ v.2) := by
        rw [show atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2) = conjVec (atlasCoord O_0.phiY (O_0.Q 0 τ.1 τ.2 q') (p₂ v.2)) from hSF.2, h4el_conjVec_invol]
      have hT := hSky_Jrev0_tgt τ.1 τ.2 q' (p₂ v.2) hIn_v
      change conjVec (atlasCoord O_0.phiY (O_0.Q 0 τ.1 τ.2 q') (p₂ v.2)) ∈ J_aff_0.Vtgt (p₂ v.2) at hT
      rwa [← hEq, h4el_conjVec_invol] at hT
    refine ⟨e.symm (u, v), by simpa [refR] using h1, by simpa [refR] using h2, by simpa [refR] using hIn_u, ?_⟩
    dsimp only [W, refR]; rw [Equiv.apply_symm_apply]
    exact ⟨hBu, hyS, hyT, hSF.1, ⟨hz_inB, hz_src⟩, hz_tgt⟩
  obtain ⟨QR, _, _, _, _, _, _, _, _, _⟩ := hRestr (Λ : ℂ) (Fin d) ((m * n) * (m * n)) O_0 refR W hO_0 hW_o hW_sub hW_cov
  have hW_sym : ∀ (idx : Fin ((m * n) * (m * n))) (y : P9Pt), y ∈ W idx →
      let z := atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))
      conjVec z ∈ W (chartSwap idx) ∧
      AtlasSame O_0bar.OY O_0bar.phiY (J_aff_0.f (refR (chartSwap idx), conjVec z)) (refR idx, conjVec y) ∧
      AtlasSame O_0.OY O_0.phiY (J_rev_0.f (refR (chartSwap idx), z)) (refR idx, y) ∧
      J_rev_0.unit (refR (chartSwap idx)) (refR idx) z * J_aff_0.unit (refR idx) (refR (chartSwap idx)) y = 1 := by
    intro idx y ⟨hyB, hyS, hyT, hInJ, ⟨hzB, hzSrc⟩, hzTgt⟩
    let u := (e idx).1; let v := (e idx).2
    let z := atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) (p₂ v.2)
    have hCompM : y ∈ (h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).Vsrc (p₂ u.2) := ⟨hyS, p₂ v.2, hInJ, hzSrc⟩
    have hyU0 : y ∈ O_0.UY (p₂ u.2) := hW_sub idx ⟨hyB, hyS, hyT, hInJ, ⟨hzB, hzSrc⟩, hzTgt⟩
    obtain ⟨p1, hp1S, hp1V, hp1I⟩ := (hWid0_map _ _ hyB.2.2.2.2.2).mpr
      ⟨(p₂ u.2, y), h4el_atlasSame_refl hA0 hyU0, hyU0, h4el_atlasSame_refl hA0 hyU0⟩
    have hComp_f : AtlasSame O_0.OY O_0.phiY ((h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).f (p₂ u.2, y)) (J_rev_0.f (p₂ v.2, z)) := by
      have hEx : ∃ j, AtlasInChart (opToCalibratedAffine O_0bar).O (J_aff_0.f (p₂ u.2, y)) j ∧
          atlasCoord (opToCalibratedAffine O_0bar).phi (J_aff_0.f (p₂ u.2, y)) j ∈ J_rev_0.Vsrc j := hCompM.2
      have hF : (h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).f (p₂ u.2, y) = J_rev_0.f (hEx.choose, atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) :=
        h4el_compAff_f hEx
      rw [hF]
      exact hJ0.2.1.2.2.2.2.2.1.1 _ (p₂ v.2, z) hEx.choose_spec.2 hzSrc
        (h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hEx.choose_spec.1)) (h4el_atlasSame_chart hInJ))
    have hComp_eq : AtlasSame O_0.OY O_0.phiY ((h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).f (p₂ u.2, y)) (p₂ u.2, y) := by
      have hC := hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO_0) (h4el_calObj hO_0bar) (h4el_calObj hO_0) hJ0.1 hJ0.2.1
      exact h4el_atlasSame_trans hA0 (hC.2.2.2.2.2.1.1 (p₂ u.2, y) p1 hCompM hp1V hp1S) hp1I
    have hRevSame : AtlasSame O_0.OY O_0.phiY (J_rev_0.f (p₂ v.2, z)) (p₂ u.2, y) :=
      h4el_atlasSame_trans hA0 (h4el_atlasSame_symm hA0 hComp_f) hComp_eq
    have hAffSame : AtlasSame O_0bar.OY O_0bar.phiY (J_aff_0.f (p₂ v.2, conjVec z)) (p₂ u.2, conjVec y) :=
      ⟨by simpa [J_rev_0, conjCalibratedAffineHom, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4el_conjVec_invol] using hRevSame.1,
       by simpa [J_rev_0, conjCalibratedAffineHom, O_0bar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, h4el_conjVec_invol] using congrArg conjVec hRevSame.2⟩
    have hUnit1 : J_rev_0.unit (p₂ v.2) (p₂ u.2) z * J_aff_0.unit (p₂ u.2) (p₂ v.2) y = 1 := by
      have hUs := hWid0_us (p₂ u.2) (p₂ u.2) (p₂ u.2) y y hCompM hyU0 hyB.2.2.2.2.2 (h4el_atlasSame_refl hA0 hyU0) hComp_eq.1
        (by change y ∈ (opToCalibratedAffine O_0).O (p₂ u.2) (p₂ u.2); rwa [(hA0.2.2.1 (p₂ u.2)).1]) |>.1
      have hC1 : O_0.cY (p₂ u.2) (p₂ u.2) y = 1 := (h4el_calObj hO_0).1.2.1.1.2.1 (p₂ u.2) y hyU0
      have hEx : ∃ j, AtlasInChart (opToCalibratedAffine O_0bar).O (J_aff_0.f (p₂ u.2, y)) j ∧
          atlasCoord (opToCalibratedAffine O_0bar).phi (J_aff_0.f (p₂ u.2, y)) j ∈ J_rev_0.Vsrc j := hCompM.2
      have hCu : (h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).unit (p₂ u.2) (p₂ u.2) y =
          J_rev_0.unit hEx.choose (p₂ u.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) * J_aff_0.unit (p₂ u.2) hEx.choose y :=
        h4el_compAff_unit hEx
      have hEqU : J_rev_0.unit hEx.choose (p₂ u.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) * J_aff_0.unit (p₂ u.2) hEx.choose y =
          J_rev_0.unit (p₂ v.2) (p₂ u.2) z * J_aff_0.unit (p₂ u.2) (p₂ v.2) y := by
        have hS1 := h4el_atlasSame_trans hA0bar (h4el_atlasSame_symm hA0bar (h4el_atlasSame_chart hEx.choose_spec.1)) (h4el_atlasSame_chart hInJ)
        have hIn_comp : AtlasInChart O_0.OY (J_rev_0.f (hEx.choose, atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose)) (p₂ u.2) := by
          have hF : (h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).f (p₂ u.2, y) =
              J_rev_0.f (hEx.choose, atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) :=
            h4el_compAff_f hEx
          rw [← hF]; exact hComp_eq.1
        have hCocR := (hJ0.2.1.2.2.2.2.2.2.2.2.2.2.2.1 hEx.choose (p₂ v.2) (p₂ u.2) (p₂ u.2) _ z hEx.choose_spec.2 hzSrc hS1 hIn_comp hRevSame.1).1
        have hCocA := (hJ0.1.2.2.2.2.2.2.2.2.2.2.2.1 (p₂ u.2) (p₂ u.2) hEx.choose (p₂ v.2) y y hyS hyS
          (h4el_atlasSame_refl hA0 hyU0) hEx.choose_spec.1 hInJ).1
        have hC2 : O_0.cY (p₂ u.2) (p₂ u.2) (atlasCoord O_0.phiY (J_rev_0.f (hEx.choose, atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose)) (p₂ u.2)) = 1 :=
          (h4el_calObj hO_0).1.2.1.1.2.1 (p₂ u.2) _ (h4el_atlasCoord_mem_U hA0 hIn_comp)
        change J_rev_0.unit (p₂ v.2) (p₂ u.2) z * O_0bar.cY hEx.choose (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) =
          O_0.cY (p₂ u.2) (p₂ u.2) (atlasCoord O_0.phiY (J_rev_0.f (hEx.choose, atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose)) (p₂ u.2)) *
            J_rev_0.unit hEx.choose (p₂ u.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) at hCocR
        rw [hC2, one_mul] at hCocR
        change J_aff_0.unit (p₂ u.2) (p₂ v.2) y * O_0.cY (p₂ u.2) (p₂ u.2) y =
          O_0bar.cY hEx.choose (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) * J_aff_0.unit (p₂ u.2) hEx.choose y at hCocA
        rw [hC1, mul_one] at hCocA
        calc J_rev_0.unit hEx.choose (p₂ u.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) * J_aff_0.unit (p₂ u.2) hEx.choose y
            = (J_rev_0.unit (p₂ v.2) (p₂ u.2) z * O_0bar.cY hEx.choose (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose)) * J_aff_0.unit (p₂ u.2) hEx.choose y := by rw [← hCocR]
          _ = J_rev_0.unit (p₂ v.2) (p₂ u.2) z * (O_0bar.cY hEx.choose (p₂ v.2) (atlasCoord O_0bar.phiY (J_aff_0.f (p₂ u.2, y)) hEx.choose) * J_aff_0.unit (p₂ u.2) hEx.choose y) := by ring
          _ = J_rev_0.unit (p₂ v.2) (p₂ u.2) z * J_aff_0.unit (p₂ u.2) (p₂ v.2) y := by rw [← hCocA]
      have hC1' : (opToCalibratedAffine O_0).c (p₂ u.2) (p₂ u.2) y = 1 := hC1
      have hUs1 : (h4CompAffHom (opToCalibratedAffine O_0bar) J_aff_0 J_rev_0).unit (p₂ u.2) (p₂ u.2) y = 1 := by
        change (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0)) J_aff_0 (conjCalibratedAffineHom J_aff_0)).unit (p₂ u.2) (p₂ u.2) y = 1
        simpa [idCalibratedAffineHom, hC1'] using hUs.symm
      rw [← hEqU, ← hCu]; exact hUs1
    refine ⟨?_, by simpa [refR, chartSwap] using hAffSame, by simpa [refR, chartSwap] using hRevSame, by simpa [refR, chartSwap] using hUnit1⟩
    simp only [W, chartSwap, refR, Equiv.apply_symm_apply]
    refine ⟨hzB, hzSrc, by simpa [J_rev_0, conjCalibratedAffineHom, conjAtlasSets, h4el_conjVec_invol] using hzTgt, hAffSame.1, ?_⟩
    have hEqC : atlasCoord O_0bar.phiY (J_aff_0.f (p₂ v.2, conjVec z)) (p₂ u.2) = conjVec y := hAffSame.2
    change atlasCoord O_0bar.phiY (J_aff_0.f (p₂ v.2, conjVec z)) (p₂ u.2) ∈ _
    rw [hEqC]
    exact ⟨⟨by simpa [h4el_conjVec_invol] using hyB, by simpa [J_rev_0, conjCalibratedAffineHom, conjAtlasSets, h4el_conjVec_invol] using hyS⟩,
      by simpa [J_rev_0, conjCalibratedAffineHom, conjAtlasSets, h4el_conjVec_invol] using hyT⟩
  obtain ⟨hJR_base, hJR, hJR_src_all, hJR_tgt_all, hJR_f_agree, hJR_f_swap⟩ :=
    h4el_step5_J_aff_R (chartSwap := chartSwap) hConjAtlas hAffComp h57 QR hO_0 hJ0 hW_sub
      (fun idx y hy => ⟨hy.2.1, hy.2.2.1, by simpa [refR, chartSwap] using hy.2.2.2.1⟩) hW_sym
  obtain ⟨hQuant_R, hRUOp_Dsq⟩ :=
    h4el_step67_quant_and_dsq hConjAtlas hB2a e QR hO_0 hJ0
      (fun a _ h => (hU1_prop a).2.2 (Metric.ball_subset_closedBall h)) hk_cell hW_sub
      (fun idx y hy => ⟨hy.1.1, hy.1.2.1, hy.1.2.2.1, hy.1.2.2.2.1, hy.1.2.2.2.2.1, hy.2.1, hy.2.2.1⟩)
      hW_sym hJR hJR_src_all hJR_tgt_all hJR_f_agree hJR_f_swap
  let J_aff_R := h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O_0))
    (h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom J_aff_0) (conjCalibratedAffineHom QR.toHom)
  let k_R : Fin ((m * n) * (m * n)) → Fin ((m * n) * (m * n)) → F1ZSym → F1ZSym :=
    fun idx1 idx2 P => k_cell (e idx1).1.1 (e idx2).1.2 (O_0bar.phiOp (p₁ (e idx1).1.1) (p₂ (e idx1).1.2) P)
  refine ⟨(m * n) * (m * n), refR, W, QR, chartSwap, J_aff_R, k_R, hW_sub, hSwap_invol, hJR_base, hJR, hQuant_R, hRUOp_Dsq,
    fun idx y hy => ⟨hJR_src_all idx y hy, hJR_tgt_all idx y hy, ?_⟩⟩
  let z := atlasCoord O_0bar.phiY (J_aff_0.f (refR idx, y)) (refR (chartSwap idx))
  obtain ⟨hzW, hAffS, _, hUnit1⟩ := hW_sym idx y hy
  have hSw1 := hJR_f_swap idx y hy
  have hSw2 := hJR_f_swap (chartSwap idx) (conjVec z) hzW
  have hZ2_eq : atlasCoord O_0bar.phiY (J_aff_0.f (refR (chartSwap idx), conjVec z)) (refR idx) = conjVec y := hAffS.2
  have hRev2 : AtlasSame QR.object.OY QR.object.phiY ((conjCalibratedAffineHom J_aff_R).f (chartSwap idx, z)) (idx, y) := by
    have h : AtlasSame QR.object.OY QR.object.phiY ((conjCalibratedAffineHom J_aff_R).f (chartSwap idx, conjVec (conjVec z)))
        (chartSwap (chartSwap idx), conjVec (atlasCoord O_0bar.phiY (J_aff_0.f (refR (chartSwap idx), conjVec z)) (refR (chartSwap (chartSwap idx))))) := hSw2.2.1
    rw [hSwap_invol, hZ2_eq, h4el_conjVec_invol, h4el_conjVec_invol] at h
    exact h
  have hUne : (conjCalibratedAffineHom J_aff_R).unit (chartSwap idx) idx z ≠ 0 := by
    have hUe : (conjCalibratedAffineHom J_aff_R).unit (chartSwap idx) idx z = J_rev_0.unit (refR (chartSwap idx)) (refR idx) z := by
      have h : star (J_aff_R.unit (chartSwap idx) (chartSwap (chartSwap idx)) (conjVec z)) =
          star (J_aff_0.unit (refR (chartSwap idx)) (refR (chartSwap (chartSwap idx))) (conjVec z)) := congrArg star hSw2.2.2
      rw [hSwap_invol] at h; exact h
    rw [hUe]; exact left_ne_zero_of_mul_eq_one hUnit1
  exact ⟨z, hzW, hSw1.1, hRev2, hUne⟩

end SymmetricRefinement

/-! ### 5. Blocks (2b) & (2c): Unconditional Global Existence Lifts & Source-Side Corollaries -/

section GlobalExistenceLift

/-- Block (2b) core: unconditional global existence lift from any `(O, J_aff, C0)` for any real `Λ : ℝ`
(also exporting `(∀ a, (0 : MPt) ∈ C0.X (old a))`). -/
private lemma h4el_block2b_global_lift
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hOvU : T_h_4c2c_independent_actual_overlap_units_v1)
    (hQCell : T_h_4c2c_quantize_prescribed_moving_cells_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℝ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {J_aff : CalibratedAffineHom ι ι} {r0 : MPt → ι → H3ModQ → Prop}
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0)
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O)
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hC0_std : h4RootSliceStandardAtV1 C0)
    (hCov0 : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
      P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) :
    ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
      (chartSwap : Fin n → Fin n)
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
      (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
      (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
      (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
      (comp_R : OpPhysicalComparison (Fin n) (Fin n))
      (γ : Type) (fγ : Fintype γ),
      letI := fγ
      let Rbar := conjOpTuple R
      let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
      let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
      ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep)
        (old : γ → α),
        (∀ a : γ, (0 : MPt) ∈ C0.X (old a)) ∧
        (conjCalibratedAffineHom J_aff_R).base 0 = 0 ∧
        IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
        IsOpFiniteRefinementV2 O R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
        IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
          (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R)
          (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
          (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
            (h4CompAffHom (opToCalibratedAffine O) h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
        h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
        (∀ a : γ, Cbar.index a = C.index a ∧ C0.index (old a) = ref (C.index a) ∧
          Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
          Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
        Cbar.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧
        C.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (∀ (a : γ) (q : H3ModQ), (Cbar.line a).frame.line (0, q) 1 = star ((C.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (a : γ) (s : MPt) (v : OpModSec), Cbar.standard a s v = opModSecConj (C.standard a 0 (opModSecConj v))) ∧
        IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
        comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
        (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
        (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
        (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
          IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) ∧
        (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp
          (fun i v => opModSmul s (jMod i v)) Cbar C) := by
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  let Obar := conjOpTuple O
  have hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) Obar := hStarLam ▸ hConjAtlas.1 hO
  have hA := (h4el_calObj hO).1.1
  -- Step 1: Finite open subchart cover `U0` subordinate to `C0`.
  obtain ⟨d, a0, U0, hXa0, hU0_o, hU0_sub, hU0_cov, hU0_sky_all⟩ := h4el_rooted_atlas_fin_cover hO C0 hCov0
  let ref0 : Fin d → ι := fun k => C0.index (a0 k)
  -- Step 2: Lift `(O, J_aff)` to `(O_0, J_aff_0)`.
  obtain ⟨Q0, J_aff_0, hJ0_base, hJ0, hSky_Jrev0_src, hSky_Jrev0_tgt⟩ :=
    h4el_step12_lift_to_O0 hConjAtlas hRestr hAffComp h57 hO hJ hU0_o hU0_sub hU0_cov
  let O_0 := Q0.object
  have hO_0 : IsIndependentOperatorObjectV2 (Λ : ℂ) O_0 := Q0.independent
  -- Steps 3–7: Symmetric refinement `(N, R, chartSwap, J_aff_R, k_R)` with `hQuant_R`, `hRUOp_Dsq`, `hSwapPt`.
  obtain ⟨N, refR, W, QR, chartSwap, J_aff_R, k_R, hW_sub, hSwap_invol, hJR_base0_eq, hJR, hQuant_R, hRUOp_Dsq, hSwapPt⟩ :=
    h4el_step3_to_7_sym_lift hConjAtlas hQCell hRestr hAffComp hB2a h57 hO_0 hJ0 hSky_Jrev0_src hSky_Jrev0_tgt
  let R := QR.object; let Rbar := conjOpTuple R; let J_rev_R := conjCalibratedAffineHom J_aff_R
  have hR : IsIndependentOperatorObjectV2 (Λ : ℂ) R := QR.independent
  have hRbar : IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar := hStarLam ▸ hConjAtlas.1 hR
  have hAR := (h4el_calObj hR).1.1; have hARbar := (h4el_calObj hRbar).1.1
  have hJR_base : J_aff_R.base = J_aff.base := hJR_base0_eq.trans hJ0_base
  have hJR_base0 : J_rev_R.base 0 = 0 := hJR.2.1.2.1
  obtain ⟨TOp_full_R, hOv_R⟩ := hOvU (Λ : ℂ) _ _ Rbar R 1 (fun _ => 1) id id J_rev_R 1 k_R hRbar hR hQuant_R
  -- Step 8: Restrict `C0` to `R` via `hRefSlice`, rescale flat, conjugate via `hConjAtlas.2.1`, and assemble via `hConjAtlas.2.2.1`.
  let ref : Fin N → ι := ref0 ∘ refR
  have hRef_OR : IsOpFiniteRefinementV2 O R ref := h4el_refinement_trans hO_0 hR Q0.finite QR.finite
  let r0_open : MPt → ι → H3ModQ → Prop := fun x i q => ∃ a_c : α, C0.index a_c = i ∧ x ∈ C0.X a_c ∧ q ∈ C0.V a_c
  let C0_open : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0_open :=
    { C0 with cover := fun _ _ _ ⟨a_c, hi, hx, hq⟩ => ⟨a_c, hi, hx, hq⟩ }
  obtain ⟨γ, fγ, N_atl, old, hN_idx, hN_X0, hN_V, hN_X, hN_std, _, _, _, _, _, _, _⟩ :=
    hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) C0_open 0 R ref
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a) hA hRef_OR (h4el_refinement_near0 hRef_OR)
      (h4el_modAt0 hO) (h4el_modAt0 hR) hR.1.1 fun a q hq => ⟨hq, by
        have hInR := ((h4el_modAt0 hR).2.1 a (q 0, q 1) 1).mp hq |>.2
        have hUR : atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 (q 0, q 1)) a ∈ U0 (refR a) := by
          have hUW : atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 (q 0, q 1)) a ∈ W a := by
            have hU : atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 (q 0, q 1)) a ∈ QR.object.UY a := h4el_atlasCoord_mem_U hAR hInR
            rwa [QR.chart] at hU
          have hU0' : atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 (q 0, q 1)) a ∈ Q0.object.UY (refR a) := hW_sub a hUW
          rwa [Q0.chart] at hU0'
        have hSameO := (hRef_OR.2.2.2.2.1.self_of_nhds (R.modPatch a).1 (R.modPatch a).2 (q 0, q 1)).2 a hInR |>.1
        have hPatch : R.modPatch a = O.modPatch (ref a) := (hRef_OR.1 a).1
        have hS' := h4el_atlasSame_symm hA hSameO
        have hInO : AtlasInChart O.OY (O.Q 0 (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 (q 0, q 1)) (ref a) := by
          simpa [hPatch, AtlasInChart, opToCalibratedAffine] using hS'.1
        have hEqO : atlasCoord O.phiY (O.Q 0 (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 (q 0, q 1)) (ref a) =
            atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 (q 0, q 1)) a := by
          simpa [hPatch, atlasCoord, opToCalibratedAffine] using hS'.2
        have hV := (hU0_sky_all (refR a) (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 (q 0, q 1) hInO (hEqO.symm ▸ hUR)).2.2
        have hQeq : (![(p1p1Coord (O.modPatch (ref a)) (O.modPatch (ref a)) (q 0, q 1)).1,
            (p1p1Coord (O.modPatch (ref a)) (O.modPatch (ref a)) (q 0, q 1)).2] : H3ModQ) = q := by
          funext k; fin_cases k <;> simp [p1p1Coord, p1FactorCoord]
        exact ⟨a0 (refR a), rfl, hXa0 (refR a), hQeq ▸ hV⟩⟩
  let _ := fγ
  have hN_stdAt : h4RootSliceStandardAtV1 N_atl := fun g _ W' hW'o hW'sub => by
    rw [hN_std g 0]; exact hC0_std (old g) (hN_X0 g) W' hW'o (hW'sub.trans (by rw [hN_V g]; exact fun _ h => h.1))
  obtain ⟨W_cf, hW_cf, _, _, _, _, _, _, _, _, _, _, _, _, _, hCFNe, _⟩ := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hConeR_ne : R.coneFrame 0 ≠ 0 := hCFNe 0 (mem_of_mem_nhds hW_cf)
  have hN_nonempty : ∃ g : γ, (0 : MPt) ∈ N_atl.X g := by
    obtain ⟨idx, _, _, hIn⟩ := (h4el_modAt0 hR).2.2.2.1 false false (0, 0)
    have hDom : (p1p1Coord (false, false) (R.modPatch idx) (0, 0), (1 : ℂ)) ∈ R.modDom 0 idx :=
      ((h4el_modAt0 hR).2.1 idx _ 1).mpr ⟨one_ne_zero, hIn⟩
    obtain ⟨g, _, hXg, _⟩ := N_atl.cover 0 idx ![(p1p1Coord (false, false) (R.modPatch idx) (0, 0)).1, (p1p1Coord (false, false) (R.modPatch idx) (0, 0)).2] hDom
    exact ⟨g, hXg⟩
  have hN_fl0_ne : N_atl.flat 0 ((false, false), false) f1CalibratedConePt ≠ 0 :=
    (N_atl.flat_iso 0 hN_nonempty).2.1 ((false, false), false) f1CalibratedConePt
      ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩
  let C0_R := h4el_rescale_rootAtlas_flat N_atl (R.coneFrame 0 / N_atl.flat 0 ((false, false), false) f1CalibratedConePt) (div_ne_zero hConeR_ne hN_fl0_ne)
  have hC0R_flat0 : C0_R.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 := by
    simp [C0_R, h4el_rescale_rootAtlas_flat, div_mul_cancel₀ _ hN_fl0_ne]
  obtain ⟨Cbar_R0, hCbar_std, hCbar_idx, hCbar_flat_conj, hCbar_flat0, hCbar_line, hCbar_std_eq, hCbar_read⟩ :=
    hConjAtlas.2.1 C0_R hN_stdAt (fun g => by simp [C0_R, h4el_rescale_rootAtlas_flat, hN_X g])
  let Cbar_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a) :=
    h4el_castAtlasKeep (fun _ a q hq => by simpa [Rbar, conjOpTuple, opConjModDom, conjAngular, h4el_sigma_zero] using hq) Cbar_R0
  let C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => J_rev_R.base 0)
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a) := h4el_castAtlasBase hJR_base0.symm C0_R
  have hPairCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin N,
      let σ := R.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar R J_rev_R 0 i (chartSwap i) := by
    intro ab1 ab2 z
    obtain ⟨j, hj1, hj2, hIn⟩ := (h4el_modAt0 hR).2.2.2.1 ab1 ab2 z
    let i := chartSwap j; let σ := R.modPatch j; let q0 : ℂ × ℂ := p1p1Coord (ab1, ab2) σ z
    have hDom : (q0, (1 : ℂ)) ∈ R.modDom 0 j := ((h4el_modAt0 hR).2.1 j q0 1).mpr ⟨one_ne_zero, hIn⟩
    have hEqQ : p1p1Coord (ab1, ab2) σ z = q0 := rfl
    have hIn : AtlasInChart R.OY (R.Q 0 σ.1 σ.2 q0) j := ((h4el_modAt0 hR).2.1 j q0 1).mp hDom |>.2
    have hUOp : f1ContactToPhase (atlasCoord R.phiY (R.Q 0 σ.1 σ.2 q0) j) 1 ∈ R.UOp j := (h4el_modAt0 hR).2.2.1 j (q0, 1) hDom
    have hDt : f1ContactToPhase (atlasCoord R.phiY (R.Q 0 σ.1 σ.2 q0) j) 1 ∈ opCompDtgt Rbar R J_rev_R i j :=
      (interior_subset (hRUOp_Dsq j hUOp)).1
    let y : P9Pt := atlasCoord R.phiY (R.Q 0 σ.1 σ.2 q0) j
    have hyW : y ∈ W j := by
      have hU : y ∈ QR.object.UY j := h4el_atlasCoord_mem_U hAR hIn
      rwa [QR.chart] at hU
    obtain ⟨hySrc, _, z_s, hzW, hAffSame, hRevSame, hUne⟩ := hSwapPt j y hyW
    -- Map `R.Q 0 σ.1 σ.2 q0` to a sky point `Rbar.Q 0 a' b' w'` via `hJR.1`, then prove finiteness in `Rbar.modPatch i` via `hU0_sky_all`!
    obtain ⟨r1, r2, hSkyJ⟩ := hJR.1.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    obtain ⟨p0, hp0S, hp0V, hp0I⟩ := (hSkyJ σ.1 σ.2 q0).1
    set a' := (r1 σ.1 q0.1).1; set b' := (r2 σ.2 q0.2).1; set w' := ((r1 σ.1 q0.1).2, (r2 σ.2 q0.2).2)
    have hB0 : J_aff_R.base 0 = 0 := hJR.1.2.1; rw [hB0] at hp0I
    have hSameImg : AtlasSame Rbar.OY Rbar.phiY (Rbar.Q 0 a' b' w') (i, z_s) :=
      h4el_atlasSame_trans hARbar (h4el_atlasSame_symm hARbar
        (h4el_atlasSame_trans hARbar (hJR.1.2.2.2.2.2.1.1 (j, y) p0 hySrc hp0V
          (h4el_atlasSame_trans hAR (h4el_atlasSame_symm hAR (h4el_atlasSame_chart hIn)) hp0S)) hp0I)) hAffSame
    have hSameOrigR : AtlasSame R.OY R.phiY (R.Q 0 b' a' (conjAngular w')) (i, conjVec z_s) :=
      ⟨by simpa [Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAtlasPt, h4el_conjVec_invol, conjAngular] using hSameImg.1,
       by simpa [Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, conjAtlasPt, h4el_conjVec_invol, conjAngular] using congrArg conjVec hSameImg.2⟩
    have hSameOrigO : AtlasSame O.OY O.phiY (ref i, conjVec z_s) (O.Q 0 b' a' (conjAngular w')) :=
      by have h := (hRef_OR.2.2.2.2.1.self_of_nhds b' a' (conjAngular w')).2 i hSameOrigR.1 |>.1
         simpa [atlasCoord, hSameOrigR.2] using h
    have hInO_s : AtlasInChart O.OY (O.Q 0 b' a' (conjAngular w')) (ref i) := (h4el_atlasSame_symm hA hSameOrigO).1
    have hCoordO_s : atlasCoord O.phiY (O.Q 0 b' a' (conjAngular w')) (ref i) = conjVec z_s := (h4el_atlasSame_symm hA hSameOrigO).2
    have hzU0 : conjVec z_s ∈ U0 (refR i) := by
      have hU : conjVec z_s ∈ Q0.object.UY (refR i) := hW_sub i hzW
      rwa [Q0.chart] at hU
    have hFinO := hU0_sky_all (refR i) b' a' (conjAngular w') hInO_s (hCoordO_s.symm ▸ hzU0)
    have hPatchI : R.modPatch i = O.modPatch (ref i) := (hRef_OR.1 i).1
    have hw1 : a' ≠ (Rbar.modPatch i).1 → w'.1 ≠ 0 := fun hne => by
      have h := hFinO.2.1 (by simpa [Rbar, conjOpTuple, hPatchI, ref, ref0] using hne)
      exact star_ne_zero.mp (by simpa [conjAngular] using h)
    have hw2 : b' ≠ (Rbar.modPatch i).2 → w'.2 ≠ 0 := fun hne => by
      have h := hFinO.1 (by simpa [Rbar, conjOpTuple, hPatchI, ref, ref0] using hne)
      exact star_ne_zero.mp (by simpa [conjAngular] using h)
    let q_src : ℂ × ℂ := p1p1Coord (a', b') (Rbar.modPatch i) w'
    have hSkyBar0 : IsSkyAt Rbar.OY Rbar.phiY Rbar.alphaY Rbar.cY Rbar.Q 0 := (h4el_calObj hRbar).1.2.2.2.self_of_nhds
    have hSameBarQ : AtlasSame Rbar.OY Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 q_src) (Rbar.Q 0 a' b' w') :=
      h4el_atlasSame_symm hARbar (hSkyBar0.1 _ _ _ _ _ _
        ⟨if h : a' = (Rbar.modPatch i).1 then Or.inl ⟨h, by simp [q_src, p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, hw1 h, by simp [q_src, p1p1Coord, p1FactorCoord, h]⟩,
         if h : b' = (Rbar.modPatch i).2 then Or.inl ⟨h, by simp [q_src, p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, hw2 h, by simp [q_src, p1p1Coord, p1FactorCoord, h]⟩⟩)
    have hS_src : AtlasSame Rbar.OY Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 q_src) (i, z_s) :=
      h4el_atlasSame_trans hARbar hSameBarQ hSameImg
    have hIn_src : AtlasInChart Rbar.OY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 q_src) i := hS_src.1
    have hCoord_src : atlasCoord Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 q_src) i = z_s := hS_src.2
    have hMod_src : (q_src, (1 : ℂ)) ∈ Rbar.modDom 0 i := ((h4el_modAt0 hRbar).2.1 i q_src 1).mpr ⟨one_ne_zero, hIn_src⟩
    have hVsrc_s : z_s ∈ J_rev_R.Vsrc i := (hSwapPt i (conjVec z_s) hzW).1
    have hDt_s : f1ContactToPhase (atlasCoord R.phiY (J_rev_R.f (i, z_s)) j) ((J_rev_R.unit i j z_s)⁻¹ * 1) ∈ opCompDtgt Rbar R J_rev_R i j := by
      have hC : atlasCoord R.phiY (J_rev_R.f (i, z_s)) j = y := hRevSame.2
      rw [hC, ← h4el_contactToPhase_smul]
      exact h4el_dtgt_conic hRbar hR J_rev_R i j _ hDt _ (inv_ne_zero hUne)
    refine ⟨i, by simpa [σ, i, hSwap_invol] using hj1, by simpa [σ, i, hSwap_invol] using hj2, ?_⟩
    simp only [h4ModTgtAtV1, h4ModTgtPhaseAtV1, h4ModSrcPhaseAtV1, Set.mem_ofPred_eq, hJR_base0, i, hSwap_invol]
    have hChIn : AtlasSame R.OY R.phiY (R.Q 0 σ.1 σ.2 q0) (j, y) := h4el_atlasSame_chart hIn
    refine ⟨⟨by simpa [σ, hEqQ] using hDom, by simpa [σ, hEqQ] using hIn, by simpa [σ, hEqQ] using hDt⟩,
      q_src, ⟨hMod_src, hIn_src, hCoord_src.symm ▸ hVsrc_s, hCoord_src.symm ▸ hRevSame.1, hCoord_src.symm ▸ hDt_s⟩,
      ⟨(i, z_s), hS_src, hVsrc_s, h4el_atlasSame_trans hAR hRevSame (h4el_atlasSame_symm hAR hChIn)⟩⟩
  obtain ⟨ZOp, jMod, comp_R, hReal, hAff, hSpin, hKF, hT, hComp, hScale⟩ :=
    hConjAtlas.2.2.1 Cbar_R C0_R C_R hR hRbar hJR hSwap_invol hQuant_R hOv_R hCbar_std hN_stdAt
      (fun _ => rfl) (hCbar_flat0 hC0R_flat0) hC0R_flat0 hCbar_flat_conj hCbar_read
      (fun g => ⟨(hCbar_idx g).1, (hCbar_idx g).2.1, hN_X g, (hCbar_idx g).2.2⟩)
      (fun ab1 ab2 z t ht => by
        obtain ⟨idx, h1, h2, hIn1⟩ := (h4el_modAt0 hR).2.2.2.1 ab1 ab2 z
        let τ := R.modPatch idx
        have hSame : P1P1Same ab1 ab2 z τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z) :=
          ⟨if h : ab1 = τ.1 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
           if h : ab2 = τ.2 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩
        have hIn : AtlasInChart R.OY (R.Q 0 ab1 ab2 z) idx :=
          (h4el_atlasSame_trans hAR ((h4el_calObj hR).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hSame) (h4el_atlasSame_chart hIn1)).1
        exact ⟨idx, hIn, hRUOp_Dsq idx ((hR.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hR.2.2.2.2.2.2.2.2.1.choose_spec.1) ab1 ab2 z t ht).1 idx hIn)⟩)
      hPairCov
  let h_to := h4CompAffHom (opToCalibratedAffine O_0) Q0.toHom QR.toHom
  let h_from := h4CompAffHom (opToCalibratedAffine O_0) QR.fromHom Q0.fromHom
  have hTo_b : h_to.base = id := by funext x; simp [h_to, h4CompAffHom, Q0.toBase, QR.toBase]
  have hFrom_b : h_from.base = id := by funext x; simp [h_from, h4CompAffHom, Q0.fromBase, QR.fromBase]
  have hTo_c : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO) (h4el_calObj hO_0) (h4el_calObj hR) Q0.forward QR.forward
  have hFrom_c : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hO_0) (h4el_calObj hO) QR.backward Q0.backward
  have hBase_conjId : ∀ {α₁ α₂ : Type} (h : CalibratedAffineHom α₁ α₂), h.base = id → (conjCalibratedAffineHom h).base = id := fun h hb => by
    funext x; simp [conjCalibratedAffineHom, conjBaseMap, hb, h4el_sigma_invol]
  have hCastC_R : ∀ (x0 : MPt) (hx : x0 = 0),
      let C' := h4el_castAtlasBase hx.symm C0_R
      h4RootSliceStandardAtV1 C' ∧
      (∀ g, C'.index g = C0_R.index g ∧ C'.X g = C0_R.X g ∧ C'.V g = C0_R.V g) ∧
      C'.flat 0 ((false, false), false) f1CalibratedConePt = C0_R.flat 0 ((false, false), false) f1CalibratedConePt ∧
      (∀ I z, C'.flat 0 I z = C0_R.flat 0 I z) ∧
      (∀ g q, (C'.line g).frame.line (0, q) 1 = (C0_R.line g).frame.line (0, q) 1) ∧
      (∀ g s v, C'.standard g s v = C0_R.standard g s v) := by
    rintro _ rfl; exact ⟨hN_stdAt, fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hCR_props := hCastC_R (J_rev_R.base 0) hJR_base0
  refine ⟨N, R, ref, chartSwap, h_to, h_from, J_aff_R, fun i => k_R i (chartSwap i),
    fun i j => TOp_full_R i j (chartSwap i) (chartSwap j), ZOp, jMod, comp_R, γ, fγ, Cbar_R, C_R, old,
    hN_X0, hJR_base0, hR, hRbar, hRef_OR, hSwap_invol, hTo_b, hFrom_b, hTo_c, hFrom_c,
    h4el_fixed_mark_rigidity h57 (h4el_calObj hO) (h4el_calObj hO)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO) (h4el_calObj hR) (h4el_calObj hO) hTo_c hFrom_c)
      (h4el_id_comp (h4el_calObj hO)) (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, idCalibratedAffineHom, hTo_b, hFrom_b]),
    h4el_fixed_mark_rigidity h57 (h4el_calObj hR) (h4el_calObj hR)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hO) (h4el_calObj hR) hFrom_c hTo_c)
      (h4el_id_comp (h4el_calObj hR)) (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, idCalibratedAffineHom, hTo_b, hFrom_b]),
    hJR,
    h4el_fixed_mark_rigidity h57 (h4el_calObj hR) (h4el_calObj hRbar) hJR.1
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hObar) (h4el_calObj hRbar)
        (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hO) (h4el_calObj hObar) hFrom_c hJ.1)
        (h4el_57_conjComp h57 _ _ _ _ _ hTo_c))
      (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, hJR_base, hFrom_b, hBase_conjId h_to hTo_b]),
    hCbar_std, hCR_props.1,
    fun g => ⟨(hCbar_idx g).1.trans (hCR_props.2.1 g).1.symm, (hN_idx g).trans (congrArg ref (hCR_props.2.1 g).1.symm),
      (hCbar_idx g).2.1, (hCR_props.2.1 g).2.1.trans (hN_X g), (hCR_props.2.1 g).2.2.symm ▸ (hCbar_idx g).2.2⟩,
    hCbar_flat0 hC0R_flat0, hCR_props.2.2.1.trans hC0R_flat0,
    fun I z => by rw [hCR_props.2.2.2.1]; exact hCbar_flat_conj I z,
    fun g q => by rw [hCR_props.2.2.2.2.1]; exact hCbar_line g q,
    fun g s v => by rw [hCR_props.2.2.2.2.2]; exact hCbar_std_eq g s v,
    hReal, hAff, hSpin, hKF, hT, hComp, hScale⟩

/-- Block (2c): zero-`C0` direct-quantizer lift & source-side `IsLorentzRealRecordPair` corollary. -/
private lemma h4el_block2c_direct_and_lorentz
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hOvU : T_h_4c2c_independent_actual_overlap_units_v1)
    (hQCell : T_h_4c2c_quantize_prescribed_moving_cells_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hQuant : T_h_4c1_direct_rooted_quantizer_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    (∀ {Λ : ℝ} {ι : Type} {C_aff : CalibratedAffineTuple ι} {J_aff : CalibratedAffineHom ι ι},
      IsCalibratedAffineObject (Λ : ℂ) C_aff →
      IsCalibratedAffineRealityInvolution C_aff J_aff →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (chartSwap : Fin n → Fin n)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
        (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
        (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
        (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
        letI := fγ; let Rbar := conjOpTuple R
        let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
        ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
          IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
          (∀ i, chartSwap (chartSwap i) = i) ∧ h_to.base = id ∧ h_from.base = id ∧
          IsCalibratedAffineComparison C_aff (opToCalibratedAffine R) h_to ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R) C_aff h_from ∧
          CalibratedAffineComparisonGermEq C_aff C_aff (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom C_aff) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom C_aff h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
            (h4CompAffHom (conjCalibratedAffineTuple C_aff) (h4CompAffHom C_aff h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
          h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
          (∀ a : γ, Cbar.index a = C.index a ∧ Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
            Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
          comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
          (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
          (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
          (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
            IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C))) ∧
    (∀ {Λ : ℝ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField},
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      CalibratedAffineRecovers (opToCalibratedAffine O) g →
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
      ∃ J_aff : CalibratedAffineHom ι ι,
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff ∧
        (∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (chartSwap : Fin n → Fin n)
          (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
          (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
          (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
          (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
          (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
          letI := fγ; let Rbar := conjOpTuple R
          let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
          let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
          ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
            (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
            IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from ∧
            IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
            comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
            (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
              IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C))) ∧
        (∀ {α : Type} [Fintype α] {r0 : MPt → ι → H3ModQ → Prop}
          (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
          h4RootSliceStandardAtV1 C0 →
          (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
            P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1) ∧ r0 0 i q) →
          ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
            (chartSwap : Fin n → Fin n) (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
            (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
            (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
            (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
            letI := fγ; let Rbar := conjOpTuple R
            let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
            let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
            ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
              (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
              IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsOpFiniteRefinementV2 O R ref ∧
              IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
              comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
              (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
                IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)))) := by
  have hDirect : ∀ {Λ : ℝ} {ι : Type} {C_aff : CalibratedAffineTuple ι} {J_aff : CalibratedAffineHom ι ι},
      IsCalibratedAffineObject (Λ : ℂ) C_aff → IsCalibratedAffineRealityInvolution C_aff J_aff →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (chartSwap : Fin n → Fin n)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (J_aff_R : CalibratedAffineHom (Fin n) (Fin n))
        (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
        (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
        (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
        letI := fγ; let Rbar := conjOpTuple R
        let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        let keepBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
        ∃ (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepBar)
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keep),
          IsIndependentOperatorObjectV2 (Λ : ℂ) R ∧ IsIndependentOperatorObjectV2 (Λ : ℂ) Rbar ∧
          (∀ i, chartSwap (chartSwap i) = i) ∧ h_to.base = id ∧ h_from.base = id ∧
          IsCalibratedAffineComparison C_aff (opToCalibratedAffine R) h_to ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R) C_aff h_from ∧
          CalibratedAffineComparisonGermEq C_aff C_aff (h4CompAffHom (opToCalibratedAffine R) h_to h_from) (idCalibratedAffineHom C_aff) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R) (h4CompAffHom C_aff h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine R)) ∧
          IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff_R ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
            (h4CompAffHom (conjCalibratedAffineTuple C_aff) (h4CompAffHom C_aff h_from J_aff) (conjCalibratedAffineHom h_to)) ∧
          h4RootSliceStandardAtV1 Cbar ∧ h4RootSliceStandardAtV1 C ∧
          (∀ a : γ, Cbar.index a = C.index a ∧ Cbar.X a = Set.univ ∧ C.X a = Set.univ ∧
            Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C.V a}) ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar.flat 0 I z = star (C.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar C ∧
          comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
          (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
          (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
          (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
            IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar (h_eq.symm ▸ C)) := by
    intro Λ ι C_aff J_aff hC hJ
    have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
    have hCbar : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple C_aff) := hStarLam ▸ h4el_57_conjObj h57 (Λ : ℂ) ι C_aff hC
    obtain ⟨m, Q_C, h_to1, h_from1, hQC, _, _, _, _, _, _, _, _, hTo1_b, hFrom1_b, hTo1, hFrom1, _, _, A_Q, _, hAQ_std, _, _⟩ :=
      hQuant (Λ : ℂ) ι C_aff hC
    have hQCbar : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple (opToCalibratedAffine Q_C)) :=
      hStarLam ▸ h4el_57_conjObj h57 (Λ : ℂ) _ _ (h4el_calObj hQC)
    have hBase_conjId : ∀ {α₁ α₂ : Type} (h : CalibratedAffineHom α₁ α₂), h.base = id → (conjCalibratedAffineHom h).base = id := fun h hb => by
      funext x; simp [conjCalibratedAffineHom, conjBaseMap, hb, h4el_sigma_invol]
    let J_aff_Q : CalibratedAffineHom (Fin m) (Fin m) :=
      h4CompAffHom (conjCalibratedAffineTuple C_aff) (h4CompAffHom C_aff h_from1 J_aff) (conjCalibratedAffineHom h_to1)
    have hJQ_base : J_aff_Q.base = J_aff.base := by funext x; simp [J_aff_Q, h4CompAffHom, hFrom1_b, hBase_conjId h_to1 hTo1_b]
    have hJQ_comp : IsCalibratedAffineComparison (opToCalibratedAffine Q_C) (conjCalibratedAffineTuple (opToCalibratedAffine Q_C)) J_aff_Q :=
      hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hQC) hCbar hQCbar
        (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hQC) hC hCbar hFrom1 hJ.1) (h4el_57_conjComp h57 _ _ _ _ _ hTo1)
    have hJQ_rev : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine Q_C)) (opToCalibratedAffine Q_C) (conjCalibratedAffineHom J_aff_Q) := by
      have h1 := h4el_57_conjComp h57 _ _ _ _ _ hJQ_comp
      rwa [h4el_57_conjTupleInvol h57 (Fin m) (opToCalibratedAffine Q_C)] at h1
    have hJQ_real : IsCalibratedAffineRealityInvolution (opToCalibratedAffine Q_C) J_aff_Q :=
      ⟨hJQ_comp, hJQ_rev,
        by filter_upwards [hJ.2.2.1] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJQ_base] using hx,
        by filter_upwards [hJ.2.2.2] with x hx; simpa [conjCalibratedAffineHom, conjBaseMap, hJQ_base] using hx⟩
    obtain ⟨n, R, _, chartSwap, h_to2, h_from2, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ, Cbar, C, _, _,
      _, hR, hRbar, _, hSwap, hTo2_b, hFrom2_b, hTo2, hFrom2, _, _, hJR, hJR_germ, hCbar_std, hC_std, hC_idx, _, _, hC_fl, _, _,
      hReal, hAff, hSpin, hKF, hT, hComp, _⟩ :=
      h4el_block2b_global_lift hConjAtlas hOvU hQCell hRestr hAffComp hB2a hRefSlice h57
        A_Q hQC hJQ_real
        (fun i _ _ _ _ => ⟨fun _ h => by rw [hAQ_std i 0]; exact h, fun _ _ _ => by rw [hAQ_std i 0]; exact h4el_modEq_refl _⟩)
        (fun a b z => by
          obtain ⟨i, h1, h2, hIn⟩ := (h4el_modAt0 hQC).2.2.2.1 a b z
          refine ⟨i, ![(p1p1Coord (a, b) (Q_C.modPatch i) z).1, (p1p1Coord (a, b) (Q_C.modPatch i) z).2],
            ⟨if h : a = (Q_C.modPatch i).1 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩,
             if h : b = (Q_C.modPatch i).2 then Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩ else Or.inr ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩⟩,
            ((h4el_modAt0 hQC).2.1 i _ 1).mpr ⟨one_ne_zero, hIn⟩⟩)
    let h_to := h4CompAffHom (opToCalibratedAffine Q_C) h_to1 h_to2
    let h_from := h4CompAffHom (opToCalibratedAffine Q_C) h_from2 h_from1
    have hTo_b : h_to.base = id := by funext x; simp [h_to, h4CompAffHom, hTo1_b, hTo2_b]
    have hFrom_b : h_from.base = id := by funext x; simp [h_from, h4CompAffHom, hFrom2_b, hFrom1_b]
    have hTo_c : IsCalibratedAffineComparison C_aff (opToCalibratedAffine R) h_to :=
      hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ hC (h4el_calObj hQC) (h4el_calObj hR) hTo1 hTo2
    have hFrom_c : IsCalibratedAffineComparison (opToCalibratedAffine R) C_aff h_from :=
      hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) (h4el_calObj hQC) hC hFrom2 hFrom1
    have hJR_b : J_aff_R.base =ᶠ[𝓝 (0 : MPt)] J_aff.base :=
      hJR_germ.1.trans (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, hFrom2_b, hBase_conjId h_to2 hTo2_b, hJQ_base])
    refine ⟨n, R, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ, Cbar, C,
      hR, hRbar, hSwap, hTo_b, hFrom_b, hTo_c, hFrom_c,
      h4el_fixed_mark_rigidity h57 hC hC (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ hC (h4el_calObj hR) hC hTo_c hFrom_c) (h4el_id_comp hC)
        (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, idCalibratedAffineHom, hTo_b, hFrom_b]),
      h4el_fixed_mark_rigidity h57 (h4el_calObj hR) (h4el_calObj hR) (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) hC (h4el_calObj hR) hFrom_c hTo_c)
        (h4el_id_comp (h4el_calObj hR)) (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, idCalibratedAffineHom, hTo_b, hFrom_b]),
      hJR,
      h4el_fixed_mark_rigidity h57 (h4el_calObj hR) (h4el_calObj hRbar) hJR.1
        (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) hCbar (h4el_calObj hRbar)
          (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hR) hC hCbar hFrom_c hJ.1) (h4el_57_conjComp h57 _ _ _ _ _ hTo_c))
        (hJR_b.trans (Filter.Eventually.of_forall fun x => by simp [h4CompAffHom, hFrom_b, hBase_conjId h_to hTo_b])),
      hCbar_std, hC_std, fun a => ⟨(hC_idx a).1, (hC_idx a).2.2.1, (hC_idx a).2.2.2.1, (hC_idx a).2.2.2.2⟩, hC_fl,
      hReal, hAff, hSpin, hKF, hT, hComp⟩
  refine ⟨hDirect, fun {Λ ι O g} hO hRec hLor => ?_⟩
  have h57R := h4el_57_lorentzReal h57 Λ ι (opToCalibratedAffine O) (h4el_calObj hO) g hRec
  obtain ⟨J_aff, hJ⟩ := h57R.2.2.2.1.mp (h57R.2.2.1.mp hLor)
  obtain ⟨n, R, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ, Cbar, C,
    hR, _, _, _, _, hTo_c, hFrom_c, _, _, _, _, _, _, _, _, hReal, hAff, hSpin, _, _, hComp⟩ := hDirect (h4el_calObj hO) hJ
  refine ⟨J_aff, hJ, ⟨n, R, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ, Cbar, C,
    hR, hTo_c, hFrom_c, hReal, hAff, hSpin, hComp⟩, fun C0 hC0_std hCov0 => ?_⟩
  obtain ⟨n', R', ref', chartSwap', _, _, J_aff_R', JOp', TOp', ZOp', jMod', comp_R', γ', fγ', Cbar', C', _, _, _,
    hR', _, hRef', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hReal', hAff', hSpin', _, _, hComp', _⟩ :=
    h4el_block2b_global_lift hConjAtlas hOvU hQCell hRestr hAffComp hB2a hRefSlice h57 C0 hO hJ hC0_std hCov0
  exact ⟨n', R', ref', chartSwap', J_aff_R', JOp', TOp', ZOp', jMod', comp_R', γ', fγ', Cbar', C', hR', hRef', hReal', hAff', hSpin', hComp'⟩

end GlobalExistenceLift

theorem S_h_4c2d_general_rooted_real_lift_v1_v1
    (hConjAtlas : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hOvU : T_h_4c2c_independent_actual_overlap_units_v1)
    (hQCell : T_h_4c2c_quantize_prescribed_moving_cells_v1)
    (hRestr : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hQuant : T_h_4c1_direct_rooted_quantizer_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_4c2d_general_rooted_real_lift_v1 :=
  ⟨fun C0 hO hJ hC0_std hCov0 =>
      h4el_block2b_global_lift hConjAtlas hOvU hQCell hRestr hAffComp hB2a hRefSlice h57 C0 hO hJ hC0_std hCov0,
    h4el_block2c_direct_and_lorentz hConjAtlas hOvU hQCell hRestr hAffComp hQuant hB2a hRefSlice h57⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
