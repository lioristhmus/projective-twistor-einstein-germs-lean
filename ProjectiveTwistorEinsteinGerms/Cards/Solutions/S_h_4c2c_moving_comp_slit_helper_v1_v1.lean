module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_slit_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private lemma h2_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h2_cal hO).1.1

private lemma h2_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_localSkyData_at_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h2_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩
  rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h2_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩
  rcases h2_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o) (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o,
    fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩,
    fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma h2_loc_sky {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x :=
  (hLoc.choose_spec.2.2.2 x (mem_of_mem_nhds hLoc.choose_spec.1)).1

private lemma h2_loc_mod {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x :=
  (hLoc.choose_spec.2.2.2 x (mem_of_mem_nhds hLoc.choose_spec.1)).2.2

private lemma h2_ref_near_zero {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {R : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O R ref) :
    h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h2_tauMod_an {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i j W_src W_tgt, OpModOvPair O x i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (O.tauMod x i j m1) (O.tauMod x i j m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (O.tauMod x i j (opModAdd m1 m2))
          (opModAdd (O.tauMod x i j m1) (O.tauMod x i j m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (O.tauMod x i j (opModSmul c v)) (opModSmul c (O.tauMod x i j v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (O.tauMod x i j v)) :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_skyFrame_ne {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hM : OpIsLocallyStandardModuleAtV2 O x) :
    ∀ i, ∀ pt ∈ O.modDom x i, AnalyticAt ℂ (O.skyFrame x i) pt.1 ∧ O.skyFrame x i pt.1 ≠ 0 :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_isOpen_iff {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hT : IsOpen T) (h : ∀ x, x ∈ S ↔ x ∈ T) : IsOpen S := (Set.ext h).symm ▸ hT

private lemma h2_arr_f {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f := ha.2.2.2.2.2.2.1

private lemma h2_arr_fInv {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv := ha.2.2.2.2.2.2.2.1

private lemma h2_arr_invOfFwd {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (ha : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s) :
    ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p := ha.2.2.2.2.2.2.2.2.1

private lemma h2_sp_srcOpen {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) : IsOpen R.P.source := R.P.spec.2.1

private lemma h2_sp_srcSub {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ R.P.source) (h2 : pt.2 ≠ 0) :
    pt ∈ h4ModSrcAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.1 ⟨h1, h2⟩

private lemma h2_sp_tgtSub {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {pt : (ℂ × ℂ) × ℂ} (h1 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius)
    (h2 : pt.2 ≠ 0) : pt ∈ h4ModTgtAtV1 O1 O2 h 0 R.P.i R.P.j := R.P.spec.2.2.2.2.1 ⟨h1, h2⟩

private lemma h2_sp_angCont {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ContinuousOn R.P.angle (Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) :=
  R.P.spec.2.2.2.2.2.1.continuousOn

private lemma h2_sp_angInvCont {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ContinuousOn R.P.angleInv R.P.source := R.P.spec.2.2.2.2.2.2.1.continuousOn

private lemma h2_sp_ang {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ}
    (hq : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius) :
    R.P.angle q ∈ R.P.source ∧ R.P.angleInv (R.P.angle q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1))
        (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0, q 1)) :=
  R.P.spec.2.2.2.2.2.2.2.1 q hq

private lemma h2_sp_angInv {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ}
    (hq : q ∈ R.P.source) :
    R.P.angleInv q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius ∧
      R.P.angle (R.P.angleInv q) = q :=
  R.P.spec.2.2.2.2.2.2.2.2.1 q hq

private lemma h2_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h2_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_cancel_left₀ (y 2) ht | 3 => mul_div_cancel_left₀ (y 3) ht | 4 => rfl

private lemma h2_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (funext fun | 0 => rfl | 1 => mul_assoc c t (y 2) | 2 => mul_assoc c t (y 3))

private lemma h2_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q :=
  funext fun | 0 => rfl | 1 => rfl | 2 => mul_div_mul_left (q.2 1) (q.2 0) hc | 3 => mul_div_mul_left (q.2 2) (q.2 0) hc | 4 => rfl

private lemma h2_opPhase_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, c • q.2) = ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
  simp only [opCompPhaseMap, h2_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)) c (q.2 0), h2_c2p_smul]

private lemma h2_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by ext a; fin_cases a <;> rfl

private lemma h2_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h2_cone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) ∧ ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  ⟨(hVo.preimage h2_pairC).inter (isOpen_ne.preimage continuous_snd),
   fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩⟩

private lemma h2_p1p1Coord_refl (σ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord σ σ q = q := by
  simp only [p1p1Coord, p1FactorCoord, ite_true]

private lemma h2_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
    else Or.inr ⟨he, h1 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
    else Or.inr ⟨he, h2 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩⟩

private lemma h2_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1,
   fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw])
      fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw])
      fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])⟩

private lemma h2_modDomOv_mem {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (h1 : pt ∈ O.modDom x i)
    (h2 : (O.modPatch i).1 ≠ (O.modPatch j).1 → pt.1.1 ≠ 0)
    (h3 : (O.modPatch i).2 ≠ (O.modPatch j).2 → pt.1.2 ≠ 0)
    (h4 : (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ O.modDom x j) :
    pt ∈ opModDomOv O x i j := by
  have hMod := h2_loc_mod hLoc; have hI := (hMod.2.1 i pt.1 pt.2).mp h1; have hJ := (hMod.2.1 j _ pt.2).mp h4
  have hInJ := (h2_same_trans (h2_at hO) ((h2_loc_sky hLoc).1 _ _ _ _ _ _ (h2_p1p1Same_coord h2 h3)) (h2_in_same_coord hJ.2)).1
  exact ⟨h1, h2, h3, hI.2, hInJ, ((hLoc.choose_spec.2.2.2 x (mem_of_mem_nhds hLoc.choose_spec.1)).2.1 _ _ pt.1 pt.2 hI.1).2.1 i j hI.2 hInJ, h4⟩

private lemma h2_mod_an_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec} (hSub : W1 ⊆ W2)
    (hWo : IsOpen W1) (hWc : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hm : opModIsAnalytic d W2 m) : opModIsAnalytic d W1 m :=
  ⟨fun d0 hd x hx => hm.1 d0 hd x (hSub hx),
   hWo.preimage ((((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd),
   fun _ hqt c hc => (hWc _ hqt).2 c hc, fun _ hqt => (hWc _ hqt).1,
   fun r => ⟨(hm.2.2.2.2.1 r).1.mono fun _ hx => hSub hx, fun qt hqt c hc => (hm.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
   fun K hK hKW => hm.2.2.2.2.2 K hK (hKW.trans fun _ hx => hSub hx)⟩

private lemma h2_dtgt_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0)
    (hq : q ∈ opCompDtgt O1 O2 h i j) : (q.1, c • q.2) ∈ opCompDtgt O1 O2 h i j :=
  ⟨(hO2.1.1 j).2 q hq.1 c hc, by rw [h2_p2c_smul hc]; exact hq.2.1,
   by rw [h2_p2c_smul hc]; exact hq.2.2.1, by rw [h2_opPhase_smul _ _ _ _ hc]; exact (hO1.1.1 i).2 _ hq.2.2.2 c hc⟩

private lemma h2_modDom_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hMod2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (i : ι) (j : κ)
    {q : ℂ × ℂ} {t c : ℂ} (hc : c ≠ 0) :
    ((q, t) ∈ opCompModDtgtV2 O1 O2 h i j → (q, c * t) ∈ opCompModDtgtV2 O1 O2 h i j) ∧
    ((q, t) ∈ opCompModDsrcV2 O1 O2 h i j → (q, c * t) ∈ opCompModDsrcV2 O1 O2 h i j) :=
  have hMod1 := h2_loc_mod (h2_localSkyData_at_zero hO1)
  have hS : ∀ q1, (q1, t) ∈ opCompModDsrc O1 O2 h i j → (q1, c * t) ∈ opCompModDsrc O1 O2 h i j := fun q1 hs =>
    ⟨((hMod1.1 i).2 (q1, t) hs.1).2 c hc, hs.2.1, hs.2.2.1, hs.2.2.2.1,
     by rw [mul_left_comm (h.unit i j _)⁻¹ c t, h2_c2p_smul]; exact h2_dtgt_conic hO1 hO2 hc hs.2.2.2.2⟩
  have hT : ∀ q2, (q2, t) ∈ opCompModDtgt O1 O2 h i j → (q2, c * t) ∈ opCompModDtgt O1 O2 h i j := fun q2 ht =>
    ⟨((hMod2.1 j).2 (q2, t) ht.1).2 c hc, ht.2.1, by rw [h2_c2p_smul]; exact h2_dtgt_conic hO1 hO2 hc ht.2.2⟩
  ⟨fun ⟨h1, q1, h2, hM⟩ => ⟨hT q h1, q1, hS q1 h2, hM⟩, fun ⟨h1, q2, h2, hM⟩ => ⟨hS q h1, q2, hT q2 h2, hM⟩⟩

private def h2_rootFiber_fwd {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p → H1SymbolFiber O (f 0) i U W p :=
  Quot.lift (Quot.mk _) fun _ _ h => by
    cases h with
    | agree h1 => exact Quot.sound (H1SymbolFiberRel.agree h1)
    | lower v hv ha => exact Quot.sound (H1SymbolFiberRel.lower v hv ha)
    | balance P hP v w ha hb => exact Quot.sound (H1SymbolFiberRel.balance P hP v w ha hb)

private def h2_rootFiber_bwd {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolFiber O (f 0) i U W p → H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p :=
  Quot.lift (Quot.mk _) fun _ _ h => by
    cases h with
    | agree h1 => exact Quot.sound (H1SymbolFiberRel.agree h1)
    | lower v hv ha => exact Quot.sound (H1SymbolFiberRel.lower v hv ha)
    | balance P hP v w ha hb => exact Quot.sound (H1SymbolFiberRel.balance P hP v w ha hb)

private def h2_rootGerm_equiv {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (p : (ℂ × ℂ) × ℂ) :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p :=
  ⟨Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
      fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ =>
        Quot.sound ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, congrArg (h2_rootFiber_fwd O f i U W p) he⟩,
   Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
      fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ =>
        Quot.sound ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, congrArg (h2_rootFiber_bwd O f i U W p) he⟩,
   Quot.ind fun _ => rfl, Quot.ind fun _ => rfl⟩

private lemma h2_singleSlice_read_rep {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (C.V a))
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (L : OpModDomLiftsInto O x i U W) (hW : p ∈ W) (v : H1SymbolSection W) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp (Quot.mk _ ⟨U, W, L, hW, v⟩) =
    h1GermAngularReadV1 (C.line a) x hx p hp (Quot.mk _ ⟨U, W, hi ▸ L, hW, v⟩) := by subst hi; rfl

private lemma h2_singleSlice_read_rep_symm {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (C.V a))
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (L : OpModDomLiftsInto O x (C.index a) U W) (hW : p ∈ W) (v : H1SymbolSection W) :
    h1GermAngularReadV1 (C.line a) x hx p hp (Quot.mk _ ⟨U, W, L, hW, v⟩) =
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp (Quot.mk _ ⟨U, W, hi ▸ L, hW, v⟩) := by
  subst hi; rfl

private lemma h2_c1_pb_rooted {ι₁ ι₂ α₁ α₂ : Type} [Fintype α₁] [Fintype α₂]
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    {c1 : OpPhysicalComparison ι₁ ι₂}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2x r2pb : MPt → ι₂ → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => c1.affHom.base 0) r2x}
    {C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂)
      (fun _ : MPt => h4ReindexPointV1 O2 c1.affHom.base) (fun _ => (0 : MPt)) r2pb}
    (hTransp : (∀ a, C2_pb.index a = C2_x2.index a ∧ C2_pb.V a = C2_x2.V a ∧
        ((0 : MPt) ∈ C2_pb.X a ↔ c1.affHom.base 0 ∈ C2_x2.X a)) ∧
      (∀ a, C2_pb.standard a 0 = C2_x2.standard a (c1.affHom.base 0)) ∧
      C2_pb.flat 0 = C2_x2.flat (c1.affHom.base 0) ∧
      (∀ a q, (C2_pb.line a).frame.line (0, q) = (C2_x2.line a).frame.line (c1.affHom.base 0, q) ∧
        (C2_pb.line a).frame.relativeSquare (0, q) = (C2_x2.line a).frame.relativeSquare (c1.affHom.base 0, q)) ∧
      (∀ a, (C2_pb.line a).frame.baseFrame 0 = (C2_x2.line a).frame.baseFrame (c1.affHom.base 0)))
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2) :
    let O2_pb := h4ReindexPointV1 O2 c1.affHom.base
    let c1_pb : OpPhysicalComparison ι₁ ι₂ := ⟨{ c1.affHom with base := id }, 1, c1.kOp, c1.TOp, c1.FMod⟩
    IsRootedOpPhysicalComparisonV1 O1 O2_pb 1 (fun _ => 1) id id c1_pb C1 C2_pb := by
  intro O2_pb c1_pb
  have hJacId : ActualNonlinearMetricPullback.jacobian id 0 = 1 := by
    change LinearMap.toMatrix' (fderiv ℂ id (0 : Point)).toLinearMap = 1
    rw [fderiv_id]; exact LinearMap.toMatrix'_id
  have hDId : HasFDerivAt (id : Point → Point)
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id 0 * (1 : Matrix Index Index ℂ)) *
        FullSpinGroup.vectorMatrix (1 : FullSpinGroup.Spin))).toContinuousLinearMap 0 := by
    rw [hJacId, mul_one, FullSpinGroup.vectorMatrix_one, one_mul]
    have hIdL : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap = ContinuousLinearMap.id ℂ Point := by
      ext v; simp [Matrix.toLin'_one]
    rw [hIdL]; exact hasFDerivAt_id 0
  have hArrPb : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb)
      1 (fun _ => 1) id id c1_pb.affHom 1 :=
    ⟨analyticAt_id, Metric.mem_ball_self zero_lt_one, rfl, hDId, hc1.1.2.2.2.2⟩
  let toPbParent : H4FinitePhysicalParentV1 O1 O2 c1.affHom c1.kOp →
      H4FinitePhysicalParentV1 O1 O2_pb c1_pb.affHom c1.kOp := fun P =>
    ⟨P.i, P.j, P.center, P.center_dom, P.radius, P.source, P.forward, P.reverse, P.angle, P.angleInv,
     P.lam, P.J, P.phi1, P.phi1Inv, P.phi2, P.phi2Inv, P.phase, P.iso1, P.iso1Inv, P.iso2, P.iso2Inv,
     P.transport, P.transportInv, by
       rcases P.spec with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
         s18, s19, s20, s21, s22, s23, s24, s25⟩
       refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
         s20, s21, s22, s23,
         s24.elim fun S => ⟨⟨S.center, S.angular, S.contains, S.rZ, S.rTheta, S.straight,
           S.chosen, S.phasePair, S.inverse_phase, S.operatorPair, S.lift⟩⟩,
         fun {X_s X_t Q_s Q_t A_s A_t} Cs Ct hs ht hQs hQt hAs hAt => ?_⟩
       let Ct' : H1SlitProjectiveGermLineV1 (fun _ => O2) id P.j {c1.affHom.base 0} Q_t (fun _ => A_t 0) :=
         { frame :=
             { line := fun pt => Ct.frame.line (0, pt.2)
               line_analytic := fun pt hpt =>
                 AnalyticAt.comp (g := fun p : MPt × H3ModQ => Ct.frame.line p 1)
                   (f := fun p : MPt × H3ModQ => (0, p.2))
                   (Ct.frame.line_analytic (0, pt.2) ⟨ht, hpt.2⟩) (analyticAt_const.prod analyticAt_snd)
               relativeSquare := fun pt => Ct.frame.relativeSquare (0, pt.2)
               relativeSquare_analytic := fun pt hpt =>
                 AnalyticAt.comp (g := Ct.frame.relativeSquare) (f := fun p : MPt × H3ModQ => (0, p.2))
                   (Ct.frame.relativeSquare_analytic (0, pt.2) ⟨ht, hpt.2⟩) (analyticAt_const.prod analyticAt_snd)
               relativeSquare_ne := fun pt hpt => Ct.frame.relativeSquare_ne (0, pt.2) ⟨ht, hpt.2⟩
               baseFrame := fun _ => Ct.frame.baseFrame 0
               baseFrame_analytic := fun _ _ => analyticAt_const
               baseFrame_ne := fun _ _ => Ct.frame.baseFrame_ne 0 ht }
           model := fun s hs' p hp =>
             let he : s = c1.affHom.base 0 := Set.mem_singleton_iff.mp hs'
             he ▸ ((h2_rootGerm_equiv O2 c1.affHom.base P.j p).symm.trans (Ct.model 0 ht p hp))
           model_reads := fun s hs' p hp v hv => by
             have he : s = c1.affHom.base 0 := Set.mem_singleton_iff.mp hs'; subst he
             exact Ct.model_reads 0 ht p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv }
       have hRes := s25 Cs Ct' hs (Set.mem_singleton _) hQs hQt hAs hAt
       refine ⟨hRes.1, fun q hq => ⟨(hRes.2 q hq).1, (hRes.2 q hq).2.1,
         fun u hu p_s p_t hps hpt ha hb Va Vb hVa hVas hVb hVbs hM U_s U_t Ls Lt hps' hpt' v hv => ?_⟩⟩
       exact (hRes.2 q hq).2.2 u hu p_s p_t hps hpt ha hb Va Vb hVa hVas hVb hVbs hM U_s U_t Ls Lt hps' hpt' v hv⟩
  let toPbWin : H4RootedPhysicalSliceWindowV1 (h := c1.affHom) (k := c1.kOp) C1 C2_x2 →
      H4RootedPhysicalSliceWindowV1 (h := c1_pb.affHom) (k := c1.kOp) C1 C2_pb := fun R =>
    ⟨toPbParent R.P, R.s, R.t, R.source_index, (hTransp.1 R.t).1.trans R.target_index,
     R.source_base, (hTransp.1 R.t).2.2.mpr R.target_base, R.center, R.radius, R.positive_radius,
     R.in_parent, by rw [(hTransp.1 R.t).2.1]; exact R.in_target, R.in_source⟩
  rcases hc1.2.2.2.2.2.2.2.2.2.2 with ⟨cov, hCov, hSlitCov⟩
  refine ⟨hArrPb, hc1.2.1, hc1.2.2.1, hc1.2.2.2.1, hc1.2.2.2.2.1, hc1.2.2.2.2.2.1, hc1.2.2.2.2.2.2.1,
    hc1.2.2.2.2.2.2.2.1, hc1.2.2.2.2.2.2.2.2.1, hc1.2.2.2.2.2.2.2.2.2.1,
    ⟨cov.image toPbWin, fun a b z => let ⟨R, hR, w, hSw, hw⟩ := hCov a b z; ⟨toPbWin R, Finset.mem_image_of_mem _ hR, w, hSw, hw⟩,
     fun R' hR' => ?_⟩⟩
  rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩
  rcases hSlitCov R hR with ⟨hBi, hCmp⟩
  refine ⟨fun q hq => by
      rcases hBi q hq with ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
    fun q hq Vs Vt hVso hVs hVto hVt hMa hMb Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  rcases hCmp q hq Vs Vt hVso hVs hVto hVt hMa hMb Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v with ⟨hf, hE1, hE2⟩
  refine ⟨hf, ?_⟩
  have hSubVt : h1SymbolCone Vt ⊆ h1SymbolCone (C2_x2.V R.t) := fun _ h => ⟨R.in_target (hVt h.1), h.2⟩
  have hSubVtPb : h1SymbolCone Vt ⊆ h1SymbolCone (C2_pb.V R.t) := by rw [(hTransp.1 R.t).2.1]; exact hSubVt
  have hTgtEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C2_pb (toPbWin R).target_base (toPbWin R).target_index)
        0 (Set.mem_singleton _) (C2_pb.flat 0) It zt ⟨(toPbWin R).in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c1.FMod R.P.i R.P.j v.val, hf⟩⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C2_x2 R.target_base R.target_index)
        (c1.affHom.base 0) (Set.mem_singleton _) (C2_x2.flat (c1.affHom.base 0)) It zt ⟨R.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c1.FMod R.P.i R.P.j v.val, hf⟩⟩) := by
    simp only [h1GermSlitReadV1, hTransp.2.2.1]; congr 1
    refine (h2_singleSlice_read_rep C2_pb (toPbWin R).target_base (toPbWin R).target_index
        (h1RootOpMarkV1 It zt) ⟨(toPbWin R).in_target (hVt ht.1), ht.2⟩ Ut (h1SymbolCone Vt) Lt ht ⟨c1.FMod R.P.i R.P.j v.val, hf⟩).trans
      (Eq.trans ?_ (h2_singleSlice_read_rep C2_x2 R.target_base R.target_index
        (h1RootOpMarkV1 It zt) ⟨R.in_target (hVt ht.1), ht.2⟩ Ut (h1SymbolCone Vt) Lt ht ⟨c1.FMod R.P.i R.P.j v.val, hf⟩).symm)
    dsimp only [h1GermAngularReadV1]
    have h1 := (C2_pb.line R.t).model_reads 0 (toPbWin R).target_base (h1RootOpMarkV1 It zt)
      ⟨(toPbWin R).in_target (hVt ht.1), ht.2⟩ ⟨Ut, h1SymbolCone Vt, (toPbWin R).target_index ▸ Lt, ht, ⟨c1.FMod R.P.i R.P.j v.val, hf⟩⟩ hSubVtPb
    have h2 := (C2_x2.line R.t).model_reads (c1.affHom.base 0) R.target_base (h1RootOpMarkV1 It zt)
      ⟨R.in_target (hVt ht.1), ht.2⟩ ⟨Ut, h1SymbolCone Vt, R.target_index ▸ Lt, ht, ⟨c1.FMod R.P.i R.P.j v.val, hf⟩⟩ hSubVt
    exact (congrArg ((C2_pb.line R.t).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))) h1).trans
      ((by rw [hTransp.2.1 R.t, (hTransp.2.2.2.1 R.t _).1] :
        (C2_pb.line R.t).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt)) _ =
        (C2_x2.line R.t).frame.line (c1.affHom.base 0, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt)) _).trans
      (congrArg ((C2_x2.line R.t).frame.line (c1.affHom.base 0, h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt))) h2).symm)
  have hFl : C2_pb.flat (c1_pb.affHom.base 0) = C2_x2.flat (c1.affHom.base 0) := hTransp.2.2.1
  exact ⟨(congrArg (· * h1ProjectiveFlatReadV1 (C1.flat 0) Is zs) hTgtEq).trans (by rw [hFl]; exact hE1),
    fun hSrc => hTgtEq.trans (by rw [hFl]; exact hE2 hSrc)⟩

private lemma h2_glued_slitMark_all {ι κ α β : Type} [Fintype α] [Fintype β]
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
  have hSlitAll := hSpec.2.2.2.2.2.2.1; have hGlueAll := hSpec.2.2.2.2.2.2.2.2.2.1
  intro R; refine ⟨fun q hq => ?_, fun q hq Vs Vt hVso hVs hVto hVt hMap hMapInv Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  · obtain ⟨Us, hLs⟩ := Cs.lift R.s 0 R.source_base; obtain ⟨Ut, hLt⟩ := Ct.lift R.t (h.base 0) R.target_base
    have hLs' : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone (Cs.V R.s)) := by simpa [R.source_index] using hLs
    have hLt' : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone (Ct.V R.t)) := by simpa [R.target_index] using hLt
    let Vs : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' R.window
    have hVso : IsOpen Vs := (h2_sp_angInvCont R).isOpen_inter_preimage (h2_sp_srcOpen R) Metric.isOpen_ball
    have hVsSub : Vs ⊆ R.P.source ∩ Cs.V R.s := fun u hu => ⟨hu.1, by have h1 := R.in_source hu.2; rwa [(h2_sp_angInv R hu.1).2] at h1⟩
    have hAngq := h2_sp_ang R (R.in_parent hq)
    exact ⟨Vs, R.window, Us, Ut, hVso, Metric.isOpen_ball, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
      hVsSub, Subset.rfl, fun u hu => ⟨(h2_sp_ang R (R.in_parent hu)).1, by simpa [(h2_sp_ang R (R.in_parent hu)).2.1] using hu⟩,
      fun _ hu => hu.2,
      ⟨hLs'.1, hLs'.2.1, hLs'.2.2.1, (h2_cone_open hVso).1, (h2_cone_open hVso).2,
        fun _ hpt => hLs'.2.2.2.2.2.1 ⟨(hVsSub hpt.1).2, hpt.2⟩, fun pt hpt => hLs'.2.2.2.2.2.2 pt ⟨(hVsSub hpt.1).2, hpt.2⟩⟩,
      ⟨hLt'.1, hLt'.2.1, hLt'.2.2.1, (h2_cone_open Metric.isOpen_ball).1, (h2_cone_open Metric.isOpen_ball).2,
        fun _ hpt => hLt'.2.2.2.2.2.1 ⟨R.in_target hpt.1, hpt.2⟩, fun pt hpt => hLt'.2.2.2.2.2.2 pt ⟨R.in_target hpt.1, hpt.2⟩⟩⟩
  · have hFwdA : opModIsAnalytic 0 (h1SymbolCone Vt) (R.P.forward v.val) :=
      (R.P.spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Vs Vt hVso (fun _ hu => (hVs hu).1) hVto (hVt.trans R.in_parent) hMap).2.2.2.1 0 v.val v.property
    obtain ⟨hfR, hEq1, hEq2⟩ := hSlitAll R q hq Vs Vt hVso hVs hVto (fun _ hu => ⟨R.in_parent (hVt hu), R.in_target (hVt hu)⟩) hMap
      Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v hFwdA
    have hGlue := (hGlueAll R Vs Vt hVso (fun _ hu => (hVs hu).1) hVto hVt hMap hMapInv).1 0 v.val v.property
    refine ⟨hGlue.2.1, ?_⟩
    have hGerm : (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨FMod R.P.i R.P.j v.val, hGlue.2.1⟩⟩ : H1RootGermV1 O2 (h.base 0) R.P.j (h1RootOpMarkV1 It zt)) =
        Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨opModSmul (O2.coneFrame (h.base 0) / O1.coneFrame 0 / R.eta R.center) (R.P.forward v.val), hfR⟩⟩ :=
      Quot.sound ⟨Ut, h1SymbolCone Vt, Lt, ht, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, ⟨_, hfR⟩, ⟨_, hfR⟩, hGlue.1, fun _ _ _ => rfl, rfl⟩
    rw [hGerm]; exact ⟨hEq1, hEq2⟩

private lemma h2_opModGen0_an {W : Set ((ℂ × ℂ) × ℂ)} (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp only [opModGen0, ne_of_gt hd, ite_false],
    hWo.preimage ((((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd),
    fun _ hqt c hc => (hWc _ hqt).2 c hc, fun _ hqt => (hWc _ hqt).1, fun r => ?_, fun _ _ _ => ?_⟩
  · cases r with
    | zero => exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form, opModGen0]⟩
    | succ r => exact ⟨analyticOnNhd_const, fun _ _ _ _ => by
        simp [h3ModPiece, opModToH3Form, opModGen0]; split_ifs with h
        · omega
        · rfl⟩
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r qt _ => ?_⟩
    cases r with
    | zero => simp [opModToH3Form, opModGen0]
    | succ r =>
      have hne : (0 - ((r + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      simp only [opModToH3Form, opModGen0, hne, ite_false, norm_zero]; positivity

private lemma h2_rootTrans_self {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    {i : ι} {q : ℂ × ℂ} {t : ℂ} (hpt : (q, t) ∈ O.modDom x i) :
    O.rootTrans i i x (O.modPatch i).1 (O.modPatch i).2 q = 1 := by
  have hMod := h2_loc_mod hLoc
  have hOv : OpModOvPair O x i i (O.modDom x i) (O.modDom x i) :=
    ⟨(hMod.1 i).1, (hMod.1 i).2, fun _ h => h2_modDomOv_mem hO hLoc h (fun e => (e rfl).elim) (fun e => (e rfl).elim) (by rw [h2_p1p1Coord_refl]; exact h),
     (hMod.1 i).1, (hMod.1 i).2, fun _ h => h2_modDomOv_mem hO hLoc h (fun e => (e rfl).elim) (fun e => (e rfl).elim) (by rw [h2_p1p1Coord_refl]; exact h),
     fun _ h => by rw [h2_p1p1Coord_refl]; exact h⟩
  have hEq := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (O.modDom x i) 0 opModGen0 hOv (h2_opModGen0_an (hMod.1 i).1 (hMod.1 i).2)
  have hRt := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i q t (hOv.2.2.1 hpt)
  rw [← hRt]; exact hEq 0 (q, t) hpt

private lemma h2_transp_atlas {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x0 y0 : MPt} (hxy : x0 = y0)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => y0) r) :
    let C' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r := hxy.symm ▸ C
    C'.index = C.index ∧ C'.X = C.X ∧ C'.V = C.V ∧ C'.flat x0 = C.flat y0 ∧
    (h4RootSliceStandardAtV1 C → h4RootSliceStandardAtV1 C') ∧
    (∀ a (hx : x0 ∈ C'.X a) (hy : y0 ∈ C.X a) {i} (hi' : C'.index a = i) (hi : C.index a = i)
      p (hp' : p ∈ h1SymbolCone (C'.V a)) (hp : p ∈ h1SymbolCone (C.V a))
      U W (L' : OpModDomLiftsInto O x0 i U W) (L : OpModDomLiftsInto O y0 i U W) (hW : p ∈ W) (v : H1SymbolSection W),
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 C' hx hi') x0 (Set.mem_singleton _) p hp' (Quot.mk _ ⟨U, W, L', hW, v⟩) =
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hy hi) y0 (Set.mem_singleton _) p hp (Quot.mk _ ⟨U, W, L, hW, v⟩)) := by
  subst hxy; exact ⟨rfl, rfl, rfl, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

private lemma h2_same_index_read {Lam : ℂ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLoc : h4HasLocalSkyModuleDataV1 O x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    {a1 a2 : α} (ha1 : x ∈ C.X a1) (ha2 : x ∈ C.X a2) {i : ι} (hi1 : C.index a1 = i) (hi2 : C.index a2 = i)
    {V : Set H3ModQ} (hV1 : V ⊆ C.V a1) (hV2 : V ⊆ C.V a2) {U : Set F1PhasePt}
    (L : OpModDomLiftsInto O x i U (h1SymbolCone V)) {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone V)
    (v : H1SymbolSection (h1SymbolCone V)) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C ha1 hi1) x (Set.mem_singleton _) p ⟨hV1 hp.1, hp.2⟩ (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, v⟩) =
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C ha2 hi2) x (Set.mem_singleton _) p ⟨hV2 hp.1, hp.2⟩ (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, v⟩) := by
  subst hi1
  refine (h2_singleSlice_read_rep C ha1 rfl p ⟨hV1 hp.1, hp.2⟩ U (h1SymbolCone V) L hp v).trans
    (Eq.trans ?_ (h2_singleSlice_read_rep C ha2 hi2 p ⟨hV2 hp.1, hp.2⟩ U (h1SymbolCone V) L hp v).symm)
  have hMod := h2_loc_mod hLoc
  have hOv : OpModOvPair O x (C.index a1) (C.index a1) (h1SymbolCone V) (h1SymbolCone V) :=
    ⟨L.2.2.2.1, L.2.2.2.2.1,
     fun pt hpt => h2_modDomOv_mem hO hLoc (L.2.2.2.2.2.1 hpt) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (by rw [h2_p1p1Coord_refl]; exact L.2.2.2.2.2.1 hpt),
     L.2.2.2.1, L.2.2.2.2.1,
     fun pt hpt => h2_modDomOv_mem hO hLoc (L.2.2.2.2.2.1 hpt) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (by rw [h2_p1p1Coord_refl]; exact L.2.2.2.2.2.1 hpt),
     fun pt hpt => by rw [h2_p1p1Coord_refl]; exact hpt⟩
  have hTauAn := (h2_tauMod_an hMod (C.index a1) (C.index a1) _ _ hOv).2.2.2 0 v.val v.property
  have hTauEq := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.index a1) _ 0 v.val hOv v.property
  have hGeq : (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, v⟩ : H1RootGermV1 O x (C.index a1) p) =
      Quot.mk _ ⟨U, h1SymbolCone V, L, hp, ⟨O.tauMod x (C.index a1) (C.index a1) v.val, hTauAn⟩⟩ :=
    Quot.sound ⟨U, h1SymbolCone V, L, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, v, ⟨_, hTauAn⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree fun _ _ h => (hTauEq _ _ h).symm)⟩
  have hTauAn2 : opModIsAnalytic 0 (h1SymbolCone V) (O.tauMod x (C.index a1) (C.index a2) v.val) := by rw [hi2]; exact hTauAn
  have hAng := C.angular a1 a2 x ha1 ha2 U U (h1SymbolCone V) (h1SymbolCone V) (by rw [hi2]; exact hOv) L (hi2 ▸ L)
    (fun _ h => ⟨hV1 h.1, h.2⟩) (fun _ h => ⟨hV2 h.1, h.2⟩) p p (by rw [hi2, h2_p1p1Coord_refl]) hp hp ⟨hV1 hp.1, hp.2⟩ ⟨hV2 hp.1, hp.2⟩ v hTauAn2
  have hRt1 : O.rootTrans (C.index a1) (C.index a2) x (O.modPatch (C.index a1)).1 (O.modPatch (C.index a1)).2 p.1 = 1 := by
    rw [hi2]; exact h2_rootTrans_self hO hLoc (L.2.2.2.2.2.1 hp)
  have hGeq2 : (Quot.mk _ ⟨U, h1SymbolCone V, L, hp, ⟨O.tauMod x (C.index a1) (C.index a1) v.val, hTauAn⟩⟩ : H1RootGermV1 O x (C.index a1) p) =
      Quot.mk _ ⟨U, h1SymbolCone V, L, hp, ⟨O.tauMod x (C.index a1) (C.index a2) v.val, hTauAn2⟩⟩ :=
    Quot.sound ⟨U, h1SymbolCone V, L, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, ⟨_, hTauAn⟩, ⟨_, hTauAn2⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree fun _ _ _ => by dsimp only; rw [hi2])⟩
  rw [hGeq, hGeq2, hAng, hRt1, one_mul]

private lemma h2_germ_restrict {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L1 : OpModDomLiftsInto O x i U1 W1) (L2 : OpModDomLiftsInto O x i U2 W2)
    (hp1 : p ∈ W1) (hp2 : p ∈ W2) (hW : W2 ⊆ W1)
    (v1 : H1SymbolSection W1) (v2 : H1SymbolSection W2) (hEq : opModEqOn W2 v1.val v2.val) :
    (Quot.mk _ ⟨U1, W1, L1, hp1, v1⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U2, W2, L2, hp2, v2⟩ :=
  have hLi : OpModDomLiftsInto O x i (U1 ∩ U2) W2 := ⟨L1.1.inter L2.1,
    fun q hq c hc => ⟨L1.2.1 q hq.1 c hc, L2.2.1 q hq.2 c hc⟩, Set.inter_subset_left.trans L1.2.2.1,
    L2.2.2.2.1, L2.2.2.2.2.1, L2.2.2.2.2.2.1,
    fun pt hpt => ⟨(L2.2.2.2.2.2.2 pt hpt).1, (L1.2.2.2.2.2.2 pt (hW hpt)).2, (L2.2.2.2.2.2.2 pt hpt).2⟩⟩
  Quot.sound ⟨U1 ∩ U2, W2, hLi, hp2, Set.inter_subset_left, Set.inter_subset_right, hW, Subset.rfl, v2, v2, hEq, fun _ _ _ => rfl, rfl⟩

private lemma h2_win_bi {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) {q : H3ModQ} (hq : q ∈ R.window) :
    ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
      IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧ Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
      Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
      OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs) ∧ OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt) := by
  have hMod1 := h2_loc_mod (h2_localSkyData_at_zero hO1)
  let Vs := {z ∈ R.P.source ∩ Cs.V R.s | R.P.angleInv z ∈ R.window}
  have hVso : IsOpen Vs := h2_isOpen_iff
    (((h2_sp_angInvCont R).isOpen_inter_preimage (h2_sp_srcOpen R) Metric.isOpen_ball).inter (Cs.open_angle R.s))
    fun _ => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  refine ⟨Vs, R.window, O1.UOp R.P.i, O2.UOp R.P.j, hVso, Metric.isOpen_ball,
    ⟨⟨(h2_sp_ang R (R.in_parent hq)).1, R.in_source hq⟩, by rw [(h2_sp_ang R (R.in_parent hq)).2.1]; exact hq⟩,
    hq, fun _ h => h.1, Subset.rfl,
    fun u hu => ⟨⟨(h2_sp_ang R (R.in_parent hu)).1, R.in_source hu⟩, by rw [(h2_sp_ang R (R.in_parent hu)).2.1]; exact hu⟩,
    fun _ hz => hz.2,
    ⟨(hO1.1.1 R.P.i).1, (hO1.1.1 R.P.i).2, Subset.rfl, (h2_cone_open hVso).1, (h2_cone_open hVso).2,
      fun _ hpt => (h2_sp_srcSub R hpt.1.1.1 hpt.2).1.1,
      fun pt hpt => ⟨((hMod1.2.1 R.P.i pt.1 pt.2).mp (h2_sp_srcSub R hpt.1.1.1 hpt.2).1.1).2,
        hMod1.2.2.1 R.P.i pt (h2_sp_srcSub R hpt.1.1.1 hpt.2).1.1⟩⟩,
    ⟨(hO2.1.1 R.P.j).1, (hO2.1.1 R.P.j).2, Subset.rfl, (h2_cone_open Metric.isOpen_ball).1, (h2_cone_open Metric.isOpen_ball).2,
      fun _ hpt => (h2_sp_tgtSub R (R.in_parent hpt.1) hpt.2).1.1,
      fun pt hpt => ⟨((hMod2.2.1 R.P.j pt.1 pt.2).mp (h2_sp_tgtSub R (R.in_parent hpt.1) hpt.2).1.1).2,
        hMod2.2.2.1 R.P.j pt (h2_sp_tgtSub R (R.in_parent hpt.1) hpt.2).1.1⟩⟩⟩

private lemma h2_skyUniq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x) {s t : Bool} {q1 q2 : ℂ × ℂ}
    (h : AtlasSame O.OY O.phiY (O.Q x s t q1) (O.Q x s t q2)) : q1 = q2 := by
  have hr := h2_p1p1Same_eq_coord (hSky.2.1.1 s t q1 s t q2 h); rw [hr.2.2, h2_p1p1Coord_refl]

private lemma h2_mapUniq_src {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {q1 q1' q2 : ℂ × ℂ}
    (hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2))
    (hB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1') (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    q1 = q1' := by
  have hAt1 := h2_at hO1; have hAt2 := h2_at hO2
  rcases (h2_arr_invOfFwd hArr) _ _ hA with ⟨p2, hS2, hp2V, hI1⟩
  rcases (h2_arr_invOfFwd hArr) _ _ hB with ⟨p2', hS2', hp2V', hI2⟩
  exact h2_skyUniq (h2_loc_sky (h2_localSkyData_at_zero hO1))
    (h2_same_trans hAt1 (h2_same_symm hAt1 hI1)
      (h2_same_trans hAt1 ((h2_arr_fInv hArr).1 p2 p2' hp2V hp2V' (h2_same_trans hAt2 (h2_same_symm hAt2 hS2) hS2')) hI2))

private lemma h2_mapUniq_tgt {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {q1 q2 q2' : ℂ × ℂ}
    (hA : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2))
    (hB : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2')) :
    q2 = q2' := by
  have hAt1 := h2_at hO1; have hAt2 := h2_at hO2
  rcases hA with ⟨p1, hS1, hp1V, hF1⟩; rcases hB with ⟨p1', hS1', hp1V', hF2⟩
  exact h2_skyUniq hSky2 (h2_same_trans hAt2 (h2_same_symm hAt2 hF1)
    (h2_same_trans hAt2 ((h2_arr_f hArr).1 p1 p1' hp1V hp1V' (h2_same_trans hAt1 (h2_same_symm hAt1 hS1) hS1')) hF2))

private lemma h2_tgt1_of_src {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    {i : ι} {j : κ} {q1 q2 : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (hD : (q1, t) ∈ opCompModDsrcV2 O1 O2 h i j)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    (q2, 1) ∈ h4ModTgtAtV1 O1 O2 h 0 i j := by
  change (q2, 1) ∈ opCompModDtgtV2 O1 O2 h i j
  have h1 : (q1, 1) ∈ opCompModDsrcV2 O1 O2 h i j := by
    rw [← inv_mul_cancel₀ ht]; exact (h2_modDom_conic hO1 hO2 (h2_loc_mod hLoc2) i j (inv_ne_zero ht)).2 hD
  rcases h1.2 with ⟨q', hq', hM'⟩
  have hqeq := h2_mapUniq_tgt hO1 hO2 (h2_loc_sky hLoc2) hArr hM hM'; subst hqeq; exact ⟨hq', q1, h1.1, hM⟩

private lemma h2_win_angle_eq {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {i : ι} {j : κ} (hi : R.P.i = i) (hj : R.P.j = j) {q1 q2 : ℂ × ℂ}
    (hq : (![q2.1, q2.2] : H3ModQ) ∈ R.window)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q1) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2)) :
    (R.P.angle ![q2.1, q2.2] 0, R.P.angle ![q2.1, q2.2] 1) = q1 ∧ R.P.angle ![q2.1, q2.2] = ![q1.1, q1.2] := by
  subst hi; subst hj
  have heq := h2_mapUniq_src hO1 hO2 hArr (h2_sp_ang R (R.in_parent hq)).2.2 hM
  exact ⟨heq, funext fun | 0 => congrArg Prod.fst heq | 1 => congrArg Prod.snd heq⟩

private lemma h2_win_pair {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {i : ι} {j : κ} (hi : R.P.i = i) (hj : R.P.j = j)
    {Bs Bt : Set H3ModQ} (hBso : IsOpen Bs) (hBto : IsOpen Bt)
    (hBsSub : Bs ⊆ R.P.source) (hBtSub : Bt ⊆ R.window) (hAng : Set.MapsTo R.P.angle Bt Bs) :
    OpCompModPair O1 O2 h i j (h1SymbolCone Bs) (h1SymbolCone Bt) := by
  subst hi; subst hj
  exact ⟨(h2_cone_open hBso).1, (h2_cone_open hBso).2, fun _ hpt => h2_sp_srcSub R (hBsSub hpt.1) hpt.2,
    (h2_cone_open hBto).1, (h2_cone_open hBto).2, fun _ hpt => h2_sp_tgtSub R (R.in_parent (hBtSub hpt.1)) hpt.2,
    fun pt hpt => ⟨(R.P.angle ![pt.1.1, pt.1.2] 0, R.P.angle ![pt.1.1, pt.1.2] 1),
      ⟨by rw [h2_fin2_eta]; exact hAng hpt.1, hpt.2⟩, (h2_sp_ang R (R.in_parent (hBtSub hpt.1))).2.2⟩⟩

private lemma h2_lift_transp {ι : Type} {O : IndependentOperatorTuple ι} {x x' : MPt} {i i' : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} (hx : x = x') (hi : i = i') (L : OpModDomLiftsInto O x i U W) :
    OpModDomLiftsInto O x' i' U W := by subst hx; subst hi; exact L

private lemma h2_lift_uop_transp {ι : Type} {O : IndependentOperatorTuple ι} {x x' : MPt} {i i' : ι}
    {W : Set ((ℂ × ℂ) × ℂ)} (hx : x = x') (hi : i = i') (L : OpModDomLiftsInto O x i (O.UOp i) W) :
    OpModDomLiftsInto O x' i' (O.UOp i') W := by subst hx; subst hi; exact L

private lemma h2_cf_mul_full {u1 u1' u2 u2' ug k1 k1a k1b k2 k2a k2b k3 k3a k3b : ℂ}
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (hu1 : u1' = u1) (hu2 : u2' = u2) (hug : ug = u2 * u1)
    (he1a : k1a = k1) (he1b : k1b = k1) (he2a : k2a = k2) (he2b : k2b = k2) (he3a : k3a = k3) (he3b : k3b = k3) :
    (u2'⁻¹ * k3a / k2a) * (u1'⁻¹ * k2b / k1a) = ug⁻¹ * k3b / k1b := by
  subst hu1; subst hu2; subst hug; subst he1a; subst he1b; subst he2a; subst he2b; subst he3a; subst he3b
  rw [mul_inv]; field_simp [hk1, hk2]

private lemma h2_slit_chain_full {gT gT' gM gM' gS gS' νS νS' νM νM' νT νT' νT'' cf1 cf1' cf2 cf2' cf3 cf3' cf3'' r1c r2c r3c : ℂ}
    (hNuM : νM ≠ 0) (hCf1 : cf1 ≠ 0) (hCf2 : cf2 ≠ 0)
    (hT : gT = gT') (hM : gM' = gM) (hS : gS = gS') (hnS : νS = νS') (hnM : νM' = νM) (hnT : νT' = νT) (hnT'' : νT'' = νT)
    (hc1 : cf1' = cf1) (hc2 : cf2' = cf2) (hc3 : cf3' = cf3) (hc3'' : cf3'' = cf3) (hr : r2c * r1c = r3c)
    (hEq1 : gM' * νS' = ((cf2' / cf1) * r1c) * gS' * νM')
    (hEq2 : gT' * νM = ((cf3' / cf2) * r2c) * gM * νT') :
    gT * νS = ((cf3'' / cf1') * r3c) * gS * νT'' := by
  rw [hT, hS, hnS, hnT'', hc1, hc3'', ← hr]
  rw [hM, hnM, hc2] at hEq1
  rw [hnT, hc3] at hEq2
  apply mul_right_cancel₀ hNuM
  calc gT' * νS' * νM = (gT' * νM) * νS' := by ring
    _ = ((cf3 / cf2 * r2c) * (gM * νS')) * νT := by rw [hEq2]; ring
    _ = (cf3 / cf1 * (r2c * r1c)) * gS' * νT * νM := by rw [hEq1]; field_simp [hCf1, hCf2]

private lemma h2_slit_mark_full {gT gS νS νT cf1 cf1' cf3 ks ks' kt ui : ℂ}
    (hNuS : νS ≠ 0) (hCf1 : cf1 ≠ 0) (hKs1 : ks ≠ 0) (hcf1 : cf1' = cf1) (hks : ks' = ks)
    (hMain : gT * νS = ((cf3 / cf1') * (ui * kt / ks')) * gS * νT) (hSrc : gS = (ks' * cf1') * νS) :
    gT = ui * (kt * cf3) * νT := by
  subst hcf1; subst hks; apply mul_right_cancel₀ hNuS; rw [hMain, hSrc]; field_simp [hCf1, hKs1, hNuS]

private lemma h2_comp_slit
    {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ γ₁ γ₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype γ₁] [Fintype γ₃] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O2_pb : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃} {mid : Fin n → ι₂}
    {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {k1 : ι₁ → ι₂ → F1ZSym → F1ZSym} {F1 : ι₁ → ι₂ → OpModSec → OpModSec}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    {k2 : ι₂ → ι₃ → F1ZSym → F1ZSym} {F2 : ι₂ → ι₃ → OpModSec → OpModSec}
    {g : CalibratedAffineHom (Fin m) (Fin n)}
    {r1 : MPt → ι₁ → H3ModQ → Prop} {r2pb : MPt → ι₂ → H3ModQ → Prop} {r3x : MPt → ι₃ → H3ModQ → Prop}
    {k1' : MPt → Fin m → H3ModQ → Prop} {k3' : MPt → Fin n → H3ModQ → Prop}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1}
    {C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2_pb) (fun _ => (0 : MPt)) r2pb}
    {C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => h2.base 0) r3x}
    {C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) k1'}
    {C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => h2.base 0) k3'}
    {old1 : γ₁ → α₁} {old3 : γ₃ → α₃}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2_pb)
    (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hLoc3 : h4HasLocalSkyModuleDataV1 O3 (h2.base 0)) (hLoc3' : h4HasLocalSkyModuleDataV1 O3' (h2.base 0))
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (hRef3Near : h4IsOpRefinementNear O3 O3' p3 (h2.base 0))
    (h10 : h1.base 0 = 0) (hg0 : g.base 0 = h2.base 0)
    (h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb) rho1 E1 phi1 psi1 h1 s1)
    (h2Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho2 E2 phi2 psi2 h2 s2)
    (hSlit1 : ∀ R1 : H4RootedPhysicalSliceWindowV1 (h := h1) (k := k1) C1 (h10.symm ▸ C2_pb), h4GluedSliceWindowSlitMarkComparisonV1 R1 F1)
    (hSlit2 : ∀ R2 : H4RootedPhysicalSliceWindowV1 (h := h2) (k := k2) C2_pb C3_x3, h4GluedSliceWindowSlitMarkComparisonV1 R2 F2)
    (hP1 : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2_pb h1 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := h1) (k := k1) C1 (h10.symm ▸ C2_pb), P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hP2 : ∀ j k q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O2_pb O3 h2 0 j k →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := h2) (k := k2) C2_pb C3_x3, P.P.i = j ∧ P.P.j = k ∧ P.center = ![q.1, q.2])
    (hSame1 : (∀ a, C1.index (old1 a) = p1 (C1'.index a)) ∧ (∀ a, (0 : MPt) ∈ C1.X (old1 a) ∧ C1'.V a ⊆ C1.V (old1 a)) ∧
      (∀ s, C1'.flat s = C1.flat 0) ∧
      ∀ a s (hs : s ∈ C1'.X a) p (hp : p ∈ h1SymbolCone (C1'.V a)),
        ∃ (hs₀ : (0 : MPt) ∈ C1.X (old1 a)) (hp₀ : p ∈ h1SymbolCone (C1.V (old1 a)))
          (e : H1RootGermV1 O1' 0 (C1'.index a) p ≃ H1RootGermV1 O1 0 (C1.index (old1 a)) p),
          (∀ v, h1GermAngularReadV1 (C1'.line a) s hs p hp v = h1GermAngularReadV1 (C1.line (old1 a)) 0 hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O1' 0 (C1'.index a) p, ∃ L : OpModDomLiftsInto O1 0 (C1.index (old1 a)) v.U v.W, e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩))
    (hSame3 : (∀ b, C3_x3.index (old3 b) = p3 (C3'.index b)) ∧ (∀ b, h2.base 0 ∈ C3_x3.X (old3 b) ∧ C3'.V b ⊆ C3_x3.V (old3 b)) ∧
      (∀ s, C3'.flat s = C3_x3.flat (h2.base 0)) ∧
      ∀ b s (hs : s ∈ C3'.X b) p (hp : p ∈ h1SymbolCone (C3'.V b)),
        ∃ (hs₀ : h2.base 0 ∈ C3_x3.X (old3 b)) (hp₀ : p ∈ h1SymbolCone (C3_x3.V (old3 b)))
          (e : H1RootGermV1 O3' (h2.base 0) (C3'.index b) p ≃ H1RootGermV1 O3 (h2.base 0) (C3_x3.index (old3 b)) p),
          (∀ v, h1GermAngularReadV1 (C3'.line b) s hs p hp v = h1GermAngularReadV1 (C3_x3.line (old3 b)) (h2.base 0) hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O3' (h2.base 0) (C3'.index b) p, ∃ L : OpModDomLiftsInto O3 (h2.base 0) (C3_x3.index (old3 b)) v.U v.W, e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩))
    (hF3an : ∀ a b W_src W_tgt, OpCompModPair O1' O3' g a b W_src W_tgt → ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (F2 (mid b) (p3 b) (F1 (p1 a) (mid b) v)))
    (hModStep : ∀ a b pt3, pt3 ∈ opCompModDtgtV2 O1' O3' g a b → ∃ q2 : ℂ × ℂ,
      (q2, pt3.2) ∈ opCompModDtgtV2 O1 O2_pb h1 (p1 a) (mid b) ∩ opCompModDsrcV2 O2_pb O3 h2 (mid b) (p3 b) ∧
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2)
        (O3.Q (h2.base 0) (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 pt3.1) ∧
      ∀ q1, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
          (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1)
          (O3'.Q (h2.base 0) (O3'.modPatch b).1 (O3'.modPatch b).2 pt3.1) →
        AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
          (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1)
          (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2))
    (hUnitComp : ∀ a b (q1 q2 q3 : ℂ × ℂ),
      AtlasInChart O1'.OY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a →
      atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a ∈ g.Vsrc a →
      AtlasInChart O2_pb.OY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) →
      atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b) ∈ h2.Vsrc (mid b) →
      AtlasInChart O3'.OY (O3'.Q (h2.base 0) (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b →
      atlasCoord O3'.phiY (O3'.Q (h2.base 0) (O3'.modPatch b).1 (O3'.modPatch b).2 q3) b ∈ g.Vtgt b →
      AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY h1.Vsrc h1.f
        (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) →
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY h2.Vsrc h2.f
        (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (O3.Q (h2.base 0) (O3.modPatch (p3 b)).1 (O3.modPatch (p3 b)).2 q3) →
      g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) a) =
        h2.unit (mid b) (p3 b) (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch (mid b)).1 (O2_pb.modPatch (mid b)).2 q2) (mid b)) *
        h1.unit (p1 a) (mid b) (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (p1 a)).1 (O1.modPatch (p1 a)).2 q1) (p1 a))) :
    let F3 : Fin m → Fin n → OpModSec → OpModSec := fun a b => F2 (mid b) (p3 b) ∘ F1 (p1 a) (mid b)
    let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => k2 (mid b) (p3 b) ∘ k1 (p1 a) (mid b)
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := g) (k := k3) C1' (hg0.symm ▸ C3'),
      h4GluedSliceWindowSlitMarkComparisonV1 R F3 := by
  intro F3 k3 R; let x3 := h2.base 0
  have hLoc1 := h2_localSkyData_at_zero hO1; have hLoc2 := h2_localSkyData_at_zero hO2
  have hMod1 := h2_loc_mod hLoc1; have hMod2 := h2_loc_mod hLoc2; have hMod3 := h2_loc_mod hLoc3
  refine ⟨fun q hq => h2_win_bi hO1' hO3' (hg0.symm ▸ h2_loc_mod hLoc3') R hq,
    fun q hq Vs Vt hVso hVs hVto hVt hMa hMb Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  set a := R.P.i; set b := R.P.j; set i := p1 a; set j := mid b; set k := p3 b
  have hPrG := h2_win_pair R rfl rfl hVso hVto (fun _ h => (hVs h).1) hVt hMa
  have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (F3 a b v.val) := hF3an a b _ _ hPrG 0 v.val v.property
  refine ⟨hf, ?_⟩
  have hTgtG : ((q 0, q 1), 1) ∈ opCompModDtgtV2 O1' O3' g a b := h2_sp_tgtSub R (by rw [h2_fin2_eta]; exact R.in_parent hq) one_ne_zero
  rcases hModStep a b ((q 0, q 1), 1) hTgtG with ⟨q2, hD2, hM2', hF1'⟩
  rcases hP1 i j q2 hD2.1 with ⟨R1, h1i, h1j, h1c⟩
  rcases hP2 j k (q 0, q 1) (h2_tgt1_of_src hO2 hO3 h2Arr hLoc3 one_ne_zero hD2.2 hM2') with ⟨R2, h2i, h2j, h2c⟩
  have hR2c : R2.center = q := h2c.trans (h2_fin2_eta q)
  have hR1m : R1.center ∈ R1.window := Metric.mem_ball_self R1.positive_radius
  have hR2m : q ∈ R2.window := by rw [← hR2c]; exact Metric.mem_ball_self R2.positive_radius
  have hA2q : R2.P.angle q = R1.center := by rw [h1c, ← h2_fin2_eta q]; exact (h2_win_angle_eq hO2 hO3 h2Arr R2 h2i h2j (by rw [h2_fin2_eta]; exact hR2m) hM2').2
  have hA1q : R1.P.angle R1.center = R.P.angle q := by
    rw [h1c, ← h2_fin2_eta (R.P.angle q)]
    have hM : AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 (R.P.angle q 0, R.P.angle q 1)) (O3'.Q x3 (O3'.modPatch b).1 (O3'.modPatch b).2 (q 0, q 1)) := by
      rw [congrArg (fun x => O3'.Q x (O3'.modPatch b).1 (O3'.modPatch b).2 (q 0, q 1)) hg0.symm]; exact (h2_sp_ang R (R.in_parent hq)).2.2
    exact (h2_win_angle_eq hO1 hO2 h1Arr R1 h1i h1j (by rw [← h1c]; exact hR1m) (by rw [h10]; exact hF1' _ hM)).2
  have hT3 := h2_transp_atlas hg0 C3'; have hT1 := h2_transp_atlas h10 C2_pb
  let A0 := Vs ∩ R1.P.source ∩ C1.V R1.s ∩ C1.V (old1 R.s)
  let B0 := {w ∈ R1.window ∩ R2.P.source ∩ C2_pb.V R2.s ∩ C2_pb.V R1.t | R1.P.angle w ∈ A0}
  let Vt0 := {u ∈ Vt ∩ R2.window ∩ C3_x3.V R2.t ∩ C3_x3.V (old3 R.t) | R2.P.angle u ∈ B0}
  let Vm0 := {w ∈ B0 | R2.P.angleInv w ∈ Vt0}; let Vs0 := {z ∈ A0 | R1.P.angleInv z ∈ Vm0}
  have hA0o : IsOpen A0 := ((hVso.inter (h2_sp_srcOpen R1)).inter (C1.open_angle R1.s)).inter (C1.open_angle (old1 R.s))
  have hB0o : IsOpen B0 := h2_isOpen_iff ((((h2_sp_angCont R1).mono R1.in_parent).isOpen_inter_preimage Metric.isOpen_ball hA0o).inter (((h2_sp_srcOpen R2).inter (C2_pb.open_angle R2.s)).inter (C2_pb.open_angle R1.t)))
    fun _ => ⟨fun ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩ => ⟨⟨h1', h5'⟩, ⟨⟨h2', h3'⟩, h4'⟩⟩, fun ⟨⟨h1', h5'⟩, ⟨⟨h2', h3'⟩, h4'⟩⟩ => ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩⟩
  have hVt0o : IsOpen Vt0 := h2_isOpen_iff ((((h2_sp_angCont R2).mono R2.in_parent).isOpen_inter_preimage Metric.isOpen_ball hB0o).inter ((hVto.inter (C3_x3.open_angle R2.t)).inter (C3_x3.open_angle (old3 R.t))))
    fun _ => ⟨fun ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩ => ⟨⟨h2', h5'⟩, ⟨⟨h1', h3'⟩, h4'⟩⟩, fun ⟨⟨h2', h5'⟩, ⟨⟨h1', h3'⟩, h4'⟩⟩ => ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩⟩
  have hVm0o : IsOpen Vm0 := h2_isOpen_iff (((h2_sp_angInvCont R2).isOpen_inter_preimage (h2_sp_srcOpen R2) hVt0o).inter hB0o) fun _ => ⟨fun ⟨h1', h2'⟩ => ⟨⟨h1'.1.1.1.2, h2'⟩, h1'⟩, fun ⟨⟨_, h2'⟩, h1'⟩ => ⟨h1', h2'⟩⟩
  have hVs0o : IsOpen Vs0 := h2_isOpen_iff (((h2_sp_angInvCont R1).isOpen_inter_preimage (h2_sp_srcOpen R1) hVm0o).inter hA0o) fun _ => ⟨fun ⟨h1', h2'⟩ => ⟨⟨h1'.1.1.2, h2'⟩, h1'⟩, fun ⟨⟨_, h2'⟩, h1'⟩ => ⟨h1', h2'⟩⟩
  have hqVt : q ∈ Vt := by have h := ht.1; change ![((h1RootOpMarkV1 It zt).1).1, ((h1RootOpMarkV1 It zt).1).2] ∈ Vt at h; rw [hpt, h2_fin2_eta] at h; exact h
  have hqA0 : R.P.angle q ∈ A0 := ⟨⟨⟨hMa hqVt, by rw [← hA1q]; exact (h2_sp_ang R1 (R1.in_parent hR1m)).1⟩, by rw [← hA1q]; exact R1.in_source hR1m⟩, (hSame1.2.1 R.s).2 (R.in_source hq)⟩
  have hqB0 : R1.center ∈ B0 := ⟨⟨⟨⟨hR1m, by rw [← hA2q]; exact (h2_sp_ang R2 (R2.in_parent hR2m)).1⟩, by rw [← hA2q]; exact R2.in_source hR2m⟩, by rw [← hT1.2.2.1]; exact R1.in_target hR1m⟩, by rwa [hA1q]⟩
  have hqVt0 : q ∈ Vt0 := ⟨⟨⟨⟨hqVt, hR2m⟩, R2.in_target hR2m⟩, (hSame3.2.1 R.t).2 (by rw [← hT3.2.2.1]; exact R.in_target hq)⟩, by rwa [hA2q]⟩
  have hqVm0 : R1.center ∈ Vm0 := ⟨hqB0, by rw [← hA2q, (h2_sp_ang R2 (R2.in_parent hR2m)).2.1]; exact hqVt0⟩
  have hqVs0 : R.P.angle q ∈ Vs0 := ⟨hqA0, by rw [← hA1q, (h2_sp_ang R1 (R1.in_parent hR1m)).2.1]; exact hqVm0⟩
  have hL10 : OpModDomLiftsInto O1 0 R1.P.i (O1.UOp R1.P.i) (h1SymbolCone Vs0) :=
    ⟨(hO1.1.1 _).1, (hO1.1.1 _).2, Subset.rfl, (h2_cone_open hVs0o).1, (h2_cone_open hVs0o).2, fun _ hpt => (h2_sp_srcSub R1 hpt.1.1.1.1.2 hpt.2).1.1,
     fun pt hpt => ⟨((hMod1.2.1 _ _ _).mp (h2_sp_srcSub R1 hpt.1.1.1.1.2 hpt.2).1.1).2, hMod1.2.2.1 _ pt (h2_sp_srcSub R1 hpt.1.1.1.1.2 hpt.2).1.1⟩⟩
  have hL20m : ∀ pt ∈ h1SymbolCone Vm0, pt ∈ O2_pb.modDom 0 j := fun pt hpt => by rw [← h1j, congrArg (fun x => pt ∈ O2_pb.modDom x R1.P.j) h10.symm]; exact (h2_sp_tgtSub R1 (R1.in_parent hpt.1.1.1.1.1.1) hpt.2).1.1
  have hL20 : OpModDomLiftsInto O2_pb 0 j (O2_pb.UOp j) (h1SymbolCone Vm0) :=
    ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, Subset.rfl, (h2_cone_open hVm0o).1, (h2_cone_open hVm0o).2, hL20m,
     fun pt hpt => ⟨((hMod2.2.1 j _ _).mp (hL20m pt hpt)).2, hMod2.2.2.1 j pt (hL20m pt hpt)⟩⟩
  have hL20_1 := h2_lift_uop_transp h10.symm h1j.symm hL20; have hL20_0 := h2_lift_uop_transp rfl h1j.symm hL20; have hL20_2 := h2_lift_uop_transp rfl h2i.symm hL20
  have hL30m : ∀ pt ∈ h1SymbolCone Vt0, pt ∈ O3.modDom x3 k := fun pt hpt => by rw [← h2j]; exact (h2_sp_tgtSub R2 (R2.in_parent hpt.1.1.1.1.2) hpt.2).1.1
  have hL30_k : OpModDomLiftsInto O3 x3 k (O3.UOp k) (h1SymbolCone Vt0) :=
    ⟨(hO3.1.1 k).1, (hO3.1.1 k).2, Subset.rfl, (h2_cone_open hVt0o).1, (h2_cone_open hVt0o).2, hL30m,
     fun pt hpt => ⟨((hMod3.2.1 k _ _).mp (hL30m pt hpt)).2, hMod3.2.2.1 k pt (hL30m pt hpt)⟩⟩
  have hL30 := h2_lift_uop_transp rfl h2j.symm hL30_k
  let Im : F1ConeCoverIdx := ((false, false), false); let zm : F1QuadricPt := (1, q2.2, q2.1, q2.1 * q2.2)
  have hzm : zm ∈ f1SkyConeSlitDom Im := ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by ring⟩, fun h => not_le.mpr (zero_lt_one' ℝ) (by have h2' : (1 : ℂ).re ≤ 0 := h.2; rwa [Complex.one_re] at h2')⟩
  have hpm : h1RootOpMarkV1 Im zm = ((q2.1, q2.2), 1) := Prod.ext (Prod.ext (div_one q2.1) (div_one q2.2)) rfl
  let hv0 : H1SymbolSection (h1SymbolCone Vs0) := ⟨v.val, h2_mod_an_mono (W2 := h1SymbolCone Vs) (fun pt (h : pt ∈ h1SymbolCone Vs0) => (⟨h.1.1.1.1.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Vs ∧ pt.2 ≠ 0)) (h2_cone_open hVs0o).1 (h2_cone_open hVs0o).2 v.property⟩
  have hps0 : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs0 := ⟨by change ![((h1RootOpMarkV1 Is zs).1).1, ((h1RootOpMarkV1 Is zs).1).2] ∈ Vs0; rw [hps, h2_fin2_eta]; exact hqVs0, hs.2⟩
  have hpm0 : h1RootOpMarkV1 Im zm ∈ h1SymbolCone Vm0 := ⟨by change ![((h1RootOpMarkV1 Im zm).1).1, ((h1RootOpMarkV1 Im zm).1).2] ∈ Vm0; rw [hpm, ← h1c]; exact hqVm0, by rw [hpm]; exact one_ne_zero⟩
  have hpt0' : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt0 := ⟨by change ![((h1RootOpMarkV1 It zt).1).1, ((h1RootOpMarkV1 It zt).1).2] ∈ Vt0; rw [hpt, h2_fin2_eta]; exact hqVt0, ht.2⟩
  rcases (hSlit1 R1).2 R1.center hR1m Vs0 Vm0 hVs0o (fun _ h => ⟨h.1.1.1.2, h.1.1.2⟩) hVm0o (fun _ h => h.1.1.1.1.1)
    (fun w hw => ⟨hw.1.2, by rw [(h2_sp_ang R1 (R1.in_parent hw.1.1.1.1.1)).2.1]; exact hw⟩) (fun _ hz => hz.2)
    (O1.UOp R1.P.i) (O2_pb.UOp R1.P.j) hL10 hL20_1 Is Im zs zm hzs hzm (by rw [hps, hA1q]) (by rw [hpm, h1c]; rfl) hps0 hpm0 hv0 with ⟨hf1, hEq1, _⟩
  rcases (hSlit2 R2).2 q hR2m Vm0 Vt0 hVm0o (fun _ h => ⟨h.1.1.1.1.2, h.1.1.1.2⟩) hVt0o (fun _ h => h.1.1.1.2)
    (fun u hu => ⟨hu.2, by rw [(h2_sp_ang R2 (R2.in_parent hu.1.1.1.2)).2.1]; exact hu⟩) (fun _ hw => hw.2)
    (O2_pb.UOp R2.P.i) (O3.UOp R2.P.j) hL20_2 hL30 Im It zm zt hzm hzt (by rw [hpm, hA2q, h1c]; rfl) hpt hpm0 hpt0' ⟨F1 R1.P.i R1.P.j v.val, hf1⟩ with ⟨hf2, hEq2, _⟩
  clear hSlit1 hSlit2
  rcases hSame1.2.2.2 R.s 0 R.source_base (h1RootOpMarkV1 Is zs) ⟨(hVs hs.1).2, hs.2⟩ with ⟨hs0, _, e1, hE1r, hE1f⟩
  rcases hE1f ⟨Us, h1SymbolCone Vs, R.source_index ▸ Ls, hs, v⟩ with ⟨L1a, hE1a⟩
  have hSrcEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C1' R.source_base R.source_index) 0 (Set.mem_singleton _) (C1'.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C1 R1.source_base R1.source_index) 0 (Set.mem_singleton _) (C1.flat 0) Is zs ⟨hps0.1.1.1.2, hs.2⟩ (Quot.mk _ ⟨O1.UOp R1.P.i, h1SymbolCone Vs0, hL10, hps0, hv0⟩) := by
    simp only [h1GermSlitReadV1, hSame1.2.2.1 0]; congr 1
    have hi1' : C1.index (old1 R.s) = R1.P.i := (hSame1.1 R.s).trans (congrArg p1 R.source_index) |>.trans h1i.symm
    exact (h2_singleSlice_read_rep C1' R.source_base R.source_index _ _ Us _ Ls hs v).trans <|
      (hE1r _).trans <| (congrArg _ hE1a).trans <| (h2_singleSlice_read_rep_symm C1 hs0 hi1' _ _ _ _ _ _ _).trans <|
      (congrArg _ (h2_germ_restrict (hi1' ▸ L1a) hL10 hs hps0 (fun pt (h : pt ∈ h1SymbolCone Vs0) => (⟨h.1.1.1.1.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Vs ∧ pt.2 ≠ 0)) v hv0 (fun _ _ _ => rfl))).trans <|
      h2_same_index_read hO1 hLoc1 C1 hs0 R1.source_base hi1' R1.source_index (fun _ h => h.1.2) (fun _ h => h.1.1.2) hL10 hps0 hv0
  have hR1t0 : (0 : MPt) ∈ C2_pb.X R1.t := (congrArg (fun x => x ∈ C2_pb.X R1.t) h10).mp ((congrArg (fun S => h1.base 0 ∈ S) (congrFun hT1.2.1 R1.t)).mp R1.target_base)
  have hR1tIdx : C2_pb.index R1.t = R1.P.j := (congrFun hT1.1 R1.t).symm.trans R1.target_index
  have hMidEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h10.symm ▸ C2_pb) R1.target_base R1.target_index) (h1.base 0) (Set.mem_singleton _) ((h10.symm ▸ C2_pb).flat (h1.base 0)) Im zm ⟨R1.in_target hpm0.1.1.1.1.1.1, hpm0.2⟩ (Quot.mk _ ⟨O2_pb.UOp R1.P.j, h1SymbolCone Vm0, hL20_1, hpm0, ⟨F1 R1.P.i R1.P.j v.val, hf1⟩⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C2_pb R2.source_base R2.source_index) 0 (Set.mem_singleton _) (C2_pb.flat 0) Im zm ⟨hpm0.1.1.1.1.2, hpm0.2⟩ (Quot.mk _ ⟨O2_pb.UOp R2.P.i, h1SymbolCone Vm0, hL20_2, hpm0, ⟨F1 R1.P.i R1.P.j v.val, hf1⟩⟩) := by
    simp only [h1GermSlitReadV1, hT1.2.2.2.1]; congr 1
    have hT1r := hT1.2.2.2.2.2 R1.t R1.target_base hR1t0 R1.target_index hR1tIdx (h1RootOpMarkV1 Im zm) ⟨R1.in_target hpm0.1.1.1.1.1.1, hpm0.2⟩ ⟨by rw [← hT1.2.2.1]; exact R1.in_target hpm0.1.1.1.1.1.1, hpm0.2⟩ (O2_pb.UOp R1.P.j) (h1SymbolCone Vm0) hL20_1 hL20_0 hpm0 ⟨F1 R1.P.i R1.P.j v.val, hf1⟩
    have hS_eq : ∀ {i1 i2 : ι₂} (_ : i1 = i2) (hI1 : C2_pb.index R1.t = i1) (hI2 : C2_pb.index R2.s = i2)
        (L1 : OpModDomLiftsInto O2_pb 0 i1 (O2_pb.UOp i1) (h1SymbolCone Vm0)) (L2 : OpModDomLiftsInto O2_pb 0 i2 (O2_pb.UOp i2) (h1SymbolCone Vm0))
        (hp1 : h1RootOpMarkV1 Im zm ∈ h1SymbolCone (C2_pb.V R1.t)) (hp2 : h1RootOpMarkV1 Im zm ∈ h1SymbolCone (C2_pb.V R2.s)),
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 C2_pb hR1t0 hI1) 0 (Set.mem_singleton _) (h1RootOpMarkV1 Im zm) hp1 (Quot.mk _ ⟨O2_pb.UOp i1, h1SymbolCone Vm0, L1, hpm0, ⟨F1 R1.P.i R1.P.j v.val, hf1⟩⟩) =
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 C2_pb R2.source_base hI2) 0 (Set.mem_singleton _) (h1RootOpMarkV1 Im zm) hp2 (Quot.mk _ ⟨O2_pb.UOp i2, h1SymbolCone Vm0, L2, hpm0, ⟨F1 R1.P.i R1.P.j v.val, hf1⟩⟩) := by
      rintro i1 _ rfl hI1 hI2 L1 L2 hp1 hp2
      exact h2_same_index_read hO2 hLoc2 C2_pb hR1t0 R2.source_base hI1 hI2 (fun _ h => h.1.1.2) (fun _ h => h.1.1.1.2) L1 hpm0 ⟨F1 R1.P.i R1.P.j v.val, hf1⟩
    exact hT1r.trans (hS_eq (h1j.trans h2i.symm) hR1tIdx R2.source_index hL20_0 hL20_2 _ _)
  have hRt3 : x3 ∈ C3'.X R.t := (congrArg (fun x => x ∈ C3'.X R.t) hg0).mp ((congrArg (fun S => g.base 0 ∈ S) (congrFun hT3.2.1 R.t)).mp R.target_base)
  have hRtIdx : C3'.index R.t = b := (congrFun hT3.1 R.t).symm.trans R.target_index
  have hLt3 := h2_lift_transp hg0 rfl Lt
  rcases hSame3.2.2.2 R.t x3 hRt3 (h1RootOpMarkV1 It zt) ⟨by rw [← hT3.2.2.1]; exact R.in_target (hVt ht.1), ht.2⟩ with ⟨ht0', _, e3, hE3r, hE3f⟩
  rcases hE3f ⟨Ut, h1SymbolCone Vt, hRtIdx ▸ hLt3, ht, ⟨F3 a b v.val, hf⟩⟩ with ⟨L3a, hE3a⟩
  have hTgtEq : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hg0.symm ▸ C3') R.target_base R.target_index) (g.base 0) (Set.mem_singleton _) ((hg0.symm ▸ C3').flat (g.base 0)) It zt ⟨R.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨F3 a b v.val, hf⟩⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C3_x3 R2.target_base R2.target_index) x3 (Set.mem_singleton _) (C3_x3.flat x3) It zt ⟨R2.in_target hpt0'.1.1.1.1.2, ht.2⟩ (Quot.mk _ ⟨O3.UOp R2.P.j, h1SymbolCone Vt0, hL30, hpt0', ⟨F2 R2.P.i R2.P.j (F1 R1.P.i R1.P.j v.val), hf2⟩⟩) := by
    simp only [h1GermSlitReadV1, hT3.2.2.2.1, hSame3.2.2.1 (h2.base 0)]; congr 1
    have hi3' : C3_x3.index (old3 R.t) = R2.P.j := (hSame3.1 R.t).trans (congrArg p3 hRtIdx) |>.trans h2j.symm
    have hT3r := hT3.2.2.2.2.2 R.t R.target_base hRt3 R.target_index hRtIdx (h1RootOpMarkV1 It zt) ⟨R.in_target (hVt ht.1), ht.2⟩ ⟨by rw [← hT3.2.2.1]; exact R.in_target (hVt ht.1), ht.2⟩ Ut (h1SymbolCone Vt) Lt hLt3 ht ⟨F3 a b v.val, hf⟩
    have hS3r := h2_singleSlice_read_rep C3' hRt3 hRtIdx (h1RootOpMarkV1 It zt) ⟨by rw [← hT3.2.2.1]; exact R.in_target (hVt ht.1), ht.2⟩ Ut (h1SymbolCone Vt) hLt3 ht ⟨F3 a b v.val, hf⟩
    exact hT3r.trans <| hS3r.trans <| (hE3r _).trans <| (congrArg _ hE3a).trans <|
      (h2_singleSlice_read_rep_symm C3_x3 ht0' hi3' _ _ _ _ _ _ _).trans <|
      (congrArg _ (h2_germ_restrict (hi3' ▸ L3a) hL30 ht hpt0' (fun pt (h : pt ∈ h1SymbolCone Vt0) => (⟨h.1.1.1.1.1, h.2⟩ : ![pt.1.1, pt.1.2] ∈ Vt ∧ pt.2 ≠ 0)) ⟨F3 a b v.val, hf⟩ ⟨F2 R2.P.i R2.P.j (F1 R1.P.i R1.P.j v.val), hf2⟩ (fun _ _ _ => by simp only [F3, Function.comp_apply, h1i, h1j, h2i, h2j]; rfl))).trans <|
      h2_same_index_read hO3 hLoc3 C3_x3 ht0' R2.target_base hi3' R2.target_index (fun _ h => h.1.2) (fun _ h => h.1.1.2) hL30 hpt0' ⟨F2 R2.P.i R2.P.j (F1 R1.P.i R1.P.j v.val), hf2⟩
  have hCf1 : O1.coneFrame 0 ≠ 0 := by rcases h2_mod hO1 with ⟨W, hWn, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩; exact hne 0 (mem_of_mem_nhds hWn)
  have hCf2 : O2_pb.coneFrame 0 ≠ 0 := by rcases h2_mod hO2 with ⟨W, hWn, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩; exact hne 0 (mem_of_mem_nhds hWn)
  have hqAngleSrc : ((R.P.angle q 0, R.P.angle q 1), (1 : ℂ)) ∈ h4ModSrcAtV1 O1' O3' g 0 a b :=
    h2_sp_srcSub R (by rw [h2_fin2_eta]; exact (hVs (by have h := hs.1; change ![((h1RootOpMarkV1 Is zs).1).1, ((h1RootOpMarkV1 Is zs).1).2] ∈ Vs at h; rw [hps, h2_fin2_eta] at h; exact h)).1) one_ne_zero
  have hKs1 : O1.skyFrame 0 i (R.P.angle q 0, R.P.angle q 1) ≠ 0 := (h2_skyFrame_ne hMod1 i _ ((h2_ref_near_zero hRef1).self_of_nhds.2.2.1 a hqAngleSrc.1.1)).2
  have hKs2 : O2_pb.skyFrame 0 j q2 ≠ 0 := (h2_skyFrame_ne hMod2 j _ (by have h := hD2.1.1.1; rwa [h10] at h)).2
  have hCalIn : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) :=
    ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by change (1 : ℂ) * 0 = 0 * 0; rw [mul_zero, mul_zero]⟩, fun h => not_le.mpr (zero_lt_one' ℝ) (by have h2' : (1 : ℂ).re ≤ 0 := h.2; rwa [Complex.one_re] at h2')⟩
  have hNuM : h1ProjectiveFlatReadV1 (C2_pb.flat 0) Im zm ≠ 0 := div_ne_zero ((C2_pb.flat_iso 0 ⟨R2.s, R2.source_base⟩).2.1 Im zm hzm) ((C2_pb.flat_iso 0 ⟨R2.s, R2.source_base⟩).2.1 ((false, false), false) f1CalibratedConePt hCalIn)
  have hNuS : h1ProjectiveFlatReadV1 (C1'.flat 0) Is zs ≠ 0 := by rw [hSame1.2.2.1 0]; exact div_ne_zero ((C1.flat_iso 0 ⟨R1.s, R1.source_base⟩).2.1 Is zs hzs) ((C1.flat_iso 0 ⟨R1.s, R1.source_base⟩).2.1 ((false, false), false) f1CalibratedConePt hCalIn)
  have hTgtG1 := hTgtG.1; dsimp only [opCompModDtgt] at hTgtG1; rw [hg0] at hTgtG1
  have hUeq : g.unit a b (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 (R.P.angle q 0, R.P.angle q 1)) a) =
      h2.unit j k (atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j).1 (O2_pb.modPatch j).2 q2) j) *
      h1.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (R.P.angle q 0, R.P.angle q 1)) i) :=
    hUnitComp a b (R.P.angle q 0, R.P.angle q 1) q2 (q 0, q 1) hqAngleSrc.1.2.1 hqAngleSrc.1.2.2.1
      hD2.2.1.2.1 hD2.2.1.2.2.1 hTgtG1.2.1 (by have h := hTgtG1.2.2.2.1; rwa [h2_recovers _ one_ne_zero] at h)
      (hF1' (R.P.angle q 0, R.P.angle q 1) (by rw [congrArg (fun x => O3'.Q x (O3'.modPatch b).1 (O3'.modPatch b).2 (q 0, q 1)) hg0.symm]; exact (h2_sp_ang R (R.in_parent hq)).2.2)) hM2'
  have hCfR : R2.contactFactor q * R1.contactFactor R1.center = R.contactFactor q := by
    have h1c' : (R1.center 0, R1.center 1) = q2 := by rw [h1c]; rfl
    exact h2_cf_mul_full hKs1 hKs2 (by rw [h1i, h1j, hA1q]) (by rw [h2i, h2j, hA2q, h1c']) hUeq
      (by rw [h1i, hA1q]) ((h2_ref_near_zero hRef1).self_of_nhds.2.2.2.2.2 a _)
      (by rw [h2i, hA2q, h1c']) (by rw [h1j, h1c']; exact congrArg (fun x => O2_pb.skyFrame x j q2) h10)
      (by rw [h2j]) ((congrArg (fun x => O3'.skyFrame x b (q 0, q 1)) hg0).trans (hRef3Near.self_of_nhds.2.2.2.2.2 b _))
  have hMain : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hg0.symm ▸ C3') R.target_base R.target_index) (g.base 0) (Set.mem_singleton _) ((hg0.symm ▸ C3').flat (g.base 0)) It zt ⟨R.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨F3 a b v.val, hf⟩⟩) * h1ProjectiveFlatReadV1 (C1'.flat 0) Is zs =
      ((O3'.coneFrame (g.base 0) / O1'.coneFrame 0) * R.contactFactor q) * h1GermSlitReadV1 (h4SingleRootSliceLineV1 C1' R.source_base R.source_index) 0 (Set.mem_singleton _) (C1'.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) * h1ProjectiveFlatReadV1 ((hg0.symm ▸ C3').flat (g.base 0)) It zt :=
    h2_slit_chain_full hNuM hCf1 hCf2 hTgtEq hMidEq hSrcEq
      (congrArg (fun f => h1ProjectiveFlatReadV1 f Is zs) (hSame1.2.2.1 0))
      (congrArg (fun f => h1ProjectiveFlatReadV1 f Im zm) hT1.2.2.2.1) rfl
      ((congrArg (fun f => h1ProjectiveFlatReadV1 f It zt) hT3.2.2.2.1).trans (congrArg (fun f => h1ProjectiveFlatReadV1 f It zt) (hSame3.2.2.1 x3)))
      (congrFun hRef1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0) (congrArg O2_pb.coneFrame h10) rfl
      ((congrArg O3'.coneFrame hg0).trans (congrFun hRef3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x3)) hCfR hEq1 hEq2
  refine ⟨hMain, fun hSrcMark => ?_⟩
  rw [hps, hpt]; dsimp only [H4RootedPhysicalSliceWindowV1.contactFactor] at hMain
  exact h2_slit_mark_full hNuS hCf1 hKs1 (congrFun hRef1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0) ((h2_ref_near_zero hRef1).self_of_nhds.2.2.2.2.2 a _) hMain (by rwa [hps] at hSrcMark)

/-- Proof of S2 Helper H2c (`T_h_4c2c_moving_comp_slit_helper_v1`). -/
theorem S_h_4c2c_moving_comp_slit_helper_v1_v1
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1) :
    T_h_4c2c_moving_comp_slit_helper_v1 := by
  dsimp only [T_h_4c2c_moving_comp_slit_helper_v1]
  intro Lam ι₁ ι₂ ι₃ α₁ α₂ α₃ γ₁ γ₃ _ _ _ _ _ m n O1 O2 O3 O1' O3' p1 p3 mid rho2 rho3
    E2 E3 phi2 psi2 phi3 psi3 c1 h2 s2 k2 T2 F2 g s3 r1 r2x r2pb r3x k1' k3'
    C1 C2_x2 C2_pb C3_x3 C1' C3' old1 old3 hg0
    hO1 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near
    hStd1 hStd2_pb hStd3 hr1 hr2pb hr3x hk1' hk3' hFl1 hFl2_pb hFl3 hTransp hSame1 hSame3
    hc1 h2Arr hk2 hT2 hF2src hgArr hgSrc0 hgTgt0 hk3Sh hT3C2 hF3an hModStep hUnitComp
  let O2_pb := h4ReindexPointV1 O2 c1.affHom.base
  let x3 := h2.base 0
  let c1_pb : OpPhysicalComparison ι₁ ι₂ := ⟨{ c1.affHom with base := id }, 1, c1.kOp, c1.TOp, c1.FMod⟩
  have hc1_pb := h2_c1_pb_rooted hTransp hc1
  have hLoc1 := h2_localSkyData_at_zero hO1
  have hLoc2_pb := h2_localSkyData_at_zero hO2_pb
  have hLoc1' := h2_localSkyData_at_zero hO1'
  have hM1 : h4HasSliceGluedModuleMapsV1 O1 O2_pb c1_pb.affHom c1.kOp c1.TOp C1 C2_pb :=
    hGluing O1 O2_pb c1_pb.affHom 1 c1.kOp hO1 hO2_pb hc1_pb.1 hc1_pb.2.2.2.2.1 hc1_pb.1.1.continuousAt
      hc1_pb.1.2.2.2.2.2.2.2.2.2.2.2.2.2 hLoc1 hLoc2_pb
      (fun s t u => let ⟨i, h1, h2', hi⟩ := (h2_loc_mod hLoc1).2.2.2.1 s t u; ⟨i, h1, h2', hi, hc1_pb.2.2.1 _ _ _ i hi⟩)
      (fun s t u => let ⟨j, h1, h2', hj⟩ := (h2_loc_mod hLoc2_pb).2.2.2.1 s t u; ⟨j, h1, h2', hj, (hc1_pb.2.2.2.1 _ _ _ j hj).1⟩)
      c1.TOp hc1_pb.2.2.2.2.2.1 C1 C2_pb hStd1 hStd2_pb
      (fun i _ q hq => hr1 i ![q.1, q.2] hq.1.1) (fun _ j q hq => hr2pb j ![q.1, q.2] hq.1.1) hFl1 hFl2_pb
  have hSlit1 : ∀ R1 : H4RootedPhysicalSliceWindowV1 (h := c1_pb.affHom) (k := c1.kOp) C1 C2_pb,
      h4GluedSliceWindowSlitMarkComparisonV1 R1 c1.FMod :=
    (hSlitProp hO1 hO2_pb hLoc2_pb hc1_pb).1
  have h2Pair : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3 ∧
      (∀ R2 : H4RootedPhysicalSliceWindowV1 (h := h2) (k := k2) C2_pb C3_x3,
        h4GluedSliceWindowSlitMarkComparisonV1 R2 F2) := by
    rcases hF2src with ⟨M2, hF2eq⟩ | hc2_x2
    · subst hF2eq; exact ⟨M2, h2_glued_slitMark_all M2⟩
    · have M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 h2 k2 T2 C2_pb C3_x3 :=
        hGluing O2_pb O3 h2 s2 k2 hO2_pb hO3 h2Arr hk2 h2Arr.1.continuousAt
          h2Arr.2.2.2.2.2.2.2.2.2.2.2.2.2 hLoc2_pb hLoc3
          (fun s t u => let ⟨j, h1, h2', hj⟩ := (h2_loc_mod hLoc2_pb).2.2.2.1 s t u; ⟨j, h1, h2', hj, hc2_x2.2.2.1 _ _ _ j hj⟩)
          (fun s t u => let ⟨k, h1, h2', hk⟩ := (h2_loc_mod hLoc3).2.2.2.1 s t u; ⟨k, h1, h2', hk, (hc2_x2.2.2.2.1 _ _ _ k hk).1⟩)
          T2 hT2 C2_pb C3_x3 hStd2_pb hStd3
          (fun j _ q hq => hr2pb j ![q.1, q.2] hq.1.1) (fun _ k q hq => hr3x k ![q.1, q.2] hq.1.1) hFl2_pb hFl3
      exact ⟨M2, (hSlitProp hO2_pb hO3 hLoc3 hc2_x2).1⟩
  rcases h2Pair with ⟨hM2, hSlit2⟩
  have ⟨_, _, _, _, hP1, _⟩ := hM1
  have ⟨_, _, _, _, hP2, _⟩ := hM2
  have hSlit3 := h2_comp_slit hO1 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near rfl hg0 hc1_pb.1 h2Arr
    hSlit1 hSlit2 hP1 hP2
    ⟨hSame1.1, hSame1.2.1, hSame1.2.2.2.2.1, fun a s hs p hp => let ⟨hs0, hp0, e, h1, h2', _⟩ := hSame1.2.2.2.2.2.2.2.2 a s hs p hp; ⟨hs0, hp0, e, h1, h2'⟩⟩
    ⟨hSame3.1, hSame3.2.1, hSame3.2.2.2.2.1, fun b s hs p hp => let ⟨hs0, hp0, e, h1, h2', _⟩ := hSame3.2.2.2.2.2.2.2.2 b s hs p hp; ⟨hs0, hp0, e, h1, h2'⟩⟩
    hF3an hModStep hUnitComp
  have hStd1' : h4RootSliceStandardAtV1 C1' := fun a _ W hWo hWs => by
    rw [hSame1.2.2.2.1 a 0]; exact hStd1 (old1 a) (hSame1.2.1 a).1 W hWo (hWs.trans (hSame1.2.1 a).2)
  have hStd3' : h4RootSliceStandardAtV1 (hg0.symm ▸ C3') := (h2_transp_atlas hg0 C3').2.2.2.2.1
    fun b _ W hWo hWs => by rw [hSame3.2.2.2.1 b x3]; exact hStd3 (old3 b) (hSame3.2.1 b).1 W hWo (hWs.trans (hSame3.2.1 b).2)
  have hFl1' : C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 := by
    rw [hSame1.2.2.2.2.1 0, congrFun hRef1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0]; exact hFl1
  have hFl3' : (hg0.symm ▸ C3').flat (g.base 0) ((false, false), false) f1CalibratedConePt = O3'.coneFrame (g.base 0) := by
    rw [(h2_transp_atlas hg0 C3').2.2.2.1, hSame3.2.2.2.2.1 x3, hg0, congrFun hRef3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x3]; exact hFl3
  have hM3 : h4HasSliceGluedModuleMapsV1 O1' O3' g (fun a b => k2 (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b))
      (fun a1 a2 b1 b2 => f1ZProd 0 0 (k2 (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2))) (T2 (mid b1) (mid b2) (p3 b1) (p3 b2)))
      C1' (hg0.symm ▸ C3') :=
    hGluing O1' O3' g s3 _ hO1' hO3' hgArr hk3Sh hgArr.1.continuousAt hgArr.2.2.2.2.2.2.2.2.2.2.2.2.2
      hLoc1' (hg0.symm ▸ hLoc3')
      (fun s t u => let ⟨a, h1, h2', ha⟩ := (h2_loc_mod hLoc1').2.2.2.1 s t u; ⟨a, h1, h2', ha, hgSrc0 _ _ _ a ha⟩)
      (fun s t u => by rw [hg0]; let ⟨b, h1, h2', hb⟩ := (h2_loc_mod hLoc3').2.2.2.1 s t u; exact ⟨b, h1, h2', hb, hgTgt0 _ _ _ b hb⟩)
      _ hT3C2 C1' (hg0.symm ▸ C3') hStd1' hStd3'
      (fun a _ q hq => hk1' a ![q.1, q.2] hq.1.1)
      (fun _ b q hq => by rw [hg0]; exact hk3' b ![q.1, q.2] (by rw [← hg0]; exact hq.1.1))
      hFl1' hFl3'
  rcases hM3 with ⟨cov3, _, _, hCov3, _⟩
  exact ⟨cov3, hCov3, hSlit3⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
