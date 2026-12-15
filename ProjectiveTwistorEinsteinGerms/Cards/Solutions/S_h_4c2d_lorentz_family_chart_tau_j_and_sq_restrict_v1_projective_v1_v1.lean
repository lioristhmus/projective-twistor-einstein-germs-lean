module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_tau_j_norm_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_b_semi_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_mark_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

/-! # Proof of `T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1` (copy of the registered
S3.3b2c2 proof; only the final assembly is applied to every open `Ω'' ⊆ Ω_fin`). -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private abbrev s33c2SwapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
private abbrev s33c2SwapConj (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])
private abbrev s33c2ConjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

private lemma s33c2_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33c2_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma s33c2_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s33c2_conjVec_invol p.1) (star_star p.2)
private lemma s33c2_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) := (s33c2_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
private lemma s33c2_conjAng_invol (q : H3ModQ) : s33c2ConjAng (s33c2ConjAng q) = q := by ext i; fin_cases i <;> simp [s33c2ConjAng]
private lemma s33c2_conjAng_cont : Continuous s33c2ConjAng := continuous_pi fun i => by fin_cases i <;> exact Complex.continuous_conj.comp (continuous_apply _)
private lemma s33c2_vec2_eta (q : H3ModQ) : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
private lemma s33c2_vec2_mem_ball {q : H3ModQ} {r : ℝ} (hr : 0 < r) : ![q 0, q 1] ∈ Metric.ball q r := by rw [s33c2_vec2_eta]; exact Metric.mem_ball_self hr
private lemma s33c2_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by funext d q t; simp [opModSecConj, conjAngular]
private lemma s33c2_p2c_c2p (y : P9Pt) (t : ℂ) (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma s33c2_c2p_snd0 (y : P9Pt) (t : ℂ) : (f1ContactToPhase y t).2 0 = t := rfl
private lemma s33c2_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k) (S : Set (H1PassiveParameterV1 k)) (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k), IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · exact ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s33c2_conjParam_cont), ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩,
      fun _ hp => hp.1, fun _ => by ext p; simp [Set.mem_preimage, s33c2_conjParam_invol, and_comm]⟩
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩
private lemma s33c2_shrink (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1) {ι : Type} {O : IndependentOperatorTuple ι} {j : ι}
    {q0 : ℂ × ℂ} {V : Set H3ModQ} {rZ rTh : ℝ} {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (h : H1ChosenStraighteningV1 O 0 j q0 V rZ rTh phi_st straight iso isoInv) (qc : H3ModQ) {r rZ' rTh' : ℝ}
    (hr : 0 < r) (hsub : Metric.ball qc r ⊆ V) (hZ : 0 < rZ') (hZle : rZ' ≤ rZ) (hTh : 0 < rTh') (hThle : rTh' ≤ rTh) :
    H1ChosenStraighteningV1 O 0 j (qc 0, qc 1) (Metric.ball qc r) rZ' rTh' phi_st straight iso isoInv :=
  hC2a.2.1.2 h Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (show (![(qc 0, qc 1).1, (qc 0, qc 1).2] : H3ModQ) ∈ Metric.ball qc r from s33c2_vec2_mem_ball (q := qc) hr) hsub hZ hZle hTh hThle
private lemma s33c2_h1SymbolCone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
private lemma s33c2_h1SymbolCone_conic (V : Set H3ModQ) :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V := fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
private lemma s33c2_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ} (hV : V₁ ⊆ V₂) (hrZ : rZ₁ ≤ rZ₂) (hrTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ := fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hrZ, h1.trans_le hrTh, h2.trans_le hrTh⟩
private lemma s33c2_h3Tube_lam0_mem {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ} {t : ℂ} (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) : (![0, q 0, q 1], ![t, 0, 0]) ∈ h3Tube V rZ rTh := by
  refine ⟨ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have : h3BaseQ (![0, q 0, q 1], ![t, 0, 0]) = q := by ext i; fin_cases i <;> rfl
  rwa [this]
private lemma s33c2_opModIsAnalytic_mono {d : ℤ} {W₁ W₂ : Set ((ℂ × ℂ) × ℂ)} (h1o : IsOpen W₁) (h1c : ∀ pt ∈ W₁, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W₁) (hSub : W₁ ⊆ W₂) {v : OpModSec} (hv : opModIsAnalytic d W₂ v) : opModIsAnalytic d W₁ v :=
  ⟨fun k hk x hx => hv.1 k hk x (hSub hx), h1o.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd),
   fun _ hqt c hc => (h1c _ hqt).2 c hc, fun _ hqt => (h1c _ hqt).1,
   fun r => ⟨(hv.2.2.2.2.1 r).1.mono (fun _ h => hSub h), fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
   fun K hKc hKs => hv.2.2.2.2.2 K hKc (hKs.trans fun _ h => hSub h)⟩
private lemma s33c2_opModEqOn_conj {V : Set H3ModQ} {v₁ v₂ : OpModSec} (hEq : opModEqOn (h1SymbolCone V) v₁ v₂) : opModEqOn (h1SymbolCone (s33c2ConjAng ⁻¹' V)) (opModSecConj v₁) (opModSecConj v₂) := fun d x hx => by
  simp only [opModSecConj]; congr 1; exact hEq d (conjAngular x.1, star x.2) ⟨by simpa [conjAngular, s33c2ConjAng] using hx.1, star_ne_zero.mpr hx.2⟩
private lemma s33c2_h4Joint_mono {k : ℕ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} {V₁ V₂ : Set H3ModQ} {d : ℤ} {v : H1PassiveParameterV1 k → OpModSec} (hV1o : IsOpen V₁) (hΩ : Ω₁ ⊆ Ω₂) (hV : V₁ ⊆ V₂) (hv : h4JointModuleFamilyV1 Ω₂ V₂ d v) : h4JointModuleFamilyV1 Ω₁ V₁ d v :=
  ⟨fun p hp => s33c2_opModIsAnalytic_mono (s33c2_h1SymbolCone_open hV1o) (s33c2_h1SymbolCone_conic V₁) (fun (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ h1SymbolCone V₁) => (⟨hV hpt.1, hpt.2⟩ : pt ∈ h1SymbolCone V₂)) (hv.1 p (hΩ hp)),
   fun r => (hv.2.1 r).mono (Set.prod_mono hΩ fun _ ⟨h1, h2⟩ => ⟨hV h1, h2⟩),
   fun K W hKc hKs hWc hWs => hv.2.2 K W hKc (hKs.trans hΩ) hWc (hWs.trans fun _ ⟨h1, h2⟩ => ⟨hV h1, h2⟩)⟩
private lemma s33c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r :=
  let h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s33c2_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
        show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from Prod.ext rfl (Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => by fin_cases l <;> rfl))]
private lemma s33c2_h2ConicTube_mem_iff (y₀ : P9Pt) (r : ℝ) (q : F1PhasePt) : q ∈ h2ConicTube (p9ToH2Pt y₀) r ↔ q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y₀ r := by simp only [h2ConicTube, Metric.mem_ball, s33c2_p9ToH2_dist]; rfl
private lemma s33c2_h2ConicTube_mono {y₀ : P9Pt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : h2ConicTube (p9ToH2Pt y₀) r₁ ⊆ h2ConicTube (p9ToH2Pt y₀) r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩
private lemma s33c2_h2ConicTube_open (y_c : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y_c) r) := by
  have hC : ContinuousOn f1PhaseToContact {q : F1PhasePt | q.2 0 ≠ 0} := continuousOn_pi.mpr fun l => by
    fin_cases l <;> simp only [f1PhaseToContact]
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
    · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
  rw [show h2ConicTube (p9ToH2Pt y_c) r = {q : F1PhasePt | q.2 0 ≠ 0} ∩ f1PhaseToContact ⁻¹' Metric.ball y_c r from Set.ext (s33c2_h2ConicTube_mem_iff y_c r)]
  exact hC.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) Metric.isOpen_ball
private lemma s33c2_h2ConicTube_conic (y_c : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y_c) r) := fun q hq c hc => by
  rw [s33c2_h2ConicTube_mem_iff] at hq ⊢
  exact ⟨mul_ne_zero hc hq.1, by rw [show f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q from by ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]]; exact hq.2⟩
private lemma s33c2_ind_atlas {Lam : ℂ} {ι : Type} {Op : IndependentOperatorTuple ι} (h : IsIndependentOperatorObjectV2 Lam Op) : IsHoloAtlas 5 Op.UY Op.OY Op.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
private lemma s33c2_ind_mod {Lam : ℂ} {ι : Type} {Op : IndependentOperatorTuple ι} (h : IsIndependentOperatorObjectV2 Lam Op) :
    (∀ j q t, (q, t) ∈ Op.modDom 0 j ↔ t ≠ 0 ∧ AtlasInChart Op.OY (Op.Q 0 (Op.modPatch j).1 (Op.modPatch j).2 q) j) ∧
    (∀ j pt, pt ∈ Op.modDom 0 j → f1ContactToPhase (atlasCoord Op.phiY (Op.Q 0 (Op.modPatch j).1 (Op.modPatch j).2 pt.1) j) pt.2 ∈ Op.UOp j) := by
  obtain ⟨W, hWn, _, hWs, _⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨(hWs 0 (mem_of_mem_nhds hWn)).2.1, (hWs 0 (mem_of_mem_nhds hWn)).2.2.1⟩

private lemma s33c2_hide {P : Prop} (h : ∀ G : Prop, (P → G) → G) : P := h P id
private lemma s33c2_conjOp_Q_inChart {ι : Type} (O : IndependentOperatorTuple ι) (i : ι) (q1 : ℂ × ℂ)
    (hIn : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) :
    AtlasInChart (conjOpTuple O).OY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q1) i ∧
    atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q1) i =
      conjVec (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) i) := by
  have h0 : LorentzWavePair.sigma (0 : MPt) = 0 := by ext l; fin_cases l <;> simp [LorentzWavePair.sigma]
  have hQ : (conjOpTuple O).Q 0 ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 q1 =
      conjAtlasPt (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (conjAngular q1)) := by
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h0]
  rw [hQ]
  exact ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, AtlasInChart, s33c2_conjVec_invol] using hIn,
    by simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt, atlasCoord, s33c2_conjVec_invol]⟩

/-! ### Section 1: Compact Side Data & O(1)-Projection Side Hypothesis Structures -/

private structure S33c2SideData (k : ℕ) (ι α : Type) (n : ℕ) where
  Ω_s : Set (H1PassiveParameterV1 k)
  rf : Fin n → ι
  sw : Fin n → Fin n
  yc : Fin n → P9Pt
  r0 : Fin n → ℝ
  rt : Fin n → ℝ
  rsq : Fin n → ℝ
  Ph : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt
  cc : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ
  RR : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)
  Ja : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)
  Usq : Fin n → Set F1PhasePt
  Jop : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym
  Zop : H1PassiveParameterV1 k → Fin n → F1ZSym
  jm : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  cmp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n)
  cst : Fin n → α
  qc : Fin n → H3ModQ
  rmod : Fin n → ℝ
  rmid : Fin n → ℝ
  rsqa : Fin n → ℝ
  rZm : Fin n → ℝ
  rThm : Fin n → ℝ
  rZmi : Fin n → ℝ
  rThmi : Fin n → ℝ
  rZsq : Fin n → ℝ
  rThsq : Fin n → ℝ
  Urev : Fin n → Set F1PhasePt
  pst : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt
  psti : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt
  st : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym
  sti : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym
  is : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec
  isi : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec
  Vt1 : Fin n → Set H3ModQ
  Vs1 : Fin n → Set H3ModQ
  rZt1 : Fin n → ℝ
  rTht1 : Fin n → ℝ
  rZs1 : Fin n → ℝ
  rThs1 : Fin n → ℝ
  ch : Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ
  chi : Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ
  lm : Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ
  jj : Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ
  AA : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec
  AAI : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec

private structure S33c2ChartHyp {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (j : Fin n) where
  hrsq_pos : 0 < SF.rsq j
  hrsq_lt : SF.rsq j < SF.rt j
  hrt_lt : SF.rt j < SF.r0 j
  hUsq_eq : SF.Usq j = h2ConicTube (p9ToH2Pt (SF.yc j)) (SF.rsq j)
  hPh_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => SF.Ph j q.1 q.2) (SF.Ω_s ×ˢ Metric.ball (SF.yc j) (SF.r0 j))
  hPh_fib : ∀ p ∈ SF.Ω_s, ∀ y ∈ Metric.ball (SF.yc j) (SF.r0 j),
    SF.cc j p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (SF.Ph j p y) (fderiv ℂ (SF.Ph j p) y v) = SF.cc j p y * p81ContactForm y v) ∧
    conjVec (SB.Ph (SB.sw j) (h4ConjParamV1 p) (conjVec (SF.Ph j p y))) = y
  hCst_idx : F.base.rootAtlas.index (SF.cst j) = SF.rf j
  hCst_X : ∀ p ∈ SF.Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X (SF.cst j)
  hAng : 0 < SF.rsqa j ∧ SF.rsqa j < SF.rmid j ∧ SF.rmid j < SF.rmod j ∧ Metric.ball (SF.qc j) (SF.rmod j) ⊆ F.base.rootAtlas.V (SF.cst j)
  hZ : 0 < SF.rZsq j ∧ SF.rZsq j ≤ SF.rZmi j ∧ SF.rZmi j ≤ SF.rZm j ∧ SF.rZm j ≤ SF.rZt1 j
  hTh : 0 < SF.rThsq j ∧ SF.rThsq j ≤ SF.rThmi j ∧ SF.rThmi j ≤ SF.rThm j ∧ SF.rThm j ≤ SF.rTht1 j
  hZB_le : SB.rZm (SB.sw j) ≤ SF.rZs1 j ∧ SB.rThm (SB.sw j) ≤ SF.rThs1 j
  hUrev_o : IsOpen (SF.Urev j)
  hUrev_c : f1IsConic (SF.Urev j)
  hUrev_sub : SF.Urev j ⊆ h2ConicTube (p9ToH2Pt (SF.yc j)) (SF.rt j)
  hPst_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => SF.pst j x.1 x.2) (SF.Ω_s ×ˢ h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j))
  hPsti_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => SF.psti j x.1 x.2) (SF.Ω_s ×ˢ SF.Urev j)
  hSt_an : ∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ SF.Ω_s → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp (SF.rf j)) →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) →
    (∀ p ∈ Ω'', Set.MapsTo (SF.pst j p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => SF.st j p (P p))
  hSt_fib : ∀ p ∈ SF.Ω_s,
    H1ChosenStraighteningV1 (O p.1 p.2) 0 (SF.rf j) (SF.qc j 0, SF.qc j 1) (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p) ∧
    Set.MapsTo (SF.pst j p) (h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j)) (SF.Urev j) ∧
    Set.MapsTo (SF.pst j p) (h3Tube (Metric.ball (SF.qc j) (SF.rsqa j)) (SF.rZsq j) (SF.rThsq j)) (SF.Usq j) ∧
    (∀ pt ∈ h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j), SF.psti j p (SF.pst j p pt) = pt) ∧
    (∀ z ∈ SF.Urev j, SF.pst j p (SF.psti j p z) = z) ∧
    (∀ z ∈ SF.Urev j, ∀ c' : ℂ, c' ≠ 0 → SF.psti j p (z.1, c' • z.2) = ((SF.psti j p z).1, c' • (SF.psti j p z).2)) ∧
    f1IsSheafLocalOpMap (h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j)) (SF.Urev j ∩ SF.psti j p ⁻¹' h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j)) (SF.sti j p) (SF.psti j p) ∧
    (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (SF.st j p (SF.sti j p Q)) Q) ∧
    (∀ q ∈ Metric.ball (SF.qc j) (SF.rmod j), let σ := (O p.1 p.2).modPatch (SF.rf j); AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (SF.rf j) ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (SF.rf j) ∈ Metric.ball (SF.yc j) (SF.rt j)) ∧
    (∀ q ∈ Metric.ball (SF.qc j) (SF.rsqa j), let σ := (O p.1 p.2).modPatch (SF.rf j); atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (SF.rf j) ∈ Metric.ball (SF.yc j) (SF.rsq j)) ∧
    (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball (SF.qc j) (SF.rmod j) → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
      ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (SF.is j p v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard (SF.cst j) (p, (0 : MPt)) v) pt.1 pt.2) ∧
    (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball (SF.qc j) (SF.rmod j) → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
      ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard (SF.cst j) (p, (0 : MPt)) (SF.isi j p w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)
  hVt1_o : IsOpen (SF.Vt1 j)
  hVm_Vt1 : Metric.ball (SF.qc j) (SF.rmod j) ⊆ SF.Vt1 j
  hVs1_o : IsOpen (SF.Vs1 j)
  hVmb_Vs1 : s33c2ConjAng ⁻¹' Metric.ball (SB.qc (SB.sw j)) (SB.rmod (SB.sw j)) ⊆ SF.Vs1 j
  hrZt1 : 0 < SF.rZt1 j
  hrTht1 : 0 < SF.rTht1 j
  hrZs1 : 0 < SF.rZs1 j
  hrThs1 : 0 < SF.rThs1 j
  hΦst_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
    s33c2SwapConj (SB.psti (SB.sw j) (h4ConjParamV1 x.1) (g5ConjPhasePt (f1ContactSymplect (SF.Ph j x.1) (SF.cc j x.1) (SF.pst j x.1 x.2))))) (SF.Ω_s ×ˢ h3Tube (SF.Vt1 j) (SF.rZt1 j) (SF.rTht1 j))
  hΦstI_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
    SF.psti j x.1 (f1ContactSymplect (fun w => conjVec (SB.Ph (SB.sw j) (h4ConjParamV1 x.1) (conjVec w))) (fun w => (SF.cc j x.1 (conjVec (SB.Ph (SB.sw j) (h4ConjParamV1 x.1) (conjVec w))))⁻¹)
      (g5ConjPhasePt (SB.pst (SB.sw j) (h4ConjParamV1 x.1) (s33c2SwapConj x.2))))) (SF.Ω_s ×ˢ h3Tube (SF.Vs1 j) (SF.rZs1 j) (SF.rThs1 j))
  hCh_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => SF.ch j x.1 x.2) (SF.Ω_s ×ˢ SF.Vt1 j)
  hChi_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => SF.chi j x.1 x.2) (SF.Ω_s ×ˢ SF.Vs1 j)
  hJj_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => SF.jj j x.1 x.2) (SF.Ω_s ×ˢ SF.Vt1 j)
  hAA_jm : h4JointModuleFamilyV1 SF.Ω_s (SF.Vt1 j) 0 (fun p => SF.AA j p opModGen0)
  hRaw_ex :
    let i := SB.sw j
    let Φs := fun p => f1ContactSymplect (SF.Ph j p) (SF.cc j p)
    let ΦIs := fun p => f1ContactSymplect (fun w => conjVec (SB.Ph i (h4ConjParamV1 p) (conjVec w))) (fun w => (SF.cc j p (conjVec (SB.Ph i (h4ConjParamV1 p) (conjVec w))))⁻¹)
    let Φst := fun p pt => s33c2SwapConj (SB.psti i (h4ConjParamV1 p) (g5ConjPhasePt (Φs p (SF.pst j p pt))))
    let ΦstI := fun p z => SF.psti j p (ΦIs p (g5ConjPhasePt (SB.pst i (h4ConjParamV1 p) (s33c2SwapConj z))))
    let ψst := fun p S => SF.st j p (SF.Jop p i (f1ZConj (SB.sti i (h4ConjParamV1 p) (h4LinearBaseOp s33c2SwapM (f1ZConj S)))))
    ∃ ψstI : H1PassiveParameterV1 k → F1ZSym → F1ZSym,
      ∀ p ∈ SF.Ω_s,
        Set.MapsTo (fun pt => Φs p (SF.pst j p pt)) (h3Tube (Metric.ball (SF.qc j) (SF.rmid j)) (SF.rZmi j) (SF.rThmi j)) (f1ConjPhaseSet (SB.Urev i)) ∧
        Set.MapsTo (SF.ch j p) (Metric.ball (SF.qc j) (SF.rmid j)) (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmod i)) ∧
        Set.MapsTo (Φst p) (h3Tube (Metric.ball (SF.qc j) (SF.rmid j)) (SF.rZmi j) (SF.rThmi j)) (h3Tube (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmod i)) (SB.rZm i) (SB.rThm i)) ∧
        Set.MapsTo (SF.ch j p) (Metric.ball (SF.qc j) (SF.rsqa j)) (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) ∧
        Set.MapsTo (Φst p) (h3Tube (Metric.ball (SF.qc j) (SF.rsqa j)) (SF.rZsq j) (SF.rThsq j)) (h3Tube (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) (SB.rZmi i) (SB.rThmi i)) ∧
        (∀ q ∈ SF.Vt1 j, SF.ch j p q ∈ SF.Vs1 j ∧ SF.chi j p (SF.ch j p q) = q ∧ SF.lm j p q ≠ 0 ∧ SF.jj j p q ≠ 0 ∧
          (SF.jj j p q) ^ 2 = (fderiv ℂ (fun w => SF.ch j p w 0) q ![1, 0] * fderiv ℂ (fun w => SF.ch j p w 1) q ![0, 1] -
            fderiv ℂ (fun w => SF.ch j p w 0) q ![0, 1] * fderiv ℂ (fun w => SF.ch j p w 1) q ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 → Φst p (![0, q 0, q 1], ![t, 0, 0]) = (![0, SF.ch j p q 0, SF.ch j p q 1], ![SF.lm j p q * t, 0, 0])) ∧
        Set.MapsTo (Φst p) (h3Tube (SF.Vt1 j) (SF.rZt1 j) (SF.rTht1 j)) (h3Tube (SF.Vs1 j) (SF.rZs1 j) (SF.rThs1 j)) ∧
        (∀ pt ∈ h3Tube (SF.Vt1 j) (SF.rZt1 j) (SF.rTht1 j), ΦstI p (Φst p pt) = pt) ∧
        (∀ pt ∈ h3Tube (SF.Vt1 j) (SF.rZt1 j) (SF.rTht1 j), ∀ c' : ℂ, c' ≠ 0 → Φst p (pt.1, c' • pt.2) = ((Φst p pt).1, c' • (Φst p pt).2)) ∧
        (∀ z ∈ h3Tube (SF.Vs1 j) (SF.rZs1 j) (SF.rThs1 j), Φst p (ΦstI p z) = z) ∧
        (∀ pt ∈ h1SymbolCone (SF.Vt1 j), opModPrincipal 0 (SF.AA j p opModGen0) pt.1 pt.2 = SF.jj j p ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ SF.Vs1 j → IsOpen V2 → V2 ⊆ SF.Vt1 j →
          0 < rZ1 → rZ1 ≤ SF.rZs1 j → 0 < rTh1 → rTh1 ≤ SF.rThs1 j → 0 < rZ2 → rZ2 ≤ SF.rZt1 j → 0 < rTh2 → rTh2 ≤ SF.rTht1 j →
          Set.MapsTo (SF.ch j p) V2 V1 → Set.MapsTo (Φst p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψst p) (SF.AA j p)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ SF.Vs1 j → IsOpen V2 → V2 ⊆ SF.Vt1 j →
          0 < rZ1 → rZ1 ≤ SF.rZs1 j → 0 < rTh1 → rTh1 ≤ SF.rThs1 j → 0 < rZ2 → rZ2 ≤ SF.rZt1 j → 0 < rTh2 → rTh2 ≤ SF.rTht1 j →
          Set.MapsTo (SF.chi j p) V1 V2 → Set.MapsTo (ΦstI p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψstI p) (SF.AAI j p)) ∧
        (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ SF.Vs1 j → IsOpen V2 → V2 ⊆ SF.Vt1 j →
          Set.MapsTo (SF.ch j p) V2 V1 → Set.MapsTo (SF.chi j p) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (SF.AAI j p (SF.AA j p v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (SF.AA j p (SF.AAI j p w)) w))
  hΨst_an : ∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ SF.Ω_s → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (SF.Vs1 j) (SF.rZs1 j) (SF.rThs1 j) →
    IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (SF.Vt1 j) (SF.rZt1 j) (SF.rTht1 j) →
    (∀ p ∈ Ω'', Set.MapsTo (fun pt => s33c2SwapConj (SB.psti (SB.sw j) (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p pt))))) V2 V1) →
    f4FamilyIsAnalytic m Ω'' V1 P →
    f4FamilyIsAnalytic m Ω'' V2 (fun p => SF.st j p (SF.Jop p (SB.sw j) (f1ZConj (SB.sti (SB.sw j) (h4ConjParamV1 p) (h4LinearBaseOp s33c2SwapM (f1ZConj (P p)))))))

private structure S33c2FibHyp {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (p : H1PassiveParameterV1 k) where
  hIndO : IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2)
  hIndOb : IsIndependentOperatorObjectV2 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
  hIndR : IsIndependentOperatorObjectV2 (L p.1 p.2) (SF.RR p)
  hIndRbar : IsIndependentOperatorObjectV2 (L p.1 p.2) (conjOpTuple (SB.RR (h4ConjParamV1 p)))
  hIndRb : IsIndependentOperatorObjectV2 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (SB.RR (h4ConjParamV1 p))
  hRefR : IsOpFiniteRefinementV2 (O p.1 p.2) (SF.RR p) SF.rf
  hRefRb : IsOpFiniteRefinementV2 (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (SB.RR (h4ConjParamV1 p)) SB.rf
  hCalAff : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple (SB.RR (h4ConjParamV1 p)))) (opToCalibratedAffine (SF.RR p)) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p)))
  hBase0 : (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))).base 0 = 0
  hROY : ∀ a b : Fin n, (SF.RR p).OY a b = {y ∈ (O p.1 p.2).OY (SF.rf a) (SF.rf b) | y ∈ (SF.RR p).UY a ∧ (O p.1 p.2).phiY (SF.rf a) (SF.rf b) y ∈ (SF.RR p).UY b} ∧
    (SF.RR p).phiY a b = (O p.1 p.2).phiY (SF.rf a) (SF.rf b)
  hRChart : ∀ j : Fin n, Metric.ball (SF.yc j) (SF.rt j) ⊆ (SF.RR p).UY j ∧ (SF.RR p).UY j ⊆ Metric.ball (SF.yc j) (SF.r0 j) ∧
    h2ConicTube (p9ToH2Pt (SF.yc j)) (SF.rt j) ⊆ (SF.RR p).UOp j ∧ (SF.RR p).UOp j ⊆ h2ConicTube (p9ToH2Pt (SF.yc j)) (SF.r0 j) ∧
    SF.Usq j ⊆ opPairedRealDsqV1 (SF.RR p) (SB.RR (h4ConjParamV1 p)) (SF.Ja p) (SB.Ja (h4ConjParamV1 p)) SB.sw j ∧
    f1ZIsAnalytic 0 (opPairedRealDsqV1 (SF.RR p) (SB.RR (h4ConjParamV1 p)) (SF.Ja p) (SB.Ja (h4ConjParamV1 p)) SB.sw j) (SF.Zop p j)
  hJrevI : ∀ i : Fin n,
    let RRbar := conjOpTuple (SB.RR (h4ConjParamV1 p)); let Jrev := conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))
    Jrev.Vsrc i = RRbar.UY i ∧ opCompDtgt RRbar (SF.RR p) Jrev i (SF.sw i) = (SF.RR p).UOp (SF.sw i) ∧
    (∀ q ∈ (SF.RR p).UOp (SF.sw i), opCompPhaseMap RRbar Jrev i (SF.sw i) q = f1ContactSymplect (SF.Ph (SF.sw i) p) (SF.cc (SF.sw i) p) q) ∧
    f1IsSheafLocalOpMap (RRbar.UOp i) (opCompDtgt RRbar (SF.RR p) Jrev i (SF.sw i)) (SF.Jop p i) (opCompPhaseMap RRbar Jrev i (SF.sw i)) ∧
    (∀ W_src W_tgt, OpCompModPair RRbar (SF.RR p) Jrev i (SF.sw i) W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (SF.jm p i m1) (SF.jm p i m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (SF.jm p i (opModAdd m1 m2)) (opModAdd (SF.jm p i m1) (SF.jm p i m2))) ∧
      (∀ d (c' : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (SF.jm p i (opModSmul c' v)) (opModSmul c' (SF.jm p i v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (SF.jm p i v))) ∧
    (∀ U_src U_tgt W_src W_tgt, OpCompModPair RRbar (SF.RR p) Jrev i (SF.sw i) W_src W_tgt →
      OpModDomLiftsInto RRbar 0 i U_src W_src → OpModDomLiftsInto (SF.RR p) 0 (SF.sw i) U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt RRbar (SF.RR p) Jrev i (SF.sw i) → Set.MapsTo (opCompPhaseMap RRbar Jrev i (SF.sw i)) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v → opModEqOn W_tgt (SF.jm p i (RRbar.modAct 0 i P v)) ((SF.RR p).modAct 0 (SF.sw i) (SF.Jop p i P) (SF.jm p i v)))
  hJrevJ : ∀ j : Fin n,
    (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))).Vtgt j = (SF.RR p).UY j ∧
    ∀ W_sq, IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_sq) →
      W_sq ⊆ opPairedRealDmodSqV1 (SF.RR p) (SB.RR (h4ConjParamV1 p)) (SF.Ja p) (SB.Ja (h4ConjParamV1 p)) SB.sw j →
      ∀ d v, opModIsAnalytic d W_sq v → opModEqOn W_sq (SF.jm p (SB.sw j) (opModSecConj (SB.jm (h4ConjParamV1 p) j (opModSecConj v)))) ((SF.RR p).modAct 0 j (SF.Zop p j) v)
  hSkyCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ),
    P1P1Same ab1 ab2 z ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q 0, q 1) ∧ q ∈ Metric.ball (SF.qc j) (SF.rsqa j)
  hEpEx :
    let pbar := h4ConjParamV1 p; let RRbar := conjOpTuple (SB.RR pbar); let Jrev := conjCalibratedAffineHom (SB.Ja pbar)
    let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (SF.RR p).modDom 0 c
    let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ RRbar.modDom 0 c
    ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0) (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
      (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar), letI := fγ; letI := fγBar
      ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => SF.RR p) (fun _ : MPt => Jrev.base 0) keepP)
        (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => RRbar) (fun _ : MPt => (0 : MPt)) keepPBar)
        (old_p : γ → α) (oldBar_p : γBar → α),
        (SF.cmp p).affHom = Jrev ∧ (∀ i : Fin n, (SF.cmp p).FMod i (SF.sw i) = SF.jm p i) ∧
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧ h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
        (∀ c : γ, F.base.rootAtlas.index (old_p c) = SF.rf (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
        (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = SB.rf (Cbar_p.index c) ∧ (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
          Cbar_p.V c ⊆ {q : H3ModQ | s33c2ConjAng q ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
        (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ) (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
          (v : H1RootGermRepV1 RRbar 0 (Cbar_p.index c) pt), v.W ⊆ h1SymbolCone (Cbar_p.V c) →
          h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
              opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) ∧
        (∀ (i j : Fin n) (q : ℂ × ℂ), (q, (1 : ℂ)) ∈ h4ModTgtAtV1 RRbar (SF.RR p) Jrev 0 i j →
          ∃ Rw : H4RootedPhysicalSliceWindowV1 (h := Jrev) (k := (SF.cmp p).kOp) Cbar_p C_p,
            Rw.P.i = i ∧ Rw.P.j = j ∧ Rw.center = ![q.1, q.2] ∧ h4GluedSliceWindowSlitMarkComparisonV1 Rw (SF.cmp p).FMod)

private structure S33c2SideHyp {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) where
  chart : ∀ j : Fin n, S33c2ChartHyp F SF SB j
  fib : ∀ p ∈ SF.Ω_s, S33c2FibHyp F SF SB p

/-! ### Section 2: Domain Inclusions, Local Mark, & Single-Side Builder -/

private abbrev S33c2DomProp {k : ℕ} {ι α : Type} {n : ℕ} (SF SB : S33c2SideData k ι α n) (rZ rTh : ℝ) (p : H1PassiveParameterV1 k) (j : Fin n) : Prop :=
  H1ChosenStraighteningV1 (SF.RR p) 0 j (SF.qc j 0, SF.qc j 1) (Metric.ball (SF.qc j) (SF.rmod j)) rZ rTh (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p) ∧
  h1SymbolCone (Metric.ball (SF.qc j) (SF.rmid j)) ⊆ opCompModDtgtV2 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) (SB.sw j) j ∧
  h1SymbolCone (SF.ch j p '' Metric.ball (SF.qc j) (SF.rmid j)) ⊆ opCompModDsrcV2 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) (SB.sw j) j ∧
  IsOpen (SF.ch j p '' Metric.ball (SF.qc j) (SF.rmid j)) ∧
  h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SB.qc (SB.sw j)) (SB.rmid (SB.sw j))) ⊆ opCompModDsrcV2 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) (SB.sw j) j ∧
  (∀ q ∈ Metric.ball (SF.qc j) (SF.rmid j),
    AtlasMapsTo (conjOpTuple (SB.RR (h4ConjParamV1 p))).OY (conjOpTuple (SB.RR (h4ConjParamV1 p))).phiY (SF.RR p).OY (SF.RR p).phiY (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))).Vsrc (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))).f
      ((conjOpTuple (SB.RR (h4ConjParamV1 p))).Q 0 ((conjOpTuple (SB.RR (h4ConjParamV1 p))).modPatch (SB.sw j)).1 ((conjOpTuple (SB.RR (h4ConjParamV1 p))).modPatch (SB.sw j)).2 (SF.ch j p q 0, SF.ch j p q 1))
      ((SF.RR p).Q ((conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))).base 0) ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q 0, q 1)))

set_option maxHeartbeats 400000 in
private lemma s33c2_dom_mid_fwd
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (hΩB : ∀ p ∈ SF.Ω_s, h4ConjParamV1 p ∈ SB.Ω_s) (hSw : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i)
    (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF) (p : H1PassiveParameterV1 k) (hp : p ∈ SF.Ω_s) (j : Fin n) :
    let i := SB.sw j; let pbar := h4ConjParamV1 p; let RRbar := conjOpTuple (SB.RR pbar); let Jrev := conjCalibratedAffineHom (SB.Ja pbar)
    H1ChosenStraighteningV1 (SF.RR p) 0 j (SF.qc j 0, SF.qc j 1) (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p) ∧
    H1ChosenStraighteningV1 (SB.RR pbar) 0 i (SB.qc i 0, SB.qc i 1) (Metric.ball (SB.qc i) (SB.rmod i)) (SB.rZm i) (SB.rThm i) (SB.pst i pbar) (SB.st i pbar) (SB.is i pbar) (SB.isi i pbar) ∧
    (∀ q ∈ Metric.ball (SF.qc j) (SF.rmid j),
      AtlasMapsTo RRbar.OY RRbar.phiY (SF.RR p).OY (SF.RR p).phiY Jrev.Vsrc Jrev.f
        (RRbar.Q 0 (RRbar.modPatch i).1 (RRbar.modPatch i).2 (SF.ch j p q 0, SF.ch j p q 1))
        ((SF.RR p).Q (Jrev.base 0) ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q 0, q 1)) ∧
      ∀ t : ℂ, t ≠ 0 →
        ((q 0, q 1), t) ∈ opCompModDtgtV2 RRbar (SF.RR p) Jrev i j ∧ ((SF.ch j p q 0, SF.ch j p q 1), t) ∈ opCompModDsrcV2 RRbar (SF.RR p) Jrev i j) := by
  apply s33c2_hide; intro G hG
  have hpbar : h4ConjParamV1 p ∈ SB.Ω_s := hΩB p hp
  let i := SB.sw j; have hswi : SF.sw i = j := (hSw j).1
  have hCJ := hSF.chart j; have hCI := hSB.chart i; have hFJ := hSF.fib p hp; have hFI := hSB.fib (h4ConjParamV1 p) hpbar
  obtain ⟨_, hRawJ⟩ := hCJ.hRaw_ex
  have hJrevDtgt : opCompDtgt (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j = (SF.RR p).UOp j := by
    simpa only [hswi] using (hFJ.hJrevI i).2.1
  have hJrevPh : ∀ q ∈ (SF.RR p).UOp j, opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 p))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j q = f1ContactSymplect (SF.Ph j p) (SF.cc j p) q := by
    simpa only [hswi] using (hFJ.hJrevI i).2.2.1
  have hStJp := hCJ.hSt_fib p hp; have hStIp := hCI.hSt_fib _ hpbar
  have hStR : H1ChosenStraighteningV1 (SF.RR p) 0 j (SF.qc j 0, SF.qc j 1) (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p) :=
    hC2a.2.1.1 hFJ.hIndO hFJ.hIndR hFJ.hRefR hFJ.hROY hStJp.1 (fun pt hpt => (hFJ.hRChart j).2.2.1 (hCJ.hUrev_sub (hStJp.2.1 hpt)))
      (fun q hq => ⟨(hStJp.2.2.2.2.2.2.2.2.1 q hq).1, (hFJ.hRChart j).1 (hStJp.2.2.2.2.2.2.2.2.1 q hq).2⟩)
  have hStRb : H1ChosenStraighteningV1 (SB.RR (h4ConjParamV1 p)) 0 i (SB.qc i 0, SB.qc i 1) (Metric.ball (SB.qc i) (SB.rmod i)) (SB.rZm i) (SB.rThm i)
      (SB.pst i (h4ConjParamV1 p)) (SB.st i (h4ConjParamV1 p)) (SB.is i (h4ConjParamV1 p)) (SB.isi i (h4ConjParamV1 p)) :=
    hC2a.2.1.1 hFJ.hIndOb hFJ.hIndRb hFJ.hRefRb hFI.hROY hStIp.1 (fun pt hpt => (hFI.hRChart i).2.2.1 (hCI.hUrev_sub (hStIp.2.1 hpt)))
      (fun q hq => ⟨(hStIp.2.2.2.2.2.2.2.2.1 q hq).1, (hFI.hRChart i).1 (hStIp.2.2.2.2.2.2.2.2.1 q hq).2⟩)
  have hRP := hRawJ p hp
  have hMidSt := s33c2_shrink hC2a hStR (SF.qc j) (hCJ.hAng.1.trans hCJ.hAng.2.1) (Metric.ball_subset_ball hCJ.hAng.2.2.1.le)
    (hCJ.hZ.1.trans_le hCJ.hZ.2.1) hCJ.hZ.2.2.1 (hCJ.hTh.1.trans_le hCJ.hTh.2.1) hCJ.hTh.2.2.1
  exact hG ⟨hStR, hStRb, fun q hq => by
    have hqV : q ∈ SF.Vt1 j := hCJ.hVm_Vt1 (Metric.ball_subset_ball hCJ.hAng.2.2.1.le hq)
    have hIncF := hC2a.2.2.1 hFJ.hIndR hFJ.hIndRbar hFJ.hIndRb hFJ.hCalAff hFJ.hBase0 (hFJ.hJrevI i).1 hJrevDtgt hJrevPh
      (fun y hy => (hCJ.hPh_fib p hp y ((hFJ.hRChart j).2.1 hy)).1)
      hMidSt hStRb hStIp.2.2.2.2.1 hRP.1 hq (hRP.2.1 hq)
      (hRP.2.2.2.2.2.1 q hqV).2.2.1 (by simpa only [mul_one] using (hRP.2.2.2.2.2.1 q hqV).2.2.2.2.2 1 one_ne_zero)
    exact ⟨by rw [hFJ.hBase0]; exact hIncF.2.1, hIncF.2.2⟩⟩

set_option maxHeartbeats 400000 in
private lemma s33c2_dom_mid_dsrc
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (hΩB : ∀ p ∈ SF.Ω_s, h4ConjParamV1 p ∈ SB.Ω_s) (hSw : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i)
    (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF) (p : H1PassiveParameterV1 k) (hp : p ∈ SF.Ω_s) (j : Fin n)
    (hStR : H1ChosenStraighteningV1 (SF.RR p) 0 j (SF.qc j 0, SF.qc j 1) (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p))
    (hStRb : H1ChosenStraighteningV1 (SB.RR (h4ConjParamV1 p)) 0 (SB.sw j) (SB.qc (SB.sw j) 0, SB.qc (SB.sw j) 1) (Metric.ball (SB.qc (SB.sw j)) (SB.rmod (SB.sw j))) (SB.rZm (SB.sw j)) (SB.rThm (SB.sw j))
      (SB.pst (SB.sw j) (h4ConjParamV1 p)) (SB.st (SB.sw j) (h4ConjParamV1 p)) (SB.is (SB.sw j) (h4ConjParamV1 p)) (SB.isi (SB.sw j) (h4ConjParamV1 p))) :
    h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SB.qc (SB.sw j)) (SB.rmid (SB.sw j))) ⊆
      opCompModDsrcV2 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) (SB.sw j) j := by
  apply s33c2_hide; intro G hG
  have hpbar : h4ConjParamV1 p ∈ SB.Ω_s := hΩB p hp
  let i := SB.sw j; have hswi : SF.sw i = j := (hSw j).1
  have hCJ := hSF.chart j; have hCI := hSB.chart i; have hFJ := hSF.fib p hp; have hFI := hSB.fib (h4ConjParamV1 p) hpbar
  obtain ⟨_, hRawI⟩ := hCI.hRaw_ex
  have hModR := s33c2_ind_mod hFJ.hIndR; have hModRb := s33c2_ind_mod hFJ.hIndRb; have hModRbar := s33c2_ind_mod hFJ.hIndRbar
  have hAR := s33c2_ind_atlas hFJ.hIndR; have hARb := s33c2_ind_atlas hFJ.hIndRb; have hARbar := s33c2_ind_atlas hFJ.hIndRbar
  have hJrevDtgt : opCompDtgt (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j = (SF.RR p).UOp j := by
    simpa only [hswi] using (hFJ.hJrevI i).2.1
  have hJrevPh : ∀ q ∈ (SF.RR p).UOp j, opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 p))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j q = f1ContactSymplect (SF.Ph j p) (SF.cc j p) q := by
    simpa only [hswi] using (hFJ.hJrevI i).2.2.1
  have hStJp := hCJ.hSt_fib p hp; have hRPb := hRawI _ hpbar
  apply hG; rintro ⟨q1, t⟩ ⟨hq1, ht⟩
  let qb : H3ModQ := s33c2ConjAng ![q1.1, q1.2]
  have hqb : qb ∈ Metric.ball (SB.qc i) (SB.rmid i) := hq1
  have hqbV : qb ∈ SB.Vt1 i := hCI.hVm_Vt1 (Metric.ball_subset_ball hCI.hAng.2.2.1.le hqb)
  have hMidStB := s33c2_shrink hC2a hStRb (SB.qc i) (hCI.hAng.1.trans hCI.hAng.2.1) (Metric.ball_subset_ball hCI.hAng.2.2.1.le)
    (hCI.hZ.1.trans_le hCI.hZ.2.1) hCI.hZ.2.2.1 (hCI.hTh.1.trans_le hCI.hTh.2.1) hCI.hTh.2.2.1
  have hIncB := hC2a.2.2.1 hFJ.hIndRb (by simpa only [s33c2_conjParam_invol] using hFI.hIndRbar) hFJ.hIndR
    (by simpa only [s33c2_conjParam_invol] using hFI.hCalAff) (by simpa only [s33c2_conjParam_invol] using hFI.hBase0)
    (by simpa only [s33c2_conjParam_invol] using (hFI.hJrevI j).1)
    (by simpa only [hswi, s33c2_conjParam_invol] using (hFI.hJrevI j).2.1)
    (by simpa only [hswi, s33c2_conjParam_invol] using (hFI.hJrevI j).2.2.1)
    (fun u hu => (hCI.hPh_fib _ hpbar u ((hFI.hRChart i).2.1 hu)).1)
    hMidStB hStR hStJp.2.2.2.2.1
    (by simpa only [hswi] using hRPb.1) hqb (by have h := hRPb.2.1 hqb; rw [hswi] at h; exact h) (hRPb.2.2.2.2.2.1 qb hqbV).2.2.1
    (by simpa only [hswi, s33c2_conjParam_invol, mul_one] using (hRPb.2.2.2.2.2.1 qb hqbV).2.2.2.2.2 1 one_ne_zero)
  let q_u : H3ModQ := s33c2ConjAng (SB.ch i (h4ConjParamV1 p) qb)
  have hqu : q_u ∈ Metric.ball (SF.qc j) (SF.rmod j) := by have h := hRPb.2.1 hqb; rw [hswi] at h; exact h
  let RRbar := conjOpTuple (SB.RR (h4ConjParamV1 p)); let Jrev := conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))
  let y_u := atlasCoord (SF.RR p).phiY ((SF.RR p).Q 0 ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q_u 0, q_u 1)) j
  let u_b := atlasCoord (SB.RR (h4ConjParamV1 p)).phiY ((SB.RR (h4ConjParamV1 p)).Q 0 ((SB.RR (h4ConjParamV1 p)).modPatch i).1 ((SB.RR (h4ConjParamV1 p)).modPatch i).2 (qb 0, qb 1)) i
  have hInRb_qb := (hModRb.1 i (qb 0, qb 1) 1).mp (hMidStB.2.2.2.2.2.1 qb hqb 1 one_ne_zero) |>.2
  have hU_b_mem : u_b ∈ Metric.ball (SB.yc i) (SB.r0 i) := (hFI.hRChart i).2.1 ((hARb.2.1 i _).2 (hARb.2.2.2.2.1 _ i hInRb_qb))
  have hPhiYu : SF.Ph j p y_u = conjVec u_b := by
    have hInc1 : SB.Ph i (h4ConjParamV1 p) u_b = conjVec y_u := hIncB.1
    have h := (hCI.hPh_fib _ hpbar u_b hU_b_mem).2.2
    rw [hswi, s33c2_conjParam_invol, hInc1, s33c2_conjVec_invol] at h; rw [← s33c2_conjVec_invol (SF.Ph j p y_u), h]
  have hModU : ((q_u 0, q_u 1), t) ∈ (SF.RR p).modDom 0 j := hStR.2.2.2.2.2.1 q_u hqu t ht
  have hInU : AtlasInChart (SF.RR p).OY ((SF.RR p).Q 0 ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q_u 0, q_u 1)) j :=
    (hModR.1 j (q_u 0, q_u 1) t).mp hModU |>.2
  have hDtgtU : ((q_u 0, q_u 1), t) ∈ opCompModDtgt RRbar (SF.RR p) Jrev i j := by
    rw [opCompModDtgt, hFJ.hBase0]; exact ⟨hModU, hInU, by rw [hJrevDtgt]; exact hModR.2 j _ hModU⟩
  have hL1 : f1ContactToPhase y_u 1 ∈ opCompDtgt RRbar (SF.RR p) Jrev i j := by
    rw [hJrevDtgt]; exact hModR.2 j _ (hStR.2.2.2.2.2.1 q_u hqu 1 one_ne_zero)
  have hUy_u : y_u ∈ (SF.RR p).UY j := (hAR.2.1 j _).2 (hAR.2.2.2.2.1 _ j hInU)
  have hcU : SF.cc j p y_u ≠ 0 := (hCJ.hPh_fib p hp y_u ((hFJ.hRChart j).2.1 hUy_u)).1
  have hPh1 : opCompPhaseMap RRbar Jrev i j (f1ContactToPhase y_u 1) = f1ContactToPhase (SF.Ph j p y_u) (SF.cc j p y_u)⁻¹ := by
    rw [hJrevPh _ (by rwa [← hJrevDtgt])]
    simp only [f1ContactSymplect, s33c2_p2c_c2p y_u 1 one_ne_zero, s33c2_c2p_snd0, mul_one]
  have hDtgt1 : y_u ∈ Jrev.Vtgt j ∧ AtlasInChart RRbar.OY (Jrev.fInv (j, y_u)) i := by
    have h1 := hL1.2; rw [s33c2_p2c_c2p y_u 1 one_ne_zero] at h1; exact ⟨h1.1, h1.2.1⟩
  have hCoordInv : atlasCoord RRbar.phiY (Jrev.fInv (j, y_u)) i = SF.Ph j p y_u := by
    have hUnitNe : Jrev.unit i j (atlasCoord RRbar.phiY (Jrev.fInv (j, y_u)) i) ≠ 0 := by
      have h := congrArg (fun x : F1PhasePt => x.2 0) hPh1
      simp only [opCompPhaseMap, s33c2_p2c_c2p y_u 1 one_ne_zero, s33c2_c2p_snd0, mul_one] at h; rw [h]; exact inv_ne_zero hcU
    have h := congrArg f1PhaseToContact hPh1
    simp only [opCompPhaseMap, s33c2_p2c_c2p y_u 1 one_ne_zero, s33c2_c2p_snd0, mul_one] at h
    rw [s33c2_p2c_c2p _ _ hUnitNe, s33c2_p2c_c2p _ _ (inv_ne_zero hcU)] at h; exact h
  have hInRbar : AtlasInChart RRbar.OY (RRbar.Q 0 (RRbar.modPatch i).1 (RRbar.modPatch i).2 q1) i ∧
      atlasCoord RRbar.phiY (RRbar.Q 0 (RRbar.modPatch i).1 (RRbar.modPatch i).2 q1) i = conjVec u_b :=
    s33c2_conjOp_Q_inChart (SB.RR (h4ConjParamV1 p)) i q1 hInRb_qb
  have hVsrc_phi : SF.Ph j p y_u ∈ Jrev.Vsrc i := by
    rw [(hFJ.hJrevI i).1, hPhiYu, ← hInRbar.2]; exact (hARbar.2.1 i _).2 (hARbar.2.2.2.2.1 _ i hInRbar.1)
  have hMapsInv : AtlasMapsTo (SF.RR p).OY (SF.RR p).phiY RRbar.OY RRbar.phiY Jrev.Vtgt Jrev.fInv (j, y_u) (i, SF.Ph j p y_u) :=
    ⟨(j, y_u), ⟨by have h := hUy_u; rw [← (hAR.2.2.1 j).1] at h; exact h, (hAR.2.2.1 j).2 y_u hUy_u⟩, hDtgt1.1, ⟨hDtgt1.2, hCoordInv⟩⟩
  obtain ⟨w, hSw', hVw, hFw⟩ := hFJ.hCalAff.2.2.2.2.2.2.2.2.1 (i, SF.Ph j p y_u) (j, y_u) hMapsInv
  have hF_same : AtlasSame (SF.RR p).OY (SF.RR p).phiY (Jrev.f (i, SF.Ph j p y_u)) (j, y_u) :=
    s33c2_atlasSame_trans hAR (hFJ.hCalAff.2.2.2.2.2.1.1 (i, SF.Ph j p y_u) w hVsrc_phi hVw hSw') hFw
  have hMaps : AtlasMapsTo RRbar.OY RRbar.phiY (SF.RR p).OY (SF.RR p).phiY Jrev.Vsrc Jrev.f
      (RRbar.Q 0 (RRbar.modPatch i).1 (RRbar.modPatch i).2 q1) ((SF.RR p).Q 0 ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q_u 0, q_u 1)) :=
    ⟨(i, SF.Ph j p y_u), ⟨hInRbar.1, hInRbar.2.trans hPhiYu.symm⟩, hVsrc_phi, s33c2_atlasSame_trans hAR hF_same (s33c2_atlasSame_symm hAR ⟨hInU, rfl⟩)⟩
  have hUnitNe : Jrev.unit i j (SF.Ph j p y_u) ≠ 0 := by
    have h := congrArg (fun x : F1PhasePt => x.2 0) hPh1
    simp only [opCompPhaseMap, s33c2_p2c_c2p y_u 1 one_ne_zero, hCoordInv, s33c2_c2p_snd0, mul_one] at h; rw [h]; exact inv_ne_zero hcU
  have hDsrc : (q1, t) ∈ opCompModDsrc RRbar (SF.RR p) Jrev i j :=
    ⟨(hModRbar.1 i q1 t).mpr ⟨ht, hInRbar.1⟩,
     hInRbar.1, by rw [hInRbar.2, ← hPhiYu]; exact hVsrc_phi, by rw [hInRbar.2, ← hPhiYu]; exact hF_same.1,
     by have hFcoord : atlasCoord (SF.RR p).phiY (Jrev.f (i, SF.Ph j p y_u)) j = y_u := hF_same.2
        rw [hInRbar.2, ← hPhiYu, hFcoord, hJrevDtgt]
        exact hModR.2 j ((q_u 0, q_u 1), (Jrev.unit i j (SF.Ph j p y_u))⁻¹ * t)
          (hStR.2.2.2.2.2.1 q_u hqu _ (mul_ne_zero (inv_ne_zero hUnitNe) ht))⟩
  exact ⟨hDsrc, (q_u 0, q_u 1), hDtgtU, by rw [hFJ.hBase0]; exact hMaps⟩

private lemma s33c2_dom_mid
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (hΩB : ∀ p ∈ SF.Ω_s, h4ConjParamV1 p ∈ SB.Ω_s) (hSw : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i)
    (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF) (p : H1PassiveParameterV1 k) (hp : p ∈ SF.Ω_s) (j : Fin n) :
    let i := SB.sw j; let pbar := h4ConjParamV1 p; let RRbar := conjOpTuple (SB.RR pbar); let Jrev := conjCalibratedAffineHom (SB.Ja pbar)
    H1ChosenStraighteningV1 (SF.RR p) 0 j (SF.qc j 0, SF.qc j 1) (Metric.ball (SF.qc j) (SF.rmod j)) (SF.rZm j) (SF.rThm j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p) ∧
    H1ChosenStraighteningV1 (SB.RR pbar) 0 i (SB.qc i 0, SB.qc i 1) (Metric.ball (SB.qc i) (SB.rmod i)) (SB.rZm i) (SB.rThm i) (SB.pst i pbar) (SB.st i pbar) (SB.is i pbar) (SB.isi i pbar) ∧
    (∀ q ∈ Metric.ball (SF.qc j) (SF.rmid j),
      AtlasMapsTo RRbar.OY RRbar.phiY (SF.RR p).OY (SF.RR p).phiY Jrev.Vsrc Jrev.f
        (RRbar.Q 0 (RRbar.modPatch i).1 (RRbar.modPatch i).2 (SF.ch j p q 0, SF.ch j p q 1))
        ((SF.RR p).Q (Jrev.base 0) ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q 0, q 1)) ∧
      ∀ t : ℂ, t ≠ 0 →
        ((q 0, q 1), t) ∈ opCompModDtgtV2 RRbar (SF.RR p) Jrev i j ∧ ((SF.ch j p q 0, SF.ch j p q 1), t) ∈ opCompModDsrcV2 RRbar (SF.RR p) Jrev i j) ∧
    h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) ⊆ opCompModDsrcV2 RRbar (SF.RR p) Jrev i j := by
  have hF := s33c2_dom_mid_fwd hC2a F SF SB hΩB hSw hSF hSB p hp j
  exact ⟨hF.1, hF.2.1, hF.2.2, s33c2_dom_mid_dsrc hC2a F SF SB hΩB hSw hSF hSB p hp j hF.1 hF.2.1⟩

set_option maxHeartbeats 400000 in
private lemma s33c2_build_mark_bs
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1) (hBSemi : T_h_4c2d_lorentz_family_local_b_semi_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (hΩB : ∀ p ∈ SF.Ω_s, h4ConjParamV1 p ∈ SB.Ω_s) (hSw : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i)
    (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF)
    (hAnΦJ : ∀ i : Fin n, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
      opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 x.1))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 x.1))) i (SF.sw i) x.2) (SF.Ω_s ×ˢ SF.Urev (SF.sw i)))
    (i : Fin n) (p : H1PassiveParameterV1 k) (hp : p ∈ SF.Ω_s) :
    let j := SF.sw i; let pbar := h4ConjParamV1 p; let RRbar := conjOpTuple (SB.RR pbar); let Jrev := conjCalibratedAffineHom (SB.Ja pbar)
    let σ := RRbar.modPatch i; let τ := (SF.RR p).modPatch j
    let y_s := atlasCoord RRbar.phiY (RRbar.Q 0 σ.1 σ.2 (SF.ch j p (SF.qc j) 0, SF.ch j p (SF.qc j) 1)) i
    AtlasMapsTo RRbar.OY RRbar.phiY (SF.RR p).OY (SF.RR p).phiY Jrev.Vsrc Jrev.f (RRbar.Q 0 σ.1 σ.2 (SF.ch j p (SF.qc j) 0, SF.ch j p (SF.qc j) 1)) ((SF.RR p).Q 0 τ.1 τ.2 (SF.qc j 0, SF.qc j 1)) ∧
    (opCompPhaseMap RRbar Jrev i j (SF.pst j p (![0, SF.qc j 0, SF.qc j 1], ![1, 0, 0]))).2 0 = Jrev.unit i j y_s * (SF.pst j p (![0, SF.qc j 0, SF.qc j 1], ![1, 0, 0])).2 0 := by
  apply s33c2_hide; intro G hG
  let j := SF.sw i; have hswbj : SB.sw j = i := (hSw i).2
  have hCJ := hSF.chart j; have hCI := hSB.chart i; obtain ⟨_, hRawJ⟩ := hCJ.hRaw_ex
  have hPreEq : s33c2ConjAng ⁻¹' (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) = Metric.ball (SB.qc i) (SB.rmid i) := by ext q; simp [Set.mem_preimage, s33c2_conjAng_invol]
  have hpbar : h4ConjParamV1 p ∈ SB.Ω_s := hΩB p hp
  have hFJ := hSF.fib p hp; have hFI := hSB.fib (h4ConjParamV1 p) hpbar
  have hRP := hRawJ p hp; have hIb := hCI.hSt_fib _ hpbar
  have hDomP := s33c2_dom_mid hC2a F SF SB hΩB hSw hSF hSB p hp j
  have hUrevSub : SF.Urev j ⊆ (SF.RR p).UOp j := hCJ.hUrev_sub.trans (hFJ.hRChart j).2.2.1
  have hStSq := s33c2_shrink hC2a hDomP.1 (SF.qc j) hCJ.hAng.1
    (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le) hCJ.hZ.1 (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1) hCJ.hTh.1 (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1)
  have hStRbI : H1ChosenStraighteningV1 (SB.RR (h4ConjParamV1 p)) 0 i (SB.qc i 0, SB.qc i 1) (Metric.ball (SB.qc i) (SB.rmod i)) (SB.rZm i) (SB.rThm i)
      (SB.pst i (h4ConjParamV1 p)) (SB.st i (h4ConjParamV1 p)) (SB.is i (h4ConjParamV1 p)) (SB.isi i (h4ConjParamV1 p)) := by
    simpa only [hswbj] using hDomP.2.1
  have hStMidB := s33c2_shrink hC2a hStRbI (SB.qc i) (hCI.hAng.1.trans hCI.hAng.2.1) (Metric.ball_subset_ball hCI.hAng.2.2.1.le)
    (hCI.hZ.1.trans_le hCI.hZ.2.1) hCI.hZ.2.2.1 (hCI.hTh.1.trans_le hCI.hTh.2.1) hCI.hTh.2.2.1
  exact hG ((hBSemi i j (L p.1 p.2) (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (SF.RR p) (SB.RR (h4ConjParamV1 p)) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p)))
    (SF.Jop p i) (SF.jm p i) (Metric.ball (SF.qc j) (SF.rsqa j)) (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) (SF.qc j) (SB.qc i)
    (SF.rZsq j) (SF.rThsq j) (SB.rZmi i) (SB.rThmi i) (SB.Urev i) (SF.Urev j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p)
    (SB.pst i (h4ConjParamV1 p)) (SB.psti i (h4ConjParamV1 p)) (SB.st i (h4ConjParamV1 p)) (SB.sti i (h4ConjParamV1 p)) (SB.is i (h4ConjParamV1 p)) (SB.isi i (h4ConjParamV1 p))
    (SF.ch j p) (SF.lm j p) Metric.isOpen_ball (Metric.isOpen_ball.preimage s33c2_conjAng_cont)
    hCJ.hZ.1 hCJ.hTh.1 (hCI.hZ.1.trans_le hCI.hZ.2.1) (hCI.hTh.1.trans_le hCI.hTh.2.1)
    hCI.hUrev_o hCI.hUrev_c hCJ.hUrev_o hCJ.hUrev_c
    (fun q hq => ((hAnΦJ i (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    hFJ.hIndR hFJ.hIndRbar hFJ.hIndRb hFJ.hCalAff hFJ.hBase0 ((hFJ.hJrevI i).2.1.symm ▸ hUrevSub)
    (hFJ.hJrevI i).2.2.2.1 (hCI.hUrev_sub.trans (hFI.hRChart i).2.2.1)
    (fun pt hpt => (hCJ.hSt_fib p hp).2.1 (s33c2_h3Tube_mono (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le) (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1) (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1) hpt))
    (fun pt hpt => by
      have hIn := (hCJ.hSt_fib p hp).2.1 (s33c2_h3Tube_mono (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le) (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1) (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1) hpt)
      have hEqP : opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 p))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j (SF.pst j p pt) = f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p pt) :=
        (hFJ.hJrevI i).2.2.1 _ (hUrevSub hIn)
      dsimp only; rw [hEqP, ← hswbj]
      exact hRP.1 (s33c2_h3Tube_mono (Metric.ball_subset_ball hCJ.hAng.2.1.le) hCJ.hZ.2.1 hCJ.hTh.2.1 hpt))
    (fun pt hpt => by simpa only [hswbj, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using ((hDomP.2.2.1 ![pt.1.1, pt.1.2] (Metric.ball_subset_ball hCJ.hAng.2.1.le hpt.1)).2 pt.2 hpt.2).1)
    (by simpa only [hswbj] using hDomP.2.2.2)
    (fun q hq => by
      have hqV := hCJ.hVm_Vt1 (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le hq)
      refine ⟨by simpa only [hswbj] using hRP.2.2.2.1 hq, (hRP.2.2.2.2.2.1 q hqV).2.2.1, fun t ht => ?_⟩
      have hIn := (hCJ.hSt_fib p hp).2.1 (s33c2_h3Tube_lam0_mem (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le hq)
        (hCJ.hZ.1.trans_le (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1)) (hCJ.hTh.1.trans_le (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1)) ht)
      have hEqP : opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 p))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j (SF.pst j p (![0, q 0, q 1], ![t, 0, 0])) = f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p (![0, q 0, q 1], ![t, 0, 0])) :=
        (hFJ.hJrevI i).2.2.1 _ (hUrevSub hIn)
      dsimp only; rw [hEqP, ← hswbj]; exact (hRP.2.2.2.2.2.1 q hqV).2.2.2.2.2 t ht)
    hStSq (hPreEq.symm ▸ hStMidB)
    (fun z hz => ((hCI.hPsti_an (h4ConjParamV1 p, z) ⟨hpbar, hz⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    (hPreEq.symm ▸ fun pt hpt => hIb.2.1 (s33c2_h3Tube_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le) hCI.hZ.2.2.1 hCI.hTh.2.2.1 hpt))
    (hPreEq.symm ▸ fun pt hpt => hIb.2.2.2.1 pt (s33c2_h3Tube_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le) hCI.hZ.2.2.1 hCI.hTh.2.2.1 hpt))
    hIb.2.2.2.2.1 hIb.2.2.2.2.2.1
    (hPreEq.symm ▸ fun U1 U2 a1 a2 a3 a4 a5 a6 a7 => hIb.2.2.2.2.2.2.1 U1 U2 a1 a2 (a3.trans (s33c2_h3Tube_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le) hCI.hZ.2.2.1 hCI.hTh.2.2.1)) a4 a5 (a6.trans (Set.inter_subset_inter_right _ (Set.preimage_mono (s33c2_h3Tube_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le) hCI.hZ.2.2.1 hCI.hTh.2.2.1)))) a7)
    (hPreEq.symm ▸ fun U2 a1 a2 a3 => hIb.2.2.2.2.2.2.2.1 U2 a1 a2 (a3.trans (s33c2_h3Tube_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le) hCI.hZ.2.2.1 hCI.hTh.2.2.1)))
    (hFJ.hJrevI i).2.2.2.2.1 (hFJ.hJrevI i).2.2.2.2.2).1 (SF.qc j) (Metric.mem_ball_self hCJ.hAng.1))

set_option maxHeartbeats 400000 in
private lemma s33c2_build_mark
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1) (hBSemi : T_h_4c2d_lorentz_family_local_b_semi_v1) (hMark : T_h_4c2d_lorentz_family_local_mark_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (p_c : H1PassiveParameterV1 k) (hΩsO : IsOpen SF.Ω_s) (hpc : p_c ∈ SF.Ω_s)
    (hΩB : ∀ p ∈ SF.Ω_s, h4ConjParamV1 p ∈ SB.Ω_s)
    (hPar : ∀ p ∈ SF.Ω_s, p ∈ F.param ∧ h4ConjParamV1 p ∈ F.param ∧ (p, (0 : MPt)) ∈ F.base.pointParent ∧ (h4ConjParamV1 p, (0 : MPt)) ∈ F.base.pointParent)
    (hSw : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i) (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF)
    (hAnΦJ : ∀ i : Fin n, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
      opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 x.1))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 x.1))) i (SF.sw i) x.2) (SF.Ω_s ×ˢ SF.Urev (SF.sw i)))
    (i : Fin n) :
    ∃ (Ω_i : Set (H1PassiveParameterV1 k)) (mk : H1PassiveParameterV1 k → ℂ),
      IsOpen Ω_i ∧ p_c ∈ Ω_i ∧ Ω_i ⊆ SF.Ω_s ∧ AnalyticOnNhd ℂ mk Ω_i ∧ (∀ p ∈ Ω_i, mk p ≠ 0) ∧
      ∀ p ∈ Ω_i, opModPrincipal 0 (SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj opModGen0))))) (SF.qc (SF.sw i) 0, SF.qc (SF.sw i) 1) 1 = mk p := by
  apply s33c2_hide; intro G hG
  let j := SF.sw i; have hswbj : SB.sw j = i := (hSw i).2
  have hCJ := hSF.chart j; have hCI := hSB.chart i; obtain ⟨_, hRawJ⟩ := hCJ.hRaw_ex
  have hDom := fun p hp => s33c2_dom_mid hC2a F SF SB hΩB hSw hSF hSB p hp j
  have hPreEq : s33c2ConjAng ⁻¹' (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) = Metric.ball (SB.qc i) (SB.rmid i) := by ext q; simp [Set.mem_preimage, s33c2_conjAng_invol]
  have hBS_sq := fun p hp => s33c2_build_mark_bs hC2a hBSemi F SF SB hΩB hSw hSF hSB hAnΦJ i p hp
  exact hG (hMark F p_c SF.Ω_s n i j SF.rf SB.rf (SF.cst j) (SB.cst i) SF.RR SB.RR SB.Ja SF.jm
    (Metric.ball (SF.qc j) (SF.rsqa j)) (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) (SF.qc j) (SB.qc i)
    (SF.rZsq j) (SF.rThsq j) (SB.rZmi i) (SB.rThmi i) (SF.Urev j) (SF.pst j) (SF.st j) (SF.is j) (SF.isi j) (SB.pst i) (SB.st i) (SB.is i) (SB.isi i) (SF.ch j)
    hΩsO hpc hPar hCJ.hCst_idx (hCJ.hCst_X p_c hpc) (hCJ.hAng.2.2.2 (Metric.mem_ball_self (hCJ.hAng.1.trans (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1))))
    hCI.hCst_idx (hCI.hCst_X (h4ConjParamV1 p_c) (hΩB p_c hpc))
    (hCI.hAng.2.2.2 (Metric.ball_subset_ball hCI.hAng.2.2.1.le (show SF.ch j p_c (SF.qc j) ∈ s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i) from by simpa only [hswbj] using (hRawJ p_c hpc).2.2.2.1 (Metric.mem_ball_self hCJ.hAng.1))))
    Metric.isOpen_ball (Metric.mem_ball_self hCJ.hAng.1) (Metric.isOpen_ball.preimage s33c2_conjAng_cont)
    hCJ.hZ.1 hCJ.hTh.1 (hCI.hZ.1.trans_le hCI.hZ.2.1) (hCI.hTh.1.trans_le hCI.hTh.2.1)
    (hCJ.hPst_an.mono (Set.prod_mono subset_rfl (s33c2_h3Tube_mono (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le) (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1) (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1))))
    (hAnΦJ i) (hCJ.hCh_an.mono (Set.prod_mono subset_rfl ((Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le).trans hCJ.hVm_Vt1)))
    (fun p hp => by
      apply s33c2_hide; intro G_ hG_
      have hpbar : h4ConjParamV1 p ∈ SB.Ω_s := hΩB p hp
      have hFJ := hSF.fib p hp; have hIb := hCI.hSt_fib _ hpbar; have hDomP := hDom p hp
      have hStSq := s33c2_shrink hC2a hDomP.1 (SF.qc j) hCJ.hAng.1
        (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le) hCJ.hZ.1 (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1) hCJ.hTh.1 (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1)
      have hStRbI : H1ChosenStraighteningV1 (SB.RR (h4ConjParamV1 p)) 0 i (SB.qc i 0, SB.qc i 1) (Metric.ball (SB.qc i) (SB.rmod i)) (SB.rZm i) (SB.rThm i)
          (SB.pst i (h4ConjParamV1 p)) (SB.st i (h4ConjParamV1 p)) (SB.is i (h4ConjParamV1 p)) (SB.isi i (h4ConjParamV1 p)) := by
        simpa only [hswbj] using hDomP.2.1
      have hStMidB := s33c2_shrink hC2a hStRbI (SB.qc i) (hCI.hAng.1.trans hCI.hAng.2.1) (Metric.ball_subset_ball hCI.hAng.2.2.1.le)
        (hCI.hZ.1.trans_le hCI.hZ.2.1) hCI.hZ.2.2.1 (hCI.hTh.1.trans_le hCI.hTh.2.1) hCI.hTh.2.2.1
      have hMapsUrev : Set.MapsTo (SF.pst j p) (h3Tube (Metric.ball (SF.qc j) (SF.rsqa j)) (SF.rZsq j) (SF.rThsq j)) (SF.Urev j) :=
        fun pt hpt => (hCJ.hSt_fib p hp).2.1 (s33c2_h3Tube_mono (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le) (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1) (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1) hpt)
      have hInUOp : SF.pst j p (![0, SF.qc j 0, SF.qc j 1], ![1, 0, 0]) ∈ opCompDtgt (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j := by
        rw [(hFJ.hJrevI i).2.1]
        exact (hFJ.hRChart j).2.2.1 (hCJ.hUrev_sub (hMapsUrev (s33c2_h3Tube_lam0_mem (Metric.mem_ball_self hCJ.hAng.1) hCJ.hZ.1 hCJ.hTh.1 one_ne_zero)))
      have hDtgt_qc : ((SF.qc j 0, SF.qc j 1), (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) 0 i j := by
        have h := ((hDomP.2.2.1 (SF.qc j) (Metric.mem_ball_self (hCJ.hAng.1.trans hCJ.hAng.2.1))).2 1 one_ne_zero).1
        rw [hswbj] at h; exact h
      obtain ⟨K_ep, K_epBar, γ, γBar, fγ, fγBar, C_p, Cbar_p, old_p, oldBar_p, hAff, hFMod, hK1, hK2, hOld1, hSame1, hOld2, hRead, hWin⟩ := hFJ.hEpEx
      obtain ⟨Rw, hRwi, hRwj, hRwc, hRwm⟩ := hWin i j (SF.qc j 0, SF.qc j 1) hDtgt_qc
      exact hG_ ⟨hFJ.hIndO, hFJ.hIndOb, hFJ.hIndR, hFJ.hIndRbar, hFJ.hIndRb, hFJ.hRefR, hFJ.hRefRb, hFJ.hCalAff, hFJ.hBase0,
        hMapsUrev, hInUOp.2.2.2,
        (fun pt hpt => by simpa only [hswbj, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using ((hDomP.2.2.1 ![pt.1.1, pt.1.2] (Metric.ball_subset_ball hCJ.hAng.2.1.le hpt.1)).2 pt.2 hpt.2).1),
        (by simpa only [hswbj] using hDomP.2.2.2), (by simpa only [hswbj] using (hRawJ p hp).2.2.2.1 (Metric.mem_ball_self hCJ.hAng.1)),
        (hBS_sq p hp).1, (hBS_sq p hp).2, hStSq,
        (fun V' h1 h2 _ => (hCJ.hSt_fib p hp).2.2.2.2.2.2.2.2.2.2.1 V' h1 (h2.trans (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le))),
        hPreEq.symm ▸ hStMidB,
        (fun V' h1 h2 _ => hIb.2.2.2.2.2.2.2.2.2.2.2 V' h1 (by rw [hPreEq] at h2; exact h2.trans (Metric.ball_subset_ball hCI.hAng.2.2.1.le))),
        (fun W_src W_tgt hPair => ⟨((hFJ.hJrevI i).2.2.2.2.1 W_src W_tgt hPair).2.2.1, ((hFJ.hJrevI i).2.2.2.2.1 W_src W_tgt hPair).2.2.2⟩),
        ⟨K_ep, K_epBar, γ, γBar, fγ, fγBar, C_p, Cbar_p, old_p, oldBar_p, SF.cmp p, hAff, hFMod i, hK1, hK2, hOld1, hSame1, hOld2, hRead,
          ⟨Rw, hRwi, hRwj, by rw [hRwc]; ext l; fin_cases l <;> rfl, hRwm⟩⟩⟩))

set_option maxHeartbeats 800000 in
private lemma s33c2_build_one_side
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1) (hTau : T_h_4c2d_lorentz_family_tau_j_norm_v1) (hBSemi : T_h_4c2d_lorentz_family_local_b_semi_v1) (hMark : T_h_4c2d_lorentz_family_local_mark_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C} {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (rZ rTh : ℝ) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (p_c : H1PassiveParameterV1 k)
    (hΩsO : IsOpen SF.Ω_s) (hpc : p_c ∈ SF.Ω_s)
    (hΩB : ∀ p ∈ SF.Ω_s, h4ConjParamV1 p ∈ SB.Ω_s)
    (hPar : ∀ p ∈ SF.Ω_s, p ∈ F.param ∧ h4ConjParamV1 p ∈ F.param ∧ (p, (0 : MPt)) ∈ F.base.pointParent ∧ (h4ConjParamV1 p, (0 : MPt)) ∈ F.base.pointParent)
    (hSw : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i)
    (hRle : ∀ j, rZ ≤ SF.rZsq j ∧ rTh ≤ SF.rThsq j ∧ rZ ≤ SB.rZsq j ∧ rTh ≤ SB.rThsq j)
    (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF) :
    let B : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec :=
      fun p i v => SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj v))))
    let τ_def : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec :=
      fun p i v => opModSmul (opModPrincipal 0 (B p i opModGen0) (SF.qc (SF.sw i) 0, SF.qc (SF.sw i) 1) 1 / SF.jj (SF.sw i) p (SF.qc (SF.sw i))) (SF.AA (SF.sw i) p v)
    ∃ Ω_loc : Set (H1PassiveParameterV1 k), IsOpen Ω_loc ∧ p_c ∈ Ω_loc ∧ Ω_loc ⊆ SF.Ω_s ∧
      (∀ p ∈ Ω_loc, ∀ j : Fin n, S33c2DomProp SF SB rZ rTh p j) ∧
      (∀ Ω' : Set (H1PassiveParameterV1 k), IsOpen Ω' → Ω' ⊆ Ω_loc →
        ∀ i : Fin n,
          (∀ p ∈ Ω',
            (∀ d v, opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmod i)}) v →
              opModEqOn (h1SymbolCone (Metric.ball (SF.qc (SF.sw i)) (SF.rmid (SF.sw i)))) (B p i v) (τ_def p i v)) ∧
            (∀ d v, opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmid i)}) v →
              opModEqOn (h1SymbolCone (Metric.ball (SF.qc (SF.sw i)) (SF.rsqa (SF.sw i)))) (B p i v) (τ_def p i v))) ∧
          (∀ d w, h4JointModuleFamilyV1 Ω' {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmod i)} d w →
            h4JointModuleFamilyV1 Ω' (Metric.ball (SF.qc (SF.sw i)) (SF.rmid (SF.sw i))) d (fun p => τ_def p i (w p))) ∧
          (∀ d w, h4JointModuleFamilyV1 Ω' {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmid i)} d w →
            h4JointModuleFamilyV1 Ω' (Metric.ball (SF.qc (SF.sw i)) (SF.rsqa (SF.sw i))) d (fun p => τ_def p i (w p)))) := by
  let B : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec :=
    fun p i v => SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj v))))
  let τ_def : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec :=
    fun p i v => opModSmul (opModPrincipal 0 (B p i opModGen0) (SF.qc (SF.sw i) 0, SF.qc (SF.sw i) 1) 1 / SF.jj (SF.sw i) p (SF.qc (SF.sw i))) (SF.AA (SF.sw i) p v)
  have hDom := fun p hp j => s33c2_dom_mid hC2a F SF SB hΩB hSw hSF hSB p hp j
  have hAnΦJ : ∀ i : Fin n, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
      opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 x.1))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 x.1))) i (SF.sw i) x.2) (SF.Ω_s ×ˢ SF.Urev (SF.sw i)) := fun i => by
    let j := SF.sw i; have hCJ := hSF.chart j
    have hAnS := hC2a.2.2.2.2.2.2 hΩsO hCJ.hrt_lt hCJ.hUrev_sub hCJ.hPh_an (fun p hp y hy => ⟨(hCJ.hPh_fib p hp y hy).1, (hCJ.hPh_fib p hp y hy).2.1⟩)
    exact fun ⟨p, q⟩ ⟨hp, hq⟩ => (hAnS (p, q) ⟨hp, hq⟩).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨SF.Ω_s ×ˢ SF.Urev j, (hΩsO.prod hCJ.hUrev_o).mem_nhds ⟨hp, hq⟩, fun ⟨p', q'⟩ ⟨hp', hq'⟩ =>
        by have hF' := hSF.fib p' hp'; exact ((hF'.hJrevI i).2.2.1 q' ((hF'.hRChart j).2.2.1 (hCJ.hUrev_sub hq'))).symm⟩)
  have hMarkEx := fun i : Fin n => s33c2_build_mark hC2a hBSemi hMark F SF SB p_c hΩsO hpc hΩB hPar hSw hSF hSB hAnΦJ i
  choose Ω_i mk_i hΩiO hpc_i hΩiSub hMkiAn hMkiNe hMkiEq using hMarkEx
  let Ω_loc : Set (H1PassiveParameterV1 k) := SF.Ω_s ∩ ⋂ i : Fin n, Ω_i i
  refine ⟨Ω_loc, hΩsO.inter (isOpen_iInter_of_finite hΩiO), ⟨hpc, Set.mem_iInter.mpr hpc_i⟩, Set.inter_subset_left, fun p hp j => ?_, fun Ω' hΩ'O hΩ'Sub i => ?_⟩
  · have hpS := hp.1; have hDomP := hDom p hpS j; have hCJ := hSF.chart j
    obtain ⟨_, hRawJ⟩ := hCJ.hRaw_ex
    have hV1o : IsOpen (SF.ch j p '' Metric.ball (SF.qc j) (SF.rmid j)) :=
      hC2a.2.2.2.1.1 hCJ.hVt1_o hCJ.hVs1_o Metric.isOpen_ball ((Metric.ball_subset_ball hCJ.hAng.2.2.1.le).trans hCJ.hVm_Vt1)
        (fun q hq => (hCJ.hCh_an (p, q) ⟨hpS, hq⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hCJ.hChi_an (p, q) ⟨hpS, hq⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => ⟨((hRawJ p hpS).2.2.2.2.2.1 q hq).1, ((hRawJ p hpS).2.2.2.2.2.1 q hq).2.1⟩)
    exact ⟨hC2a.2.1.2 hDomP.1 Metric.isOpen_ball (convex_ball _ _).isPreconnected
        (s33c2_vec2_mem_ball (hCJ.hAng.1.trans (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1))) subset_rfl
        hrZ ((hRle j).1.trans (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1)) hrTh ((hRle j).2.1.trans (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1)),
      fun pt hpt => ((hDomP.2.2.1 ![pt.1.1, pt.1.2] hpt.1).2 pt.2 hpt.2).1,
      fun pt ⟨⟨q, hq, hEq⟩, ht⟩ => by
        have h := ((hDomP.2.2.1 q hq).2 pt.2 ht).2
        have hqEq : (SF.ch j p q 0, SF.ch j p q 1) = pt.1 := Prod.ext (congrFun hEq 0) (congrFun hEq 1)
        rw [hqEq] at h; exact h,
      hV1o, hDomP.2.2.2, fun q hq => (hDomP.2.2.1 q hq).1⟩
  · let j := SF.sw i; have hswbj : SB.sw j = i := (hSw i).2
    have hΩ'i : Ω' ⊆ Ω_i i := fun _ hp => Set.mem_iInter.mp (hΩ'Sub hp).2 i; have hΩ's : Ω' ⊆ SF.Ω_s := hΩ'Sub.trans Set.inter_subset_left
    have hCJ := hSF.chart j; have hCI := hSB.chart i
    obtain ⟨ψstI, hRawJ⟩ := hCJ.hRaw_ex
    have hTauRes := hTau Ω' (SF.Vt1 j) (SF.Vs1 j) (SF.qc j) (SF.rZt1 j) (SF.rTht1 j) (SF.rZs1 j) (SF.rThs1 j)
      (fun p pt => s33c2SwapConj (SB.psti i (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p pt)))))
      (fun p z => SF.psti j p (f1ContactSymplect (fun w => conjVec (SB.Ph i (h4ConjParamV1 p) (conjVec w))) (fun w => (SF.cc j p (conjVec (SB.Ph i (h4ConjParamV1 p) (conjVec w))))⁻¹) (g5ConjPhasePt (SB.pst i (h4ConjParamV1 p) (s33c2SwapConj z)))))
      (SF.ch j) (SF.chi j) (SF.lm j) (SF.jj j)
      (fun p S => SF.st j p (SF.Jop p i (f1ZConj (SB.sti i (h4ConjParamV1 p) (h4LinearBaseOp s33c2SwapM (f1ZConj S)))))) ψstI (SF.AA j) (SF.AAI j) (mk_i i)
      hΩ'O hCJ.hVt1_o (hCJ.hVm_Vt1 (Metric.mem_ball_self (hCJ.hAng.1.trans (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1)))) hCJ.hVs1_o hCJ.hrZt1 hCJ.hrTht1 hCJ.hrZs1 hCJ.hrThs1
      (by simpa only [hswbj] using hCJ.hΦst_an.mono (Set.prod_mono hΩ's subset_rfl))
      (by simpa only [hswbj] using hCJ.hΦstI_an.mono (Set.prod_mono hΩ's subset_rfl))
      (hCJ.hCh_an.mono (Set.prod_mono hΩ's subset_rfl)) (hCJ.hChi_an.mono (Set.prod_mono hΩ's subset_rfl))
      (hCJ.hJj_an.mono (Set.prod_mono hΩ's subset_rfl)) ((hMkiAn i).mono hΩ'i) (fun p hp => hMkiNe i p (hΩ'i hp))
      (fun p hp => by rw [← hswbj]; exact (hRawJ p (hΩ's hp)).2.2.2.2.2.1)
      (fun p hp => by dsimp only; rw [← hswbj]; exact ⟨(hRawJ p (hΩ's hp)).2.2.2.2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.2.2.1⟩)
      (fun Ω'' V1 V2 m P a1 a2 => by rw [← hswbj]; exact hCJ.hΨst_an Ω'' V1 V2 m P a1 (a2.trans hΩ's))
      (fun p hp => by rw [← hswbj]; exact ⟨(hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.2.2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.2.2.2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (s33c2_h4Joint_mono hCJ.hVt1_o hΩ's subset_rfl hCJ.hAA_jm)
    have hτEq : ∀ p ∈ Ω', ∀ v, τ_def p i v = opModSmul (mk_i i p / SF.jj j p (SF.qc j)) (SF.AA j p v) := fun p hp v => by dsimp only [τ_def]; rw [hMkiEq i p (hΩ'i hp)]
    refine ⟨fun p hp => ?_,
      fun d w hw => hC2a.2.2.2.2.1 hΩ'O Metric.isOpen_ball
        ((hTauRes.2.2.2.2.2.1 Ω' (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmod i)) (Metric.ball (SF.qc j) (SF.rmid j)) (SB.rZm i) (SB.rThm i) (SF.rZmi j) (SF.rThmi j) hΩ'O subset_rfl
          (Metric.isOpen_ball.preimage s33c2_conjAng_cont) (by simpa only [hswbj] using hCJ.hVmb_Vs1)
          Metric.isOpen_ball ((Metric.ball_subset_ball hCJ.hAng.2.2.1.le).trans hCJ.hVm_Vt1)
          (hCI.hZ.1.trans_le (hCI.hZ.2.1.trans hCI.hZ.2.2.1)) (by simpa only [hswbj] using hCJ.hZB_le.1)
          (hCI.hTh.1.trans_le (hCI.hTh.2.1.trans hCI.hTh.2.2.1)) (by simpa only [hswbj] using hCJ.hZB_le.2)
          (hCJ.hZ.1.trans_le hCJ.hZ.2.1) (hCJ.hZ.2.2.1.trans hCJ.hZ.2.2.2) (hCJ.hTh.1.trans_le hCJ.hTh.2.1) (hCJ.hTh.2.2.1.trans hCJ.hTh.2.2.2)
          (fun p hp => by rw [← hswbj]; exact ⟨(hRawJ p (hΩ's hp)).2.1, (hRawJ p (hΩ's hp)).2.2.1⟩)).2 d w hw)
        (fun p hp k' x _ => congrFun (congrFun (congrFun (hτEq p hp (w p)).symm k') x.1) x.2),
      fun d w hw => hC2a.2.2.2.2.1 hΩ'O Metric.isOpen_ball
        ((hTauRes.2.2.2.2.2.1 Ω' (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) (Metric.ball (SF.qc j) (SF.rsqa j)) (SB.rZmi i) (SB.rThmi i) (SF.rZsq j) (SF.rThsq j) hΩ'O subset_rfl
          (Metric.isOpen_ball.preimage s33c2_conjAng_cont) ((Set.preimage_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le)).trans (by simpa only [hswbj] using hCJ.hVmb_Vs1))
          Metric.isOpen_ball ((Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le).trans hCJ.hVm_Vt1)
          (hCI.hZ.1.trans_le hCI.hZ.2.1) (hCI.hZ.2.2.1.trans (by simpa only [hswbj] using hCJ.hZB_le.1))
          (hCI.hTh.1.trans_le hCI.hTh.2.1) (hCI.hTh.2.2.1.trans (by simpa only [hswbj] using hCJ.hZB_le.2))
          hCJ.hZ.1 (hCJ.hZ.2.1.trans (hCJ.hZ.2.2.1.trans hCJ.hZ.2.2.2)) hCJ.hTh.1 (hCJ.hTh.2.1.trans (hCJ.hTh.2.2.1.trans hCJ.hTh.2.2.2))
          (fun p hp => by rw [← hswbj]; exact ⟨(hRawJ p (hΩ's hp)).2.2.2.1, (hRawJ p (hΩ's hp)).2.2.2.2.1⟩)).2 d w hw)
        (fun p hp k' x _ => congrFun (congrFun (congrFun (hτEq p hp (w p)).symm k') x.1) x.2)⟩
    have hpS := hΩ's hp; have hpbar : h4ConjParamV1 p ∈ SB.Ω_s := hΩB p hpS
    have hFJ := hSF.fib p hpS; have hFI := hSB.fib (h4ConjParamV1 p) hpbar
    have hRP := hRawJ p hpS; have hIb := hCI.hSt_fib _ hpbar; have hDomP := hDom p hpS j
    have hUrevSub : SF.Urev j ⊆ (SF.RR p).UOp j := hCJ.hUrev_sub.trans (hFJ.hRChart j).2.2.1
    have hMatchOn : ∀ (V1 V2 : Set H3ModQ) (q1_src : H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → IsPreconnected (s33c2ConjAng ⁻¹' V1) → q1_src ∈ s33c2ConjAng ⁻¹' V1 → V1 ⊆ s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmod i) →
        h1SymbolCone V1 ⊆ opCompModDsrcV2 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j →
        IsOpen V2 → IsPreconnected V2 → SF.qc j ∈ V2 → V2 ⊆ Metric.ball (SF.qc j) (SF.rmid j) →
        0 < rZ1 → rZ1 ≤ SB.rZm i → 0 < rTh1 → rTh1 ≤ SB.rThm i → 0 < rZ2 → rZ2 ≤ SF.rZmi j → 0 < rTh2 → rTh2 ≤ SF.rThmi j →
        Set.MapsTo (SF.ch j p) V2 V1 →
        Set.MapsTo (fun pt => s33c2SwapConj (SB.psti i (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p pt))))) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        ∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V2) (B p i v) (τ_def p i v) := by
      intro V1 V2 q1_src rZ1 rTh1 rZ2 rTh2 hV1o hV1p hq1s hV1s hV1src hV2o hV2p hqc2 hV2s hrZ1 hrZ1le hrTh1 hrTh1le hrZ2 hrZ2le hrTh2 hrTh2le hChMap hΦMap d v hv
      have hV1Sb : s33c2ConjAng ⁻¹' V1 ⊆ Metric.ball (SB.qc i) (SB.rmod i) := fun q hq => by have := hV1s hq; simpa [Set.mem_preimage, s33c2_conjAng_invol] using this
      have hBS := (hBSemi i j (L p.1 p.2) (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (SF.RR p) (SB.RR (h4ConjParamV1 p)) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p)))
        (SF.Jop p i) (SF.jm p i) V2 V1 (SF.qc j) q1_src rZ2 rTh2 rZ1 rTh1 (SB.Urev i) (SF.Urev j) (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p)
        (SB.pst i (h4ConjParamV1 p)) (SB.psti i (h4ConjParamV1 p)) (SB.st i (h4ConjParamV1 p)) (SB.sti i (h4ConjParamV1 p)) (SB.is i (h4ConjParamV1 p)) (SB.isi i (h4ConjParamV1 p))
        (SF.ch j p) (SF.lm j p) hV2o hV1o hrZ2 hrTh2 hrZ1 hrTh1 hCI.hUrev_o hCI.hUrev_c hCJ.hUrev_o hCJ.hUrev_c
        (fun q hq => ((hAnΦJ i (p, q) ⟨hpS, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        hFJ.hIndR hFJ.hIndRbar hFJ.hIndRb hFJ.hCalAff hFJ.hBase0 ((hFJ.hJrevI i).2.1.symm ▸ hUrevSub)
        (hFJ.hJrevI i).2.2.2.1 (hCI.hUrev_sub.trans (hFI.hRChart i).2.2.1)
        (fun pt hpt => (hCJ.hSt_fib p hpS).2.1 (s33c2_h3Tube_mono (hV2s.trans (Metric.ball_subset_ball hCJ.hAng.2.2.1.le)) (hrZ2le.trans hCJ.hZ.2.2.1) (hrTh2le.trans hCJ.hTh.2.2.1) hpt))
        (fun pt hpt => by
          have hIn := (hCJ.hSt_fib p hpS).2.1 (s33c2_h3Tube_mono (hV2s.trans (Metric.ball_subset_ball hCJ.hAng.2.2.1.le)) (hrZ2le.trans hCJ.hZ.2.2.1) (hrTh2le.trans hCJ.hTh.2.2.1) hpt)
          have hEqP : opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 p))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j (SF.pst j p pt) = f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p pt) :=
            (hFJ.hJrevI i).2.2.1 _ (hUrevSub hIn)
          change opCompPhaseMap _ _ i j (SF.pst j p pt) ∈ f1ConjPhaseSet (SB.Urev i)
          rw [hEqP, ← hswbj]; exact hRP.1 (s33c2_h3Tube_mono hV2s hrZ2le hrTh2le hpt))
        (fun pt hpt => by simpa only [hswbj, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using ((hDomP.2.2.1 ![pt.1.1, pt.1.2] (hV2s hpt.1)).2 pt.2 hpt.2).1) hV1src
        (fun q hq => by
          have hqV := hCJ.hVm_Vt1 (Metric.ball_subset_ball hCJ.hAng.2.2.1.le (hV2s hq))
          refine ⟨hChMap hq, (hRP.2.2.2.2.2.1 q hqV).2.2.1, fun t ht => ?_⟩
          have hIn := (hCJ.hSt_fib p hpS).2.1 (s33c2_h3Tube_lam0_mem (Metric.ball_subset_ball hCJ.hAng.2.2.1.le (hV2s hq)) (hrZ2.trans_le (hrZ2le.trans hCJ.hZ.2.2.1)) (hrTh2.trans_le (hrTh2le.trans hCJ.hTh.2.2.1)) ht)
          have hEqP : opCompPhaseMap (conjOpTuple (SB.RR (h4ConjParamV1 p))) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j (SF.pst j p (![0, q 0, q 1], ![t, 0, 0])) = f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p (![0, q 0, q 1], ![t, 0, 0])) :=
            (hFJ.hJrevI i).2.2.1 _ (hUrevSub hIn)
          dsimp only; rw [hEqP, ← hswbj]; exact (hRP.2.2.2.2.2.1 q hqV).2.2.2.2.2 t ht)
        (hC2a.2.1.2 hDomP.1 hV2o hV2p (by
            have h : ![SF.qc j 0, SF.qc j 1] = SF.qc j := by ext m; fin_cases m <;> rfl
            change ![SF.qc j 0, SF.qc j 1] ∈ V2; rw [h]; exact hqc2) (hV2s.trans (Metric.ball_subset_ball hCJ.hAng.2.2.1.le)) hrZ2 (hrZ2le.trans hCJ.hZ.2.2.1) hrTh2 (hrTh2le.trans hCJ.hTh.2.2.1))
        (hC2a.2.1.2 (hswbj ▸ hDomP.2.1) (hV1o.preimage s33c2_conjAng_cont) hV1p (by rw [s33c2_vec2_eta]; exact hq1s) hV1Sb hrZ1 hrZ1le hrTh1 hrTh1le)
        (fun z hz => ((hCI.hPsti_an (h4ConjParamV1 p, z) ⟨hpbar, hz⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        (fun pt hpt => hIb.2.1 (s33c2_h3Tube_mono hV1Sb hrZ1le hrTh1le hpt))
        (fun pt hpt => hIb.2.2.2.1 pt (s33c2_h3Tube_mono hV1Sb hrZ1le hrTh1le hpt)) hIb.2.2.2.2.1 hIb.2.2.2.2.2.1
        (fun U1 U2 a1 a2 a3 a4 a5 a6 a7 => hIb.2.2.2.2.2.2.1 U1 U2 a1 a2 (a3.trans (s33c2_h3Tube_mono hV1Sb hrZ1le hrTh1le)) a4 a5 (a6.trans (Set.inter_subset_inter_right _ (Set.preimage_mono (s33c2_h3Tube_mono hV1Sb hrZ1le hrTh1le)))) a7)
        (fun U2 a1 a2 a3 => hIb.2.2.2.2.2.2.2.1 U2 a1 a2 (a3.trans (s33c2_h3Tube_mono hV1Sb hrZ1le hrTh1le)))
        (hFJ.hJrevI i).2.2.2.2.1 (hFJ.hJrevI i).2.2.2.2.2).2
      have hEqM := hTauRes.2.2.2.2.2.2 p hp V1 V2 rZ1 rTh1 rZ2 rTh2 (B p i) hV1o (hV1s.trans (by simpa only [hswbj] using hCJ.hVmb_Vs1))
        hV2o hV2p hqc2 ((hV2s.trans (Metric.ball_subset_ball hCJ.hAng.2.2.1.le)).trans hCJ.hVm_Vt1)
        hrZ1 (hrZ1le.trans (by simpa only [hswbj] using hCJ.hZB_le.1)) hrTh1 (hrTh1le.trans (by simpa only [hswbj] using hCJ.hZB_le.2))
        hrZ2 (hrZ2le.trans (hCJ.hZ.2.2.1.trans hCJ.hZ.2.2.2)) hrTh2 (hrTh2le.trans (hCJ.hTh.2.2.1.trans hCJ.hTh.2.2.2))
        hChMap hΦMap (fun V1' V2' a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 c5 c6 c7 c8 d1 d2 =>
          hBS V1' V2' a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 c5 c6 c7 c8 d1 (fun pt hpt => by
            have hIn := (hCJ.hSt_fib p hpS).2.1 (s33c2_h3Tube_mono ((b4.trans hV2s).trans (Metric.ball_subset_ball hCJ.hAng.2.2.1.le))
              ((c6.trans hrZ2le).trans hCJ.hZ.2.2.1) ((c8.trans hrTh2le).trans hCJ.hTh.2.2.1) hpt)
            dsimp only [j]; rw [(hFJ.hJrevI i).2.2.1 _ (hUrevSub hIn)]; exact d2 hpt)) (hMkiEq i p (hΩ'i hp)) d v hv
      intro k' x hx; rw [hτEq p hp v]; exact hEqM k' x hx
    refine ⟨fun d v hv => ?_, fun d v hv => ?_⟩
    · let V1 := SF.ch j p '' Metric.ball (SF.qc j) (SF.rmid j)
      have hV1o : IsOpen V1 := hC2a.2.2.2.1.1 hCJ.hVt1_o hCJ.hVs1_o Metric.isOpen_ball ((Metric.ball_subset_ball hCJ.hAng.2.2.1.le).trans hCJ.hVm_Vt1)
        (fun q hq => (hCJ.hCh_an (p, q) ⟨hpS, hq⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => (hCJ.hChi_an (p, q) ⟨hpS, hq⟩).comp (analyticAt_const.prod analyticAt_id))
        (fun q hq => ⟨(hRP.2.2.2.2.2.1 q hq).1, (hRP.2.2.2.2.2.1 q hq).2.1⟩)
      have hV1s : V1 ⊆ s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmod i) := by rintro _ ⟨q, hq, rfl⟩; simpa only [hswbj] using hRP.2.1 hq
      have hPreV1 : s33c2ConjAng ⁻¹' V1 = (fun q => s33c2ConjAng (SF.ch j p q)) '' Metric.ball (SF.qc j) (SF.rmid j) := by
        ext q; constructor
        · rintro ⟨q', hq', hEq⟩; exact ⟨q', hq', by dsimp only; rw [hEq, s33c2_conjAng_invol]⟩
        · rintro ⟨q', hq', hEq⟩; exact ⟨q', hq', by rw [← hEq, s33c2_conjAng_invol]⟩
      have hV1p : IsPreconnected (s33c2ConjAng ⁻¹' V1) := by
        rw [hPreV1]; refine (convex_ball (SF.qc j) (SF.rmid j)).isPreconnected.image _ fun q hq => ?_
        have hqV := hCJ.hVm_Vt1 (Metric.ball_subset_ball hCJ.hAng.2.2.1.le hq)
        exact (s33c2_conjAng_cont.continuousAt.comp ((hCJ.hCh_an (p, q) ⟨hpS, hqV⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt).continuousWithinAt
      have hV1src : h1SymbolCone V1 ⊆ opCompModDsrcV2 (conjOpTuple (SB.RR (h4ConjParamV1 p))) (SF.RR p) (conjCalibratedAffineHom (SB.Ja (h4ConjParamV1 p))) i j := by
        rintro ⟨q1, t⟩ ⟨⟨q, hq, hEq⟩, ht⟩; have h := ((hDomP.2.2.1 q hq).2 t ht).2
        have hqEq : (SF.ch j p q 0, SF.ch j p q 1) = q1 := Prod.ext (congrFun hEq 0) (congrFun hEq 1); simpa [hswbj, hqEq] using h
      have hv1 := s33c2_opModIsAnalytic_mono (s33c2_h1SymbolCone_open hV1o) (s33c2_h1SymbolCone_conic V1) (fun (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ h1SymbolCone V1) => (⟨hV1s hpt.1, hpt.2⟩ : pt ∈ h1SymbolCone _)) hv
      intro k' pt hpt; let q := ![pt.1.1, pt.1.2]; let r := (dist q (SF.qc j) + SF.rmid j) / 2
      have hr_pos : 0 < r := by dsimp only [r]; linarith [dist_nonneg (x := q) (y := SF.qc j), hCJ.hAng.1.trans hCJ.hAng.2.1]
      have hr_lt : r < SF.rmid j := by dsimp only [r, j, q]; linarith [Metric.mem_ball.mp hpt.1]
      have hqBr : q ∈ Metric.ball (SF.qc j) r := by rw [Metric.mem_ball]; dsimp only [r, j, q]; linarith [Metric.mem_ball.mp hpt.1]
      have hΦAn' : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          s33c2SwapConj (SB.psti i (h4ConjParamV1 x.1) (g5ConjPhasePt (f1ContactSymplect (SF.Ph j x.1) (SF.cc j x.1) (SF.pst j x.1 x.2)))))
          (SF.Ω_s ×ˢ h3Tube (SF.Vt1 j) (SF.rZt1 j) (SF.rTht1 j)) := by simpa only [hswbj] using hCJ.hΦst_an
      obtain ⟨rZ2, rTh2, hrZ2, hrZ2le, hrTh2, hrTh2le, hMapsR⟩ := hC2a.2.2.2.1.2
        (Φ := fun pt => s33c2SwapConj (SB.psti i (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (SF.Ph j p) (SF.cc j p) (SF.pst j p pt))))) hV1o
        (hCJ.hZ.1.trans_le hCJ.hZ.2.1) (hCJ.hTh.1.trans_le hCJ.hTh.2.1)
        (hCI.hZ.1.trans_le (hCI.hZ.2.1.trans hCI.hZ.2.2.1)) (hCI.hTh.1.trans_le (hCI.hTh.2.1.trans hCI.hTh.2.2.1))
        (fun x hx => ((hΦAn' (p, x) ⟨hpS, s33c2_h3Tube_mono ((Metric.ball_subset_ball hCJ.hAng.2.2.1.le).trans hCJ.hVm_Vt1)
          (hCJ.hZ.2.2.1.trans hCJ.hZ.2.2.2) (hCJ.hTh.2.2.1.trans hCJ.hTh.2.2.2) hx⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
        (fun x hx c' hc' => by
          have hH := hRP.2.2.2.2.2.2.2.2.1 x (s33c2_h3Tube_mono ((Metric.ball_subset_ball hCJ.hAng.2.2.1.le).trans hCJ.hVm_Vt1)
            (hCJ.hZ.2.2.1.trans hCJ.hZ.2.2.2) (hCJ.hTh.2.2.1.trans hCJ.hTh.2.2.2) hx) c' hc'
          rw [hswbj] at hH; exact hH)
        hr_pos (Metric.closedBall_subset_ball hr_lt)
        (fun q' hq' => by
          have hq'M := Metric.closedBall_subset_ball hr_lt hq'; have hq'V := hCJ.hVm_Vt1 (Metric.ball_subset_ball hCJ.hAng.2.2.1.le hq'M)
          have hEq := (hRP.2.2.2.2.2.1 q' hq'V).2.2.2.2.2 1 one_ne_zero
          dsimp only at hEq; rw [hswbj, mul_one] at hEq; rw [hEq]
          exact s33c2_h3Tube_lam0_mem ⟨q', hq'M, rfl⟩ (hCI.hZ.1.trans_le (hCI.hZ.2.1.trans hCI.hZ.2.2.1)) (hCI.hTh.1.trans_le (hCI.hTh.2.1.trans hCI.hTh.2.2.1)) (hRP.2.2.2.2.2.1 q' hq'V).2.2.1)
      exact hMatchOn V1 (Metric.ball (SF.qc j) r) (s33c2ConjAng (SF.ch j p (SF.qc j))) (SB.rZm i) (SB.rThm i) rZ2 rTh2
        hV1o hV1p (by simp [Set.mem_preimage, s33c2_conjAng_invol]; exact ⟨SF.qc j, Metric.mem_ball_self (hCJ.hAng.1.trans hCJ.hAng.2.1), rfl⟩)
        hV1s hV1src Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr_pos) (Metric.ball_subset_ball hr_lt.le)
        (hCI.hZ.1.trans_le (hCI.hZ.2.1.trans hCI.hZ.2.2.1)) le_rfl (hCI.hTh.1.trans_le (hCI.hTh.2.1.trans hCI.hTh.2.2.1)) le_rfl
        hrZ2 hrZ2le hrTh2 hrTh2le (fun q' hq' => ⟨q', Metric.ball_subset_ball hr_lt.le hq', rfl⟩) hMapsR d v hv1 k' pt ⟨hqBr, hpt.2⟩
    · have hPreEq : s33c2ConjAng ⁻¹' (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) = Metric.ball (SB.qc i) (SB.rmid i) := by ext q; simp [Set.mem_preimage, s33c2_conjAng_invol]
      exact hMatchOn (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i)) (Metric.ball (SF.qc j) (SF.rsqa j)) (SB.qc i) (SB.rZmi i) (SB.rThmi i) (SF.rZsq j) (SF.rThsq j)
        (Metric.isOpen_ball.preimage s33c2_conjAng_cont) (hPreEq.symm ▸ (convex_ball _ _).isPreconnected)
        (hPreEq.symm ▸ Metric.mem_ball_self (hCI.hAng.1.trans hCI.hAng.2.1)) (Set.preimage_mono (Metric.ball_subset_ball hCI.hAng.2.2.1.le))
        (by simpa only [hswbj] using hDomP.2.2.2) Metric.isOpen_ball (convex_ball _ _).isPreconnected
        (Metric.mem_ball_self hCJ.hAng.1) (Metric.ball_subset_ball hCJ.hAng.2.1.le)
        (hCI.hZ.1.trans_le hCI.hZ.2.1) hCI.hZ.2.2.1 (hCI.hTh.1.trans_le hCI.hTh.2.1) hCI.hTh.2.2.1
        hCJ.hZ.1 hCJ.hZ.2.1 hCJ.hTh.1 hCJ.hTh.2.1
        (by simpa only [hswbj] using hRP.2.2.2.1) (by simpa only [hswbj] using hRP.2.2.2.2.1) d v hv

/-! ### Section 3: Standardized Module Real Square & Main Solution Theorem for S3.3b2c2 -/

set_option maxHeartbeats 1200000 in
private lemma s33c2_assemble_sideOut
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    (hSw : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {n : ℕ} (SF SB : S33c2SideData k ι α n) (rZ rTh : ℝ) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (Ω_s Ω_s_bar : Set (H1PassiveParameterV1 k)) (hΩsO : IsOpen Ω_s) (hΩsBarO : IsOpen Ω_s_bar)
    (hSub : Ω_s ⊆ SF.Ω_s) (hSubB : Ω_s_bar ⊆ SB.Ω_s)
    (hConjF : ∀ p ∈ Ω_s, h4ConjParamV1 p ∈ Ω_s_bar) (hConjB : ∀ pbar ∈ Ω_s_bar, h4ConjParamV1 pbar ∈ Ω_s)
    (τJ τJb : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (hSwInv : ∀ i, SF.sw (SB.sw i) = i ∧ SB.sw (SF.sw i) = i)
    (hRle : ∀ j, rZ ≤ SF.rZsq j ∧ rTh ≤ SF.rThsq j ∧ rZ ≤ SB.rZsq j ∧ rTh ≤ SB.rThsq j)
    (hSF : S33c2SideHyp F SF SB) (hSB : S33c2SideHyp F SB SF)
    (hDomF : ∀ p ∈ Ω_s, ∀ j : Fin n, S33c2DomProp SF SB rZ rTh p j)
    (hDomB : ∀ pbar ∈ Ω_s_bar, ∀ i : Fin n, S33c2DomProp SB SF rZ rTh pbar i)
    (hMF : ∀ i : Fin n,
      (∀ p ∈ Ω_s,
        (∀ d v, opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmod i)}) v →
          opModEqOn (h1SymbolCone (Metric.ball (SF.qc (SF.sw i)) (SF.rmid (SF.sw i)))) (SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj v))))) (τJ p i v)) ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmid i)}) v →
          opModEqOn (h1SymbolCone (Metric.ball (SF.qc (SF.sw i)) (SF.rsqa (SF.sw i)))) (SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj v))))) (τJ p i v))) ∧
      (∀ d w, h4JointModuleFamilyV1 Ω_s {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmod i)} d w →
        h4JointModuleFamilyV1 Ω_s (Metric.ball (SF.qc (SF.sw i)) (SF.rmid (SF.sw i))) d (fun p => τJ p i (w p))) ∧
      (∀ d w, h4JointModuleFamilyV1 Ω_s {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmid i)} d w →
        h4JointModuleFamilyV1 Ω_s (Metric.ball (SF.qc (SF.sw i)) (SF.rsqa (SF.sw i))) d (fun p => τJ p i (w p))))
    (hMB : ∀ j : Fin n,
      (∀ pbar ∈ Ω_s_bar,
        (∀ d v, opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SF.qc j) (SF.rmod j)}) v →
          opModEqOn (h1SymbolCone (Metric.ball (SB.qc (SB.sw j)) (SB.rmid (SB.sw j)))) (SB.is (SB.sw j) pbar (SB.jm pbar j (opModSecConj (SF.isi j (h4ConjParamV1 pbar) (opModSecConj v))))) (τJb pbar j v)) ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SF.qc j) (SF.rmid j)}) v →
          opModEqOn (h1SymbolCone (Metric.ball (SB.qc (SB.sw j)) (SB.rsqa (SB.sw j)))) (SB.is (SB.sw j) pbar (SB.jm pbar j (opModSecConj (SF.isi j (h4ConjParamV1 pbar) (opModSecConj v))))) (τJb pbar j v))) ∧
      (∀ d w, h4JointModuleFamilyV1 Ω_s_bar {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SF.qc j) (SF.rmod j)} d w →
        h4JointModuleFamilyV1 Ω_s_bar (Metric.ball (SB.qc (SB.sw j)) (SB.rmid (SB.sw j))) d (fun pbar => τJb pbar j (w pbar))) ∧
      (∀ d w, h4JointModuleFamilyV1 Ω_s_bar {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SF.qc j) (SF.rmid j)} d w →
        h4JointModuleFamilyV1 Ω_s_bar (Metric.ball (SB.qc (SB.sw j)) (SB.rsqa (SB.sw j))) d (fun pbar => τJb pbar j (w pbar)))) :
    let Vm : Fin n → Set H3ModQ := fun j => Metric.ball (SF.qc j) (SF.rmod j)
    let Vmi : Fin n → Set H3ModQ := fun j => Metric.ball (SF.qc j) (SF.rmid j)
    let Vsq : Fin n → Set H3ModQ := fun j => Metric.ball (SF.qc j) (SF.rsqa j)
    let Vmb : Fin n → Set H3ModQ := fun i => Metric.ball (SB.qc i) (SB.rmod i)
    let Vmib : Fin n → Set H3ModQ := fun i => Metric.ball (SB.qc i) (SB.rmid i)
    (∀ j : Fin n,
      IsOpen (Vm j) ∧ IsPreconnected (Vm j) ∧ IsOpen (Vmi j) ∧ Vmi j ⊆ Vm j ∧ IsOpen (Vsq j) ∧ Vsq j ⊆ Vmi j ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => SF.pst j x.1 x.2) (Ω_s ×ˢ h3Tube (Vm j) rZ rTh) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_s, V_src ⊆ (SF.RR p).UOp j) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Vm j) rZ rTh →
        (∀ p ∈ Ω_s, Set.MapsTo (SF.pst j p) V_tgt V_src) → f4FamilyIsAnalytic m Ω_s V_src P → f4FamilyIsAnalytic m Ω_s V_tgt (fun p => SF.st j p (P p))) ∧
      (∀ p ∈ Ω_s, H1ChosenStraighteningV1 (SF.RR p) 0 j (SF.qc j 0, SF.qc j 1) (Vm j) rZ rTh (SF.pst j p) (SF.st j p) (SF.is j p) (SF.isi j p) ∧
        h1SymbolCone (Vsq j) ⊆ opPairedRealDmodSqV1 (SF.RR p) (SB.RR (h4ConjParamV1 p)) (SF.Ja p) (SB.Ja (h4ConjParamV1 p)) SB.sw j) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec), h4JointModuleFamilyV1 Ω_s (Vm j) d w →
        h4JointModuleFamilyV1 Ω_s (Vsq j) d (fun p => τJ p (SB.sw j) (opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
        h4JointModuleFamilyV1 Ω_s (Vsq j) d (fun p => opStdModAct 0 d (SF.st j p (SF.Zop p j)) (w p)) ∧
        ∀ p ∈ Ω_s, opModEqOn (h1SymbolCone (Vsq j))
          (τJ p (SB.sw j) (opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p))))) (opStdModAct 0 d (SF.st j p (SF.Zop p j)) (w p)))) ∧
    (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ), P1P1Same ab1 ab2 z ((SF.RR p).modPatch j).1 ((SF.RR p).modPatch j).2 (q 0, q 1) ∧ q ∈ Vsq j) ∧
    (∀ i : Fin n,
      (∀ p ∈ Ω_s,
        (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Vmb i}) v →
          opModEqOn (h1SymbolCone (Vmi (SF.sw i))) (SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj v))))) (τJ p i v)) ∧
        (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Vmib i}) v →
          opModEqOn (h1SymbolCone (Vsq (SF.sw i))) (SF.is (SF.sw i) p (SF.jm p i (opModSecConj (SB.isi i (h4ConjParamV1 p) (opModSecConj v))))) (τJ p i v))) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec), h4JointModuleFamilyV1 Ω_s {q : H3ModQ | s33c2ConjAng q ∈ Vmb i} d w →
        h4JointModuleFamilyV1 Ω_s (Vmi (SF.sw i)) d (fun p => τJ p i (w p))) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec), h4JointModuleFamilyV1 Ω_s {q : H3ModQ | s33c2ConjAng q ∈ Vmib i} d w →
        h4JointModuleFamilyV1 Ω_s (Vsq (SF.sw i)) d (fun p => τJ p i (w p)))) := by
  refine ⟨fun j => ?_, fun p hp => (hSF.fib p (hSub hp)).hSkyCov, hMF⟩
  let i := SB.sw j; have hswi : SF.sw i = j := (hSwInv j).1
  have hCJ := hSF.chart j; have hCI := hSB.chart i
  obtain ⟨_, hRawF⟩ := hCJ.hRaw_ex; obtain ⟨_, hRawB⟩ := hCI.hRaw_ex
  have hrZle : rZ ≤ SF.rZm j := (hRle j).1.trans (hCJ.hZ.2.1.trans hCJ.hZ.2.2.1)
  have hrThle : rTh ≤ SF.rThm j := (hRle j).2.1.trans (hCJ.hTh.2.1.trans hCJ.hTh.2.2.1)
  have hDmodSq : ∀ p ∈ Ω_s, h1SymbolCone (Metric.ball (SF.qc j) (SF.rsqa j)) ⊆ opPairedRealDmodSqV1 (SF.RR p) (SB.RR (h4ConjParamV1 p)) (SF.Ja p) (SB.Ja (h4ConjParamV1 p)) SB.sw j := by
    intro p hp ⟨q1, t⟩ ⟨hq1, ht⟩
    have hpE := hSub hp; have hpbar : h4ConjParamV1 p ∈ Ω_s_bar := hConjF p hp
    have hFJ := hSF.fib p hpE
    have hMemF : (q1, t) ∈ h1SymbolCone (Metric.ball (SF.qc j) (SF.rmid j)) := ⟨Metric.ball_subset_ball hCJ.hAng.2.1.le hq1, ht⟩
    have hDt := (hDomF p hp j).2.1 hMemF
    have hDs : (conjAngular q1, star t) ∈ opCompModDsrcV2 (conjOpTuple (SF.RR p)) (SB.RR (h4ConjParamV1 p)) (conjCalibratedAffineHom (SF.Ja p)) j i := by
      have hq1' : s33c2ConjAng ![(conjAngular q1).1, (conjAngular q1).2] ∈ Metric.ball (SF.qc (SF.sw i)) (SF.rmid (SF.sw i)) := by
        rw [hswi]
        have hEq : s33c2ConjAng ![(conjAngular q1).1, (conjAngular q1).2] = ![q1.1, q1.2] := by
          ext l; fin_cases l <;> simp [s33c2ConjAng, conjAngular]
        rw [hEq]; exact Metric.ball_subset_ball hCJ.hAng.2.1.le hq1
      have hMemB : (conjAngular q1, star t) ∈ h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SF.qc (SF.sw i)) (SF.rmid (SF.sw i))) := ⟨hq1', star_ne_zero.mpr ht⟩
      have h := (hDomB (h4ConjParamV1 p) hpbar i).2.2.2.2.1 hMemB
      simpa only [hswi, s33c2_conjParam_invol] using h
    have hStF := hCJ.hSt_fib p hpE
    have hq_sq := hStF.2.2.2.2.2.2.2.2.2.1 ![q1.1, q1.2] hq1
    have hq_mod := hStF.2.2.2.2.2.2.2.2.1 ![q1.1, q1.2] (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le hq1)
    have hTr := hC2a.1 hFJ.hIndO hFJ.hIndR hFJ.hRefR hFJ.hROY hq_mod.1 ((hFJ.hRChart j).1 hq_mod.2)
    have hmp : (SF.RR p).modPatch j = (O p.1 p.2).modPatch (SF.rf j) := (hFJ.hRefR.1 j).1
    have hq1_eta : (![q1.1, q1.2] 0, ![q1.1, q1.2] 1) = q1 := Prod.ext rfl rfl
    rw [hq1_eta] at hTr
    refine ⟨hDt, by rw [hmp]; exact hTr.1, hDs, (hFJ.hRChart j).2.2.2.2.1 ?_⟩
    rw [hCJ.hUsq_eq, hmp, hTr.2, s33c2_h2ConicTube_mem_iff]; exact ⟨ht, by simpa [s33c2_p2c_c2p _ t ht] using hq_sq⟩
  refine ⟨Metric.isOpen_ball, (convex_ball _ _).isPreconnected, Metric.isOpen_ball, Metric.ball_subset_ball hCJ.hAng.2.2.1.le,
    Metric.isOpen_ball, Metric.ball_subset_ball hCJ.hAng.2.1.le,
    hCJ.hPst_an.mono (Set.prod_mono hSub (s33c2_h3Tube_mono subset_rfl hrZle hrThle)),
    fun V_src V_tgt m P h1 h2 h3 h4 h5 h6 h7 h8 => hCJ.hSt_an Ω_s V_src V_tgt m P hΩsO hSub h1 h2
      (fun p hp => (h3 p hp).trans ((hSF.fib p (hSub hp)).hRefR.1 j).2.2) h4 h5 (h6.trans (s33c2_h3Tube_mono subset_rfl hrZle hrThle)) h7 h8,
    fun p hp => ⟨(hDomF p hp j).1, hDmodSq p hp⟩, fun d w hw => ?_⟩
  have hPreEqB : h4ConjParamV1 ⁻¹' Ω_s_bar = Ω_s := by
    ext p; exact ⟨fun h => by simpa [s33c2_conjParam_invol] using hConjB _ h, fun h => hConjF p h⟩
  have hPreEqF : h4ConjParamV1 ⁻¹' Ω_s = Ω_s_bar := by
    ext p; exact ⟨fun h => by simpa [s33c2_conjParam_invol] using hConjF _ h, fun h => hConjB p h⟩
  have hW1 : h4JointModuleFamilyV1 Ω_s_bar {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SF.qc j) (SF.rmod j)} d (fun pbar => opModSecConj (w (h4ConjParamV1 pbar))) :=
    hSw.2.1 Ω_s_bar (Metric.ball (SF.qc j) (SF.rmod j)) d w hΩsBarO Metric.isOpen_ball (by rwa [hPreEqB])
  have hW2 := (hMB j).2.1 d _ hW1
  have hW3 : h4JointModuleFamilyV1 Ω_s {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SB.qc i) (SB.rmid i)} d (fun p => opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p)))) := by
    simpa only [s33c2_conjParam_invol] using hSw.2.1 Ω_s (Metric.ball (SB.qc i) (SB.rmid i)) d (fun pbar => τJb pbar j (opModSecConj (w (h4ConjParamV1 pbar)))) hΩsO Metric.isOpen_ball (by rwa [hPreEqF])
  have hW4 : h4JointModuleFamilyV1 Ω_s (Metric.ball (SF.qc j) (SF.rsqa j)) d (fun p => τJ p i (opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p))))) := by
    simpa only [hswi] using (hMF i).2.2 d _ hW3
  have hEqAll : ∀ p ∈ Ω_s, opModEqOn (h1SymbolCone (Metric.ball (SF.qc j) (SF.rsqa j)))
      (τJ p i (opModSecConj (τJb (h4ConjParamV1 p) j (opModSecConj (w p))))) (opStdModAct 0 d (SF.st j p (SF.Zop p j)) (w p)) := by
    intro p hp; let pbar := h4ConjParamV1 p; have hpE := hSub hp; have hpbar : pbar ∈ Ω_s_bar := hConjF p hp
    have hFJ := hSF.fib p hpE; have hFI := hSB.fib pbar (hSubB hpbar)
    have hStR := (hDomF p hp j).1; have hStRb := (hDomB pbar hpbar i).1
    have hv := hw.1 p hp
    have hvc : opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33c2ConjAng q ∈ Metric.ball (SF.qc j) (SF.rmod j)}) (opModSecConj (w p)) := by
      simpa [pbar, s33c2_conjParam_invol] using hW1.1 pbar hpbar
    have h1 : opModEqOn (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) (SB.is i pbar (SB.jm pbar j (opModSecConj (SF.isi j p (w p))))) (τJb pbar j (opModSecConj (w p))) := by
      have h := ((hMB j).1 pbar hpbar).1 d (opModSecConj (w p)) hvc; simpa [pbar, s33c2_conjParam_invol, s33c2_opModSecConj_invol] using h
    have h1_an : opModIsAnalytic d (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) (τJb pbar j (opModSecConj (w p))) := by
      simpa [pbar, s33c2_conjParam_invol] using hW2.1 pbar hpbar
    have hAnConst : ∀ {V0 : Set H3ModQ} {v0 : OpModSec}, opModIsAnalytic d (h1SymbolCone V0) v0 → h4JointModuleFamilyV1 (Set.univ : Set (H1PassiveParameterV1 k)) V0 d (fun _ => v0) := by
      intro V0 v0 hv0
      have hSetEq : opModToH3Set (h1SymbolCone V0) = h3ConeDom V0 := by
        ext ⟨q, t⟩; have hq : ![q 0, q 1] = q := by ext l; fin_cases l <;> rfl
        simp [opModToH3Set, h1SymbolCone, h3ConeDom, hq]
      refine ⟨fun _ _ => hv0, fun r => (hv0.2.2.2.2.1 r).1.comp analyticOnNhd_snd (fun _ hx => hSetEq.symm ▸ hx.2),
        fun K W _ _ hWc hWs => ?_⟩
      obtain ⟨M, A, hM, hA, hB⟩ := hv0.2.2.2.2.2 W hWc (hSetEq.symm ▸ hWs)
      exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hB⟩⟩
    have hModR := s33c2_ind_mod hFJ.hIndR; have hModRb := s33c2_ind_mod hFJ.hIndRb
    have hWmod_eq : {pt ∈ (SF.RR p).modDom 0 j | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball (SF.qc j) (SF.rmod j)} = h1SymbolCone (Metric.ball (SF.qc j) (SF.rmod j)) := by
      ext ⟨q, t⟩; constructor
      · rintro ⟨hmem, hq⟩; exact ⟨hq, (hModR.1 j q t).mp hmem |>.1⟩
      · rintro ⟨hq, ht⟩; exact ⟨hStR.2.2.2.2.2.1 ![q.1, q.2] hq t ht, hq⟩
    have hWmidb_eq : {pt ∈ (SB.RR pbar).modDom 0 i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball (SB.qc i) (SB.rmid i)} = h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i)) := by
      ext ⟨q, t⟩; constructor
      · rintro ⟨hmem, hq⟩; exact ⟨hq, (hModRb.1 i q t).mp hmem |>.1⟩
      · rintro ⟨hq, ht⟩; exact ⟨hStRb.2.2.2.2.2.1 ![q.1, q.2] (Metric.ball_subset_ball hCI.hAng.2.2.1.le hq) t ht, hq⟩
    have hWsq_eq : {pt ∈ (SF.RR p).modDom 0 j | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball (SF.qc j) (SF.rsqa j)} = h1SymbolCone (Metric.ball (SF.qc j) (SF.rsqa j)) := by
      ext ⟨q, t⟩; constructor
      · rintro ⟨hmem, hq⟩; exact ⟨hq, (hModR.1 j q t).mp hmem |>.1⟩
      · rintro ⟨hq, ht⟩; exact ⟨hStR.2.2.2.2.2.1 ![q.1, q.2] (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le hq) t ht, hq⟩
    have hStModM := hStR.2.2.2.2.2.2.2.2.2.2.2.2 (Metric.ball (SF.qc j) (SF.rmod j)) Metric.isOpen_ball subset_rfl; rw [hWmod_eq] at hStModM
    have hStMidBM := hStRb.2.2.2.2.2.2.2.2.2.2.2.2 (Metric.ball (SB.qc i) (SB.rmid i)) Metric.isOpen_ball (Metric.ball_subset_ball hCI.hAng.2.2.1.le); rw [hWmidb_eq] at hStMidBM
    have hStSqM := hStR.2.2.2.2.2.2.2.2.2.2.2.2 (Metric.ball (SF.qc j) (SF.rsqa j)) Metric.isOpen_ball (Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le); rw [hWsq_eq] at hStSqM
    have hIsi_mod := (hStModM.2.2.2.1 d (w p) hv).2
    have hIsi_conj : opModIsAnalytic d (h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SF.qc j) (SF.rmod j))) (opModSecConj (SF.isi j p (w p))) :=
      (hSw.2.1 Set.univ (Metric.ball (SF.qc j) (SF.rmod j)) d (fun _ : H1PassiveParameterV1 k => SF.isi j p (w p)) isOpen_univ Metric.isOpen_ball (hAnConst hIsi_mod)).1 p trivial
    have hV1bSub : SB.ch i pbar '' Metric.ball (SB.qc i) (SB.rmid i) ⊆ s33c2ConjAng ⁻¹' Metric.ball (SF.qc j) (SF.rmod j) := by
      rintro _ ⟨q, hq, rfl⟩; simpa only [hswi] using (hRawB pbar (hSubB hpbar)).2.1 hq
    have hcp : h4ConjParamV1 pbar = p := s33c2_conjParam_invol p
    have hPairB : OpCompModPair (conjOpTuple (SF.RR p)) (SB.RR pbar) (conjCalibratedAffineHom (SF.Ja p)) j i
        (h1SymbolCone (SB.ch i pbar '' Metric.ball (SB.qc i) (SB.rmid i))) (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) :=
      ⟨s33c2_h1SymbolCone_open (hDomB pbar hpbar i).2.2.2.1, s33c2_h1SymbolCone_conic _,
       by simpa only [hswi, hcp] using (hDomB pbar hpbar i).2.2.1,
       s33c2_h1SymbolCone_open Metric.isOpen_ball, s33c2_h1SymbolCone_conic _,
       by simpa only [hswi, hcp] using (hDomB pbar hpbar i).2.1,
       fun pt' hpt' =>
         ⟨(SB.ch i pbar ![pt'.1.1, pt'.1.2] 0, SB.ch i pbar ![pt'.1.1, pt'.1.2] 1),
          ⟨by rw [s33c2_vec2_eta]; exact ⟨![pt'.1.1, pt'.1.2], hpt'.1, rfl⟩, hpt'.2⟩,
          by simpa only [hswi, hcp, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using (hDomB pbar hpbar i).2.2.2.2.2 ![pt'.1.1, pt'.1.2] hpt'.1⟩⟩
    have hJmb_an : opModIsAnalytic d (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) (SB.jm pbar j (opModSecConj (SF.isi j p (w p)))) := by
      have hJmB := (hFI.hJrevI j).2.2.2.2.1; simp only [pbar, s33c2_conjParam_invol] at hJmB
      exact (hJmB _ _ hPairB).2.2.2 d _ (s33c2_opModIsAnalytic_mono (s33c2_h1SymbolCone_open (hDomB pbar hpbar i).2.2.2.1) (s33c2_h1SymbolCone_conic _) (fun (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ h1SymbolCone _) => (⟨hV1bSub hpt.1, hpt.2⟩ : pt ∈ h1SymbolCone _)) hIsi_conj)
    have hIsb_an : opModIsAnalytic d (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) (SB.is i pbar (SB.jm pbar j (opModSecConj (SF.isi j p (w p))))) :=
      (hC2a.2.2.2.2.1 isOpen_univ Metric.isOpen_ball (hAnConst h1_an) (fun _ _ k' x hx => (h1 k' x hx).symm)).1 p trivial
    have h2 : opModEqOn (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) (SB.isi i pbar (τJb pbar j (opModSecConj (w p)))) (SB.jm pbar j (opModSecConj (SF.isi j p (w p)))) :=
      fun k' x hx => ((hStMidBM.1 d _ _ h1_an hIsb_an (fun k'' y hy => (h1 k'' y hy).symm)).2 k' x hx).trans ((hStMidBM.2.2.2.2.1 d _ hJmb_an).1 k' x hx)
    have hPairF : OpCompModPair (conjOpTuple (SB.RR pbar)) (SF.RR p) (conjCalibratedAffineHom (SB.Ja pbar)) i j
        (h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i))) (h1SymbolCone (Metric.ball (SF.qc j) (SF.rsqa j))) :=
      ⟨s33c2_h1SymbolCone_open (Metric.isOpen_ball.preimage s33c2_conjAng_cont), s33c2_h1SymbolCone_conic _, (hDomF p hp j).2.2.2.2.1,
       s33c2_h1SymbolCone_open Metric.isOpen_ball, s33c2_h1SymbolCone_conic _,
       fun pt (hpt : pt ∈ h1SymbolCone (Metric.ball (SF.qc j) (SF.rsqa j))) => (hDmodSq p hp hpt).1,
       fun pt' hpt' =>
         ⟨(SF.ch j p ![pt'.1.1, pt'.1.2] 0, SF.ch j p ![pt'.1.1, pt'.1.2] 1),
          ⟨by rw [s33c2_vec2_eta]; exact (hRawF p hpE).2.2.2.1 hpt'.1, hpt'.2⟩,
          by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using (hDomF p hp j).2.2.2.2.2 ![pt'.1.1, pt'.1.2] (Metric.ball_subset_ball hCJ.hAng.2.1.le hpt'.1)⟩⟩
    have hAnConjB : ∀ {v0 : OpModSec}, opModIsAnalytic d (h1SymbolCone (Metric.ball (SB.qc i) (SB.rmid i))) v0 →
        opModIsAnalytic d (h1SymbolCone (s33c2ConjAng ⁻¹' Metric.ball (SB.qc i) (SB.rmid i))) (opModSecConj v0) := fun {v0} hv0 =>
      (hSw.2.1 Set.univ (Metric.ball (SB.qc i) (SB.rmid i)) d (fun _ : H1PassiveParameterV1 k => v0) isOpen_univ Metric.isOpen_ball (hAnConst hv0)).1 p trivial
    have hJmF := (hFJ.hJrevI i).2.2.2.2.1; rw [hswi] at hJmF
    have h4 := (hJmF _ _ hPairF).1 d _ _ (hAnConjB (hStMidBM.2.2.2.1 d _ h1_an).2) (hAnConjB hJmb_an) (s33c2_opModEqOn_conj h2)
    have hIsi_sq := s33c2_opModIsAnalytic_mono (s33c2_h1SymbolCone_open Metric.isOpen_ball) (s33c2_h1SymbolCone_conic _)
      (fun (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ h1SymbolCone _) => (⟨Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le hpt.1, hpt.2⟩ : pt ∈ h1SymbolCone _)) hIsi_mod
    have h5 := (hFJ.hJrevJ j).2 (h1SymbolCone (Metric.ball (SF.qc j) (SF.rsqa j))) ⟨s33c2_h1SymbolCone_open Metric.isOpen_ball, s33c2_h1SymbolCone_conic _⟩ (hDmodSq p hp) d _ hIsi_sq
    have hZan := (hFJ.hRChart j).2.2.2.2.2; have hUsqD := (hFJ.hRChart j).2.2.2.2.1
    have h6 := hStSqM.2.2.2.2.2 (SF.Usq j) rZ rTh hrZ le_rfl hrTh le_rfl (hCJ.hUsq_eq ▸ s33c2_h2ConicTube_open (SF.yc j) (SF.rsq j)) (hCJ.hUsq_eq ▸ s33c2_h2ConicTube_conic (SF.yc j) (SF.rsq j))
      (hCJ.hUsq_eq.symm ▸ (s33c2_h2ConicTube_mono hCJ.hrsq_lt.le).trans (hFJ.hRChart j).2.2.1)
      (fun pt hpt => (hCJ.hSt_fib p hpE).2.2.1 (s33c2_h3Tube_mono subset_rfl (hRle j).1 (hRle j).2.1 hpt))
      0 d (SF.Zop p j) (SF.isi j p (w p))
      ⟨fun m hm q hq => hZan.1 m hm q (hUsqD hq), hCJ.hUsq_eq ▸ s33c2_h2ConicTube_open (SF.yc j) (SF.rsq j), hCJ.hUsq_eq ▸ s33c2_h2ConicTube_conic (SF.yc j) (SF.rsq j),
       fun r => ⟨(hZan.2.2.2.1 r).1.mono hUsqD, fun q hq => (hZan.2.2.2.1 r).2 q (hUsqD hq)⟩, fun K hKc hKs => hZan.2.2.2.2 K hKc (hKs.trans hUsqD)⟩ hIsi_sq
    have h7 := hC2a.2.2.2.2.2.1 Metric.isOpen_ball 0 d (SF.st j p (SF.Zop p j)) ((hStSqM.2.2.2.2.1 d (w p) (s33c2_opModIsAnalytic_mono (s33c2_h1SymbolCone_open Metric.isOpen_ball) (s33c2_h1SymbolCone_conic _)
      (fun (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ h1SymbolCone _) => (⟨Metric.ball_subset_ball (hCJ.hAng.2.1.trans hCJ.hAng.2.2.1).le hpt.1, hpt.2⟩ : pt ∈ h1SymbolCone _)) hv)).2)
    have hJm1_an := (hJmF _ _ hPairF).2.2.2 d _ (hAnConjB (hStMidBM.2.2.2.1 d _ h1_an).2)
    have hJm2_an := (hJmF _ _ hPairF).2.2.2 d _ (hAnConjB hJmb_an)
    have hAct_an := (hC2a.2.2.2.2.1 isOpen_univ Metric.isOpen_ball (hAnConst hJm2_an) (fun _ _ => h5)).1 p trivial
    have hIsoEq := (hStSqM.1 d _ _ hJm1_an hAct_an (fun k' x hx => (h4 k' x hx).trans (h5 k' x hx))).1
    have hMF_eq := ((hMF i).1 p hp).2 d (opModSecConj (τJb pbar j (opModSecConj (w p)))) (hW3.1 p hp)
    rw [hswi, s33c2_opModSecConj_invol] at hMF_eq
    intro k' x hx; exact ((hMF_eq k' x hx).symm.trans (hIsoEq k' x hx)).trans ((h6 k' x hx).trans (h7 k' x hx))
  exact ⟨hW4, hC2a.2.2.2.2.1 hΩsO Metric.isOpen_ball hW4 hEqAll, hEqAll⟩

/-- Final solution theorem for S3 Helper S3.3b2c2. -/
theorem S_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1_v1 (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    (hSw : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) (hTau : T_h_4c2d_lorentz_family_tau_j_norm_v1)
    (hBSemi : T_h_4c2d_lorentz_family_local_b_semi_v1) (hMark : T_h_4c2d_lorentz_family_local_mark_v1_projective_v1) :
    T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_ep p₀ n ref refBar chartSwap chartSwapBar
    y_c u_c r_0 r_0_bar r_tgt r_tgt_bar r_sq r_sq_bar Φ Φ_bar c c_bar R R_bar J_aff J_aff_bar
    U_sq U_sq_bar JOp JOp_bar ZOp ZOp_bar jMod jMod_bar comp comp_bar c_st c_st_bar q_c q_c_bar
    r_mod r_mid r_sq_ang r_mod_bar r_mid_bar r_sq_ang_bar rZ_mod rTh_mod rZ_mid rTh_mid rZ_sq rTh_sq rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar rZ_sq_bar rTh_sq_bar
    U_st_rev U_st_rev_bar phi_st phiInv_st phi_st_bar phiInv_st_bar straight straightInv straight_bar straightInv_bar
    iso isoInv iso_bar isoInv_bar V_t1 V_s1 V_t1_bar V_s1_bar rZ_t1 rTh_t1 rZ_s1 rTh_s1 rZ_t1_bar rTh_t1_bar rZ_s1_bar rTh_s1_bar
    χ χInv χ_bar χInv_bar lam J lam_bar J_bar A AInv A_bar AInv_bar Ω_ep_bar p₀bar _ _ hΩepO hp₀_ep hn hΩepPar hΩepSym hSwap hSideF_raw hSideB_raw
  let DF : S33c2SideData k ι α n := ⟨Ω_ep, ref, chartSwap, y_c, r_0, r_tgt, r_sq, Φ, c, R, J_aff, U_sq, JOp, ZOp, jMod, comp, c_st, q_c, r_mod, r_mid, r_sq_ang, rZ_mod, rTh_mod, rZ_mid, rTh_mid, rZ_sq, rTh_sq, U_st_rev, phi_st, phiInv_st, straight, straightInv, iso, isoInv, V_t1, V_s1, rZ_t1, rTh_t1, rZ_s1, rTh_s1, χ, χInv, lam, J, A, AInv⟩
  let DB : S33c2SideData k ι α n := ⟨Ω_ep_bar, refBar, chartSwapBar, u_c, r_0_bar, r_tgt_bar, r_sq_bar, Φ_bar, c_bar, R_bar, J_aff_bar, U_sq_bar, JOp_bar, ZOp_bar, jMod_bar, comp_bar, c_st_bar, q_c_bar, r_mod_bar, r_mid_bar, r_sq_ang_bar, rZ_mod_bar, rTh_mod_bar, rZ_mid_bar, rTh_mid_bar, rZ_sq_bar, rTh_sq_bar, U_st_rev_bar, phi_st_bar, phiInv_st_bar, straight_bar, straightInv_bar, iso_bar, isoInv_bar, V_t1_bar, V_s1_bar, rZ_t1_bar, rTh_t1_bar, rZ_s1_bar, rTh_s1_bar, χ_bar, χInv_bar, lam_bar, J_bar, A_bar, AInv_bar⟩
  let hSF : S33c2SideHyp F DF DB := ⟨fun j => let c1 := hSideF_raw.1 j; let c2 := c1.2.2.2.2.2.2.2.2; let c3 := c2.2.2.2.2.2.2.2.2; let c4 := c3.2.2.2.2.2.2.2.2
      ⟨c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2.1, c1.2.2.2.2.2.2.1, c1.2.2.2.2.2.2.2.1, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2.1, c2.2.2.2.2.2.2.1, c2.2.2.2.2.2.2.2.1, c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2.1, c3.2.2.2.2.2.1, c3.2.2.2.2.2.2.1, c3.2.2.2.2.2.2.2.1, c4.1, c4.2.1, c4.2.2.1, c4.2.2.2.1, c4.2.2.2.2.1, c4.2.2.2.2.2.1, c4.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.2.2.2⟩,
     fun p hp => let f1 := hSideF_raw.2 p hp; let f2 := f1.2.2.2.2.2.2.2.2
      ⟨f1.1, f1.2.1, f1.2.2.1, f1.2.2.2.1, f1.2.2.2.2.1, f1.2.2.2.2.2.1, f1.2.2.2.2.2.2.1, f1.2.2.2.2.2.2.2.1, f2.1, f2.2.1, f2.2.2.1, f2.2.2.2.1, f2.2.2.2.2.1, f2.2.2.2.2.2.1, f2.2.2.2.2.2.2⟩⟩
  let hSB : S33c2SideHyp F DB DF := ⟨fun j => let c1 := hSideB_raw.1 j; let c2 := c1.2.2.2.2.2.2.2.2; let c3 := c2.2.2.2.2.2.2.2.2; let c4 := c3.2.2.2.2.2.2.2.2
      ⟨c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2.1, c1.2.2.2.2.2.2.1, c1.2.2.2.2.2.2.2.1, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2.1, c2.2.2.2.2.2.2.1, c2.2.2.2.2.2.2.2.1, c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2.1, c3.2.2.2.2.2.1, c3.2.2.2.2.2.2.1, c3.2.2.2.2.2.2.2.1, c4.1, c4.2.1, c4.2.2.1, c4.2.2.2.1, c4.2.2.2.2.1, c4.2.2.2.2.2.1, c4.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.2.2.1, c4.2.2.2.2.2.2.2.2.2.2⟩,
     fun p hp => let f1 := hSideB_raw.2 p hp; let f2 := f1.2.2.2.2.2.2.2.2
      ⟨f1.1, f1.2.1, f1.2.2.1, f1.2.2.2.1, f1.2.2.2.2.1, f1.2.2.2.2.2.1, f1.2.2.2.2.2.2.1, f1.2.2.2.2.2.2.2.1, f2.1, f2.2.1, f2.2.2.1, f2.2.2.2.1, f2.2.2.2.2.1, f2.2.2.2.2.2.1, f2.2.2.2.2.2.2⟩⟩
  have hΩepBarO : IsOpen Ω_ep_bar := hΩepO.preimage s33c2_conjParam_cont
  have hp₀bar_ep : p₀bar ∈ Ω_ep_bar := by simpa [Ω_ep_bar, p₀bar, Set.mem_preimage, s33c2_conjParam_invol] using hp₀_ep
  have hΩB_F : ∀ p ∈ DF.Ω_s, h4ConjParamV1 p ∈ DB.Ω_s := fun p hp => by simpa [DF, DB, Ω_ep_bar, Set.mem_preimage, s33c2_conjParam_invol] using hp
  have hΩB_B : ∀ pbar ∈ DB.Ω_s, h4ConjParamV1 pbar ∈ DF.Ω_s := fun _ hp => hp
  have hFinNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let rZ : ℝ := Finset.univ.inf' hFinNe (fun j : Fin n => min (rZ_sq j) (rZ_sq_bar j))
  let rTh : ℝ := Finset.univ.inf' hFinNe (fun j : Fin n => min (rTh_sq j) (rTh_sq_bar j))
  have hrZ_pos : 0 < rZ := (Finset.lt_inf'_iff hFinNe).mpr fun j _ => lt_min (hSF.chart j).hZ.1 (hSB.chart j).hZ.1
  have hrTh_pos : 0 < rTh := (Finset.lt_inf'_iff hFinNe).mpr fun j _ => lt_min (hSF.chart j).hTh.1 (hSB.chart j).hTh.1
  have hrZ_leF : ∀ j : Fin n, rZ ≤ rZ_sq j := fun j => (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _)
  have hrZ_leB : ∀ j : Fin n, rZ ≤ rZ_sq_bar j := fun j => (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)
  have hrTh_leF : ∀ j : Fin n, rTh ≤ rTh_sq j := fun j => (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _)
  have hrTh_leB : ∀ j : Fin n, rTh ≤ rTh_sq_bar j := fun j => (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)
  obtain ⟨Ω_locF, hΩlocFO, hp₀_locF, hΩlocFSub, hDomF, hMatchF⟩ :=
    s33c2_build_one_side hC2a hTau hBSemi hMark F DF DB rZ rTh hrZ_pos hrTh_pos p₀ hΩepO hp₀_ep hΩB_F hΩepPar hSwap
      (fun j => ⟨hrZ_leF j, hrTh_leF j, hrZ_leB j, hrTh_leB j⟩) hSF hSB
  obtain ⟨Ω_locB, hΩlocBO, hp₀bar_locB, hΩlocBSub, hDomB, hMatchB⟩ :=
    s33c2_build_one_side hC2a hTau hBSemi hMark F DB DF rZ rTh hrZ_pos hrTh_pos p₀bar hΩepBarO hp₀bar_ep hΩB_B
      (fun pbar hpbar => by have h := hΩepPar (h4ConjParamV1 pbar) hpbar; rw [s33c2_conjParam_invol] at h; exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩)
      (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) (fun j => ⟨hrZ_leB j, hrTh_leB j, hrZ_leF j, hrTh_leF j⟩) hSB hSF
  obtain ⟨Ω_fin, hΩfinO, hp₀_fin, hΩfinSub, hΩfinSym⟩ := s33c2_sym_open p₀ (Ω_locF ∩ h4ConjParamV1 ⁻¹' Ω_locB) (hΩlocFO.inter (hΩlocBO.preimage s33c2_conjParam_cont)) ⟨hp₀_locF, hp₀bar_locB⟩
  let Ω_fin_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_fin
  have hFinLocF : Ω_fin ⊆ Ω_locF := hΩfinSub.trans Set.inter_subset_left
  have hFinLocB : Ω_fin_bar ⊆ Ω_locB := fun pbar hpbar => by have h := (hΩfinSub hpbar).2; simpa [Set.mem_preimage, s33c2_conjParam_invol] using h
  let BF : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun p i v => iso (chartSwap i) p (jMod p i (opModSecConj (isoInv_bar i (h4ConjParamV1 p) (opModSecConj v))))
  let BB : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun pbar i v => iso_bar (chartSwapBar i) pbar (jMod_bar pbar i (opModSecConj (isoInv i (h4ConjParamV1 pbar) (opModSecConj v))))
  let τ_J : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun p i v => opModSmul (opModPrincipal 0 (BF p i opModGen0) (q_c (chartSwap i) 0, q_c (chartSwap i) 1) 1 / J (chartSwap i) p (q_c (chartSwap i))) (A (chartSwap i) p v)
  let τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun pbar i v => opModSmul (opModPrincipal 0 (BB pbar i opModGen0) (q_c_bar (chartSwapBar i) 0, q_c_bar (chartSwapBar i) 1) 1 / J_bar (chartSwapBar i) pbar (q_c_bar (chartSwapBar i))) (A_bar (chartSwapBar i) pbar v)
  refine ⟨Ω_fin, rZ, rTh, τ_J, τ_J_bar, hΩfinO, hp₀_fin, hFinLocF.trans hΩlocFSub, hrZ_pos, hrTh_pos, hΩfinSym,
    fun hp₀_sc hSwE hQcE hIsoE hIsoIE hJmE hJE hAE => by dsimp only [τ_J, τ_J_bar, BF, BB]; rw [hSwE, hQcE, hIsoE, hIsoIE, hJmE, hJE, hAE],
    fun W hWo hWs => ?_, fun W hWo hWs => ?_⟩
  · have hWbO : IsOpen (h4ConjParamV1 ⁻¹' W) := hWo.preimage s33c2_conjParam_cont
    have hWL : W ⊆ Ω_locF := hWs.trans hFinLocF
    have hWbL : h4ConjParamV1 ⁻¹' W ⊆ Ω_locB := fun pb hpb => hFinLocB (hWs hpb)
    exact s33c2_assemble_sideOut hC2a hSw F DF DB rZ rTh hrZ_pos hrTh_pos W (h4ConjParamV1 ⁻¹' W) hWo hWbO
      (hWL.trans hΩlocFSub) (hWbL.trans hΩlocBSub) (fun p hp => by simpa [Set.mem_preimage, s33c2_conjParam_invol] using hp) (fun _ hp => hp) τ_J τ_J_bar hSwap
      (fun j => ⟨hrZ_leF j, hrTh_leF j, hrZ_leB j, hrTh_leB j⟩) hSF hSB
      (fun p hp => hDomF p (hWL hp)) (fun pb hpb => hDomB pb (hWbL hpb)) (hMatchF W hWo hWL) (hMatchB _ hWbO hWbL)
  · have hWbO : IsOpen (h4ConjParamV1 ⁻¹' W) := hWo.preimage s33c2_conjParam_cont
    have hWL : W ⊆ Ω_locB := hWs.trans hFinLocB
    have hWbL : h4ConjParamV1 ⁻¹' W ⊆ Ω_locF := fun p hp => hFinLocF (by simpa [Ω_fin_bar, Set.mem_preimage, s33c2_conjParam_invol] using hWs hp)
    exact s33c2_assemble_sideOut hC2a hSw F DB DF rZ rTh hrZ_pos hrTh_pos W (h4ConjParamV1 ⁻¹' W) hWo hWbO
      (hWL.trans hΩlocBSub) (hWbL.trans hΩlocFSub) (fun p hp => by simpa [Set.mem_preimage, s33c2_conjParam_invol] using hp) (fun _ hp => hp) τ_J_bar τ_J
      (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) (fun j => ⟨hrZ_leB j, hrTh_leB j, hrZ_leF j, hrTh_leF j⟩) hSB hSF
      (fun pb hpb => hDomB pb (hWL hpb)) (fun p hp => hDomF p (hWbL hp)) (hMatchB W hWo hWL) (hMatchF _ hWbO hWbL)

end ProjectiveTwistorEinsteinGerms.Cards

end
