module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_restriction_bridge_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.3b2b2a (`S_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1` from `T_h_4c2d_lorentz_family_paired_restriction_bridge_v1`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Conjugation, Conic Tubes, Sheaf-Local Restriction, and Atlas Helpers -/

private lemma s33b2a_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33b2a_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma s33b2a_conjVec_dist (a b : P9Pt) : dist (conjVec a) (conjVec b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← (show conjVec (a - b) = conjVec a - conjVec b from funext fun l => by simp [conjVec])]
  simp only [Pi.norm_def, conjVec, nnnorm_star]
private lemma s33b2a_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s33b2a_conjVec_invol p.1) (star_star p.2)
private lemma s33b2a_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) := (s33b2a_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
private lemma s33b2a_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k) (S : Set (H1PassiveParameterV1 k)) (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k), IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · exact ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s33b2a_conjParam_cont), ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩, fun _ hp => hp.1, fun _ => by ext p; simp [Set.mem_preimage, s33b2a_conjParam_invol, and_comm]⟩
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩
private lemma s33b2a_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]; simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]
private lemma s33b2a_phaseToContact_cont : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun l => by
    fin_cases l
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma s33b2a_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma s33b2a_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma s33b2a_phaseToContact_conj (q : F1PhasePt) : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec, star_div₀]
private lemma s33b2a_conicLift_props {V : Set P9Pt} (hVo : IsOpen V) :
    let U := {q ∈ f1ConicSector | f1PhaseToContact q ∈ V}; IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector := by
  have hSecO : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  exact ⟨s33b2a_phaseToContact_cont.isOpen_inter_preimage hSecO hVo,
    fun q hq c hc => ⟨mul_ne_zero hc hq.1, by simpa [s33b2a_phaseToContact_smul q hc] using hq.2⟩, fun _ h => h.1⟩
private lemma s33b2a_h2ConicTube_eq_lift (y₀ : P9Pt) (r : ℝ) : h2ConicTube (p9ToH2Pt y₀) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y₀ r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s33b2a_p9ToH2_dist]
private lemma s33b2a_h2ConicTube_props (y₀ : P9Pt) (r : ℝ) :
    IsOpen (h2ConicTube (p9ToH2Pt y₀) r) ∧ f1IsConic (h2ConicTube (p9ToH2Pt y₀) r) ∧ h2ConicTube (p9ToH2Pt y₀) r ⊆ f1ConicSector := by
  rw [s33b2a_h2ConicTube_eq_lift]; exact s33b2a_conicLift_props Metric.isOpen_ball
private lemma s33b2a_h2ConicTube_mono {c : H2ContactPt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : h2ConicTube c r₁ ⊆ h2ConicTube c r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩
private lemma s33b2a_conj_h2ConicTube (y₀ : P9Pt) (r : ℝ) : f1ConjPhaseSet (h2ConicTube (p9ToH2Pt y₀) r) = h2ConicTube (p9ToH2Pt (conjVec y₀)) r := by
  ext q; simp only [f1ConjPhaseSet, s33b2a_h2ConicTube_eq_lift, Set.mem_sep_iff, Metric.mem_ball, s33b2a_phaseToContact_conj]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa [f1ConicSector, conjVec] using h1, by rwa [← s33b2a_conjVec_dist, s33b2a_conjVec_invol]⟩,
    fun ⟨h1, h2⟩ => ⟨by simpa [f1ConicSector, conjVec] using h1, by rwa [← s33b2a_conjVec_dist, s33b2a_conjVec_invol] at h2⟩⟩

private lemma s33b2a_sheafLocalOpMap_restrict {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ Φ' : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (hS : D_src' ⊆ D_src) (hT : D_tgt' ⊆ D_tgt)
    (hEq : ∀ q ∈ D_tgt', Φ' q = Φ q) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ' := fun V_src V_tgt hVo hVc hVs hTo hTc hTs hMap => by
  have hL := h V_src V_tgt hVo hVc (hVs.trans hS) hTo hTc (hTs.trans hT) (fun q hq => by rw [← hEq q (hTs hq)]; exact hMap hq)
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1, fun q hq => by
    dsimp only; rw [(hL.2.2.2.2.1 m P hP).2 q hq, hEq q (hTs hq)]⟩, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩

private lemma s33b2a_f4Family_constCoordY {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY c) := by
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ d hd _ _ => by dsimp only [f1ZCoordY, f1OfDrop]; split_ifs; omega; rfl,
    fun r => ⟨?_, fun _ _ q hq t ht => by cases r <;> simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]⟩⟩, fun _ K _ _ hKc _ => ?_⟩
  · cases r with
    | zero =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordY c (0 - (0 : ℕ)) x.2.1 x.2.2) = fun x => x.2.1 c from funext fun x => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]]
      exact ((ContinuousLinearMap.proj (R := ℂ) c).analyticOnNhd Set.univ).comp (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticOnNhd Set.univ).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticOnNhd (Ω ×ˢ U)) (fun _ _ => trivial)) (fun _ _ => trivial)
    | succ r' =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 from funext fun x => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]]; exact analyticOnNhd_const
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun _ _ => ⟨le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero => simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]; exact le_trans (le_trans (norm_le_pi_norm q.1 c) (le_trans (le_max_left ‖q.1‖ ‖q.2‖) (hM q hq))) (le_max_right 0 M)
    | succ r' => change ‖f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _; rw [show f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = 0 by simp [f1ZCoordY, f1OfDrop, f1DropQ0], norm_zero]; positivity

private lemma s33b2a_f4Family_constCoordP {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f4FamilyIsAnalytic 1 Ω U (fun _ => f1ZCoordP c) := by
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ d hd _ _ => by dsimp only [f1ZCoordP, f1OfDrop]; split_ifs; omega; rfl,
    fun r => ⟨?_, fun _ _ q hq t ht => by cases r with | zero => simp [f1ZPiece, f1ZCoordP, f1OfDrop, f1DropQ0] | succ n => simp only [f1ZPiece, f1ZCoordP, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | simp⟩⟩, fun _ K _ _ hKc _ => ?_⟩
  · cases r with
    | zero =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordP c (1 - (0 : ℕ)) x.2.1 x.2.2) = fun x => x.2.2 c from funext fun x => by simp [f1ZCoordP, f1OfDrop, f1DropQ0]]
      exact ((ContinuousLinearMap.proj (R := ℂ) c).analyticOnNhd Set.univ).comp (((ContinuousLinearMap.snd ℂ F1Coord F1Coord).analyticOnNhd Set.univ).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticOnNhd (Ω ×ˢ U)) (fun _ _ => trivial)) (fun _ _ => trivial)
    | succ r' =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 from funext fun x => by simp only [f1ZCoordP, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl]; exact analyticOnNhd_const
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun _ _ => ⟨le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero => simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]; exact le_trans (le_trans (norm_le_pi_norm q.2 c) (le_trans (le_max_right ‖q.1‖ ‖q.2‖) (hM q hq))) (le_max_right 0 M)
    | succ r' => change ‖f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _; rw [show f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = 0 by simp only [f1ZCoordP, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl, norm_zero]; positivity

private lemma s33b2a_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma s33b2a_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s33b2a_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33b2a_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma s33b2a_conj_atlasSame_trans {ι : Type} {O : IndependentOperatorTuple ι}
    (hA : IsHoloAtlas 5 O.UY O.OY O.phiY) {p q r : ι × P9Pt}
    (h1 : AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY p q)
    (h2 : AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY q r) :
    AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY p r := by
  have hc : ∀ {a b : ι × P9Pt}, AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY a b →
      AtlasSame O.OY O.phiY (a.1, conjVec a.2) (b.1, conjVec b.2) := fun h =>
    ⟨h.1, by have h2 := congrArg conjVec h.2; simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33b2a_conjVec_invol] using h2⟩
  have ht := s33b2a_atlasSame_trans hA (hc h1) (hc h2)
  exact ⟨ht.1, by have h2 := congrArg conjVec ht.2; simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, s33b2a_conjVec_invol] using h2⟩

private lemma s33b2a_ref_sky_to_R {Lam : ℂ} {ι : Type} {n : ℕ} {O : IndependentOperatorTuple ι}
    {ref : Fin n → ι} {U : Fin n → Set P9Pt} (hO : IsIndependentOperatorObjectV2 Lam O) (Q : H4C2cChosenRefinement Lam O ref U)
    (hROY : ∀ a b, Q.object.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b})
    {ab1 ab2 : Bool} {z : ℂ × ℂ} {j : Fin n} (hIn : AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref j)) (hy : atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref j) ∈ U j) :
    AtlasInChart Q.object.OY (Q.object.Q 0 ab1 ab2 z) j ∧ atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) j = atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref j) := by
  have hAO := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hAR := Q.independent.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨a, hIn_a, hSame_a⟩ := (Q.finite.2.2.2.2.1.self_of_nhds ab1 ab2 z).1
  have hSa := s33b2a_atlasSame_trans hAO hSame_a (s33b2a_atlasSame_coord (φ := O.phiY) hIn)
  have hOa_j : atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) a ∈ Q.object.OY a j := by
    have hSa2 : O.phiY (ref a) (ref j) (atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) a) = atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref j) := hSa.2
    rw [hROY]; exact ⟨hSa.1, (congrFun Q.chart a) ▸ (hAR.2.1 a _).2 (hAR.2.2.2.2.1 _ a hIn_a), by rw [hSa2]; exact hy⟩
  have hTr := s33b2a_atlasSame_trans hAR (s33b2a_atlasSame_coord (φ := Q.object.phiY) hIn_a)
    (⟨hOa_j, rfl⟩ : AtlasSame Q.object.OY Q.object.phiY (a, atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) a) (j, Q.object.phiY a j (atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) a)))
  exact ⟨hTr.1, by rw [show atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) j = Q.object.phiY a j (atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) a) from hTr.2, Q.phi a j]; exact hSa.2⟩

private lemma s33b2a_ref_sky_from_R {Lam : ℂ} {ι : Type} {n : ℕ} {O : IndependentOperatorTuple ι}
    {ref : Fin n → ι} {U : Fin n → Set P9Pt} (hO : IsIndependentOperatorObjectV2 Lam O) (Q : H4C2cChosenRefinement Lam O ref U)
    {ab1 ab2 : Bool} {z : ℂ × ℂ} {j : Fin n} (hIn : AtlasInChart Q.object.OY (Q.object.Q 0 ab1 ab2 z) j) :
    AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref j) ∧ atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref j) = atlasCoord Q.object.phiY (Q.object.Q 0 ab1 ab2 z) j := by
  have hS := s33b2a_atlasSame_symm hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 ((Q.finite.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j hIn).1; exact ⟨hS.1, hS.2⟩

/-! ### Section 2: Deterministic Overlap Tube `U_ov` and Uniform Transition Shrink -/

private def S33b2aHit {ι : Type} (Op : IndependentOperatorTuple ι) (i₁ i₂ : ι) (y₁ y₂ : P9Pt) (r₁ r₂ : ℝ) : Prop :=
  ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ), AtlasInChart Op.OY (Op.Q 0 ab1 ab2 z) i₁ ∧ AtlasInChart Op.OY (Op.Q 0 ab1 ab2 z) i₂ ∧
    atlasCoord Op.phiY (Op.Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ ∧ atlasCoord Op.phiY (Op.Q 0 ab1 ab2 z) i₂ ∈ Metric.closedBall y₂ r₂

private def S33b2aSkyCov {k : ℕ} {ι : Type} {n : ℕ} (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω_s : Set (H1PassiveParameterV1 k)) (ref : Fin n → ι) (sw : Fin n → Fin n)
    (y_c u_c : Fin n → P9Pt) (r_sq r_sq_bar : Fin n → ℝ) (Φ : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt) : Prop :=
  ∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
    let τ := (O p.1 p.2).modPatch (ref j)
    (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
    AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref j) ∧
    AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
    atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref j) =
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
    atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∈ Metric.ball (y_c j) (r_sq j) ∧
    conjVec (Φ j p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j))) ∈ Metric.ball (u_c (sw j)) (r_sq_bar (sw j))

private def s33b2a_UovDef {k : ℕ} {ι : Type} {n : ℕ} (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (p_c : H1PassiveParameterV1 k) (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
    (y_c : Fin n → P9Pt) (r_ov2 r_sq : Fin n → ℝ) (i₁ i₂ : Fin n) : Set F1PhasePt :=
  let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
  if S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂) then
    {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball (y_c j₁) (r_ov2 j₁) ∧
      (O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q) ∈ Metric.ball (y_c j₂) (r_ov2 j₂)}
  else ∅

private lemma s33b2a_build_Uov_shrink
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_s : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k)
    (hΩo : IsOpen Ω_s) (hp_c : p_c ∈ Ω_s) (hΩsub : Ω_s ⊆ F.param)
    {n : ℕ} (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
    (y_c : Fin n → P9Pt) (r_0 r_tgt r_ov r_ov2 r_sq : Fin n → ℝ)
    (hRad : ∀ j, 0 < r_sq j ∧ r_sq j = r_ov2 j / 2 ∧ r_ov2 j = r_ov j / 2 ∧ r_ov j < r_tgt j ∧ r_tgt j < r_0 j)
    (hHit_b : ∀ i₁ i₂ : Fin n, S33b2aHit (O p_c.1 p_c.2) (ref (chartSwap i₁)) (ref (chartSwap i₂)) (y_c (chartSwap i₁)) (y_c (chartSwap i₂)) (r_sq (chartSwap i₁)) (r_sq (chartSwap i₂)) →
      ∃ b_R : β, (F.base.opParent b_R).i = ref (chartSwap i₁) ∧ (F.base.opParent b_R).j = ref (chartSwap i₂) ∧
        Ω_s ⊆ (F.base.opParent b_R).param ∧
        Metric.ball (y_c (chartSwap i₁)) (r_0 (chartSwap i₁)) ⊆ (O p_c.1 p_c.2).OY (ref (chartSwap i₁)) (ref (chartSwap i₂)) ∧
        h2ConicTube (p9ToH2Pt (y_c (chartSwap i₁))) (r_0 (chartSwap i₁)) ⊆ (F.base.opParent b_R).U_i) :
    ∃ Ω_ov : Set (H1PassiveParameterV1 k), IsOpen Ω_ov ∧ p_c ∈ Ω_ov ∧ Ω_ov ⊆ Ω_s ∧
      ∀ i₁ i₂ : Fin n,
        let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
        let U_ov := s33b2a_UovDef O p_c ref chartSwap y_c r_ov2 r_sq i₁ i₂
        IsOpen U_ov ∧ f1IsConic U_ov ∧ U_ov ⊆ f1ConicSector ∧ U_ov ⊆ h2ConicTube (p9ToH2Pt (y_c j₁)) (r_ov2 j₁) ∧
        (∀ p ∈ Ω_ov, ∀ q ∈ U_ov, (O p.1 p.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q) ∈ Metric.ball (y_c j₂) (r_ov j₂)) ∧
        (∀ p ∈ Ω_ov, ∀ y₁ ∈ Metric.ball (y_c j₁) (r_sq j₁),
          (O p.1 p.2).phiY (ref j₁) (ref j₂) y₁ ∈ Metric.ball (y_c j₂) (r_sq j₂) →
          S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂) →
          ∀ t : ℂ, t ≠ 0 → f1ContactToPhase y₁ t ∈ U_ov) := by
  have hPair : ∀ pq : Fin n × Fin n, ∃ Ω_pq : Set (H1PassiveParameterV1 k), IsOpen Ω_pq ∧ p_c ∈ Ω_pq ∧ Ω_pq ⊆ Ω_s ∧
      let j₁ := chartSwap pq.1; let j₂ := chartSwap pq.2
      let U_ov := s33b2a_UovDef O p_c ref chartSwap y_c r_ov2 r_sq pq.1 pq.2
      IsOpen U_ov ∧ f1IsConic U_ov ∧ U_ov ⊆ f1ConicSector ∧ U_ov ⊆ h2ConicTube (p9ToH2Pt (y_c j₁)) (r_ov2 j₁) ∧
      (∀ p ∈ Ω_pq, ∀ q ∈ U_ov, (O p.1 p.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q) ∈ Metric.ball (y_c j₂) (r_ov j₂)) ∧
      (∀ p ∈ Ω_pq, ∀ y₁ ∈ Metric.ball (y_c j₁) (r_sq j₁),
        (O p.1 p.2).phiY (ref j₁) (ref j₂) y₁ ∈ Metric.ball (y_c j₂) (r_sq j₂) →
        S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂) →
        ∀ t : ℂ, t ≠ 0 → f1ContactToPhase y₁ t ∈ U_ov) := by
    rintro ⟨i₁, i₂⟩; let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
    by_cases hH : S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂)
    · obtain ⟨b_R, hbRi, hbRj, hbRp, _, hbRtube⟩ := hHit_b i₁ i₂ hH
      have hU_eq : s33b2a_UovDef O p_c ref chartSwap y_c r_ov2 r_sq i₁ i₂ =
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ {y ∈ Metric.ball (y_c j₁) (r_ov2 j₁) |
            (O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) y ∈ Metric.ball (y_c j₂) (r_ov2 j₂)}} := by
        dsimp only [s33b2a_UovDef]; exact (ite_eq_left_iff.mpr fun h => (h hH).elim).trans rfl
      obtain ⟨hR1a, hR1b, hR1c, hR1d, hR1e⟩ := hRad j₁; obtain ⟨hR2a, hR2b, hR2c, hR2d, hR2e⟩ := hRad j₂
      have hov2_lt0 : r_ov2 j₁ < r_0 j₁ := by linarith
      have hsq_ltov2 : r_sq j₁ < r_ov2 j₁ := by linarith
      have hInRel : ∀ p ∈ Ω_s, ∀ y ∈ Metric.ball (y_c j₁) (r_0 j₁),
          (p, y) ∈ h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2)) (ref j₁) (ref j₂) := fun p hp y hy => by
        have hq : f1ContactToPhase y 1 ∈ (F.base.opParent b_R).U_i := hbRtube ⟨one_ne_zero, by
          rw [← s33b2a_p9ToH2_dist, s33b2a_phaseToContact_contactToPhase y one_ne_zero]; exact Metric.mem_ball.mp hy⟩
        have hOOp : f1ContactToPhase y 1 ∈ (O p.1 p.2).OOp (ref j₁) (ref j₂) := by
          have h := ((F.base.opParent b_R).actual p (hbRp hp)).1 hq; rwa [hbRi, hbRj] at h
        have hOY : y ∈ (O p.1 p.2).OY (ref j₁) (ref j₂) := by
          have h := ((F.base.fibre p (F.param_subset (hΩsub hp))).2.2.2.2.2.1 (ref j₁) (ref j₂)).1 hOOp
          rwa [s33b2a_phaseToContact_contactToPhase y one_ne_zero] at h
        exact ⟨hΩsub hp, hOY⟩
      have hPhi_c : ContinuousOn ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂)) (Metric.ball (y_c j₁) (r_0 j₁)) := fun y hy =>
        ((F.transition_an (ref j₁) (ref j₂) (p_c, y) (hInRel p_c hp_c y hy)).continuousAt.comp
          (f := fun z : P9Pt => (p_c, z)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      have hV_o : IsOpen {y ∈ Metric.ball (y_c j₁) (r_ov2 j₁) | (O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) y ∈ Metric.ball (y_c j₂) (r_ov2 j₂)} :=
        (hPhi_c.mono (Metric.ball_subset_ball hov2_lt0.le)).isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
      have hLift := s33b2a_conicLift_props hV_o
      let K := Metric.closedBall (y_c j₁) (r_ov2 j₁)
      have hPt : ∀ y₀ : P9Pt, ∃ (U_p : Set (H1PassiveParameterV1 k)) (V_y : Set P9Pt),
          IsOpen U_p ∧ p_c ∈ U_p ∧ U_p ⊆ Ω_s ∧ IsOpen V_y ∧ y₀ ∈ V_y ∧
          (y₀ ∈ K → ∀ p ∈ U_p, ∀ y ∈ V_y, dist ((O p.1 p.2).phiY (ref j₁) (ref j₂) y) ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) y) < r_sq j₂) := fun y₀ => by
        by_cases hy₀ : y₀ ∈ K
        · have hy₀_b : y₀ ∈ Metric.ball (y_c j₁) (r_0 j₁) := Metric.closedBall_subset_ball hov2_lt0 hy₀
          have hC_rhs : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => (O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) x.2) (p_c, y₀) :=
            ContinuousAt.comp (g := fun q : H1PassiveParameterV1 k × P9Pt => (O q.1.1 q.1.2).phiY (ref j₁) (ref j₂) q.2)
              (f := fun x : H1PassiveParameterV1 k × P9Pt => (p_c, x.2))
              ((F.transition_an (ref j₁) (ref j₂) (p_c, y₀) (hInRel p_c hp_c y₀ hy₀_b)).continuousAt)
              (continuousAt_const.prodMk continuousAt_snd)
          have hC1 : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt =>
              dist ((O x.1.1 x.1.2).phiY (ref j₁) (ref j₂) x.2) ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) x.2)) (p_c, y₀) :=
            ((F.transition_an (ref j₁) (ref j₂) (p_c, y₀) (hInRel p_c hp_c y₀ hy₀_b)).continuousAt).dist hC_rhs
          have hEv' : ∀ᶠ x : H1PassiveParameterV1 k × P9Pt in 𝓝 p_c ×ˢ 𝓝 y₀,
              dist ((O x.1.1 x.1.2).phiY (ref j₁) (ref j₂) x.2) ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) x.2) < r_sq j₂ := by
            rw [← nhds_prod_eq]
            exact hC1.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa [dist_self] using hR2a))
          obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hEv'
          exact ⟨Ω_s ∩ interior {p | P p}, interior {y | Q y}, hΩo.inter isOpen_interior, ⟨hp_c, mem_interior_iff_mem_nhds.mpr hP⟩,
            fun _ h => h.1, isOpen_interior, mem_interior_iff_mem_nhds.mpr hQ, fun _ p hp y hy =>
              hPQ (interior_subset (s := {p | P p}) hp.2) (interior_subset (s := {y | Q y}) hy)⟩
        · exact ⟨Ω_s, Set.univ, hΩo, hp_c, subset_rfl, isOpen_univ, trivial, fun hc => (hy₀ hc).elim⟩
      choose U_p V_y hUo hpU _ hVo hyV hUV using hPt
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall (y_c j₁) (r_ov2 j₁)).elim_finite_subcover_image
        (fun y _ => hVo y) (fun y hy => Set.mem_biUnion hy (hyV y))
      let Ω_pq := Ω_s ∩ ⋂ y ∈ t, U_p y
      have hVar : ∀ p ∈ Ω_pq, ∀ y ∈ K, dist ((O p.1 p.2).phiY (ref j₁) (ref j₂) y) ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) y) < r_sq j₂ := fun p hp y hy => by
        obtain ⟨y₀, hy₀t, hyV0⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
        exact hUV y₀ (ht_sub hy₀t) p (Set.mem_iInter₂.mp hp.2 y₀ hy₀t) y hyV0
      refine ⟨Ω_pq, hΩo.inter (ht_fin.isOpen_biInter fun y _ => hUo y), ⟨hp_c, Set.mem_iInter₂.mpr fun y _ => hpU y⟩, fun _ h => h.1,
        hU_eq ▸ hLift.1, hU_eq ▸ hLift.2.1, hU_eq ▸ hLift.2.2,
        fun q hq => by rw [hU_eq] at hq; rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hq.1, hq.2.1⟩,
        fun p hp q hq => ?_, fun p hp y₁ hy₁ hy₂ _ t ht => ?_⟩
      · rw [hU_eq] at hq; rw [Metric.mem_ball]
        have h1 := hVar p hp (f1PhaseToContact q) (Metric.ball_subset_closedBall hq.2.1)
        have h2 := Metric.mem_ball.mp hq.2.2
        have h3 := dist_triangle ((O p.1 p.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q))
          ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q)) (y_c j₂)
        linarith
      · rw [hU_eq]
        have hy₁_ov2 : y₁ ∈ Metric.ball (y_c j₁) (r_ov2 j₁) := Metric.ball_subset_ball hsq_ltov2.le hy₁
        have h1 := hVar p hp y₁ (Metric.ball_subset_closedBall hy₁_ov2); rw [dist_comm] at h1
        have h2 : dist ((O p.1 p.2).phiY (ref j₁) (ref j₂) y₁) (y_c j₂) < r_sq j₂ := Metric.mem_ball.mp hy₂
        have h3 := dist_triangle ((O p_c.1 p_c.2).phiY (ref j₁) (ref j₂) y₁) ((O p.1 p.2).phiY (ref j₁) (ref j₂) y₁) (y_c j₂)
        refine ⟨by simpa [f1ConicSector, f1ContactToPhase] using ht, ?_⟩
        rw [s33b2a_phaseToContact_contactToPhase y₁ ht]; exact ⟨hy₁_ov2, Metric.mem_ball.mpr (by linarith)⟩
    · have hU_eq : s33b2a_UovDef O p_c ref chartSwap y_c r_ov2 r_sq i₁ i₂ = ∅ := by dsimp only [s33b2a_UovDef]; rw [ite_eq_right_iff]; exact fun h => (hH h).elim
      exact ⟨Ω_s, hΩo, hp_c, subset_rfl, hU_eq ▸ isOpen_empty, hU_eq ▸ fun _ h _ _ => h.elim,
        hU_eq ▸ Set.empty_subset _, hU_eq ▸ Set.empty_subset _, fun _ _ _ hq => (hU_eq ▸ hq).elim,
        fun _ _ _ _ _ hH' => (hH hH').elim⟩
  choose Ω_pq hΩpq_o hp_pq hΩpq_sub hP using hPair
  refine ⟨Ω_s ∩ ⋂ pq : Fin n × Fin n, Ω_pq pq, hΩo.inter (isOpen_iInter_of_finite hΩpq_o),
    ⟨hp_c, Set.mem_iInter.mpr hp_pq⟩, fun _ h => h.1, fun i₁ i₂ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP (i₁, i₂)
  exact ⟨h1, h2, h3, h4, fun p hp => h5 p (Set.mem_iInter.mp hp.2 (i₁, i₂)), fun p hp => h6 p (Set.mem_iInter.mp hp.2 (i₁, i₂))⟩

/-! ### Section 3: Deterministic Exact Restriction Choice & One-Sided Transfer -/

private lemma s33b2a_f4Family_empty {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (U : Set F1PhasePt) (hUo : IsOpen U) (hUc : f1IsConic U) (P : E → F1ZSym) :
    f4FamilyIsAnalytic m (∅ : Set E) U P :=
  ⟨⟨isOpen_empty, hUo, hUc, fun _ hp => hp.elim,
    fun _ => ⟨fun _ hx => hx.1.elim, fun _ hp => hp.elim⟩⟩,
   fun _ _ _ hA _ _ => ⟨0, 1, le_refl 0, zero_lt_one, fun _ hp => (hA hp).elim⟩⟩

private def s33b2a_chooseRefinement (hS2b2 : T_h_4c2d_lorentz_family_paired_restriction_bridge_v1)
    {ι : Type} {n : ℕ} (hn : 0 < n) (Lam : ℂ) (O : IndependentOperatorTuple ι) (ref : Fin n → ι) (U : Fin n → Set P9Pt) :
    IndependentOperatorTuple (Fin n) × CalibratedAffineHom ι (Fin n) × CalibratedAffineHom (Fin n) ι :=
  if h : IsIndependentOperatorObjectV2 Lam O ∧ (∀ a, IsOpen (U a)) ∧ (∀ a, U a ⊆ O.UY (ref a)) ∧ h4c2c_chartsCoverSky O 0 ref U then
    let Q := (hS2b2.1 Lam ι n O ref U h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    (Q.object, Q.toHom, Q.fromHom)
  else
    let i0 : Fin n := ⟨0, hn⟩
    let dummyO : IndependentOperatorTuple (Fin n) :=
      { UY := fun _ => ∅, OY := fun _ _ => ∅, phiY := fun _ _ y => y, alphaY := fun _ _ => 0, cY := fun _ _ _ => 1,
        Q := fun _ _ _ _ => (i0, 0), u1Shift := fun _ _ _ => 0, tau := fun _ _ _ _ _ => 0, e0 := 0, beta0 := 0,
        UOp := fun _ => ∅, OOp := fun _ _ => ∅, O3Op := fun _ _ _ => ∅, O4Op := fun _ _ _ _ => ∅,
        phiOp := fun _ _ P => P, COp := fun _ _ _ => f1ZOne, u1Torsor := fun _ _ => f1ZOne,
        modPatch := fun _ => (false, false), modDom := fun _ _ => ∅, modAct := fun _ _ _ v => v,
        tauMod := fun _ _ _ v => v, skyFrame := fun _ _ _ => 1, rootTrans := fun _ _ _ _ _ _ => 1,
        rootSquareId := fun _ _ _ _ _ _ => 1, baseCanonFactor := fun _ _ _ => 1, totalCanonCocycle := fun _ _ _ _ _ _ => 1,
        coneLocSys := fun _ _ _ _ => 1, coneFrame := fun _ => 1 }
    (dummyO, ⟨id, fun _ => ∅, fun _ => ∅, fun _ => (i0, 0), fun _ => (ref i0, 0), fun _ _ _ => 1, fun _ _ _ => 0⟩,
     ⟨id, fun _ => ∅, fun _ => ∅, fun _ => (ref i0, 0), fun _ => (i0, 0), fun _ _ _ => 1, fun _ _ _ => 0⟩)

private lemma s33b2a_chooseRefinement_spec (hS2b2 : T_h_4c2d_lorentz_family_paired_restriction_bridge_v1)
    {ι : Type} {n : ℕ} (hn : 0 < n) (Lam : ℂ) (O : IndependentOperatorTuple ι) (ref : Fin n → ι) (U : Fin n → Set P9Pt)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hUo : ∀ a, IsOpen (U a))
    (hUsub : ∀ a, U a ⊆ O.UY (ref a)) (hCov : h4c2c_chartsCoverSky O 0 ref U) :
    ∃ Q : H4C2cChosenRefinement Lam O ref U,
      Q.object = (s33b2a_chooseRefinement hS2b2 hn Lam O ref U).1 ∧
      Q.toHom = (s33b2a_chooseRefinement hS2b2 hn Lam O ref U).2.1 ∧
      Q.fromHom = (s33b2a_chooseRefinement hS2b2 hn Lam O ref U).2.2 ∧
      (∀ a b, Q.object.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
      (∀ a b, Q.object.OOp a b = {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ Q.object.OY a b}) ∧
      (∀ a b, Q.object.cY a b = O.cY (ref a) (ref b) ∧ Q.object.u1Shift a b = O.u1Shift (ref a) (ref b)) ∧
      (∀ a b, Q.object.phiOp a b = O.phiOp (ref a) (ref b)) ∧
      (∀ a b c, Q.object.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
        (h4CompAffHom (opToCalibratedAffine Q.object) Q.toHom Q.fromHom)
        (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine Q.object) (opToCalibratedAffine Q.object)
        (h4CompAffHom (opToCalibratedAffine O) Q.fromHom Q.toHom)
        (idCalibratedAffineHom (opToCalibratedAffine Q.object)) := by
  have hCond : IsIndependentOperatorObjectV2 Lam O ∧ (∀ a, IsOpen (U a)) ∧
      (∀ a, U a ⊆ O.UY (ref a)) ∧ h4c2c_chartsCoverSky O 0 ref U := ⟨hO, hUo, hUsub, hCov⟩
  let hex := hS2b2.1 Lam ι n O ref U hO hUo hUsub hCov
  have hDef : s33b2a_chooseRefinement hS2b2 hn Lam O ref U = (hex.choose.object, hex.choose.toHom, hex.choose.fromHom) := by
    dsimp only [s33b2a_chooseRefinement]; split_ifs; rfl
  rcases hex.choose_spec with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨hex.choose, by rw [hDef], by rw [hDef], by rw [hDef], h1, h2, h3, h4, h5, h6, h7⟩

private lemma s33b2a_one_side_package
    (hS2b2 : T_h_4c2d_lorentz_family_paired_restriction_bridge_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_s : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k)
    (J_src J_opp : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    {n : ℕ} (hn : 0 < n) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (y_c u_c : Fin n → P9Pt) (r_0 r_0_bar r_tgt r_tgt_bar r_ov r_ov2 r_sq r_sq_bar : Fin n → ℝ)
    (Φ Φ_bar : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c c_bar : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ)
    (U_src_q U_tgt_q U_rev_q U_inv_q : Fin n → Set F1PhasePt)
    (kQ kInv : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (hΩsub : Ω_s ⊆ F.param) (hΩb_sub : h4ConjParamV1 ⁻¹' Ω_s ⊆ F.param) (hΩo : IsOpen Ω_s)
    (hLam_conj : ∀ p ∈ Ω_s, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2))
    (hPaired : ∀ p ∈ Ω_s,
      let pbar := h4ConjParamV1 p; let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
      let CfBar := fun s : H1PassiveParameterV1 k => conjCalibratedAffineTuple (Cf (h4ConjParamV1 s))
      let J_rev := conjCalibratedAffineHom (J_opp pbar)
      IsCalibratedAffineComparison (Cf p) (CfBar p) (J_src p) ∧
      IsCalibratedAffineComparison (Cf pbar) (CfBar pbar) (J_opp pbar) ∧
      (fun x : MPt => J_rev.base ((J_src p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun x : MPt => (J_src p).base (J_rev.base x)) =ᶠ[𝓝 (0 : MPt)] id)
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hRad : ∀ j, 0 < r_sq j ∧ r_sq j = r_ov2 j / 2 ∧ r_ov2 j = r_ov j / 2 ∧ r_ov j < r_tgt j ∧ r_tgt j < r_0 j)
    (hRad_bar : ∀ i, 0 < r_sq_bar i ∧ r_sq_bar i < r_tgt_bar i ∧ r_tgt_bar i < r_0_bar i)
    (hSide : ∀ j : Fin n, let i := chartSwapBar j; let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2); let CfBar := fun s : H1PassiveParameterV1 k => conjCalibratedAffineTuple (Cf (h4ConjParamV1 s))
      let Φ_sym := fun p => f1ContactSymplect (Φ j p) (c j p)
      let ΦInv_sym := fun p => f1ContactSymplect (fun w => conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec w))) (fun w => (c j p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec w))))⁻¹)
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ j q.1 q.2) (Ω_s ×ˢ Metric.ball (y_c j) (r_0 j)) ∧
      (∀ p ∈ Ω_s, let pbar := h4ConjParamV1 p; let J_rev_orig := conjCalibratedAffineHom (J_opp pbar)
        Metric.ball (y_c j) (r_0 j) ⊆ (O p.1 p.2).UY (ref j) ∧ h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j) ⊆ (O p.1 p.2).UOp (ref j) ∧
        (∀ y ∈ Metric.closedBall (y_c j) (r_tgt j), conjVec (Φ j p y) ∈ Metric.ball (u_c i) (r_0_bar i)) ∧ (∀ y ∈ Metric.closedBall (y_c j) (r_ov j), conjVec (Φ j p y) ∈ Metric.ball (u_c i) (r_tgt_bar i)) ∧
        (∀ y ∈ Metric.ball (y_c j) (r_0 j), AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_src p).Vsrc (J_src p).f (ref j, y) (refBar i, Φ j p y) ∧
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi J_rev_orig.Vtgt J_rev_orig.fInv (ref j, y) (refBar i, Φ j p y) ∧
          c j p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Φ j p y) (fderiv ℂ (Φ j p) y v) = c j p y * p81ContactForm y v) ∧
          conjVec (Φ_bar i pbar (conjVec (Φ j p y))) = y ∧ star (c_bar i pbar (conjVec (Φ j p y))) * c j p y = 1)) ∧
      IsOpen (U_src_q j) ∧ f1IsConic (U_src_q j) ∧ U_src_q j ⊆ f1ConicSector ∧ IsOpen (U_tgt_q j) ∧ f1IsConic (U_tgt_q j) ∧ U_tgt_q j ⊆ f1ConicSector ∧
      IsOpen (U_rev_q j) ∧ f1IsConic (U_rev_q j) ∧ U_rev_q j ⊆ U_src_q j ∧ IsOpen (U_inv_q j) ∧ f1IsConic (U_inv_q j) ∧ U_inv_q j ⊆ U_tgt_q j ∧
      h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j) ⊆ U_inv_q j ∧ h2ConicTube (p9ToH2Pt (conjVec (u_c i))) (r_0_bar i) ⊆ U_rev_q j ∧
      (∀ p ∈ Ω_s, Set.MapsTo (Φ_sym p) (U_tgt_q j) (U_src_q j) ∧ Set.MapsTo (ΦInv_sym p) (U_rev_q j) (U_tgt_q j) ∧ Set.MapsTo (Φ_sym p) (U_inv_q j) (U_rev_q j) ∧
        (∀ q ∈ U_tgt_q j, ΦInv_sym p (Φ_sym p q) = q) ∧ (∀ w ∈ U_rev_q j, Φ_sym p (ΦInv_sym p w) = w) ∧
        f1IsSheafLocalOpMap (U_src_q j) (U_tgt_q j) (kQ j p) (Φ_sym p) ∧ f1IsSheafLocalOpMap (U_tgt_q j) (U_rev_q j) (kInv j p) (ΦInv_sym p) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q j → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q j → V_rev ⊆ V_src → Set.MapsTo (Φ_sym p) V_tgt V_src → Set.MapsTo (ΦInv_sym p) V_rev V_tgt → ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv j p (kQ j p P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q j →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q j → V_inv ⊆ V_tgt → Set.MapsTo (ΦInv_sym p) V_rev V_tgt → Set.MapsTo (Φ_sym p) V_inv V_rev → ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ j p (kInv j p P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q j → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j → (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ j p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q j → (∀ p ∈ Ω'', Set.MapsTo (ΦInv_sym p) V_rev V_tgt) → f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => kInv j p (P p))) ∧
      (∃ c_rt : α, F.base.rootAtlas.index c_rt = ref j ∧ ∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
        ∀ q : H3ModQ, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch (ref j)).1 ((O p.1 p.2).modPatch (ref j)).2 (q 0, q 1)) (ref j) →
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch (ref j)).1 ((O p.1 p.2).modPatch (ref j)).2 (q 0, q 1)) (ref j) ∈ Metric.ball (y_c j) (r_0 j) → q ∈ F.base.rootAtlas.V c_rt))
    (hSide_bar : ∀ i : Fin n, let j := chartSwap i; let Cf := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2); let CfBar := fun s : H1PassiveParameterV1 k => conjCalibratedAffineTuple (Cf (h4ConjParamV1 s))
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar i q.1 q.2) ((h4ConjParamV1 ⁻¹' Ω_s) ×ˢ Metric.ball (u_c i) (r_0_bar i)) ∧
      (∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_s, let p := h4ConjParamV1 pbar; let J_rev_orig_bar := conjCalibratedAffineHom (J_src p)
        Metric.ball (u_c i) (r_0_bar i) ⊆ (O pbar.1 pbar.2).UY (refBar i) ∧ h2ConicTube (p9ToH2Pt (u_c i)) (r_0_bar i) ⊆ (O pbar.1 pbar.2).UOp (refBar i) ∧
        (∀ u ∈ Metric.closedBall (u_c i) (r_tgt_bar i), conjVec (Φ_bar i pbar u) ∈ Metric.ball (y_c j) (r_0 j)) ∧
        (∀ u ∈ Metric.ball (u_c i) (r_0_bar i), AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi (J_opp pbar).Vsrc (J_opp pbar).f (refBar i, u) (ref j, Φ_bar i pbar u) ∧
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi J_rev_orig_bar.Vtgt J_rev_orig_bar.fInv (refBar i, u) (ref j, Φ_bar i pbar u) ∧
          c_bar i pbar u ≠ 0 ∧ (∀ w : P9Pt, p81ContactForm (Φ_bar i pbar u) (fderiv ℂ (Φ_bar i pbar) u w) = c_bar i pbar u * p81ContactForm u w) ∧
          conjVec (Φ j p (conjVec (Φ_bar i pbar u))) = u ∧ star (c j p (conjVec (Φ_bar i pbar u))) * c_bar i pbar u = 1)))
    (hSkyCov : S33b2aSkyCov O Ω_s ref chartSwapBar y_c u_c r_sq r_sq_bar Φ) (hSkyCov_bar : S33b2aSkyCov O (h4ConjParamV1 ⁻¹' Ω_s) refBar chartSwap u_c y_c r_sq_bar r_sq Φ_bar)
    (hUov_prop : ∀ i₁ i₂ : Fin n, let j₁ := chartSwap i₁; let j₂ := chartSwap i₂; let U_ov := s33b2a_UovDef O p_c ref chartSwap y_c r_ov2 r_sq i₁ i₂
      IsOpen U_ov ∧ f1IsConic U_ov ∧ U_ov ⊆ f1ConicSector ∧ U_ov ⊆ h2ConicTube (p9ToH2Pt (y_c j₁)) (r_ov2 j₁) ∧
      (∀ p ∈ Ω_s, ∀ q ∈ U_ov, (O p.1 p.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q) ∈ Metric.ball (y_c j₂) (r_ov j₂)) ∧
      (∀ p ∈ Ω_s, ∀ y₁ ∈ Metric.ball (y_c j₁) (r_sq j₁), (O p.1 p.2).phiY (ref j₁) (ref j₂) y₁ ∈ Metric.ball (y_c j₂) (r_sq j₂) →
        S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂) → ∀ t : ℂ, t ≠ 0 → f1ContactToPhase y₁ t ∈ U_ov))
    (hHitMiss : ∀ i₁ i₂ : Fin n, let j₁ := chartSwap i₁; let j₂ := chartSwap i₂; let Hit := S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂)
      (Hit → ∃ b_R b_L : β, (F.base.opParent b_R).i = ref j₁ ∧ (F.base.opParent b_R).j = ref j₂ ∧ Ω_s ⊆ (F.base.opParent b_R).param ∧ h2ConicTube (p9ToH2Pt (y_c j₁)) (r_0 j₁) ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = refBar i₁ ∧ (F.base.opParent b_L).j = refBar i₂ ∧ (h4ConjParamV1 ⁻¹' Ω_s) ⊆ (F.base.opParent b_L).param ∧ h2ConicTube (p9ToH2Pt (u_c i₁)) (r_0_bar i₁) ⊆ (F.base.opParent b_L).U_i) ∧
      (¬ Hit → ∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁) →
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁) ∈ Metric.closedBall (y_c j₁) (r_sq j₁) →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) ∉ Metric.closedBall (y_c j₂) (r_sq j₂)))
    (hOOp_r0 : ∀ p ∈ Ω_s, ∀ j₁ j₂ : Fin n,
      (∃ y ∈ Metric.ball (y_c j₁) (r_0 j₁), y ∈ (O p.1 p.2).OY (ref j₁) (ref j₂) ∧
        (O p.1 p.2).phiY (ref j₁) (ref j₂) y ∈ Metric.ball (y_c j₂) (r_0 j₂)) →
      h2ConicTube (p9ToH2Pt (y_c j₁)) (r_0 j₁) ⊆ (O p.1 p.2).OOp (ref j₁) (ref j₂)) :
    let U_dom : H1PassiveParameterV1 k → Fin n → Set P9Pt := fun p j => {y ∈ Metric.ball (y_c j) (r_0 j) | conjVec (Φ j p y) ∈ Metric.ball (u_c (chartSwapBar j)) (r_0_bar (chartSwapBar j))}
    let U_dom_bar : H1PassiveParameterV1 k → Fin n → Set P9Pt := fun pbar i => {u ∈ Metric.ball (u_c i) (r_0_bar i) | conjVec (Φ_bar i pbar u) ∈ Metric.ball (y_c (chartSwap i)) (r_0 (chartSwap i))}
    let R := fun p => (s33b2a_chooseRefinement hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p)).1
    let h_to := fun p => (s33b2a_chooseRefinement hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p)).2.1
    let h_from := fun p => (s33b2a_chooseRefinement hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p)).2.2
    let R_bar := fun pbar => (s33b2a_chooseRefinement hS2b2 hn (L pbar.1 pbar.2) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)).1
    let h_to_bar := fun pbar => (s33b2a_chooseRefinement hS2b2 hn (L pbar.1 pbar.2) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)).2.1
    let h_from_bar := fun pbar => (s33b2a_chooseRefinement hS2b2 hn (L pbar.1 pbar.2) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)).2.2
    let Rbar := fun p => conjOpTuple (R_bar (h4ConjParamV1 p)); let Rbar_bar := fun pbar => conjOpTuple (R (h4ConjParamV1 pbar))
    let J_aff := fun p => h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))) (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) (h_from p) (J_src p)) (conjCalibratedAffineHom (h_to_bar (h4ConjParamV1 p)))
    let J_aff_bar := fun pbar => h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2))) (h4CompAffHom (opToCalibratedAffine (O pbar.1 pbar.2)) (h_from_bar pbar) (J_opp pbar)) (conjCalibratedAffineHom (h_to (h4ConjParamV1 pbar)))
    let J_rev := fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p)); let J_rev_bar := fun pbar => conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))
    let U_tgt : Fin n → Set F1PhasePt := fun i => h2ConicTube (p9ToH2Pt (y_c (chartSwap i))) (r_tgt (chartSwap i))
    let U_tgt_bar : Fin n → Set F1PhasePt := fun i => h2ConicTube (p9ToH2Pt (u_c (chartSwapBar i))) (r_tgt_bar (chartSwapBar i))
    let U_sq : Fin n → Set F1PhasePt := fun j => h2ConicTube (p9ToH2Pt (y_c j)) (r_sq j)
    let U_sq_bar : Fin n → Set F1PhasePt := fun j => h2ConicTube (p9ToH2Pt (u_c j)) (r_sq_bar j)
    let U_ov := s33b2a_UovDef O p_c ref chartSwap y_c r_ov2 r_sq
    let JOp := fun p i => kQ (chartSwap i) p; let JOpInv := fun p i => kInv (chartSwap i) p
    (∀ p ∈ Ω_s, let pbar := h4ConjParamV1 p; let O_p := O p.1 p.2; let Λ_p := L p.1 p.2
      IsIndependentOperatorObjectV2 Λ_p (R p) ∧ IsIndependentOperatorObjectV2 Λ_p (Rbar p) ∧ IsOpFiniteRefinementV2 O_p (R p) ref ∧ IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
      (∀ a b, (R p).phiOp a b = O_p.phiOp (ref a) (ref b)) ∧ (∀ a b c, (R p).COp a b c = O_p.COp (ref a) (ref b) (ref c)) ∧ (h_to p).base = id ∧ (h_from p).base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O_p) (opToCalibratedAffine (R p)) (h_to p) ∧ IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine O_p) (h_from p) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p) (h4CompAffHom (opToCalibratedAffine (R p)) (h_to p) (h_from p)) (idCalibratedAffineHom (opToCalibratedAffine O_p)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (R p)) (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (h_to p)) (idCalibratedAffineHom (opToCalibratedAffine (R p))) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) ∧ IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
      (J_rev p).base 0 = 0 ∧ (fun x : MPt => (J_rev p).base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧ (fun x : MPt => (J_aff p).base ((J_rev p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) (J_aff p) ∧
      (∀ i : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) = (R p).UOp (chartSwap i)) ∧ (∀ j : Fin n, opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j = (R p).UOp j)) ∧
    (∀ p ∈ Ω_s, ∀ a : Fin n, ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 a → ∃ c : α, F.base.rootAtlas.index c = ref a ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c) ∧
    (∀ i : Fin n, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧ ∀ p ∈ Ω_s, U_tgt i ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
    (∀ j : Fin n, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧ U_sq j ⊆ U_tgt (chartSwapBar j) ∧
      ∀ p ∈ Ω_s, U_sq j ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j ∧ Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j) (U_sq j) (f1ConjPhaseSet (U_tgt_bar j))) ∧
    (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∃ j : Fin n, AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      let q : F1PhasePt := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t
      q ∈ U_sq j ∧ q ∈ U_tgt (chartSwapBar j) ∧ opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j q ∈ f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j)) ∧
    (∀ i₁ i₂ : Fin n, IsOpen (U_ov i₁ i₂) ∧ f1IsConic (U_ov i₁ i₂) ∧ U_ov i₁ i₂ ⊆ f1ConicSector ∧ U_ov i₁ i₂ ⊆ U_tgt i₁ ∧
      (∀ p ∈ Ω_s, U_ov i₁ i₂ ⊆ opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂) ∧
        Set.MapsTo (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂)) ((R p).cY (chartSwap i₁) (chartSwap i₂))) (U_ov i₁ i₂) (U_tgt i₂) ∧
        Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁)) (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar (chartSwap i₁))) ∧
        Set.MapsTo (fun q => opCompPhaseMap (Rbar p) (J_rev p) i₂ (chartSwap i₂) (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂)) ((R p).cY (chartSwap i₁) (chartSwap i₂)) q)) (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar (chartSwap i₂)))) ∧
      ((U_ov i₁ i₂).Nonempty → ∃ b_R b_L : β, (F.base.opParent b_R).i = ref (chartSwap i₁) ∧ (F.base.opParent b_R).j = ref (chartSwap i₂) ∧
        Ω_s ⊆ (F.base.opParent b_R).param ∧ U_ov i₁ i₂ ⊆ (F.base.opParent b_R).U_i ∧ (F.base.opParent b_L).i = refBar i₁ ∧ (F.base.opParent b_L).j = refBar i₂ ∧
        (h4ConjParamV1 ⁻¹' Ω_s) ⊆ (F.base.opParent b_L).param ∧ ∀ p ∈ Ω_s, Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁)) (U_ov i₁ i₂) (f1ConjPhaseSet (F.base.opParent b_L).U_i))) ∧
    (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i₁ i₂ : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁) → AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₂) →
      let q : F1PhasePt := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁)) t
      q ∈ U_sq (chartSwap i₁) → f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂)) ((R p).cY (chartSwap i₁) (chartSwap i₂)) q ∈ U_sq (chartSwap i₂) → q ∈ U_ov i₁ i₂) ∧
    (∀ i : Fin n,
      let Φp := fun p => opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)
      let ΦInvp := fun p (q : F1PhasePt) => let r := opCompPhaseMap (Rbar_bar (h4ConjParamV1 p)) (J_rev_bar (h4ConjParamV1 p)) (chartSwap i) i (conjVec q.1, conjVec q.2); (conjVec r.1, conjVec r.2)
      (∀ p ∈ Ω_s, f1IsSheafLocalOpMap ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) (JOp p i) (Φp p) ∧
        f1IsSheafLocalOpMap (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ((Rbar p).UOp i) (JOpInv p i) (ΦInvp p) ∧
        Set.MapsTo (Φp p) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ((Rbar p).UOp i) ∧ Set.MapsTo (ΦInvp p) ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
        (∀ q ∈ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i), ΦInvp p (Φp p q) = q) ∧ (∀ w ∈ (Rbar p).UOp i, Φp p (ΦInvp p w) = w) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar p).UOp i → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar p).UOp i → V_rev ⊆ V_src → Set.MapsTo (Φp p) V_tgt V_src → Set.MapsTo (ΦInvp p) V_rev V_tgt → ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (JOpInv p i (JOp p i P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar p).UOp i →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) → V_inv ⊆ V_tgt → Set.MapsTo (ΦInvp p) V_rev V_tgt → Set.MapsTo (Φp p) V_inv V_rev → ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp p i (JOpInv p i P)) P)) ∧
      (∀ c_idx : Fin 3, f4FamilyIsAnalytic 0 Ω_s (U_tgt i) (fun p => JOp p i (f1ZCoordY c_idx)) ∧ f4FamilyIsAnalytic 1 Ω_s (U_tgt i) (fun p => JOp p i (f1ZCoordP c_idx))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (Rbar p).UOp i) → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i → (∀ p ∈ Ω'', Set.MapsTo (Φp p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i → IsOpen V_rev → f1IsConic V_rev → (∀ p ∈ Ω'', V_rev ⊆ (Rbar p).UOp i) → (∀ p ∈ Ω'', Set.MapsTo (ΦInvp p) V_rev V_tgt) → f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => JOpInv p i (P p)))) ∧
    (∀ p ∈ Ω_s,
      (∀ a b : Fin n, (R p).OY a b = {y ∈ (O p.1 p.2).OY (ref a) (ref b) | y ∈ (R p).UY a ∧ (O p.1 p.2).phiY (ref a) (ref b) y ∈ (R p).UY b} ∧ (R p).phiY a b = (O p.1 p.2).phiY (ref a) (ref b)) ∧
      (∀ j : Fin n, Metric.ball (y_c j) (r_tgt j) ⊆ (R p).UY j ∧ (R p).UY j ⊆ Metric.ball (y_c j) (r_0 j) ∧ h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ⊆ (R p).UOp j ∧ (R p).UOp j ⊆ h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j)) ∧
      (∀ i : Fin n, JOp p i = kQ (chartSwap i) p ∧ JOpInv p i = kInv (chartSwap i) p ∧ (J_rev p).Vsrc i = (Rbar p).UY i ∧ ∀ q ∈ (R p).UOp (chartSwap i), opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i) q = f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q) ∧
      (∀ j : Fin n, (J_rev p).Vtgt j = (R p).UY j) ∧ (∀ i j : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ (R p).OOp j (chartSwap i))) := by
  intro U_dom U_dom_bar R h_to h_from R_bar h_to_bar h_from_bar Rbar Rbar_bar J_aff J_aff_bar J_rev J_rev_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOpInv
  have hFib : ∀ p ∈ Ω_s,
      let pbar := h4ConjParamV1 p
      ∃ (Q : H4C2cChosenRefinement (L p.1 p.2) (O p.1 p.2) ref (U_dom p))
        (Q_bar : H4C2cChosenRefinement (star (L p.1 p.2)) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)),
        Q.object = R p ∧ Q.toHom = h_to p ∧ Q.fromHom = h_from p ∧
        Q_bar.object = R_bar pbar ∧ Q_bar.toHom = h_to_bar pbar ∧ Q_bar.fromHom = h_from_bar pbar ∧
        (∀ a b, (R p).OY a b = {y ∈ (O p.1 p.2).OY (ref a) (ref b) | y ∈ U_dom p a ∧ (O p.1 p.2).phiY (ref a) (ref b) y ∈ U_dom p b}) ∧
        (∀ a b, (R p).OOp a b = {q ∈ (O p.1 p.2).OOp (ref a) (ref b) | f1PhaseToContact q ∈ (R p).OY a b}) ∧
        (∀ a b, (R p).cY a b = (O p.1 p.2).cY (ref a) (ref b)) ∧
        (∀ a b, (R p).phiOp a b = (O p.1 p.2).phiOp (ref a) (ref b)) ∧
        (∀ a b c', (R p).COp a b c' = (O p.1 p.2).COp (ref a) (ref b) (ref c')) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine (O p.1 p.2))
          (h4CompAffHom (opToCalibratedAffine (R p)) (h_to p) (h_from p)) (idCalibratedAffineHom (opToCalibratedAffine (O p.1 p.2))) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (R p))
          (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) (h_from p) (h_to p)) (idCalibratedAffineHom (opToCalibratedAffine (R p))) ∧
        IsIndependentOperatorObjectV2 (L p.1 p.2) (Rbar p) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
        (J_rev p).base 0 = 0 ∧
        (fun x : MPt => (J_rev p).base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
        (fun x : MPt => (J_aff p).base ((J_rev p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) (J_aff p) ∧
        (∀ i : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
        (∀ i : Fin n, ∀ q ∈ (R p).UOp (chartSwap i),
          opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i) q = f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q) ∧
        (∀ i : Fin n, ∀ w ∈ (Rbar p).UOp i,
          let r := opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) (chartSwap i) i (conjVec w.1, conjVec w.2)
          (conjVec r.1, conjVec r.2) =
            f1ContactSymplect (fun z => conjVec (Φ_bar i pbar (conjVec z)))
              (fun z => (c (chartSwap i) p (conjVec (Φ_bar i pbar (conjVec z))))⁻¹) w) ∧
        (∀ j : Fin n, opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j = (R p).UOp j) ∧
        (∀ i₁ i₂ : Fin n, ∀ q ∈ (R p).UOp (chartSwap i₁),
          q ∈ (O p.1 p.2).OOp (ref (chartSwap i₁)) (ref (chartSwap i₂)) →
          f1PhaseToContact q ∈ (O p.1 p.2).OY (ref (chartSwap i₁)) (ref (chartSwap i₂)) →
          (O p.1 p.2).phiY (ref (chartSwap i₁)) (ref (chartSwap i₂)) (f1PhaseToContact q) ∈ U_dom p (chartSwap i₂) →
          opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁) q ∈
            f1ConjPhaseSet ((O pbar.1 pbar.2).OOp (refBar i₁) (refBar i₂)) →
          q ∈ opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂)) := by
    intro p hp; let pbar := h4ConjParamV1 p
    have hpbar : pbar ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [pbar, Set.mem_preimage, s33b2a_conjParam_invol] using hp
    have hOp := F.base.fibre p (F.param_subset (hΩsub hp))
    have hOpbar : IsIndependentOperatorObjectV2 (star (L p.1 p.2)) (O pbar.1 pbar.2) := by
      rw [← hLam_conj p hp]; exact F.base.fibre pbar (F.param_subset (hΩb_sub hpbar))
    have hUo : ∀ j, IsOpen (U_dom p j) := fun j => by
      have hCont : ContinuousOn (fun y : P9Pt => conjVec (Φ j p y)) (Metric.ball (y_c j) (r_0 j)) := fun y hy =>
        (s33b2a_conjVec_cont.continuousAt.comp (((hSide j).1 (p, y) ⟨hp, hy⟩).continuousAt.comp
          (f := fun z : P9Pt => (p, z)) (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
      exact hCont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hUbo : ∀ i, IsOpen (U_dom_bar pbar i) := fun i => by
      have hCont : ContinuousOn (fun u : P9Pt => conjVec (Φ_bar i pbar u)) (Metric.ball (u_c i) (r_0_bar i)) := fun u hu =>
        (s33b2a_conjVec_cont.continuousAt.comp (((hSide_bar i).1 (pbar, u) ⟨hpbar, hu⟩).continuousAt.comp
          (f := fun z : P9Pt => (pbar, z)) (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
      exact hCont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hUsub : ∀ j, U_dom p j ⊆ (O p.1 p.2).UY (ref j) := fun j _ hy => ((hSide j).2.1 p hp).1 hy.1
    have hUbsub : ∀ i, U_dom_bar pbar i ⊆ (O pbar.1 pbar.2).UY (refBar i) := fun i _ hu => ((hSide_bar i).2 pbar hpbar).1 hu.1
    have hCov : h4c2c_chartsCoverSky (O p.1 p.2) 0 ref (U_dom p) := fun ab1 ab2 z => by
      obtain ⟨j, h1, h2, hInτ, _, hEq, hB1, hB2⟩ := hSkyCov p hp ab1 ab2 z
      obtain ⟨a1, a2, a3, a4, a5⟩ := hRad j; obtain ⟨b1, b2, b3⟩ := hRad_bar (chartSwapBar j)
      refine ⟨j, h1, h2, hInτ, ?_⟩; rw [hEq]
      exact ⟨Metric.ball_subset_ball (by linarith) hB1, Metric.ball_subset_ball (by linarith) hB2⟩
    have hCovb : h4c2c_chartsCoverSky (O pbar.1 pbar.2) 0 refBar (U_dom_bar pbar) := fun ab1 ab2 z => by
      obtain ⟨i, h1, h2, hInτ, _, hEq, hB1, hB2⟩ := hSkyCov_bar pbar hpbar ab1 ab2 z
      obtain ⟨b1, b2, b3⟩ := hRad_bar i; obtain ⟨a1, a2, a3, a4, a5⟩ := hRad (chartSwap i)
      refine ⟨i, h1, h2, hInτ, ?_⟩; rw [hEq]
      exact ⟨Metric.ball_subset_ball (by linarith) hB1, Metric.ball_subset_ball (by linarith) hB2⟩
    obtain ⟨Q, hQ1, hQ2, hQ3, hROY, hROOp, hRcY, hRphiOp, hRCOp, hG1, hG2⟩ :=
      s33b2a_chooseRefinement_spec hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p) hOp hUo hUsub hCov
    obtain ⟨Q_bar, hQb1, hQb2, hQb3, hRbOY, hRbOOp, _, _, _, _, _⟩ :=
      s33b2a_chooseRefinement_spec hS2b2 hn (star (L p.1 p.2)) (O pbar.1 pbar.2) refBar (U_dom_bar pbar) hOpbar hUbo hUbsub hCovb
    have hLamEq : L pbar.1 pbar.2 = star (L p.1 p.2) := hLam_conj p hp
    have hQb1' : Q_bar.object = R_bar pbar := by dsimp only [R_bar]; rw [hLamEq]; exact hQb1
    have hQb2' : Q_bar.toHom = h_to_bar pbar := by dsimp only [h_to_bar]; rw [hLamEq]; exact hQb2
    have hQb3' : Q_bar.fromHom = h_from_bar pbar := by dsimp only [h_from_bar]; rw [hLamEq]; exact hQb3
    have hPair := hPaired p hp
    have hB := hS2b2.2 (L p.1 p.2) ι n (O p.1 p.2) (O pbar.1 pbar.2) ref refBar chartSwap chartSwapBar
      (U_dom p) (U_dom_bar pbar) Q Q_bar (J_src p) (J_opp pbar) (fun j => Φ j p) (fun i => Φ_bar i pbar)
      (fun j => c j p) (fun i => c_bar i pbar) hOp hOpbar
      (fun j => ⟨hUo j, hUsub j, fun q hq hy => ((hSide j).2.1 p hp).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hq, hy.1⟩)⟩)
      (fun i => ⟨hUbo i, hUbsub i, fun q hq hu => ((hSide_bar i).2 pbar hpbar).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hq, hu.1⟩)⟩)
      hROY hROOp hRbOY hRbOOp hSwap hPair.1
      (by simpa [pbar, s33b2a_conjParam_invol] using hPair.2.1) hPair.2.2.1 hPair.2.2.2
      (fun j => ⟨fun y hy => (((hSide j).1 (p, y) ⟨hp, hy.1⟩).differentiableAt.comp y (differentiableAt_const p |>.prodMk differentiableAt_id)).differentiableWithinAt,
        fun y hy => by
          have hL := ((hSide j).2.1 p hp).2.2.2.2 y hy.1
          exact ⟨⟨hy.2, by rw [hL.2.2.2.2.1, (hSwap j).1]; exact hy.1⟩, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2⟩⟩)
      (fun i => ⟨fun u hu => (((hSide_bar i).1 (pbar, u) ⟨hpbar, hu.1⟩).differentiableAt.comp u (differentiableAt_const pbar |>.prodMk differentiableAt_id)).differentiableWithinAt,
        fun u hu => by
          have hL := ((hSide_bar i).2 pbar hpbar).2.2.2 u hu.1
          have hp_eq : h4ConjParamV1 pbar = p := s33b2a_conjParam_invol p
          have hL1 := hL.1; have hL2 := hL.2.1; have hL5 := hL.2.2.2.2.1; have hL6 := hL.2.2.2.2.2
          dsimp only at hL1 hL2; rw [hp_eq] at hL1 hL2 hL5 hL6
          exact ⟨⟨hu.2, by rw [hL5, (hSwap i).2]; exact hu.1⟩, hL1, hL2, hL.2.2.1, hL.2.2.2.1, hL5, hL6⟩⟩)
    have hJaff_eq : h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2)))
        (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) Q.fromHom (J_src p)) (conjCalibratedAffineHom Q_bar.toHom) = J_aff p := by
      dsimp only [J_aff, pbar]; rw [hQ3, hQb2']
    have hJaffb_eq : h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
        (h4CompAffHom (opToCalibratedAffine (O pbar.1 pbar.2)) Q_bar.fromHom (J_opp pbar)) (conjCalibratedAffineHom Q.toHom) = J_aff_bar pbar := by
      dsimp only [J_aff_bar, pbar]; rw [s33b2a_conjParam_invol, hQb3', hQ2]
    refine ⟨Q, Q_bar, hQ1, hQ2, hQ3, hQb1', hQb2', hQb3',
      by simpa [hQ1] using hROY, by simpa [hQ1] using hROOp, fun a b => by simpa [hQ1] using (hRcY a b).1,
      by simpa [hQ1] using hRphiOp, by simpa [hQ1] using hRCOp,
      by simpa [hQ1, hQ2, hQ3] using hG1, by simpa [hQ1, hQ2, hQ3] using hG2,
      by simpa [Rbar, pbar, hQb1'] using hB.1,
      by simpa [Rbar, pbar, hQ1, hQb1', hJaff_eq] using hB.2.1,
      by simpa [Rbar, J_rev, pbar, hQ1, hQb1', hJaffb_eq] using hB.2.2.1,
      by simpa [J_rev, pbar, hJaffb_eq] using hB.2.2.2.1,
      by simpa [J_rev, pbar, hJaff_eq, hJaffb_eq] using hB.2.2.2.2.1,
      by simpa [J_rev, pbar, hJaff_eq, hJaffb_eq] using hB.2.2.2.2.2.1,
      by simpa [Rbar, pbar, hQ1, hQb1', hJaff_eq] using hB.2.2.2.2.2.2.1,
      by simpa [Rbar, J_rev, pbar, hQ1, hQb1', hJaffb_eq] using hB.2.2.2.2.2.2.2.1,
      by simpa [Rbar, J_rev, pbar, hQ1, hQb1', hJaffb_eq] using hB.2.2.2.2.2.2.2.2.1,
      by simpa [Rbar, Rbar_bar, J_rev_bar, pbar, s33b2a_conjParam_invol, hQ1, hQb1', hJaff_eq] using hB.2.2.2.2.2.2.2.2.2.1,
      by simpa [pbar, hQ1, hQb1', hJaff_eq, hJaffb_eq] using hB.2.2.2.2.2.2.2.2.2.2.1,
      by simpa [Rbar, J_rev, pbar, hQ1, hQb1', hJaffb_eq] using hB.2.2.2.2.2.2.2.2.2.2.2⟩
  have hUtgt_sub : ∀ i p, p ∈ Ω_s → U_tgt i ⊆ (R p).UOp (chartSwap i) := fun i p hp q hq => by
    obtain ⟨Q, _, hQ1, _⟩ := hFib p hp; rw [← hQ1, Q.phase]; dsimp only [U_tgt] at hq; rw [s33b2a_h2ConicTube_eq_lift] at hq
    have hR := hRad (chartSwap i)
    refine ⟨((hSide (chartSwap i)).2.1 p hp).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hq.1, Metric.ball_subset_ball hR.2.2.2.2.le hq.2⟩),
      Metric.ball_subset_ball hR.2.2.2.2.le hq.2, ((hSide (chartSwap i)).2.1 p hp).2.2.1 _ (Metric.ball_subset_closedBall hq.2)⟩
  have hRUOp_sub_r0 : ∀ j p, p ∈ Ω_s → (R p).UOp j ⊆ h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j) := fun j p hp q hq => by
    obtain ⟨Q, _, hQ1, _⟩ := hFib p hp; rw [← hQ1, Q.phase] at hq
    have hSec : q ∈ f1ConicSector := ((F.base.fibre p (F.param_subset (hΩsub hp))).2.2.2.2.1 (ref j)).1 hq.1
    rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hSec, hq.2.1⟩
  have hRUOp_sub : ∀ j p, p ∈ Ω_s → (R p).UOp j ⊆ U_inv_q j := fun j p hp =>
    (hRUOp_sub_r0 j p hp).trans (hSide j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRbarUOp_sub : ∀ i p, p ∈ Ω_s → (Rbar p).UOp i ⊆ U_rev_q (chartSwap i) := fun i p hp w hw => by
    obtain ⟨_, Q_bar, _, _, _, hQb1, _⟩ := hFib p hp
    have hw' : (conjVec w.1, conjVec w.2) ∈ (R_bar (h4ConjParamV1 p)).UOp i := hw; rw [← hQb1, Q_bar.phase] at hw'
    have hpbar : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [Set.mem_preimage, s33b2a_conjParam_invol] using hp
    have hSec : (conjVec w.1, conjVec w.2) ∈ f1ConicSector := ((F.base.fibre _ (F.param_subset (hΩb_sub hpbar))).2.2.2.2.1 (refBar i)).1 hw'.1
    have hW : w ∈ h2ConicTube (p9ToH2Pt (conjVec (u_c i))) (r_0_bar i) := by
      rw [← s33b2a_conj_h2ConicTube, s33b2a_h2ConicTube_eq_lift]; exact ⟨hSec, hw'.2.1⟩
    have hS := (hSide (chartSwap i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(hSwap i).2] at hS; exact hS hW
  have hPhi_maps : ∀ i p, p ∈ Ω_s → ∀ q ∈ (R p).UOp (chartSwap i),
      opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i) q ∈ (Rbar p).UOp i := fun i p hp q hq => by
    obtain ⟨Q, Q_bar, hQ1, _, _, hQb1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhEq, _⟩ := hFib p hp
    rw [hPhEq i q hq]; rw [← hQ1, Q.phase] at hq
    have hSec : q ∈ f1ConicSector := ((F.base.fibre p (F.param_subset (hΩsub hp))).2.2.2.2.1 (ref (chartSwap i))).1 hq.1
    have hc0 : c (chartSwap i) p (f1PhaseToContact q) ≠ 0 := (((hSide (chartSwap i)).2.1 p hp).2.2.2.2 _ hq.2.1).2.2.1
    have hpbar : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [Set.mem_preimage, s33b2a_conjParam_invol] using hp
    show (conjVec _, conjVec _) ∈ (R_bar (h4ConjParamV1 p)).UOp i; rw [← hQb1, Q_bar.phase]
    have htne : (c (chartSwap i) p (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hSec
    have hSec' : (conjVec (f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q).1,
        conjVec (f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q).2) ∈ f1ConicSector := by
      simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase, conjVec] using htne
    have hPt : f1PhaseToContact (conjVec (f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q).1,
        conjVec (f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q).2) = conjVec (Φ (chartSwap i) p (f1PhaseToContact q)) := by
      rw [s33b2a_phaseToContact_conj, f1ContactSymplect, s33b2a_phaseToContact_contactToPhase _ htne]
    have hu1 : conjVec (Φ (chartSwap i) p (f1PhaseToContact q)) ∈ Metric.ball (u_c i) (r_0_bar i) := by
      have h := hq.2.2; rwa [(hSwap i).2] at h
    have hu2 : conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec (Φ (chartSwap i) p (f1PhaseToContact q)))) ∈ Metric.ball (y_c (chartSwap i)) (r_0 (chartSwap i)) := by
      have h := (((hSide (chartSwap i)).2.1 p hp).2.2.2.2 _ hq.2.1).2.2.2.2.1; rw [(hSwap i).2] at h; rw [h]; exact hq.2.1
    exact ⟨((hSide_bar i).2 _ hpbar).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hSec', by rw [hPt]; exact hu1⟩), by rw [hPt]; exact ⟨hu1, hu2⟩⟩
  have hPhiInv_maps : ∀ i p, p ∈ Ω_s → ∀ w ∈ (Rbar p).UOp i,
      (let r := opCompPhaseMap (Rbar_bar (h4ConjParamV1 p)) (J_rev_bar (h4ConjParamV1 p)) (chartSwap i) i (conjVec w.1, conjVec w.2)
       (conjVec r.1, conjVec r.2)) ∈ (R p).UOp (chartSwap i) := fun i p hp w hw => by
    obtain ⟨Q, Q_bar, hQ1, _, _, hQb1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhInvEq, _⟩ := hFib p hp
    dsimp only; rw [hPhInvEq i w hw, ← hQ1, Q.phase]
    have hw' : (conjVec w.1, conjVec w.2) ∈ (R_bar (h4ConjParamV1 p)).UOp i := hw; rw [← hQb1, Q_bar.phase] at hw'
    have hpbar : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [Set.mem_preimage, s33b2a_conjParam_invol] using hp
    have hSecw : w ∈ f1ConicSector := by
      have h := ((F.base.fibre _ (F.param_subset (hΩb_sub hpbar))).2.2.2.2.1 (refBar i)).1 hw'.1
      simpa [f1ConicSector, conjVec] using h
    have hu_eq : conjVec (f1PhaseToContact w) = f1PhaseToContact (conjVec w.1, conjVec w.2) := (s33b2a_phaseToContact_conj w).symm
    have hy1 : conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec (f1PhaseToContact w))) ∈ Metric.ball (y_c (chartSwap i)) (r_0 (chartSwap i)) := by rw [hu_eq]; exact hw'.2.2
    have hc0 : c (chartSwap i) p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec (f1PhaseToContact w)))) ≠ 0 := (((hSide (chartSwap i)).2.1 p hp).2.2.2.2 _ hy1).2.2.1
    have htne : ((c (chartSwap i) p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec (f1PhaseToContact w)))))⁻¹)⁻¹ * w.2 0 ≠ 0 := by rw [inv_inv]; exact mul_ne_zero hc0 hSecw
    have hSec' : f1ContactSymplect (fun z => conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec z)))
        (fun z => (c (chartSwap i) p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec z))))⁻¹) w ∈ f1ConicSector := by
      simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using htne
    have hPt : f1PhaseToContact (f1ContactSymplect (fun z => conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec z)))
        (fun z => (c (chartSwap i) p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec z))))⁻¹) w) =
        conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec (f1PhaseToContact w))) := s33b2a_phaseToContact_contactToPhase _ htne
    have hy2 : conjVec (Φ (chartSwap i) p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec (f1PhaseToContact w))))) ∈
        Metric.ball (u_c (chartSwapBar (chartSwap i))) (r_0_bar (chartSwapBar (chartSwap i))) := by
      have hEq := (((hSide_bar i).2 _ hpbar).2.2.2 _ (hu_eq.symm ▸ hw'.2.1)).2.2.2.2.1
      rw [s33b2a_conjParam_invol] at hEq; rw [(hSwap i).2, hEq, hu_eq]; exact hw'.2.1
    exact ⟨((hSide (chartSwap i)).2.1 p hp).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hSec', by rw [hPt]; exact hy1⟩), by rw [hPt]; exact ⟨hy1, hy2⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨Q, Q_bar, hQ1, hQ2, hQ3, hQb1, _, _, _, _, _, hRphiOp, hRCOp, hG1, hG2, hRbar_ind, hJaff, hJrev, hJrev0, hB1, hB2, hJG, hDtgt, _, _, hDsq, _⟩ := hFib p hp
    exact ⟨hQ1 ▸ Q.independent, hRbar_ind, hQ1 ▸ Q.finite, hQb1 ▸ Q_bar.finite, hRphiOp, hRCOp,
      hQ2 ▸ Q.toBase, hQ3 ▸ Q.fromBase, hQ1 ▸ hQ2 ▸ Q.forward, hQ1 ▸ hQ3 ▸ Q.backward,
      hG1, hG2, hJaff, hJrev, hJrev0, hB1, hB2, hJG, hDtgt, hDsq⟩
  · intro p hp a q hq
    obtain ⟨Q, _, hQ1, _⟩ := hFib p hp
    obtain ⟨W, hW, _, hModW, _⟩ := (hQ1 ▸ Q.independent).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMod0 := hModW 0 (mem_of_mem_nhds hW)
    have hInR : AtlasInChart (R p).OY ((R p).Q 0 ((R p).modPatch a).1 ((R p).modPatch a).2 (q 0, q 1)) a := ((hMod0.2.1 a (q 0, q 1) 1).mp hq).2
    have hUOpR : f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ((R p).modPatch a).1 ((R p).modPatch a).2 (q 0, q 1)) a) 1 ∈ (R p).UOp a := hMod0.2.2.1 a ((q 0, q 1), 1) hq
    have hMP : (R p).modPatch a = (O p.1 p.2).modPatch (ref a) := ((hQ1 ▸ Q.finite).1 a).1
    have hFromR := s33b2a_ref_sky_from_R (F.base.fibre p (F.param_subset (hΩsub hp))) Q
      (ab1 := ((O p.1 p.2).modPatch (ref a)).1) (ab2 := ((O p.1 p.2).modPatch (ref a)).2)
      (z := (q 0, q 1)) (j := a) (by rw [hQ1, ← hMP]; exact hInR)
    rw [← hQ1, Q.phase a] at hUOpR
    have hUdom : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch (ref a)).1 ((O p.1 p.2).modPatch (ref a)).2 (q 0, q 1)) (ref a) ∈ U_dom p a := by
      have h1 := hUOpR.2; rw [s33b2a_phaseToContact_contactToPhase _ one_ne_zero, hQ1] at h1; rw [hFromR.2, hQ1, ← hMP]; exact h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c_rt, hci_rt, hRt⟩ := hSide a
    exact ⟨c_rt, hci_rt, (hRt p hp).1, (hRt p hp).2 q hFromR.1 hUdom.1⟩
  · intro i; refine ⟨(s33b2a_h2ConicTube_props _ _).1, (s33b2a_h2ConicTube_props _ _).2.1, (s33b2a_h2ConicTube_props _ _).2.2, fun p hp => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDtgt, _⟩ := hFib p hp
    rw [hDtgt i]; exact hUtgt_sub i p hp
  · intro j; obtain ⟨hRa, hRb, hRc, hRd, hRe⟩ := hRad j
    refine ⟨(s33b2a_h2ConicTube_props _ _).1, (s33b2a_h2ConicTube_props _ _).2.1, (s33b2a_h2ConicTube_props _ _).2.2,
      by dsimp only [U_sq, U_tgt]; rw [(hSwap j).1]; exact s33b2a_h2ConicTube_mono (by linarith), fun p hp => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhEq, _, hDsq, _⟩ := hFib p hp
    have hUsq_sub : U_sq j ⊆ (R p).UOp j := (s33b2a_h2ConicTube_mono (r₁ := r_sq j) (r₂ := r_tgt j) (by linarith)).trans (by simpa [U_tgt, (hSwap j).1] using hUtgt_sub (chartSwapBar j) p hp)
    refine ⟨by rw [hDsq j]; exact hUsq_sub, fun q hq => ?_⟩
    have hPh : opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j q = f1ContactSymplect (Φ j p) (c j p) q := by
      have h := hPhEq (chartSwapBar j) q (by rw [(hSwap j).1]; exact hUsq_sub hq); simpa [(hSwap j).1] using h
    rw [hPh]; dsimp only [U_sq] at hq; rw [s33b2a_h2ConicTube_eq_lift] at hq
    have hc0 : c j p (f1PhaseToContact q) ≠ 0 := (((hSide j).2.1 p hp).2.2.2.2 _ (Metric.ball_subset_ball (by linarith) hq.2)).2.2.1
    have htne : (c j p (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hq.1
    show (conjVec _, conjVec _) ∈ U_tgt_bar j; dsimp only [U_tgt_bar]; rw [s33b2a_h2ConicTube_eq_lift]
    exact ⟨by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase, conjVec] using htne, by
      rw [s33b2a_phaseToContact_conj, f1ContactSymplect, s33b2a_phaseToContact_contactToPhase _ htne]
      exact ((hSide j).2.1 p hp).2.2.2.1 _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq.2))⟩
  · intro p hp ab1 ab2 z t ht
    obtain ⟨j, _, _, _, hIn, _, hB1, hB2⟩ := hSkyCov p hp ab1 ab2 z
    obtain ⟨Q, _, hQ1, _, _, _, _, _, hROY, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhEq, _⟩ := hFib p hp
    obtain ⟨hRa, hRb, hRc, hRd, hRe⟩ := hRad j; obtain ⟨hRba, hRbb, hRbc⟩ := hRad_bar (chartSwapBar j)
    have hInR := s33b2a_ref_sky_to_R (F.base.fibre p (F.param_subset (hΩsub hp))) Q (by simpa [hQ1] using hROY) hIn
      ⟨Metric.ball_subset_ball (by linarith) hB1, Metric.ball_subset_ball (by linarith) hB2⟩
    refine ⟨j, hQ1 ▸ hInR.1, ?_, ?_, ?_⟩
    · dsimp only [U_sq]; rw [s33b2a_h2ConicTube_eq_lift]
      exact ⟨by simpa [f1ConicSector, f1ContactToPhase] using ht, by rw [s33b2a_phaseToContact_contactToPhase _ ht, ← hQ1, hInR.2]; exact hB1⟩
    · dsimp only [U_tgt]; rw [(hSwap j).1, s33b2a_h2ConicTube_eq_lift]
      exact ⟨by simpa [f1ConicSector, f1ContactToPhase] using ht, by rw [s33b2a_phaseToContact_contactToPhase _ ht, ← hQ1, hInR.2]; exact Metric.ball_subset_ball (by linarith) hB1⟩
    · let y := atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j)
      rw [show f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t = f1ContactToPhase y t by rw [← hQ1, hInR.2]]
      have hSub' : h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ⊆ (R p).UOp j := by simpa [U_tgt, (hSwap j).1] using hUtgt_sub (chartSwapBar j) p hp
      have hq_UOp : f1ContactToPhase y t ∈ (R p).UOp j := hSub' (by
        rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨by simpa [f1ConicSector, f1ContactToPhase] using ht, by rw [s33b2a_phaseToContact_contactToPhase _ ht]; exact Metric.ball_subset_ball (by linarith) hB1⟩)
      have hPh : opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j (f1ContactToPhase y t) = f1ContactSymplect (Φ j p) (c j p) (f1ContactToPhase y t) := by
        have h := hPhEq (chartSwapBar j) (f1ContactToPhase y t) (by rwa [(hSwap j).1]); simpa [(hSwap j).1] using h
      rw [hPh]
      have hc0 : c j p y ≠ 0 := (((hSide j).2.1 p hp).2.2.2.2 y (Metric.ball_subset_ball (by linarith) hB1)).2.2.1
      have htne : (c j p y)⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hc0) ht
      have hSym : f1ContactSymplect (Φ j p) (c j p) (f1ContactToPhase y t) = f1ContactToPhase (Φ j p y) ((c j p y)⁻¹ * t) := by
        dsimp only [f1ContactSymplect]; rw [s33b2a_phaseToContact_contactToPhase y ht]; simp [f1ContactToPhase]
      rw [hSym]; show (conjVec _, conjVec _) ∈ U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j
      have hSec' : (conjVec (f1ContactToPhase (Φ j p y) ((c j p y)⁻¹ * t)).1, conjVec (f1ContactToPhase (Φ j p y) ((c j p y)⁻¹ * t)).2) ∈ f1ConicSector := by
        simpa [f1ConicSector, f1ContactToPhase, conjVec] using htne
      have hPt : f1PhaseToContact (conjVec (f1ContactToPhase (Φ j p y) ((c j p y)⁻¹ * t)).1, conjVec (f1ContactToPhase (Φ j p y) ((c j p y)⁻¹ * t)).2) = conjVec (Φ j p y) := by
        rw [s33b2a_phaseToContact_conj, s33b2a_phaseToContact_contactToPhase _ htne]
      exact ⟨by dsimp only [U_sq_bar]; rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hSec', by rw [hPt]; exact hB2⟩,
        by dsimp only [U_tgt_bar]; rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨hSec', by rw [hPt]; exact Metric.ball_subset_ball hRbb.le hB2⟩⟩
  · intro i₁ i₂; let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
    obtain ⟨hUo, hUc, hUsec, hUsub, hPhi_ov, _⟩ := hUov_prop i₁ i₂
    obtain ⟨hR1a, hR1b, hR1c, hR1d, hR1e⟩ := hRad j₁; obtain ⟨hR2a, hR2b, hR2c, hR2d, hR2e⟩ := hRad j₂
    have hHit_of_ne : (U_ov i₁ i₂).Nonempty → S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂) := fun hNe => by
      by_contra hN
      have hE : U_ov i₁ i₂ = ∅ := by dsimp only [U_ov, s33b2a_UovDef]; rw [ite_eq_right_iff]; exact fun h => (hN h).elim
      exact (hE ▸ hNe).ne_empty rfl
    have hMap1 : ∀ p ∈ Ω_s, Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ j₁) (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar j₁)) := fun p hp q hq => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhEq, _⟩ := hFib p hp
      have hq_ov2 := hUsub hq; have hq_UOp := hUtgt_sub i₁ p hp (s33b2a_h2ConicTube_mono (by linarith) hq_ov2)
      rw [hPhEq i₁ q hq_UOp]; rw [s33b2a_h2ConicTube_eq_lift] at hq_ov2
      have hc0 : c j₁ p (f1PhaseToContact q) ≠ 0 := (((hSide j₁).2.1 p hp).2.2.2.2 _ (Metric.ball_subset_ball (by linarith) hq_ov2.2)).2.2.1
      have htne : (c j₁ p (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hq_ov2.1
      show (conjVec _, conjVec _) ∈ U_tgt_bar j₁; dsimp only [U_tgt_bar]; rw [s33b2a_h2ConicTube_eq_lift]
      exact ⟨by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase, conjVec] using htne, by
        rw [s33b2a_phaseToContact_conj, f1ContactSymplect, s33b2a_phaseToContact_contactToPhase _ htne]
        exact ((hSide j₁).2.1 p hp).2.2.2.1 _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq_ov2.2))⟩
    refine ⟨hUo, hUc, hUsec, hUsub.trans (s33b2a_h2ConicTube_mono (by linarith)), fun p hp => ?_, fun hNe => ?_⟩
    · obtain ⟨Q, _, hQ1, _, _, _, _, _, hROY, hROOp, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhEq, _, _, hDov⟩ := hFib p hp
      have hMapR : Set.MapsTo (f1ContactSymplect ((R p).phiY j₁ j₂) ((R p).cY j₁ j₂)) (U_ov i₁ i₂) (h2ConicTube (p9ToH2Pt (y_c j₂)) (r_ov j₂)) := fun q hq => by
        obtain ⟨b_R, _, hbRi, hbRj, hbRp, hbRtube, _, _, _, _⟩ := (hHitMiss i₁ i₂).1 (hHit_of_ne ⟨q, hq⟩)
        have hq_OOp : q ∈ (O p.1 p.2).OOp (ref j₁) (ref j₂) := by
          have h := ((F.base.opParent b_R).actual p (hbRp hp)).1 (hbRtube (s33b2a_h2ConicTube_mono (by linarith) (hUsub hq))); rwa [hbRi, hbRj] at h
        have hq_OY : f1PhaseToContact q ∈ (O p.1 p.2).OY (ref j₁) (ref j₂) :=
          ((F.base.fibre p (F.param_subset (hΩsub hp))).2.2.2.2.2.1 (ref j₁) (ref j₂)).1 hq_OOp
        have hq_R_OOp : q ∈ (R p).OOp j₁ j₂ := by
          rw [hROOp, hROY]
          have hy2 := hPhi_ov p hp q hq; have hq_ov2 := hUsub hq; rw [s33b2a_h2ConicTube_eq_lift] at hq_ov2
          exact ⟨hq_OOp, hq_OY,
            ⟨Metric.ball_subset_ball (by linarith) hq_ov2.2, ((hSide j₁).2.1 p hp).2.2.1 _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq_ov2.2))⟩,
            ⟨Metric.ball_subset_ball (by linarith) hy2, ((hSide j₂).2.1 p hp).2.2.1 _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball hR2d.le hy2))⟩⟩
        have hRind : IsIndependentOperatorObjectV2 (L p.1 p.2) (R p) := hQ1 ▸ Q.independent
        have hSec' : f1ContactSymplect ((R p).phiY j₁ j₂) ((R p).cY j₁ j₂) q ∈ f1ConicSector :=
          (hRind.2.2.2.2.1 j₂).1 ((hRind.1.2.1 j₂ j₁).2.2 ((hRind.2.2.2.2.2.1 j₁ j₂).2 hq_R_OOp))
        have htne : ((R p).cY j₁ j₂ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using hSec'
        rw [s33b2a_h2ConicTube_eq_lift]
        exact ⟨hSec', by rw [f1ContactSymplect, s33b2a_phaseToContact_contactToPhase _ htne, ← hQ1, Q.phi j₁ j₂]; exact hPhi_ov p hp q hq⟩
      refine ⟨fun q hq => ?_, fun q hq => s33b2a_h2ConicTube_mono hR2d.le (hMapR hq), hMap1 p hp, fun q hq => ?_⟩
      · obtain ⟨b_R, b_L, hbRi, hbRj, hbRp, hbRtube, hbLi, hbLj, hbLp, hbLtube⟩ := (hHitMiss i₁ i₂).1 (hHit_of_ne ⟨q, hq⟩)
        have hq_UOp := hUtgt_sub i₁ p hp (s33b2a_h2ConicTube_mono (by linarith) (hUsub hq))
        have hq_OOp : q ∈ (O p.1 p.2).OOp (ref j₁) (ref j₂) := by
          have h := ((F.base.opParent b_R).actual p (hbRp hp)).1 (hbRtube (s33b2a_h2ConicTube_mono (by linarith) (hUsub hq))); rwa [hbRi, hbRj] at h
        have hq_OY : f1PhaseToContact q ∈ (O p.1 p.2).OY (ref j₁) (ref j₂) :=
          ((F.base.fibre p (F.param_subset (hΩsub hp))).2.2.2.2.2.1 (ref j₁) (ref j₂)).1 hq_OOp
        have hy2 := hPhi_ov p hp q hq
        have hy2_dom : (O p.1 p.2).phiY (ref j₁) (ref j₂) (f1PhaseToContact q) ∈ U_dom p j₂ :=
          ⟨Metric.ball_subset_ball (by linarith) hy2, ((hSide j₂).2.1 p hp).2.2.1 _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball hR2d.le hy2))⟩
        have hBar_OOp : opCompPhaseMap (Rbar p) (J_rev p) i₁ j₁ q ∈ f1ConjPhaseSet ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).OOp (refBar i₁) (refBar i₂)) := by
          have h1 := hMap1 p hp hq; dsimp only [f1ConjPhaseSet, U_tgt_bar] at h1 ⊢; rw [(hSwap i₁).2] at h1
          have h3 := ((F.base.opParent b_L).actual (h4ConjParamV1 p) (hbLp (by simpa [Set.mem_preimage, s33b2a_conjParam_invol] using hp))).1 (hbLtube (s33b2a_h2ConicTube_mono (hRad_bar i₁).2.2.le h1))
          rwa [hbLi, hbLj] at h3
        exact hDov i₁ i₂ q hq_UOp hq_OOp hq_OY hy2_dom hBar_OOp
      · have hq' := hMapR hq; have hq'_UOp := hUtgt_sub i₂ p hp (s33b2a_h2ConicTube_mono hR2d.le hq')
        dsimp only; rw [hPhEq i₂ _ hq'_UOp]; rw [s33b2a_h2ConicTube_eq_lift] at hq'
        have hc0 : c j₂ p (f1PhaseToContact _) ≠ 0 := (((hSide j₂).2.1 p hp).2.2.2.2 _ (Metric.ball_subset_ball (by linarith) hq'.2)).2.2.1
        have htne : (c j₂ p (f1PhaseToContact _))⁻¹ * (f1ContactSymplect ((R p).phiY j₁ j₂) ((R p).cY j₁ j₂) q).2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hq'.1
        show (conjVec _, conjVec _) ∈ U_tgt_bar j₂; dsimp only [U_tgt_bar]; rw [s33b2a_h2ConicTube_eq_lift]
        exact ⟨by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase, conjVec] using htne, by
          rw [s33b2a_phaseToContact_conj, f1ContactSymplect, s33b2a_phaseToContact_contactToPhase _ htne]
          exact ((hSide j₂).2.1 p hp).2.2.2.1 _ (Metric.ball_subset_closedBall hq'.2)⟩
    · obtain ⟨b_R, b_L, hbRi, hbRj, hbRp, hbRtube, hbLi, hbLj, hbLp, hbLtube⟩ := (hHitMiss i₁ i₂).1 (hHit_of_ne hNe)
      refine ⟨b_R, b_L, hbRi, hbRj, hbRp, hUsub.trans ((s33b2a_h2ConicTube_mono (by linarith)).trans hbRtube),
        hbLi, hbLj, hbLp, fun p hp q hq => ?_⟩
      have h1 := hMap1 p hp hq; dsimp only [f1ConjPhaseSet, U_tgt_bar] at h1 ⊢
      rw [(hSwap i₁).2] at h1; exact hbLtube (s33b2a_h2ConicTube_mono (hRad_bar i₁).2.2.le h1)
  · intro p hp ab1 ab2 z t ht i₁ i₂ hIn1 hIn2 q hq1 hq2
    let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
    obtain ⟨Q, _, hQ1, _⟩ := hFib p hp
    have hOp := F.base.fibre p (F.param_subset (hΩsub hp)); have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    obtain ⟨hInO1, hEq1⟩ := s33b2a_ref_sky_from_R hOp Q (hQ1.symm ▸ hIn1)
    obtain ⟨hInO2, hEq2⟩ := s33b2a_ref_sky_from_R hOp Q (hQ1.symm ▸ hIn2)
    have hSame12 := s33b2a_atlasSame_trans hAO (s33b2a_atlasSame_symm hAO (s33b2a_atlasSame_coord (φ := (O p.1 p.2).phiY) hInO1)) (s33b2a_atlasSame_coord (φ := (O p.1 p.2).phiY) hInO2)
    have hy1_sq : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁) ∈ Metric.ball (y_c j₁) (r_sq j₁) := by
      dsimp only [U_sq] at hq1; rw [s33b2a_h2ConicTube_eq_lift] at hq1; have h := hq1.2; rwa [s33b2a_phaseToContact_contactToPhase _ ht, ← hQ1, ← hEq1] at h
    have hy2_sq : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) ∈ Metric.ball (y_c j₂) (r_sq j₂) := by
      dsimp only [U_sq] at hq2; rw [s33b2a_h2ConicTube_eq_lift] at hq2
      have htne : ((R p).cY j₁ j₂ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := by simpa [f1ConicSector, f1ContactSymplect, f1ContactToPhase] using hq2.1
      have hPt : f1PhaseToContact (f1ContactSymplect ((R p).phiY j₁ j₂) ((R p).cY j₁ j₂) q) = atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) := by
        rw [f1ContactSymplect, s33b2a_phaseToContact_contactToPhase _ htne, ← hQ1, Q.phi j₁ j₂]
        dsimp only [q]; rw [s33b2a_phaseToContact_contactToPhase _ ht, ← hQ1, ← hEq1]; exact hSame12.2
      have h := hq2.2; rwa [hPt] at h
    have hHit : S33b2aHit (O p_c.1 p_c.2) (ref j₁) (ref j₂) (y_c j₁) (y_c j₂) (r_sq j₁) (r_sq j₂) := by
      by_contra hN; exact (hHitMiss i₁ i₂).2 hN p hp ab1 ab2 z hInO1 hInO2 (Metric.ball_subset_closedBall hy1_sq) (Metric.ball_subset_closedBall hy2_sq)
    have hS12 : (O p.1 p.2).phiY (ref j₁) (ref j₂) (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁)) = atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) := hSame12.2
    simpa [U_ov, q, ← hQ1, ← hEq1] using (hUov_prop i₁ i₂).2.2.2.2.2 p hp _ hy1_sq (hS12.symm ▸ hy2_sq) hHit t ht
  · intro i; let j := chartSwap i
    obtain ⟨_, _, hUs_o, hUs_c, _, _, _, _, _, _, hUr_sub, _, _, hUi_sub, hT_inv, _, hQ_pt, hQ_an, hQinv_an, _⟩ := hSide j
    have hSw : chartSwapBar j = i := (hSwap i).2; dsimp only at hQ_pt hQ_an hQinv_an; rw [hSw] at hQ_pt hQinv_an
    refine ⟨fun p hp => ?_, fun c_idx => ?_, fun Ω'' V_src V_tgt m P hΩ''o hΩ''sub hVso hVsc hVs_sub hVto hVtc hVt_sub hMap hP => ?_,
      fun Ω'' V_tgt V_rev m P hΩ''o hΩ''sub hVto hVtc hVt_sub hVro hVrc hVr_sub hMap hP => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDtgt, hPhEq, hPhInvEq, _⟩ := hFib p hp
      obtain ⟨_, _, _, hInv1, hInv2, hSL1, hSL2, hRI1, hRI2⟩ := hQ_pt p hp
      have hSub_tgt : opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ U_tgt_q j := by rw [hDtgt i]; exact (hRUOp_sub j p hp).trans hUi_sub
      have hSub_inv : opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ U_inv_q j := by rw [hDtgt i]; exact hRUOp_sub j p hp
      have hSub_rev : (Rbar p).UOp i ⊆ U_rev_q j := hRbarUOp_sub i p hp
      have hSub_src : (Rbar p).UOp i ⊆ U_src_q j := hSub_rev.trans hUr_sub
      refine ⟨s33b2a_sheafLocalOpMap_restrict hSL1 hSub_src hSub_tgt (fun q hq => hPhEq i q (hDtgt i ▸ hq)),
        s33b2a_sheafLocalOpMap_restrict hSL2 hSub_tgt hSub_rev (fun w hw => hPhInvEq i w hw),
        fun q hq => hPhi_maps i p hp q (hDtgt i ▸ hq), fun w hw => by rw [hDtgt i]; exact hPhiInv_maps i p hp w hw,
        fun q hq => by have h1 := hPhi_maps i p hp q (hDtgt i ▸ hq); dsimp only; rw [hPhInvEq i _ h1, hPhEq i q (hDtgt i ▸ hq)]; exact hInv1 q (hSub_tgt hq),
        fun w hw => by have h1 := hPhiInv_maps i p hp w hw; dsimp only; rw [hPhEq i _ h1, hPhInvEq i w hw]; exact hInv2 w (hSub_rev hw),
        fun V_src V_tgt V_rev h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 m P hP =>
          hRI1 V_src V_tgt V_rev h1 h2 (h3.trans hSub_src) h4 h5 (h6.trans hSub_tgt) h7 h8 (h9.trans hSub_rev) h10
            (fun q hq => by rw [← hPhEq i q (hDtgt i ▸ h6 hq)]; exact h11 hq)
            (fun w hw => by rw [← hPhInvEq i w (h9 hw)]; exact h12 hw) m P hP,
        fun V_tgt V_rev V_inv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 m P hP =>
          hRI2 V_tgt V_rev V_inv h1 h2 (h3.trans hSub_tgt) h4 h5 (h6.trans hSub_rev) h7 h8 (h9.trans hSub_inv) h10
            (fun w hw => by rw [← hPhInvEq i w (h6 hw)]; exact h11 hw)
            (fun q hq => by rw [← hPhEq i q (hDtgt i ▸ h3 (h10 hq))]; exact h12 hq) m P hP⟩
    · have hUt_sub : U_tgt i ⊆ U_tgt_q j := (s33b2a_h2ConicTube_mono (hRad j).2.2.2.2.le).trans (hT_inv.trans hUi_sub)
      exact ⟨hQ_an Ω_s (U_src_q j) (U_tgt i) 0 (fun _ => f1ZCoordY c_idx) hΩo subset_rfl hUs_o hUs_c subset_rfl
          (s33b2a_h2ConicTube_props _ _).1 (s33b2a_h2ConicTube_props _ _).2.1 hUt_sub
          (fun p hp q hq => (hQ_pt p hp).1 (hUt_sub hq)) (s33b2a_f4Family_constCoordY Ω_s (U_src_q j) hΩo hUs_o hUs_c c_idx),
        hQ_an Ω_s (U_src_q j) (U_tgt i) 1 (fun _ => f1ZCoordP c_idx) hΩo subset_rfl hUs_o hUs_c subset_rfl
          (s33b2a_h2ConicTube_props _ _).1 (s33b2a_h2ConicTube_props _ _).2.1 hUt_sub
          (fun p hp q hq => (hQ_pt p hp).1 (hUt_sub hq)) (s33b2a_f4Family_constCoordP Ω_s (U_src_q j) hΩo hUs_o hUs_c c_idx)⟩
    · by_cases hNe : Ω''.Nonempty
      · obtain ⟨p₁, hp₁⟩ := hNe
        exact hQ_an Ω'' V_src V_tgt m P hΩ''o hΩ''sub hVso hVsc ((hVs_sub p₁ hp₁).trans ((hRbarUOp_sub i p₁ (hΩ''sub hp₁)).trans hUr_sub))
          hVto hVtc (hVt_sub.trans ((s33b2a_h2ConicTube_mono (hRad j).2.2.2.2.le).trans (hT_inv.trans hUi_sub)))
          (fun p hp q hq => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhEq, _⟩ := hFib p (hΩ''sub hp)
            rw [← hPhEq i q (hUtgt_sub i p (hΩ''sub hp) (hVt_sub hq))]; exact hMap p hp hq) hP
      · rw [Set.not_nonempty_iff_eq_empty.mp hNe]; exact s33b2a_f4Family_empty m V_tgt hVto hVtc _
    · by_cases hNe : Ω''.Nonempty
      · obtain ⟨p₁, hp₁⟩ := hNe
        exact hQinv_an Ω'' V_tgt V_rev m P hΩ''o hΩ''sub hVto hVtc (hVt_sub.trans ((s33b2a_h2ConicTube_mono (hRad j).2.2.2.2.le).trans (hT_inv.trans hUi_sub)))
          hVro hVrc ((hVr_sub p₁ hp₁).trans (hRbarUOp_sub i p₁ (hΩ''sub hp₁)))
          (fun p hp w hw => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPhInvEq, _⟩ := hFib p (hΩ''sub hp)
            rw [← hPhInvEq i w (hVr_sub p hp hw)]; exact hMap p hp hw) hP
      · rw [Set.not_nonempty_iff_eq_empty.mp hNe]; exact s33b2a_f4Family_empty m V_rev hVro hVrc _
  · -- (3a) S3.3 linking identities on `Ω_s`
    intro p hp; let pbar := h4ConjParamV1 p
    have hpbar : pbar ∈ h4ConjParamV1 ⁻¹' Ω_s := by simpa [pbar, Set.mem_preimage, s33b2a_conjParam_invol] using hp
    obtain ⟨Q, Q_bar, hQ1, hQ2, _, hQb1, _, hQb3, hROY, hROOp, _, _, _, _, _, hRbar_ind, _, hJrev, _, _, _, _, hDtgt, hPhEq, _⟩ := hFib p hp
    have hOp := F.base.fibre p (F.param_subset (hΩsub hp)); have hAO := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hOpbar := F.base.fibre pbar (F.param_subset (hΩb_sub hpbar)); have hAObar := hOpbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hAR : IsHoloAtlas 5 (R p).UY (R p).OY (R p).phiY := (hQ1 ▸ Q.independent).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hARbar : IsHoloAtlas 5 (Rbar p).UY (Rbar p).OY (Rbar p).phiY := hRbar_ind.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hJaffb_eq : h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
        (h4CompAffHom (opToCalibratedAffine (O pbar.1 pbar.2)) Q_bar.fromHom (J_opp pbar))
        (conjCalibratedAffineHom Q.toHom) = J_aff_bar pbar := by
      dsimp only [J_aff_bar, pbar]; rw [s33b2a_conjParam_invol, hQb3, hQ2]
    have hVtgt_eq : ∀ j : Fin n, (J_rev p).Vtgt j = (R p).UY j := fun j => Set.Subset.antisymm
      (fun y hy => by
        have h1 : conjVec y ∈ (J_aff_bar pbar).Vtgt j := hy
        rw [← hJaffb_eq] at h1
        have h2 : y ∈ Q.toHom.Vtgt j := by simpa [h4CompAffHom, conjCalibratedAffineHom, conjAtlasSets, s33b2a_conjVec_invol] using h1.1
        rw [← hQ1, Q.chart]; rwa [Q.toTgt] at h2)
      (fun y hy => by
        have hy_dom : y ∈ U_dom p j := by rwa [← hQ1, Q.chart] at hy
        have hq_UOp : f1ContactToPhase y 1 ∈ (R p).UOp j := by
          rw [← hQ1, Q.phase]
          refine ⟨((hSide j).2.1 p hp).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨by simp [f1ConicSector, f1ContactToPhase], by rw [s33b2a_phaseToContact_contactToPhase y one_ne_zero]; exact hy_dom.1⟩), ?_⟩
          rw [s33b2a_phaseToContact_contactToPhase y one_ne_zero]; exact hy_dom
        have hq_D : f1ContactToPhase y 1 ∈ opCompDtgt (Rbar p) (R p) (J_rev p) (chartSwapBar j) j := by
          have h := hDtgt (chartSwapBar j); rw [(hSwap j).1] at h; exact h.symm ▸ hq_UOp
        simpa [s33b2a_phaseToContact_contactToPhase y one_ne_zero] using hq_D.2.1)
    have hVsrc_eq : ∀ i : Fin n, (J_rev p).Vsrc i = (Rbar p).UY i := fun i => Set.Subset.antisymm
      (fun u_bar hu_bar => by
        have h1 : conjVec u_bar ∈ (J_aff_bar pbar).Vsrc i := hu_bar
        rw [← hJaffb_eq] at h1
        have h2 : conjVec u_bar ∈ U_dom_bar pbar i := by rw [← Q_bar.fromSrc]; exact h1.1.1
        show conjVec u_bar ∈ (R_bar pbar).UY i; rw [← hQb1, Q_bar.chart]; exact h2)
      (fun u_bar hu_bar => by
        have hu : conjVec u_bar ∈ U_dom_bar pbar i := by
          have h : conjVec u_bar ∈ (R_bar pbar).UY i := hu_bar; rwa [← hQb1, Q_bar.chart] at h
        show conjVec u_bar ∈ (J_aff_bar pbar).Vsrc i; rw [← hJaffb_eq]
        let u := conjVec u_bar
        have hL := ((hSide_bar i).2 pbar hpbar).2.2.2 u hu.1
        dsimp only at hL; rw [s33b2a_conjParam_invol] at hL
        obtain ⟨p₀_m, hSame0, hp0V, hSameImg⟩ := hL.1
        have hEx12 : ∃ j₁ : ι, AtlasInChart (O pbar.1 pbar.2).OY (Q_bar.fromHom.f (i, u)) j₁ ∧
            atlasCoord (O pbar.1 pbar.2).phiY (Q_bar.fromHom.f (i, u)) j₁ ∈ (J_opp pbar).Vsrc j₁ :=
          ⟨p₀_m.1, by rw [Q_bar.fromMap]; exact hSame0.1, by
            rw [Q_bar.fromMap]
            change (O pbar.1 pbar.2).phiY (refBar i) p₀_m.1 u ∈ (J_opp pbar).Vsrc p₀_m.1
            rw [show (O pbar.1 pbar.2).phiY (refBar i) p₀_m.1 u = p₀_m.2 from hSame0.2]; exact hp0V⟩
        refine ⟨⟨by rw [Q_bar.fromSrc]; exact hu, hEx12⟩, ref (chartSwap i), ?_⟩
        have hF12 : (h4CompAffHom (opToCalibratedAffine (O pbar.1 pbar.2)) Q_bar.fromHom (J_opp pbar)).f (i, u) =
            (J_opp pbar).f (hEx12.choose, atlasCoord (O pbar.1 pbar.2).phiY (Q_bar.fromHom.f (i, u)) hEx12.choose) := by
          dsimp only [h4CompAffHom]
          cases Classical.propDecidable (∃ j₁, AtlasInChart (opToCalibratedAffine (O pbar.1 pbar.2)).O (Q_bar.fromHom.f (i, u)) j₁ ∧
              atlasCoord (opToCalibratedAffine (O pbar.1 pbar.2)).phi (Q_bar.fromHom.f (i, u)) j₁ ∈ (J_opp pbar).Vsrc j₁) with
          | isTrue _ => rfl
          | isFalse h => exact absurd hEx12 h
        have hSameCh : AtlasSame (O pbar.1 pbar.2).OY (O pbar.1 pbar.2).phiY (hEx12.choose, atlasCoord (O pbar.1 pbar.2).phiY (Q_bar.fromHom.f (i, u)) hEx12.choose) p₀_m :=
          s33b2a_atlasSame_trans hAObar (s33b2a_atlasSame_symm hAObar ((congrArg (fun x => AtlasSame (O pbar.1 pbar.2).OY (O pbar.1 pbar.2).phiY x (hEx12.choose, atlasCoord (O pbar.1 pbar.2).phiY (Q_bar.fromHom.f (i, u)) hEx12.choose)) (congrFun Q_bar.fromMap (i, u))).mp (s33b2a_atlasSame_coord hEx12.choose_spec.1))) hSame0
        have hJopp_map := (hPaired p hp).2.1.2.2.2.2.2.1.1
        dsimp only at hJopp_map; rw [s33b2a_conjParam_invol] at hJopp_map
        have hSameF : AtlasSame (conjOpTuple (O p.1 p.2)).OY (conjOpTuple (O p.1 p.2)).phiY
            ((J_opp pbar).f (hEx12.choose, atlasCoord (O pbar.1 pbar.2).phiY (Q_bar.fromHom.f (i, u)) hEx12.choose))
            (ref (chartSwap i), Φ_bar i pbar u) :=
          s33b2a_conj_atlasSame_trans hAO (hJopp_map _ _ hEx12.choose_spec.2 hp0V hSameCh) hSameImg
        rw [hF12]; refine ⟨hSameF.1, ?_⟩
        change conjVec (atlasCoord (conjOpTuple (O p.1 p.2)).phiY _ (ref (chartSwap i))) ∈ Q.toHom.Vsrc (ref (chartSwap i))
        rw [show atlasCoord (conjOpTuple (O p.1 p.2)).phiY _ (ref (chartSwap i)) = Φ_bar i pbar u from hSameF.2, Q.toSrc]
        have hy'_dom : conjVec (Φ_bar i pbar u) ∈ U_dom p (chartSwap i) :=
          ⟨hu.2, by rw [(hSwap i).2, hL.2.2.2.2.1]; exact hu.1⟩
        have hy'_UY : conjVec (Φ_bar i pbar u) ∈ (O p.1 p.2).UY (ref (chartSwap i)) := ((hSide (chartSwap i)).2.1 p hp).1 hy'_dom.1
        exact ⟨hy'_UY, chartSwap i,
          by change conjVec (Φ_bar i pbar u) ∈ (opToCalibratedAffine (O p.1 p.2)).O _ _; rw [(hAO.2.2.1 _).1]; exact hy'_UY,
          by change (opToCalibratedAffine (O p.1 p.2)).phi _ _ _ ∈ _; rw [(hAO.2.2.1 _).2 _ hy'_UY]; exact hy'_dom⟩)
    refine ⟨fun a b => ⟨by rw [hROY a b, ← hQ1, Q.chart], by rw [← hQ1, Q.phi a b]⟩,
      fun j => ⟨fun y hy => by rw [← hQ1, Q.chart]; exact ⟨Metric.ball_subset_ball (hRad j).2.2.2.2.le hy, ((hSide j).2.1 p hp).2.2.1 y (Metric.ball_subset_closedBall hy)⟩,
        fun y hy => by rw [← hQ1, Q.chart] at hy; exact hy.1,
        by simpa [U_tgt, (hSwap j).1] using hUtgt_sub (chartSwapBar j) p hp, hRUOp_sub_r0 j p hp⟩,
      fun i => ⟨rfl, rfl, hVsrc_eq i, hPhEq i⟩, hVtgt_eq, fun i j q hq => ?_⟩
    -- Prove `opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ (R p).OOp j (chartSwap i)`
    let y := f1PhaseToContact q
    have hq_UOp : q ∈ (R p).UOp j := hq.1
    have hy_dom : y ∈ U_dom p j := by
      have h := hq_UOp; rw [← hQ1, Q.phase] at h; exact h.2
    have hIn_i : AtlasInChart (Rbar p).OY ((J_rev p).fInv (j, y)) i := hq.2.2.1
    let u_bar := atlasCoord (Rbar p).phiY ((J_rev p).fInv (j, y)) i
    have hu_bar_UY : u_bar ∈ (Rbar p).UY i := (hARbar.2.1 i _).2 (hARbar.2.2.2.2.1 _ i hIn_i)
    have hu_dom : conjVec u_bar ∈ U_dom_bar pbar i := by
      have h : conjVec u_bar ∈ (R_bar pbar).UY i := hu_bar_UY; rwa [← hQb1, Q_bar.chart] at h
    have hL_bar := ((hSide_bar i).2 pbar hpbar).2.2.2 (conjVec u_bar) hu_dom.1
    dsimp only at hL_bar; rw [s33b2a_conjParam_invol] at hL_bar
    let y' := conjVec (Φ_bar i pbar (conjVec u_bar))
    have hy'_dom : y' ∈ U_dom p (chartSwap i) := ⟨hu_dom.2, by rw [(hSwap i).2, hL_bar.2.2.2.2.1]; exact hu_dom.1⟩
    have hq'_UOp : f1ContactToPhase y' 1 ∈ (R p).UOp (chartSwap i) := by
      rw [← hQ1, Q.phase]
      exact ⟨((hSide (chartSwap i)).2.1 p hp).2.1 (by rw [s33b2a_h2ConicTube_eq_lift]; exact ⟨by simp [f1ConicSector, f1ContactToPhase], by rw [s33b2a_phaseToContact_contactToPhase y' one_ne_zero]; exact hy'_dom.1⟩),
        by rw [s33b2a_phaseToContact_contactToPhase y' one_ne_zero]; exact hy'_dom⟩
    have hq'_D : f1ContactToPhase y' 1 ∈ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) := (hDtgt i).symm ▸ hq'_UOp
    have hPh_q' := hPhEq i (f1ContactToPhase y' 1) hq'_UOp
    have hPt_q' : atlasCoord (Rbar p).phiY ((J_rev p).fInv (chartSwap i, y')) i = u_bar := by
      have hSecL : opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i) (f1ContactToPhase y' 1) ∈ f1ConicSector :=
        (hRbar_ind.2.2.2.2.1 i).1 hq'_D.2.2.2
      have hL_eq : f1PhaseToContact (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i) (f1ContactToPhase y' 1)) =
          atlasCoord (Rbar p).phiY ((J_rev p).fInv (chartSwap i, y')) i := by
        dsimp only [opCompPhaseMap] at hSecL ⊢
        have htne : (J_rev p).unit i (chartSwap i) (atlasCoord (Rbar p).phiY ((J_rev p).fInv (chartSwap i, f1PhaseToContact (f1ContactToPhase y' 1))) i) * (f1ContactToPhase y' 1).2 0 ≠ 0 := by
          simpa [f1ConicSector, f1ContactToPhase] using hSecL
        rw [s33b2a_phaseToContact_contactToPhase _ htne, s33b2a_phaseToContact_contactToPhase y' one_ne_zero]
      have hSecR : f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) (f1ContactToPhase y' 1) ∈ f1ConicSector := hPh_q' ▸ hSecL
      have hR_eq : f1PhaseToContact (f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) (f1ContactToPhase y' 1)) = u_bar := by
        dsimp only [f1ContactSymplect] at hSecR ⊢
        have htne : (c (chartSwap i) p (f1PhaseToContact (f1ContactToPhase y' 1)))⁻¹ * (f1ContactToPhase y' 1).2 0 ≠ 0 := by
          simpa [f1ConicSector, f1ContactToPhase] using hSecR
        rw [s33b2a_phaseToContact_contactToPhase _ htne, s33b2a_phaseToContact_contactToPhase y' one_ne_zero]
        have h := congrArg conjVec hL_bar.2.2.2.2.1; simpa [y', s33b2a_conjVec_invol] using h
      rw [← hL_eq, hPh_q', hR_eq]
    have hMT1 : AtlasMapsTo (Rbar p).OY (Rbar p).phiY (R p).OY (R p).phiY (J_rev p).Vsrc (J_rev p).f (i, u_bar) (j, y) :=
      hJrev.2.2.2.2.2.2.2.2.1 (i, u_bar) (j, y) ⟨(j, y), s33b2a_atlasSame_refl hAR (by rw [← hQ1, Q.chart]; exact hy_dom), hq.2.1, ⟨hIn_i, rfl⟩⟩
    have hMT2 : AtlasMapsTo (Rbar p).OY (Rbar p).phiY (R p).OY (R p).phiY (J_rev p).Vsrc (J_rev p).f (i, u_bar) (chartSwap i, y') :=
      hJrev.2.2.2.2.2.2.2.2.1 (i, u_bar) (chartSwap i, y')
        ⟨(chartSwap i, y'), s33b2a_atlasSame_refl hAR (by rw [← hQ1, Q.chart]; exact hy'_dom),
         by rw [hVtgt_eq, ← hQ1, Q.chart]; exact hy'_dom,
         ⟨(by simpa [s33b2a_phaseToContact_contactToPhase y' one_ne_zero] using hq'_D.2.2.1 : AtlasInChart (Rbar p).OY ((J_rev p).fInv (chartSwap i, y')) i), hPt_q'⟩⟩
    obtain ⟨p₁, hS1, hp1V, hImg1⟩ := hMT1; obtain ⟨p₂, hS2, hp2V, hImg2⟩ := hMT2
    have hSame12 := hJrev.2.2.2.2.2.1.1 p₁ p₂ hp1V hp2V (s33b2a_atlasSame_trans hARbar (s33b2a_atlasSame_symm hARbar hS1) hS2)
    have hSame_y : AtlasSame (R p).OY (R p).phiY (j, y) (chartSwap i, y') :=
      s33b2a_atlasSame_trans hAR (s33b2a_atlasSame_symm hAR hImg1) (s33b2a_atlasSame_trans hAR hSame12 hImg2)
    have hy_OY : y ∈ (O p.1 p.2).OY (ref j) (ref (chartSwap i)) := by
      have h := hSame_y.1; rw [hROY] at h; exact h.1
    have hy_phi : (O p.1 p.2).phiY (ref j) (ref (chartSwap i)) y = y' := by
      have h := hSame_y.2; rwa [← hQ1, Q.phi] at h
    have hTube_OOp := hOOp_r0 p hp j (chartSwap i) ⟨y, hy_dom.1, hy_OY, hy_phi.symm ▸ hy'_dom.1⟩
    rw [hROOp]; exact ⟨hTube_OOp (hRUOp_sub_r0 j p hp hq_UOp), hSame_y.1⟩

/-! ### Section 4: Main Solution Theorem for S3.3b2b2a -/

/-- Final solution theorem for S3 Helper S3.3b2b2a. -/
theorem S_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1_v1
    (hS2b2 : T_h_4c2d_lorentz_family_paired_restriction_bridge_v1) :
    T_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀
    Ω_c n ref refBar chartSwap chartSwapBar y_c u_c
    r_0 r_0_bar r_tgt r_tgt_bar r_ov r_ov_bar r_ov2 r_ov2_bar r_sq r_sq_bar
    Φ Φ_bar c c_bar U_src_q U_tgt_q U_rev_q U_inv_q U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar
    kQ kInv kQ_bar kInv_bar
  dsimp only
  intro hΩsub hΩbar_sub hp₀ hLam_conj hPaired hPairedBar
    hΩco hp₀_c hΩc_sub hn _ hSC_cell hSwap hRad hRadBar hSide hSideBar hSkyCov hSkyCovBar hHM hHMBar hOOp_r0 hOOp_r0_bar
  let p₀bar := h4ConjParamV1 p₀
  have hp₀bar_c : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_c := by simpa [p₀bar, Set.mem_preimage, s33b2a_conjParam_invol] using hp₀_c
  obtain ⟨Ω_ov1, hΩov1_o, hp₀_ov1, hΩov1_sub, hUov1⟩ :=
    s33b2a_build_Uov_shrink F Ω_c p₀ hΩco hp₀_c (hΩc_sub.trans hΩsub) ref chartSwap y_c r_0 r_tgt r_ov r_ov2 r_sq hRad
      (fun i₁ i₂ hH => by obtain ⟨b_R, _, h1, h2, h3, h4, h5, _⟩ := (hHM i₁ i₂).1 hH; exact ⟨b_R, h1, h2, h3, h4, h5⟩)
  obtain ⟨Ω_ov2, hΩov2_o, hp₀bar_ov2, hΩov2_sub, hUov2⟩ :=
    s33b2a_build_Uov_shrink F (h4ConjParamV1 ⁻¹' Ω_c) p₀bar (hΩco.preimage s33b2a_conjParam_cont) hp₀bar_c
      ((Set.preimage_mono hΩc_sub).trans hΩbar_sub) refBar chartSwapBar u_c r_0_bar r_tgt_bar r_ov_bar r_ov2_bar r_sq_bar hRadBar
      (fun i₁ i₂ hH => by obtain ⟨b_R, _, h1, h2, h3, h4, h5, _⟩ := (hHMBar i₁ i₂).1 hH; exact ⟨b_R, h1, h2, h3, h4, h5⟩)
  obtain ⟨Ω', hΩ'o, hp₀', hΩ'sub_inter, hΩ'sc⟩ := s33b2a_sym_open p₀ (Ω_ov1 ∩ h4ConjParamV1 ⁻¹' Ω_ov2)
    (hΩov1_o.inter (hΩov2_o.preimage s33b2a_conjParam_cont)) ⟨hp₀_ov1, hp₀bar_ov2⟩
  have hΩ'sub_c : Ω' ⊆ Ω_c := fun _ hp => hΩov1_sub (hΩ'sub_inter hp).1
  have hΩ'bar_sub_c : h4ConjParamV1 ⁻¹' Ω' ⊆ h4ConjParamV1 ⁻¹' Ω_c := Set.preimage_mono hΩ'sub_c
  have hΩ'bar_sub_ov2 : h4ConjParamV1 ⁻¹' Ω' ⊆ Ω_ov2 := fun _ hp => by simpa [Set.mem_preimage, s33b2a_conjParam_invol] using (hΩ'sub_inter hp).2
  have hΩ'bar_conj : h4ConjParamV1 ⁻¹' (h4ConjParamV1 ⁻¹' Ω') = Ω' := by ext p; simp [Set.mem_preimage, s33b2a_conjParam_invol]
  let U_dom : H1PassiveParameterV1 k → Fin n → Set P9Pt := fun p j => {y ∈ Metric.ball (y_c j) (r_0 j) | conjVec (Φ j p y) ∈ Metric.ball (u_c (chartSwapBar j)) (r_0_bar (chartSwapBar j))}
  let U_dom_bar : H1PassiveParameterV1 k → Fin n → Set P9Pt := fun pbar i => {u ∈ Metric.ball (u_c i) (r_0_bar i) | conjVec (Φ_bar i pbar u) ∈ Metric.ball (y_c (chartSwap i)) (r_0 (chartSwap i))}
  let R := fun p : H1PassiveParameterV1 k => (s33b2a_chooseRefinement hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p)).1
  let h_to := fun p : H1PassiveParameterV1 k => (s33b2a_chooseRefinement hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p)).2.1
  let h_from := fun p : H1PassiveParameterV1 k => (s33b2a_chooseRefinement hS2b2 hn (L p.1 p.2) (O p.1 p.2) ref (U_dom p)).2.2
  let R_bar := fun pbar : H1PassiveParameterV1 k => (s33b2a_chooseRefinement hS2b2 hn (L pbar.1 pbar.2) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)).1
  let h_to_bar := fun pbar : H1PassiveParameterV1 k => (s33b2a_chooseRefinement hS2b2 hn (L pbar.1 pbar.2) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)).2.1
  let h_from_bar := fun pbar : H1PassiveParameterV1 k => (s33b2a_chooseRefinement hS2b2 hn (L pbar.1 pbar.2) (O pbar.1 pbar.2) refBar (U_dom_bar pbar)).2.2
  let J_aff := fun p : H1PassiveParameterV1 k => h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))) (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) (h_from p) (J_aff_orig p)) (conjCalibratedAffineHom (h_to_bar (h4ConjParamV1 p)))
  let J_aff_bar := fun pbar : H1PassiveParameterV1 k => h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2))) (h4CompAffHom (opToCalibratedAffine (O pbar.1 pbar.2)) (h_from_bar pbar) (J_aff_orig_bar pbar)) (conjCalibratedAffineHom (h_to (h4ConjParamV1 pbar)))
  let U_tgt : Fin n → Set F1PhasePt := fun i => h2ConicTube (p9ToH2Pt (y_c (chartSwap i))) (r_tgt (chartSwap i))
  let U_tgt_bar : Fin n → Set F1PhasePt := fun i => h2ConicTube (p9ToH2Pt (u_c (chartSwapBar i))) (r_tgt_bar (chartSwapBar i))
  let U_sq : Fin n → Set F1PhasePt := fun j => h2ConicTube (p9ToH2Pt (y_c j)) (r_sq j)
  let U_sq_bar : Fin n → Set F1PhasePt := fun j => h2ConicTube (p9ToH2Pt (u_c j)) (r_sq_bar j)
  let U_ov := s33b2a_UovDef O p₀ ref chartSwap y_c r_ov2 r_sq; let U_ov_bar := s33b2a_UovDef O p₀bar refBar chartSwapBar u_c r_ov2_bar r_sq_bar
  let JOp := fun p (i : Fin n) => kQ (chartSwap i) p; let JOpInv := fun p (i : Fin n) => kInv (chartSwap i) p
  let JOp_bar := fun pbar (i : Fin n) => kQ_bar (chartSwapBar i) pbar; let JOpInv_bar := fun pbar (i : Fin n) => kInv_bar (chartSwapBar i) pbar
  have hFwd := s33b2a_one_side_package hS2b2 F Ω' p₀ J_aff_orig J_aff_orig_bar hn ref refBar chartSwap chartSwapBar
    y_c u_c r_0 r_0_bar r_tgt r_tgt_bar r_ov r_ov2 r_sq r_sq_bar Φ Φ_bar c c_bar U_src_q U_tgt_q U_rev_q U_inv_q kQ kInv
    (hΩ'sub_c.trans (hΩc_sub.trans hΩsub)) (hΩ'bar_sub_c.trans ((Set.preimage_mono hΩc_sub).trans hΩbar_sub)) hΩ'o
    (fun p hp => hLam_conj p (Or.inl (hΩc_sub (hΩ'sub_c hp))))
    (fun p hp => by
      have hp1 := hPaired.2.2.2.1 p (hΩc_sub (hΩ'sub_c hp))
      have hp2 := hPairedBar.2.2.2.1 (h4ConjParamV1 p) (Set.preimage_mono hΩc_sub (hΩ'bar_sub_c (by simpa [Set.mem_preimage, s33b2a_conjParam_invol] using hp)))
      exact ⟨hp1.1, hp2.1, hp1.2.2.1, hp1.2.2.2.1⟩)
    hSwap hRad (fun i => by obtain ⟨a1, a2, a3, a4, a5⟩ := hRadBar i; exact ⟨a1, by linarith, a5⟩)
    (fun j => by
      rcases hSide j with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, c_rt, hci, hRt⟩
      exact ⟨a1.mono (Set.prod_mono hΩ'sub_c subset_rfl), fun p hp => a2 p (hΩ'sub_c hp),
        a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, fun p hp => a17 p (hΩ'sub_c hp),
        fun Ω'' V_src V_tgt m P h1 h2 => a18 Ω'' V_src V_tgt m P h1 (h2.trans hΩ'sub_c),
        fun Ω'' V_tgt V_rev m P h1 h2 => a19 Ω'' V_tgt V_rev m P h1 (h2.trans hΩ'sub_c),
        ⟨c_rt, hci, fun p hp => hRt p (hΩ'sub_c hp)⟩⟩)
    (fun i => ⟨(hSideBar i).1.mono (Set.prod_mono hΩ'bar_sub_c subset_rfl), fun pbar hpbar =>
      let h := (hSideBar i).2.1 pbar (hΩ'bar_sub_c hpbar); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩⟩)
    (fun p hp => hSkyCov p (hΩ'sub_c hp)) (fun pbar hpbar => hSkyCovBar pbar (hΩ'bar_sub_c hpbar))
    (fun i₁ i₂ => let h := hUov1 i₁ i₂; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => h.2.2.2.2.1 p (hΩ'sub_inter hp).1, fun p hp => h.2.2.2.2.2 p (hΩ'sub_inter hp).1⟩)
    (fun i₁ i₂ => ⟨fun hH => by
        obtain ⟨b_R, b_L, h1, h2, h3, _, h5, h6, h7, h8, h9⟩ := (hHM i₁ i₂).1 hH
        exact ⟨b_R, b_L, h1, h2, hΩ'sub_c.trans h3, h5, h6, h7, hΩ'bar_sub_c.trans h8, h9⟩,
      fun hN p hp => (hHM i₁ i₂).2 hN p (hΩ'sub_c hp)⟩)
    (fun p hp => hOOp_r0 p (hΩ'sub_c hp))
  have hBar := s33b2a_one_side_package hS2b2 F (h4ConjParamV1 ⁻¹' Ω') p₀bar J_aff_orig_bar J_aff_orig hn refBar ref chartSwapBar chartSwap
    u_c y_c r_0_bar r_0 r_tgt_bar r_tgt r_ov_bar r_ov2_bar r_sq_bar r_sq Φ_bar Φ c_bar c U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar kQ_bar kInv_bar
    (hΩ'bar_sub_c.trans ((Set.preimage_mono hΩc_sub).trans hΩbar_sub)) (by rw [hΩ'bar_conj]; exact hΩ'sub_c.trans (hΩc_sub.trans hΩsub))
    (hΩ'o.preimage s33b2a_conjParam_cont) (fun pbar hpbar => hLam_conj pbar (Or.inr (Set.preimage_mono hΩc_sub (hΩ'bar_sub_c hpbar))))
    (fun pbar hpbar => by
      have hp1 := hPairedBar.2.2.2.1 pbar (Set.preimage_mono hΩc_sub (hΩ'bar_sub_c hpbar))
      have hp2 := hPaired.2.2.2.1 (h4ConjParamV1 pbar) (hΩc_sub (hΩ'sub_c hpbar))
      exact ⟨hp1.1, hp2.1, hp1.2.2.1, hp1.2.2.2.1⟩)
    (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) hRadBar (fun j => by obtain ⟨a1, a2, a3, a4, a5⟩ := hRad j; exact ⟨a1, by linarith, a5⟩)
    (fun i => by
      rcases hSideBar i with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, c_rt, hci, hRt⟩
      exact ⟨a1.mono (Set.prod_mono hΩ'bar_sub_c subset_rfl), fun pbar hpbar => a2 pbar (hΩ'bar_sub_c hpbar),
        a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, fun pbar hpbar => a17 pbar (hΩ'bar_sub_c hpbar),
        fun Ω'' V_src V_tgt m P h1 h2 => a18 Ω'' V_src V_tgt m P h1 (h2.trans hΩ'bar_sub_c),
        fun Ω'' V_tgt V_rev m P h1 h2 => a19 Ω'' V_tgt V_rev m P h1 (h2.trans hΩ'bar_sub_c),
        ⟨c_rt, hci, fun pbar hpbar => hRt pbar (hΩ'bar_sub_c hpbar)⟩⟩)
    (fun j => ⟨(hSide j).1.mono (Set.prod_mono (by rw [hΩ'bar_conj]; exact hΩ'sub_c) subset_rfl), fun p hp =>
      let h := (hSide j).2.1 p (hΩ'sub_c (hΩ'bar_conj ▸ hp)); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩⟩)
    (fun pbar hpbar => hSkyCovBar pbar (hΩ'bar_sub_c hpbar)) (fun p hp => hSkyCov p (hΩ'sub_c (hΩ'bar_conj ▸ hp)))
    (fun i₁ i₂ => let h := hUov2 i₁ i₂; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun pbar hpbar => h.2.2.2.2.1 pbar (hΩ'bar_sub_ov2 hpbar), fun pbar hpbar => h.2.2.2.2.2 pbar (hΩ'bar_sub_ov2 hpbar)⟩)
    (fun i₁ i₂ => ⟨fun hH => by
        obtain ⟨b_R, b_L, h1, h2, h3, _, h5, h6, h7, h8, h9⟩ := (hHMBar i₁ i₂).1 hH
        exact ⟨b_R, b_L, h1, h2, hΩ'bar_sub_c.trans h3, h5, h6, h7, by rw [hΩ'bar_conj]; exact hΩ'sub_c.trans h8, h9⟩,
      fun hN pbar hpbar => (hHMBar i₁ i₂).2 hN pbar (hΩ'bar_sub_c hpbar)⟩)
    (fun pbar hpbar => hOOp_r0_bar pbar (hΩ'bar_sub_c hpbar))
  refine ⟨Ω', R, R_bar, h_to, h_to_bar, h_from, h_from_bar, J_aff, J_aff_bar,
    U_tgt, U_tgt_bar, U_sq, U_sq_bar, U_ov, U_ov_bar, JOp, JOpInv, JOp_bar, JOpInv_bar,
    hΩ'o, hp₀', hΩ'sub_c, hΩ'sc, ?_,
    hFwd.1, hBar.1, hFwd.2.1, hBar.2.1,
    hFwd.2.2.1, hFwd.2.2.2.1, hFwd.2.2.2.2.1, hFwd.2.2.2.2.2.1, hFwd.2.2.2.2.2.2.1,
    hBar.2.2.1, hBar.2.2.2.1, hBar.2.2.2.2.1,
    fun i₁ i₂ => let h := hBar.2.2.2.2.2.1 i₁ i₂
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hNe => by
        obtain ⟨b_R, b_L, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.2.2.2.2.2 hNe
        exact ⟨b_R, b_L, a1, a2, a3, a4, a5, a6, hΩ'bar_conj ▸ a7, a8⟩⟩,
    hBar.2.2.2.2.2.2.1, hFwd.2.2.2.2.2.2.2.1, hBar.2.2.2.2.2.2.2.1,
    hFwd.2.2.2.2.2.2.2.2, hBar.2.2.2.2.2.2.2.2⟩
  intro hp₀_sc hJ_sc
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _, _, _, _, e15, e16⟩ := hSC_cell hp₀_sc hJ_sc
  have hUdom_eq : U_dom_bar = U_dom := by funext p j; dsimp only [U_dom_bar, U_dom]; rw [e2, e3, e4, e9]
  have hR_eq : R_bar = R := by funext p; dsimp only [R_bar, R]; rw [e1, hUdom_eq]
  have hTo_eq : h_to_bar = h_to := by funext p; dsimp only [h_to_bar, h_to]; rw [e1, hUdom_eq]
  have hFrom_eq : h_from_bar = h_from := by funext p; dsimp only [h_from_bar, h_from]; rw [e1, hUdom_eq]
  have hJaff_eq : J_aff_bar = J_aff := by funext p; dsimp only [J_aff_bar, J_aff]; rw [hFrom_eq, hJ_sc, hTo_eq]
  have hUtgt_eq : U_tgt_bar = U_tgt := by funext i; dsimp only [U_tgt_bar, U_tgt]; rw [e2, e3, e5]
  have hUsq_eq : U_sq_bar = U_sq := by funext j; dsimp only [U_sq_bar, U_sq]; rw [e3, e8]
  have hUov_eq : U_ov_bar = U_ov := by funext i₁ i₂; dsimp only [U_ov_bar, U_ov, p₀bar]; rw [hp₀_sc, e1, e2, e3, e7, e8]
  have hJOp_eq : JOp_bar = JOp := by funext p i; dsimp only [JOp_bar, JOp]; rw [e2, e15]
  have hJOpInv_eq : JOpInv_bar = JOpInv := by funext p i; dsimp only [JOpInv_bar, JOpInv]; rw [e2, e16]
  exact ⟨hR_eq, hTo_eq, hFrom_eq, hJaff_eq, hUtgt_eq, hUsq_eq, hUov_eq, hJOp_eq, hJOpInv_eq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
