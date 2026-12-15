module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_homeo_and_overlap_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proof of S3 Helper S3.2b1 (`S_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1` from `s3-2a`, `s3-2b0`, and `T_h_1` sky-torsor bridge. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Conjugation, Atlas, Moving Sky Point, and Torsor Tube Helpers -/

private lemma s32b1_conjVec_invol (v : P9Pt) : conjVec (conjVec v) = v := by
  funext l; simp [conjVec]

private lemma s32b1_conjVec_cont : Continuous (conjVec (N := 5)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s32b1_conjVec_norm (v : P9Pt) : ‖conjVec v‖ = ‖v‖ := by
  simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma s32b1_conjVec_sub (a b : P9Pt) : conjVec (a - b) = conjVec a - conjVec b := by
  funext l; simp [conjVec]

private lemma s32b1_conjVec_dist (a b : P9Pt) : dist (conjVec a) (conjVec b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← s32b1_conjVec_sub, s32b1_conjVec_norm]

private lemma s32b1_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (by funext l; simp [h4ConjParamV1, conjVec]) (by simp [h4ConjParamV1])

private lemma s32b1_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l) |>.comp continuous_fst).prodMk
    (Complex.continuous_conj.comp continuous_snd)

private lemma s32b1_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k) (S : Set (H1PassiveParameterV1 k))
    (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · refine ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s32b1_conjParam_cont),
      ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩, fun _ hp => hp.1, fun _ => ?_⟩
    ext p; simp [Set.mem_preimage, s32b1_conjParam_invol, and_comm]
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩

private lemma s32b1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private lemma s32b1_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have ht := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨ht.1, by rw [← ht.2, h1.2, h2.2]⟩

private lemma s32b1_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (hp : AtlasInChart O p i) :
    AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hp, rfl⟩

private lemma s32b1_atlasSame_conj_iff {ι : Type} (C : CalibratedAffineTuple ι) (p q : ι × P9Pt) :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi p q ↔
      AtlasSame C.O C.phi (conjAtlasPt p) (conjAtlasPt q) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := congrArg conjVec h2
    simpa [conjCalibratedAffineTuple, conjAtlasPt, s32b1_conjVec_invol] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := congrArg conjVec h2
    simpa [conjCalibratedAffineTuple, conjAtlasPt, s32b1_conjVec_invol] using this

private lemma s32b1_atlasMapsTo_conj {ι κ : Type} (C₁ : CalibratedAffineTuple ι)
    (C₂ : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ)
    {p : ι × P9Pt} {q : κ × P9Pt}
    (hM : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h.Vsrc h.f p q) :
    AtlasMapsTo (conjCalibratedAffineTuple C₁).O (conjCalibratedAffineTuple C₁).phi
      (conjCalibratedAffineTuple C₂).O (conjCalibratedAffineTuple C₂).phi
      (conjCalibratedAffineHom h).Vsrc (conjCalibratedAffineHom h).f
      (conjAtlasPt p) (conjAtlasPt q) := by
  obtain ⟨p₀, hS1, hV, hS2⟩ := hM
  refine ⟨conjAtlasPt p₀, (s32b1_atlasSame_conj_iff C₁ _ _).mpr ?_, ?_, (s32b1_atlasSame_conj_iff C₂ _ _).mpr ?_⟩
  · simpa [conjAtlasPt, s32b1_conjVec_invol] using hS1
  · simpa [conjCalibratedAffineHom, conjAtlasSets, conjAtlasPt, s32b1_conjVec_invol] using hV
  · simpa [conjCalibratedAffineHom, conjAtlasPt, s32b1_conjVec_invol] using hS2

private lemma s32b1_atlasCoord_of_atlasSame {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have htr := s32b1_atlasSame_trans hAt (s32b1_atlasSame_symm hAt hSame) (s32b1_atlasSame_coord hp)
  exact ⟨htr.1, htr.2⟩

private lemma s32b1_cY_ne_zero {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  have hAt := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have h1 := hC.1.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hC.1.2.1 i y ((hAt.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma s32b1_conj_fderiv {f : P9Pt → P9Pt} {z : P9Pt}
    (hf : DifferentiableAt ℂ f (conjVec z)) (w : P9Pt) :
    fderiv ℂ (fun x => conjVec (f (conjVec x))) z w =
      conjVec (fderiv ℂ f (conjVec z) (conjVec w)) := by
  have hLim := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
  have hadd : ∀ a b : P9Pt, conjVec (a + b) = conjVec a + conjVec b := fun a b => by
    funext l; simp [conjVec]
  have hHas : HasFDerivAt (fun x => conjVec (f (conjVec x)))
      (ContinuousLinearMap.mk
        { toFun := fun u => conjVec (fderiv ℂ f (conjVec z) (conjVec u)),
          map_add' := fun a b => by rw [hadd, map_add]; funext l; simp [conjVec],
          map_smul' := fun (r : ℂ) a => by
            have hsm : conjVec (r • a) = star r • conjVec a := by funext l; simp [conjVec]
            rw [hsm, map_smul]; funext l; simp [conjVec] }
        (s32b1_conjVec_cont.comp ((fderiv ℂ f (conjVec z)).continuous.comp s32b1_conjVec_cont))) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hSub : ∀ h : P9Pt, conjVec (f (conjVec (z + h))) - conjVec (f (conjVec z)) -
        conjVec (fderiv ℂ f (conjVec z) (conjVec h)) =
        conjVec (f (conjVec z + conjVec h) - f (conjVec z) - fderiv ℂ f (conjVec z) (conjVec h)) :=
      fun h => by rw [hadd]; funext l; simp [conjVec]
    rw [Asymptotics.isLittleO_iff] at hLim ⊢
    intro ε hε
    have h0 : conjVec (0 : P9Pt) = 0 := by funext l; simp [conjVec]
    filter_upwards [(s32b1_conjVec_cont.continuousAt (x := (0 : P9Pt))).eventually
      (by simpa [h0] using hLim hε)] with h hh
    change ‖conjVec (f (conjVec (z + h))) - conjVec (f (conjVec z)) -
      conjVec (fderiv ℂ f (conjVec z) (conjVec h))‖ ≤ ε * ‖h‖
    rw [hSub h, s32b1_conjVec_norm, ← s32b1_conjVec_norm h]; exact hh
  simpa using congrArg (fun L => L w) hHas.fderiv

private lemma s32b1_p1Spinor_ne_zero (a : Bool) (z : ℂ) : p1Spinor a z ≠ 0 := by
  intro h; have h1 := congrFun h (p1Hat a); simp [p1Spinor] at h1

private lemma s32b1_moving_sky_pt_cont {k : ℕ} {ι : Type}
    {B : Set (H1PassiveParameterV1 k)} {P : Set (H1PassivePointV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (hRel : H1RelativeContactSkyCoordinatesV1 B P
      (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
    {p_c : H1PassiveParameterV1 k} (hp_c : (p_c, (0 : MPt)) ∈ P)
    (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι)
    (hIn₀ : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i) :
    (∀ᶠ p : H1PassiveParameterV1 k in 𝓝 p_c,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i) ∧
    ContinuousAt (fun p : H1PassiveParameterV1 k =>
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i) p_c := by
  let ψ : H1PassiveParameterV1 k → H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) :=
    fun p => ((p, (0 : MPt)), (p1Spinor ab1 z.1, p1Spinor ab2 z.2))
  have hψ_cont : ContinuousAt ψ p_c :=
    (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
  obtain ⟨i₀, hEv_i₀, hAn_i₀⟩ := hRel.homogeneous_read (ψ p_c) hp_c
    (s32b1_p1Spinor_ne_zero ab1 z.1) (s32b1_p1Spinor_ne_zero ab2 z.2)
  have hAt0 := hRel.atlas (p_c, 0) hp_c
  have hSame0 := hRel.same_sky (p_c, 0) hp_c ab1 ab2 z
  have hIn_i₀0 : AtlasInChart (O p_c.1 p_c.2).OY (h1CanonicalHomogeneousSkyV1 O (ψ p_c)) i₀ :=
    hEv_i₀.self_of_nhds
  have hIn_i0_h : AtlasInChart (O p_c.1 p_c.2).OY (h1CanonicalHomogeneousSkyV1 O (ψ p_c)) i :=
    (s32b1_atlasCoord_of_atlasSame hAt0 (s32b1_atlasSame_symm hAt0 hSame0) hIn₀).1
  have hOv0 : (p_c, atlasCoord (O p_c.1 p_c.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ p_c)) i₀) ∈
      h1RelativeContactOverlapV1 B (fun s => opToCalibratedAffine (O s.1 s.2)) i₀ i :=
    ⟨(hRel.parent hp_c).1, (s32b1_atlasSame_trans hAt0 (s32b1_atlasSame_symm hAt0 (s32b1_atlasSame_coord hIn_i₀0))
      (s32b1_atlasSame_coord hIn_i0_h)).1⟩
  let coord0 : H1PassiveParameterV1 k → P9Pt :=
    fun p => atlasCoord (O p.1 p.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ p)) i₀
  have hPair_cont : ContinuousAt (fun p : H1PassiveParameterV1 k => (p, coord0 p)) p_c :=
    continuousAt_id.prodMk (hAn_i₀.continuousAt.comp hψ_cont)
  have hEv_both : ∀ᶠ p : H1PassiveParameterV1 k in 𝓝 p_c,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i = (O p.1 p.2).phiY i₀ i (coord0 p) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hRel.open_base.mem_nhds hp_c),
      hψ_cont.eventually hEv_i₀, hPair_cont.eventually ((hRel.overlap_open i₀ i).mem_nhds hOv0)]
      with p hpP hpi₀ hpov
    have hAt := hRel.atlas (p, 0) hpP
    have htr := hAt.2.2.2.2.2.2.1 _ i₀ i _ hpi₀ hpov.2
    have hEq := s32b1_atlasCoord_of_atlasSame hAt (hRel.same_sky (p, 0) hpP ab1 ab2 z) htr.1
    exact ⟨hEq.1, hEq.2.trans htr.2.symm⟩
  refine ⟨hEv_both.mono fun _ h => h.1, ?_⟩
  have hComp_cont : ContinuousAt (fun p : H1PassiveParameterV1 k => (O p.1 p.2).phiY i₀ i (coord0 p)) p_c :=
    ((hRel.transition_an i₀ i (p_c, coord0 p_c) hOv0).continuousAt).comp
      (f := fun p : H1PassiveParameterV1 k => (p, coord0 p)) hPair_cont
  exact hComp_cont.congr (hEv_both.mono fun _ h => h.2.symm)

private lemma s32b1_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    have ha : ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) := by
      simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
    have hb : ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) := by
      simp [Pi.norm_def, Fin.univ_succ]
    rw [ha, hb]; simp only [max_assoc]; congr 1; ac_rfl
  have hsub : p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y :=
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))
  rw [dist_eq_norm, ← h1 (x - y), hsub]

private lemma s32b1_h2ConicTube_mono {c : H2ContactPt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    h2ConicTube c r₁ ⊆ h2ConicTube c r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩

private lemma s32b1_h2ConicTube_sub_sector {c : H2ContactPt} {r : ℝ} :
    h2ConicTube c r ⊆ f1ConicSector := fun _ h => h.1

private lemma s32b1_torsor_tube {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p₀ : H1PassiveParameterV1 k) (hp₀ : p₀ ∈ F.param) (i : ι) (y₀ : P9Pt)
    (hy₀ : y₀ ∈ (O p₀.1 p₀.2).UY i) :
    ∃ (Ω_t : Set (H1PassiveParameterV1 k)) (r_t : ℝ),
      IsOpen Ω_t ∧ p₀ ∈ Ω_t ∧ Ω_t ⊆ F.param ∧ 0 < r_t ∧
      ∀ p ∈ Ω_t, Metric.ball y₀ r_t ⊆ (O p.1 p.2).UY i ∧
        h2ConicTube (p9ToH2Pt y₀) r_t ⊆ (O p.1 p.2).UOp i := by
  have hO0 := F.base.fibre p₀ (F.param_subset hp₀)
  have hOii : (O p₀.1 p₀.2).OY i i = (O p₀.1 p₀.2).UY i := (hO0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1.2.2.1 i).1
  have hy_O : y₀ ∈ (O p₀.1 p₀.2).OY i i := hOii.symm ▸ hy₀
  obtain ⟨t₀, ht₀, hmem⟩ := F.torsorParent_covers i i (p₀, y₀) ⟨hp₀, hy_O⟩
  obtain ⟨Ω_t, B_t, hΩt_o, hBt_o, hp₀_t, hq_t, hsub⟩ :=
    isOpen_prod_iff.mp (F.torsorParent_open i i) p₀ (f1ContactToPhase y₀ t₀) hmem
  have hC : Continuous (fun y : P9Pt => f1ContactToPhase y t₀) :=
    Continuous.prodMk (continuous_pi fun l => by fin_cases l <;> fun_prop)
      (continuous_pi fun l => by fin_cases l <;> fun_prop)
  obtain ⟨r_t, hr_t, hBr⟩ := Metric.isOpen_iff.mp (hBt_o.preimage hC) y₀ hq_t
  refine ⟨Ω_t ∩ F.param, r_t, hΩt_o.inter F.param_open, ⟨hp₀_t, hp₀⟩, fun _ h => h.2, hr_t, fun p hp => ?_⟩
  have hTube : h2ConicTube (p9ToH2Pt y₀) r_t ⊆ (O p.1 p.2).UOp i := fun q ⟨hq0, hqR⟩ => by
    have hy : f1PhaseToContact q ∈ Metric.ball y₀ r_t := by rw [Metric.mem_ball, s32b1_p9ToH2_dist]; exact hqR
    have h1 := F.torsorParent_conic i i p _ (hsub ⟨hp.1, hBr hy⟩) (q.2 0 / t₀) (div_ne_zero hq0 ht₀)
    have hq0' : q.2 0 ≠ 0 := hq0
    have hsc : ((f1ContactToPhase (f1PhaseToContact q) t₀).1,
        (q.2 0 / t₀) • (f1ContactToPhase (f1PhaseToContact q) t₀).2) = q :=
      Prod.ext (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact])
        (funext fun l => by
          fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact, Pi.smul_apply, smul_eq_mul]
          · exact div_mul_cancel₀ _ ht₀
          · field_simp [ht₀, hq0']
          · field_simp [ht₀, hq0'])
    have h2 : (p, q) ∈ F.torsorParent i i := hsc ▸ h1
    have hact := F.torsorParent_actual i i (p, q) h2
    exact ((F.base.fibre p (F.param_subset hact.1)).1.2.1 i i).2.2 hact.2
  refine ⟨fun y hy => ?_, hTube⟩
  have hpc : f1PhaseToContact (f1ContactToPhase y 1) = y := by
    funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase]
  have hq : f1ContactToPhase y 1 ∈ (O p.1 p.2).UOp i := hTube ⟨one_ne_zero, by
    rw [hpc, ← s32b1_p9ToH2_dist]; exact Metric.mem_ball.mp hy⟩
  have hU := ((F.base.fibre p (F.param_subset hp.2)).2.2.2.2.1 i).2 hq
  rwa [hpc] at hU

/-! ### Section 2: One-Sided Local Darboux Coordinate Chart -/

private lemma s32b1_one_side_darboux
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hS2b0 : T_h_4c2d_lorentz_family_sky_homeo_and_overlap_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (hOvOpen : ∀ i j, IsOpen (h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2)) i j))
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ) (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k) (hΩsub : Ω_m ⊆ F.param) (hΩbar_sub : h4ConjParamV1 ⁻¹' Ω_m ⊆ F.param)
    (hp₀ : p₀ ∈ Ω_m) (hPaired : IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar)
    (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (i j : ι)
    (hIn_i : AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i)
    (hIn_j : AtlasInChart (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).OY ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 ab1' ab2' z') j)
    (hMap0 : AtlasMapsTo (opToCalibratedAffine (O p₀.1 p₀.2)).O (opToCalibratedAffine (O p₀.1 p₀.2)).phi
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).O
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).phi
      (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f ((O p₀.1 p₀.2).Q 0 ab1 ab2 z)
      (conjAtlasPt ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0 ab1' ab2' z'))) :
    let p₀bar := h4ConjParamV1 p₀
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
    let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    let y_s : P9Pt := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i
    let u_s : P9Pt := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z') j
    ∃ (Ω₁ : Set (H1PassiveParameterV1 k)) (r₁ : ℝ)
      (Φ : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ),
      IsOpen Ω₁ ∧ p₀ ∈ Ω₁ ∧ Ω₁ ⊆ Ω_m ∧ 0 < r₁ ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (Ω₁ ×ˢ Metric.ball y_s r₁) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (Ω₁ ×ˢ Metric.ball y_s r₁) ∧
      Φ p₀ y_s = conjVec u_s ∧
      ∀ p ∈ Ω₁, ∀ y ∈ Metric.ball y_s r₁,
        AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
        c p y ≠ 0 ∧
        ∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v := by
  let p₀bar := h4ConjParamV1 p₀
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
  let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
  let y_s : P9Pt := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i
  let u_s : P9Pt := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z') j
  obtain ⟨hΩo, _, _, hCompAll, n_c, srcIdx, tgtIdx, cell, hCellO, hCellCov, hCellData⟩ := hPaired
  obtain ⟨a_c, hIn_a, hy_a_cell⟩ := hCellCov p₀ hp₀ ab1 ab2 z
  let i_a := srcIdx a_c; let j_a := tgtIdx a_c
  let y_a := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i_a
  have hp₀bar_mem : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_m := by simpa [Set.mem_preimage, p₀bar, s32b1_conjParam_invol] using hp₀
  have hAt0 := (F.base.fibre p₀ (F.param_subset (hΩsub hp₀))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt0bar := (F.base.fibre p₀bar (F.param_subset (hΩbar_sub hp₀bar_mem))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hy_s_same := s32b1_atlasSame_trans hAt0 (s32b1_atlasSame_symm hAt0 (s32b1_atlasSame_coord hIn_i))
    (s32b1_atlasSame_coord hIn_a)
  have hy_s_ov : (p₀, y_s) ∈ h1RelativeContactOverlapV1 F.param Cf i i_a := ⟨hΩsub hp₀, hy_s_same.1⟩
  have hy_s_map : (O p₀.1 p₀.2).phiY i i_a y_s = y_a := hy_s_same.2
  let Fa : H1PassiveParameterV1 k × P9Pt → P9Pt :=
    fun q => atlasCoord (CfBar q.1).phi ((J_aff_orig q.1).f (i_a, q.2)) j_a
  let ua : H1PassiveParameterV1 k × P9Pt → ℂ := fun q => (J_aff_orig q.1).unit i_a j_a q.2
  have hFa_an : AnalyticOnNhd ℂ Fa (Ω_m ×ˢ cell a_c) := (hCellData a_c).2.1
  have hua_an : AnalyticOnNhd ℂ ua (Ω_m ×ˢ cell a_c) := (hCellData a_c).2.2.1
  have hFa0_same : AtlasSame (Cf p₀bar).O (Cf p₀bar).phi (j_a, conjVec (Fa (p₀, y_a))) (j, u_s) := by
    have hV_ya : y_a ∈ (J_aff_orig p₀).Vsrc i_a := ((hCellData a_c).1 p₀ hp₀ y_a hy_a_cell).1
    have hIn_ja : AtlasInChart (CfBar p₀).O ((J_aff_orig p₀).f (i_a, y_a)) j_a := ((hCellData a_c).1 p₀ hp₀ y_a hy_a_cell).2
    obtain ⟨q₀, hSq, hVq, hTq⟩ := hMap0
    have hS1 := s32b1_atlasSame_trans hAt0 (s32b1_atlasSame_symm hAt0 (s32b1_atlasSame_coord hIn_a)) hSq
    have hF1 := (hCompAll p₀ hp₀).1.2.2.2.2.2.1.1 (i_a, y_a) q₀ hV_ya hVq hS1
    have hA := (s32b1_atlasSame_conj_iff (Cf p₀bar) _ _).mp (s32b1_atlasSame_coord hIn_ja)
    have hB := (s32b1_atlasSame_conj_iff (Cf p₀bar) _ _).mp hF1
    have hC := (s32b1_atlasSame_conj_iff (Cf p₀bar) _ _).mp hTq
    simp only [conjAtlasPt, s32b1_conjVec_invol] at hA hC
    exact s32b1_atlasSame_trans hAt0bar (s32b1_atlasSame_symm hAt0bar hA)
      (s32b1_atlasSame_trans hAt0bar hB (s32b1_atlasSame_trans hAt0bar hC (s32b1_atlasSame_coord hIn_j)))
  have hFa0_ov : (p₀bar, conjVec (Fa (p₀, y_a))) ∈ h1RelativeContactOverlapV1 F.param Cf j_a j :=
    ⟨hΩbar_sub hp₀bar_mem, hFa0_same.1⟩
  have hFa0_val : (O p₀bar.1 p₀bar.2).phiY j_a j (conjVec (Fa (p₀, y_a))) = u_s := hFa0_same.2
  let Φ : H1PassiveParameterV1 k → P9Pt → P9Pt := fun p y =>
    (CfBar p).phi j_a j (Fa (p, (O p.1 p.2).phiY i i_a y))
  let c : H1PassiveParameterV1 k → P9Pt → ℂ := fun p y =>
    (CfBar p).c j_a j (Fa (p, (O p.1 p.2).phiY i i_a y)) *
      ua (p, (O p.1 p.2).phiY i i_a y) * (O p.1 p.2).cY i i_a y
  let g1 : H1PassiveParameterV1 k × P9Pt → H1PassiveParameterV1 k × P9Pt :=
    fun q => (q.1, (O q.1.1 q.1.2).phiY i i_a q.2)
  have hg1_an : AnalyticAt ℂ g1 (p₀, y_s) := analyticAt_fst.prod (F.transition_an i i_a (p₀, y_s) hy_s_ov)
  have hFa0 : AnalyticAt ℂ Fa (g1 (p₀, y_s)) := by
    have heq : g1 (p₀, y_s) = (p₀, y_a) := Prod.ext rfl hy_s_map
    rw [heq]; exact hFa_an (p₀, y_a) ⟨hp₀, hy_a_cell⟩
  have hg2_an : AnalyticAt ℂ (fun q => (q.1, Fa (g1 q))) (p₀, y_s) :=
    analyticAt_fst.prod (hFa0.comp hg1_an)
  let S_bar : Set (H1PassiveParameterV1 k × P9Pt) :=
    (fun q : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 q.1, conjVec q.2)) ⁻¹'
      h1RelativeContactOverlapV1 F.param Cf j_a j
  have hS_bar_o : IsOpen S_bar :=
    (hOvOpen j_a j).preimage ((s32b1_conjParam_cont.comp continuous_fst).prodMk (s32b1_conjVec_cont.comp continuous_snd))
  have hEv : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y_s),
      q.1 ∈ Ω_m ∧ q ∈ h1RelativeContactOverlapV1 F.param Cf i i_a ∧
      g1 q ∈ Ω_m ×ˢ cell a_c ∧ (q.1, Fa (g1 q)) ∈ S_bar := by
    have h1 : (p₀, y_s) ∈ (Ω_m ×ˢ Set.univ) := ⟨hp₀, trivial⟩
    have hy_a_cell' : y_a ∈ cell a_c := hy_a_cell
    have h2 : g1 (p₀, y_s) ∈ Ω_m ×ˢ cell a_c := ⟨hp₀, by simpa [g1, hy_s_map] using hy_a_cell'⟩
    have h3 : (p₀, Fa (g1 (p₀, y_s))) ∈ S_bar := by simpa [S_bar, g1, hy_s_map] using hFa0_ov
    filter_upwards [(hΩo.prod isOpen_univ).mem_nhds h1, (hOvOpen i i_a).mem_nhds hy_s_ov,
      hg1_an.continuousAt.eventually ((hΩo.prod (hCellO a_c)).mem_nhds h2),
      hg2_an.continuousAt.eventually (hS_bar_o.mem_nhds h3)] with q a1 a2 a3 a4 using ⟨a1.1, a2, a3, a4⟩
  have hEv' : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 p₀ ×ˢ 𝓝 y_s,
      q.1 ∈ Ω_m ∧ q ∈ h1RelativeContactOverlapV1 F.param Cf i i_a ∧
      g1 q ∈ Ω_m ×ˢ cell a_c ∧ (q.1, Fa (g1 q)) ∈ S_bar := by rwa [← nhds_prod_eq]
  obtain ⟨P1, hP1, Q1, hQ1, hPQ1⟩ := Filter.eventually_prod_iff.mp hEv'
  obtain ⟨r₁, hr₁, hBr₁⟩ := Metric.mem_nhds_iff.mp hQ1
  let Ω₁ := Ω_m ∩ interior {p | P1 p}
  have hΩ₁o : IsOpen Ω₁ := hΩo.inter isOpen_interior
  have hp₀₁ : p₀ ∈ Ω₁ := ⟨hp₀, mem_interior_iff_mem_nhds.mpr hP1⟩
  have hIn : ∀ p ∈ Ω₁, ∀ y ∈ Metric.ball y_s r₁,
      p ∈ Ω_m ∧ (p, y) ∈ h1RelativeContactOverlapV1 F.param Cf i i_a ∧
      g1 (p, y) ∈ Ω_m ×ˢ cell a_c ∧ (p, Fa (g1 (p, y))) ∈ S_bar := fun p hp y hy =>
    hPQ1 (interior_subset hp.2) (hBr₁ hy)
  have hcY_i_an := hS2b0.1 F i i_a
  have hcY_j_an := hS2b0.1 F j_a j
  have hS_bar_pre : (fun q : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 q.1, conjVec q.2)) ⁻¹' S_bar =
      h1RelativeContactOverlapV1 F.param Cf j_a j := by
    ext ⟨p, u⟩; simp [S_bar, Set.mem_preimage, s32b1_conjParam_invol, s32b1_conjVec_invol]
  have hBar_phi_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (CfBar q.1).phi j_a j q.2) S_bar :=
    hS2a.1.2.2 S_bar (fun q => (O q.1.1 q.1.2).phiY j_a j q.2) (by rw [hS_bar_pre]; exact F.transition_an j_a j)
  have hBar_c_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (CfBar q.1).c j_a j q.2) S_bar :=
    hS2a.1.2.1 S_bar (fun q => (O q.1.1 q.1.2).cY j_a j q.2) (by rw [hS_bar_pre]; exact hcY_j_an)
  refine ⟨Ω₁, r₁, Φ, c, hΩ₁o, hp₀₁, fun _ h => h.1, hr₁, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hZ := hIn q.1 hq.1 q.2 hq.2
    have h1 : AnalyticAt ℂ g1 q := analyticAt_fst.prod (F.transition_an i i_a q hZ.2.1)
    have h2 : AnalyticAt ℂ (fun x => (x.1, Fa (g1 x))) q :=
      analyticAt_fst.prod ((hFa_an (g1 q) hZ.2.2.1).comp (f := g1) h1)
    exact (hBar_phi_an (q.1, Fa (g1 q)) hZ.2.2.2).comp (f := fun x => (x.1, Fa (g1 x))) h2
  · intro q hq
    have hZ := hIn q.1 hq.1 q.2 hq.2
    have h1 : AnalyticAt ℂ g1 q := analyticAt_fst.prod (F.transition_an i i_a q hZ.2.1)
    have h2 : AnalyticAt ℂ (fun x => (x.1, Fa (g1 x))) q :=
      analyticAt_fst.prod ((hFa_an (g1 q) hZ.2.2.1).comp (f := g1) h1)
    exact (((hBar_c_an (q.1, Fa (g1 q)) hZ.2.2.2).comp (f := fun x => (x.1, Fa (g1 x))) h2).mul
      ((hua_an (g1 q) hZ.2.2.1).comp (f := g1) h1)).mul (hcY_i_an q hZ.2.1)
  · dsimp only [Φ, CfBar, Cf, conjCalibratedAffineTuple, opToCalibratedAffine]
    rw [hy_s_map]; exact congrArg conjVec hFa0_val
  · intro p hp y hy
    have hZ := hIn p hp y hy
    have hpbar : h4ConjParamV1 p ∈ F.param := hΩbar_sub (by simpa [Set.mem_preimage, s32b1_conjParam_invol] using hZ.1)
    have hOp := F.base.fibre p (F.param_subset (hΩsub hZ.1))
    have hOpbar := F.base.fibre (h4ConjParamV1 p) (F.param_subset hpbar)
    have hAtp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hAtpbar := hOpbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hCp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hCpbar := hOpbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    let y1 := (O p.1 p.2).phiY i i_a y
    let w1 := Fa (p, y1)
    have hCD := (hCellData a_c).1 p hZ.1 y1 hZ.2.2.1.2
    have hComp := (hCompAll p hZ.1).1
    have hAM : AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
        (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) := by
      refine ⟨(i_a, y1), ⟨hZ.2.1.2, rfl⟩, hCD.1, (s32b1_atlasSame_conj_iff (Cf (h4ConjParamV1 p)) _ _).mpr ?_⟩
      have h1 := (s32b1_atlasSame_conj_iff (Cf (h4ConjParamV1 p)) _ _).mp (s32b1_atlasSame_coord hCD.2)
      have h2 : AtlasSame (Cf (h4ConjParamV1 p)).O (Cf (h4ConjParamV1 p)).phi
          (j_a, conjVec w1) (j, conjVec (Φ p y)) :=
        ⟨hZ.2.2.2.2, by dsimp only [Φ, CfBar, conjCalibratedAffineTuple]; rw [s32b1_conjVec_invol]⟩
      exact s32b1_atlasSame_trans hAtpbar h1 h2
    have hc1_ne : (O p.1 p.2).cY i i_a y ≠ 0 := s32b1_cY_ne_zero hOp i i_a y hZ.2.1.2
    have hc2_ne : ua (p, y1) ≠ 0 := (hComp.2.2.2.2.2.2.2.2.2.2.1 i_a y1 j_a hCD.1 hCD.2).1
    have hc3_ne : (CfBar p).c j_a j w1 ≠ 0 :=
      star_ne_zero.mpr (s32b1_cY_ne_zero hOpbar j_a j (conjVec w1) hZ.2.2.2.2)
    refine ⟨hAM, mul_ne_zero (mul_ne_zero hc3_ne hc2_ne) hc1_ne, fun v => ?_⟩
    have hd1 : DifferentiableAt ℂ ((O p.1 p.2).phiY i i_a) y :=
      ((F.transition_an i i_a (p, y) hZ.2.1).comp (f := fun x : P9Pt => (p, x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun x => Fa (p, x)) y1 :=
      ((hFa_an (p, y1) hZ.2.2.1).comp (f := fun x : P9Pt => (p, x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hd3 : DifferentiableAt ℂ ((CfBar p).phi j_a j) w1 :=
      ((hBar_phi_an (p, w1) hZ.2.2.2).comp (f := fun x : P9Pt => (p, x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hcomp : Φ p = ((CfBar p).phi j_a j) ∘ (fun x => Fa (p, x)) ∘ ((O p.1 p.2).phiY i i_a) := rfl
    rw [hcomp, fderiv_comp y hd3 (hd2.comp y hd1), fderiv_comp y hd2 hd1]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    have hw1_in : w1 ∈ (CfBar p).U j_a := (hAtpbar.2.1 j_a j).2 hZ.2.2.2.2
    have hOut_in : (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY j_a j (conjVec w1) ∈
        (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).UY j :=
      (hAtpbar.2.1 j j_a).2 (hAtpbar.2.2.2.2.1 j_a j hZ.2.2.2.2)
    have hStep3 : p81ContactForm ((CfBar p).phi j_a j w1) (fderiv ℂ ((CfBar p).phi j_a j) w1
        (fderiv ℂ (fun x => Fa (p, x)) y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v))) =
        (CfBar p).c j_a j w1 * p81ContactForm w1
          (fderiv ℂ (fun x => Fa (p, x)) y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v)) := by
      let w_vec := fderiv ℂ (fun x => Fa (p, x)) y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v)
      have hDbar : DifferentiableAt ℂ ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY j_a j) (conjVec w1) :=
        (hAtpbar.2.2.2.1 j_a j (conjVec w1) hZ.2.2.2.2).differentiableAt ((hAtpbar.2.1 j_a j).1.mem_nhds hZ.2.2.2.2)
      have hfd_bar : fderiv ℂ ((CfBar p).phi j_a j) w1 w_vec =
          conjVec (fderiv ℂ ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY j_a j) (conjVec w1) (conjVec w_vec)) :=
        s32b1_conj_fderiv hDbar w_vec
      rw [hfd_bar]
      have hCbar := hCpbar.2.2.2.2 j_a j (conjVec w1) hZ.2.2.2.2 (conjVec w_vec)
      dsimp only [opToCalibratedAffine] at hCbar
      rw [hOpbar.2.2.2.1 j _ hOut_in, hOpbar.2.2.2.1 j_a _ hw1_in] at hCbar
      have hStar := congrArg star hCbar
      have hp81_conj : ∀ a b : P9Pt, p81ContactForm (conjVec a) (conjVec b) = star (p81ContactForm a b) :=
        fun a b => by simp [p81ContactForm, conjVec]
      dsimp only [CfBar, Cf, conjCalibratedAffineTuple, opToCalibratedAffine]
      rw [hp81_conj, hStar, star_mul', ← hp81_conj, s32b1_conjVec_invol, s32b1_conjVec_invol]
    have hBar_darb : ∀ u : P9Pt, (CfBar p).alpha j_a w1 u = p81ContactForm w1 u := fun u => by
      dsimp only [CfBar, Cf, conjCalibratedAffineTuple, opToCalibratedAffine, conjCLM]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hpt : ∀ l : Fin 5, (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).alphaY j_a (conjVec w1) (Pi.single l 1) =
          p81ContactForm (conjVec w1) (Pi.single l 1) := fun l => hOpbar.2.2.2.1 j_a (conjVec w1) hw1_in (Pi.single l 1)
      simp_rw [hpt]; simp [Fin.sum_univ_five, p81ContactForm, conjVec]
    have hy1_in : y1 ∈ (O p.1 p.2).UY i_a := (hAtp.2.1 i_a i).2 (hAtp.2.2.2.2.1 i i_a hZ.2.1.2)
    have hStep2 : p81ContactForm w1 (fderiv ℂ (fun x => Fa (p, x)) y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v)) =
        ua (p, y1) * p81ContactForm y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v) := by
      have h := (hComp.2.2.2.2.2.2.2.2.2.2.1 i_a y1 j_a hCD.1 hCD.2).2 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v)
      rw [hBar_darb] at h
      change p81ContactForm w1 (fderiv ℂ (fun x => Fa (p, x)) y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v)) =
        ua (p, y1) * (O p.1 p.2).alphaY i_a y1 (fderiv ℂ ((O p.1 p.2).phiY i i_a) y v) at h
      rwa [hOp.2.2.2.1 i_a y1 hy1_in] at h
    have hStep1 := hCp.2.2.2.2 i i_a y hZ.2.1.2 v
    dsimp only [opToCalibratedAffine] at hStep1
    rw [hOp.2.2.2.1 i_a y1 hy1_in, hOp.2.2.2.1 i y ((hAtp.2.1 i i_a).2 hZ.2.1.2)] at hStep1
    rw [hStep3, hStep2, hStep1]; ring

/-! ### Section 3: Identity-Theorem Mutual Inversion & `J_rev_orig.fInv` Matching -/

private lemma s32b1_mutual_inv_one_side
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m Ω_mid : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ) (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (hΩsub : Ω_m ⊆ F.param) (hΩbar_sub : h4ConjParamV1 ⁻¹' Ω_m ⊆ F.param) (hΩmid_sub : Ω_mid ⊆ Ω_m) (_hΩmid_o : IsOpen Ω_mid)
    (hPaired : IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar)
    (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι) (y_s u_s : P9Pt) (r_mid r₂ : ℝ) (_hr_mid : 0 < r_mid)
    (Φ Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt) (c c_bar : H1PassiveParameterV1 k → P9Pt → ℂ)
    (hΦ_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω_mid ×ˢ Metric.ball y_s r_mid))
    (hΦb_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar q.1 q.2) ((h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball u_s r₂))
    (hMaps : ∀ p ∈ Ω_mid, ∀ y ∈ Metric.ball y_s r_mid, conjVec (Φ p y) ∈ Metric.ball u_s r₂)
    (hSky_in : ∀ p ∈ Ω_mid, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∈ Metric.ball y_s r_mid)
    (hΦ_prop : ∀ p ∈ Ω_mid, ∀ y ∈ Metric.ball y_s r_mid,
      AtlasMapsTo (opToCalibratedAffine (O p.1 p.2)).O (opToCalibratedAffine (O p.1 p.2)).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))).O
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))).phi
        (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
      ∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v)
    (hΦb_prop : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_mid, ∀ u ∈ Metric.ball u_s r₂,
      AtlasMapsTo (opToCalibratedAffine (O pbar.1 pbar.2)).O (opToCalibratedAffine (O pbar.1 pbar.2)).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2))).O
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2))).phi
        (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (j, u) (i, Φ_bar pbar u) ∧
      ∀ w : P9Pt, p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u w) = c_bar pbar u * p81ContactForm u w) :
    ∀ p ∈ Ω_mid, ∀ y ∈ Metric.ball y_s r_mid,
      let pbar := h4ConjParamV1 p
      let Cf := opToCalibratedAffine (O p.1 p.2)
      let CfBar := conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2))
      let J_rev_orig := conjCalibratedAffineHom (J_aff_orig_bar pbar)
      conjVec (Φ_bar pbar (conjVec (Φ p y))) = y ∧
      AtlasMapsTo Cf.O Cf.phi CfBar.O CfBar.phi J_rev_orig.Vtgt J_rev_orig.fInv (i, y) (j, Φ p y) ∧
      star (c_bar pbar (conjVec (Φ p y))) * c p y = 1 := by
  -- Schwarz-reflected `ΦInv (p, w) := conjVec (Φ_bar (conj p) (conjVec w))` is analytic on `Ω_mid ×ˢ conjVec⁻¹(ball u_s r₂)`.
  let S_inv : Set (H1PassiveParameterV1 k × P9Pt) := Ω_mid ×ˢ Metric.ball (conjVec u_s) r₂
  have hS_inv_pre : (fun q : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 q.1, conjVec q.2)) ⁻¹' S_inv =
      (h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball u_s r₂ := by
    ext ⟨p, u⟩
    simp only [Set.mem_preimage, Set.mem_prod, S_inv, Metric.mem_ball]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [s32b1_conjVec_dist] at h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, by rwa [s32b1_conjVec_dist]⟩⟩
  have hΦInv_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
      conjVec (Φ_bar (h4ConjParamV1 q.1) (conjVec q.2))) S_inv :=
    hS2a.1.2.2 S_inv (fun q => Φ_bar q.1 q.2) (by rwa [hS_inv_pre])
  intro p hp
  let pbar := h4ConjParamV1 p
  let Cf := opToCalibratedAffine (O p.1 p.2)
  let CfBar := conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2))
  let J_rev_orig := conjCalibratedAffineHom (J_aff_orig_bar pbar)
  have hp_m : p ∈ Ω_m := hΩmid_sub hp
  have hpbar_mid : pbar ∈ h4ConjParamV1 ⁻¹' Ω_mid := by simpa [Set.mem_preimage, pbar, s32b1_conjParam_invol] using hp
  have hpbar_param : pbar ∈ F.param := hΩbar_sub (by simpa [Set.mem_preimage, pbar, s32b1_conjParam_invol] using hp_m)
  have hOp := F.base.fibre p (F.param_subset (hΩsub hp_m))
  have hOpbar := F.base.fibre pbar (F.param_subset hpbar_param)
  have hAtp := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAtpbar := hOpbar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hComp := hPaired.2.2.2.1 p hp_m
  let g : P9Pt → P9Pt := fun y => conjVec (Φ_bar pbar (conjVec (Φ p y)))
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball y_s r_mid) := fun y hy => by
    have h1 : AnalyticAt ℂ (fun x => (p, Φ p x)) y :=
      analyticAt_const.prod ((hΦ_an (p, y) ⟨hp, hy⟩).comp (f := fun x : P9Pt => (p, x))
        (analyticAt_const.prod analyticAt_id))
    have hmem : (p, Φ p y) ∈ S_inv :=
      ⟨hp, by rw [Metric.mem_ball, ← s32b1_conjVec_dist, s32b1_conjVec_invol]; exact hMaps p hp y hy⟩
    exact (hΦInv_an (p, Φ p y) hmem).comp (f := fun x => (p, Φ p x)) h1
  -- Show `g =ᶠ[𝓝 y_p] id` around the moving sky point `y_p ∈ ball y_s r_mid`
  let y_p := atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i
  have hIn_yp : AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i := (hSky_in p hp).1
  have hyp_ball : y_p ∈ Metric.ball y_s r_mid := (hSky_in p hp).2
  obtain ⟨_, W, hW, _, hGerm_iff, _⟩ := hComp.2.2.2.2.1
  have hInW_sky : AtlasIn Cf.O Cf.phi W ((O p.1 p.2).Q 0 ab1 ab2 z) := hW.2 _ ⟨ab1, ab2, z, rfl⟩
  obtain ⟨k_w, hk_in_sky, hk_W_sky⟩ := hInW_sky
  have hSame_yp_sky : AtlasSame Cf.O Cf.phi (i, y_p) ((O p.1 p.2).Q 0 ab1 ab2 z) :=
    s32b1_atlasSame_symm hAtp (s32b1_atlasSame_coord hIn_yp)
  have hk_yp : AtlasSame Cf.O Cf.phi (i, y_p) k_w := s32b1_atlasSame_trans hAtp hSame_yp_sky hk_in_sky
  have hOpen_W : IsOpen {y : P9Pt | y ∈ Cf.O i k_w.1 ∧ Cf.phi i k_w.1 y ∈ W k_w.1} :=
    ((hAtp.2.2.2.1 i k_w.1).continuousOn.isOpen_inter_preimage (hAtp.2.1 i k_w.1).1 (hW.1 k_w.1).1)
  have hyp_in_W : y_p ∈ {y : P9Pt | y ∈ Cf.O i k_w.1 ∧ Cf.phi i k_w.1 y ∈ W k_w.1} :=
    ⟨hk_yp.1, by rw [hk_yp.2]; exact hk_W_sky⟩
  have hg_ev : g =ᶠ[𝓝 y_p] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hyp_ball, hOpen_W.mem_nhds hyp_in_W] with y hy_ball hy_W
    have hM1 := (hΦ_prop p hp y hy_ball).1
    have hM2_raw := (hΦb_prop pbar hpbar_mid (conjVec (Φ p y)) (hMaps p hp y hy_ball)).1
    have hM2 := s32b1_atlasMapsTo_conj (opToCalibratedAffine (O pbar.1 pbar.2))
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2)))
      (J_aff_orig_bar pbar) hM2_raw
    obtain ⟨p1, hSp1, hVp1, hTp1⟩ := hM1
    obtain ⟨q2, hSq2, hVq2, hTq2⟩ := hM2
    have hSq2' : AtlasSame CfBar.O CfBar.phi (j, Φ p y) q2 := by
      simpa [CfBar, conjAtlasPt, s32b1_conjVec_invol] using hSq2
    have hQ12 : AtlasSame CfBar.O CfBar.phi ((J_aff_orig p).f p1) q2 :=
      (s32b1_atlasSame_conj_iff (opToCalibratedAffine (O pbar.1 pbar.2)) _ _).mpr
        (s32b1_atlasSame_trans hAtpbar
          ((s32b1_atlasSame_conj_iff (opToCalibratedAffine (O pbar.1 pbar.2)) _ _).mp hTp1)
          ((s32b1_atlasSame_conj_iff (opToCalibratedAffine (O pbar.1 pbar.2)) _ _).mp hSq2'))
    have hEx_k : ∃ k' : ι, AtlasInChart CfBar.O ((J_aff_orig p).f p1) k' ∧
        atlasCoord CfBar.phi ((J_aff_orig p).f p1) k' ∈ J_rev_orig.Vsrc k' :=
      ⟨q2.1, hQ12.1, by simpa [atlasCoord, hQ12.2] using hVq2⟩
    have hp1_comp : p1.2 ∈ (h4CompAffHom CfBar (J_aff_orig p) J_rev_orig).Vsrc p1.1 := ⟨hVp1, hEx_k⟩
    let k0 := hEx_k.choose
    have hk0_in : AtlasInChart CfBar.O ((J_aff_orig p).f p1) k0 := hEx_k.choose_spec.1
    have hk0_V : atlasCoord CfBar.phi ((J_aff_orig p).f p1) k0 ∈ J_rev_orig.Vsrc k0 := hEx_k.choose_spec.2
    have hk0_q2 : AtlasSame CfBar.O CfBar.phi (k0, atlasCoord CfBar.phi ((J_aff_orig p).f p1) k0) q2 :=
      (s32b1_atlasSame_conj_iff (opToCalibratedAffine (O pbar.1 pbar.2)) _ _).mpr
        (s32b1_atlasSame_trans hAtpbar
          (s32b1_atlasSame_symm hAtpbar
            ((s32b1_atlasSame_conj_iff (opToCalibratedAffine (O pbar.1 pbar.2)) _ _).mp (s32b1_atlasSame_coord hk0_in)))
          ((s32b1_atlasSame_conj_iff (opToCalibratedAffine (O pbar.1 pbar.2)) _ _).mp hQ12))
    have hF_comp : (h4CompAffHom CfBar (J_aff_orig p) J_rev_orig).f p1 =
        J_rev_orig.f (k0, atlasCoord CfBar.phi ((J_aff_orig p).f p1) k0) := by
      dsimp only [h4CompAffHom]; split_ifs; rfl
    have hF_same : AtlasSame Cf.O Cf.phi ((h4CompAffHom CfBar (J_aff_orig p) J_rev_orig).f p1) (i, g y) := by
      rw [hF_comp]
      have h1 := hComp.2.1.2.2.2.2.2.1.1 _ q2 hk0_V hVq2 hk0_q2
      have h2 : AtlasSame Cf.O Cf.phi (J_rev_orig.f q2) (i, g y) := by
        have h2' := (s32b1_atlasSame_conj_iff (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2)) _ _).mp
          ((s32b1_atlasSame_conj_iff (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2))) _ _).mp hTq2)
        simpa [Cf, J_rev_orig, pbar, s32b1_conjParam_invol, conjAtlasPt, s32b1_conjVec_invol, g] using h2'
      exact s32b1_atlasSame_trans hAtp h1 h2
    have hCompMaps : AtlasMapsTo Cf.O Cf.phi Cf.O Cf.phi
        (h4CompAffHom CfBar (J_aff_orig p) J_rev_orig).Vsrc
        (h4CompAffHom CfBar (J_aff_orig p) J_rev_orig).f (i, y) (i, g y) :=
      ⟨p1, hSp1, hp1_comp, hF_same⟩
    have hIdMaps := (hGerm_iff (i, y) (i, g y) ⟨(k_w.1, Cf.phi i k_w.1 y), ⟨hy_W.1, rfl⟩, hy_W.2⟩).mp hCompMaps
    obtain ⟨r0, hSr0, _, hTr0⟩ := hIdMaps
    have hSame_y : AtlasSame Cf.O Cf.phi (i, y) (i, g y) := s32b1_atlasSame_trans hAtp hSr0 hTr0
    have hy_U : y ∈ Cf.U i := (hAtp.2.1 i i).2 hSame_y.1
    exact ((hAtp.2.2.1 i).2 y hy_U).symm.trans hSame_y.2 |>.symm
  have hg_eq : Set.EqOn g id (Metric.ball y_s r_mid) :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id (convex_ball y_s r_mid).isPreconnected
      hyp_ball hg_ev
  intro y hy
  have hgy : g y = y := hg_eq hy
  -- Deduce `AtlasMapsTo J_rev_orig.Vtgt J_rev_orig.fInv (i, y) (j, Φ p y)`
  have hM2_raw := (hΦb_prop pbar hpbar_mid (conjVec (Φ p y)) (hMaps p hp y hy)).1
  have hM2 := s32b1_atlasMapsTo_conj (opToCalibratedAffine (O pbar.1 pbar.2))
    (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2)))
    (J_aff_orig_bar pbar) hM2_raw
  have hM2_f : AtlasMapsTo CfBar.O CfBar.phi Cf.O Cf.phi J_rev_orig.Vsrc J_rev_orig.f (j, Φ p y) (i, y) := by
    obtain ⟨r0, hSr, hVr, hTr⟩ := hM2
    refine ⟨r0, by simpa [CfBar, conjAtlasPt, s32b1_conjVec_invol] using hSr, hVr, ?_⟩
    have hTr' := (s32b1_atlasSame_conj_iff (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2)) _ _).mp
      ((s32b1_atlasSame_conj_iff (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 pbar).1 (h4ConjParamV1 pbar).2))) _ _).mp hTr)
    simpa [Cf, J_rev_orig, pbar, s32b1_conjParam_invol, conjAtlasPt, s32b1_conjVec_invol, g, hgy] using hTr'
  have hM_fInv : AtlasMapsTo Cf.O Cf.phi CfBar.O CfBar.phi J_rev_orig.Vtgt J_rev_orig.fInv (i, y) (j, Φ p y) :=
    hComp.2.1.2.2.2.2.2.2.2.1 (j, Φ p y) (i, y) hM2_f
  -- Deduce `star (c_bar pbar (conjVec (Φ p y))) * c p y = 1` via chain rule at `e0`
  have hc_prod : star (c_bar pbar (conjVec (Φ p y))) * c p y = 1 := by
    let e0 : P9Pt := ![1, 0, 0, 0, 0]
    have hDΦ : DifferentiableAt ℂ (Φ p) y :=
      ((hΦ_an (p, y) ⟨hp, hy⟩).comp (f := fun x : P9Pt => (p, x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hDΦb : DifferentiableAt ℂ (Φ_bar pbar) (conjVec (Φ p y)) :=
      ((hΦb_an (pbar, conjVec (Φ p y)) ⟨hpbar_mid, hMaps p hp y hy⟩).comp (f := fun x : P9Pt => (pbar, x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hDInv : DifferentiableAt ℂ (fun w => conjVec (Φ_bar pbar (conjVec w))) (Φ p y) :=
      ((hΦInv_an (p, Φ p y) ⟨hp, by rw [Metric.mem_ball, ← s32b1_conjVec_dist, s32b1_conjVec_invol]; exact hMaps p hp y hy⟩).comp
        (f := fun x : P9Pt => (p, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hg_fd : fderiv ℂ g y = ContinuousLinearMap.id ℂ P9Pt := by
      have hev : g =ᶠ[𝓝 y] id := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hg_eq
      rw [hev.fderiv_eq, fderiv_id]
    have hcomp_fd := congrArg (fun L => L e0) (fderiv_comp y hDInv hDΦ)
    change fderiv ℂ g y e0 = fderiv ℂ (fun w => conjVec (Φ_bar pbar (conjVec w))) (Φ p y) (fderiv ℂ (Φ p) y e0) at hcomp_fd
    rw [hg_fd, ContinuousLinearMap.id_apply] at hcomp_fd
    have hfd_bar := s32b1_conj_fderiv (f := Φ_bar pbar) (z := Φ p y) hDΦb (fderiv ℂ (Φ p) y e0)
    have hp81_conj : ∀ a b : P9Pt, p81ContactForm (conjVec a) (conjVec b) = star (p81ContactForm a b) :=
      fun a b => by simp [p81ContactForm, conjVec]
    have h1 := (hΦb_prop pbar hpbar_mid (conjVec (Φ p y)) (hMaps p hp y hy)).2 (conjVec (fderiv ℂ (Φ p) y e0))
    have h2 := congrArg star h1
    rw [star_mul', ← hp81_conj, ← hp81_conj, s32b1_conjVec_invol, s32b1_conjVec_invol, ← hfd_bar, ← hcomp_fd] at h2
    have h3 := (hΦ_prop p hp y hy).2 e0
    have he0 : p81ContactForm y e0 = 1 := by simp [p81ContactForm, e0]
    have hg_e0 : p81ContactForm (g y) e0 = 1 := by simp [p81ContactForm, e0]
    rw [h3, he0, mul_one] at h2
    change p81ContactForm (g y) e0 = star (c_bar pbar (conjVec (Φ p y))) * c p y at h2
    rw [hg_e0] at h2
    exact h2.symm
  exact ⟨hgy, hM_fInv, hc_prod⟩

/-! ### Section 4: Paired Quantization Core & Main Theorem for S3 Helper S3.2b1 -/

private lemma s32b1_sky_rel (hSkyBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites) :
    ∃ P_sky : Set (H1PassivePointV1 k), F.base.pointCore ⊆ P_sky ∧
      H1RelativeContactSkyCoordinatesV1 F.param P_sky (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O) := by
  obtain ⟨P_sky, _, hPcore, _, hRel, _⟩ := hSkyBridge a Tin Rrad D L O sites F
  exact ⟨P_sky, hPcore, hRel⟩

private def s32b1_SingleQuant {k : ℕ} (Ω : Set (H1PassiveParameterV1 k))
    (Φ ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (U_src U_tgt U_rev U_inv : Set F1PhasePt)
    (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym) : Prop :=
  (∀ p ∈ Ω,
    Set.MapsTo (Φ p) U_tgt U_src ∧ Set.MapsTo (ΦInv p) U_rev U_tgt ∧
    Set.MapsTo (Φ p) U_inv U_rev ∧
    (∀ q ∈ U_tgt, ΦInv p (Φ p q) = q) ∧ (∀ w ∈ U_rev, Φ p (ΦInv p w) = w) ∧
    f1IsSheafLocalOpMap U_src U_tgt (kQ p) (Φ p) ∧ f1IsSheafLocalOpMap U_tgt U_rev (kInv p) (ΦInv p) ∧
    (∀ V_src V_tgt V_rev : Set F1PhasePt,
      IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
      Set.MapsTo (Φ p) V_tgt V_src → Set.MapsTo (ΦInv p) V_rev V_tgt →
      ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv p (kQ p P)) P) ∧
    (∀ V_tgt V_rev V_inv : Set F1PhasePt,
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
      IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
      Set.MapsTo (ΦInv p) V_rev V_tgt → Set.MapsTo (Φ p) V_inv V_rev →
      ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ p (kInv p P)) P)) ∧
  (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ Ω → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt → (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
    f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ p (P p))) ∧
  (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
    IsOpen Ω'' → Ω'' ⊆ Ω → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
    IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → (∀ p ∈ Ω'', Set.MapsTo (ΦInv p) V_rev V_tgt) →
    f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => kInv p (P p)))

private lemma s32b1_paired_quant_core
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    {k : ℕ} (Ω_mid : Set (H1PassiveParameterV1 k)) (p₀ : H1PassiveParameterV1 k) (y_s u_s : P9Pt) (r_mid : ℝ)
    (Φ Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt) (c c_bar : H1PassiveParameterV1 k → P9Pt → ℂ) (P_self : Prop)
    (hΩ_mid_o : IsOpen Ω_mid) (hp₀_mid : p₀ ∈ Ω_mid) (hr_mid : 0 < r_mid)
    (hΩ_mid_sym : h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω_mid = Ω_mid)
    (hSelf_eq : P_self → h4ConjParamV1 p₀ = p₀ ∧ u_s = y_s ∧ Φ_bar = Φ ∧ c_bar = c)
    (hΦ_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω_mid ×ˢ Metric.ball y_s r_mid))
    (hΦb_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar q.1 q.2) ((h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball u_s r_mid))
    (hc_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => c q.1 q.2) (Ω_mid ×ˢ Metric.ball y_s r_mid))
    (hcb_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => c_bar q.1 q.2) ((h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball u_s r_mid))
    (hΦ0 : Φ p₀ y_s = conjVec u_s) (hΦb0 : Φ_bar (h4ConjParamV1 p₀) u_s = conjVec y_s)
    (hc0 : c p₀ y_s ≠ 0) (hcb0 : c_bar (h4ConjParamV1 p₀) u_s ≠ 0)
    (hForm1 : ∀ p ∈ Ω_mid, ∀ y ∈ Metric.ball y_s r_mid, ∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v)
    (hForm2 : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_mid, ∀ u ∈ Metric.ball u_s r_mid, ∀ w : P9Pt,
      p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u w) = c_bar pbar u * p81ContactForm u w)
    (hInv1 : ∀ p ∈ Ω_mid, ∀ y ∈ Metric.ball y_s r_mid, conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (Φ p y))) = y)
    (hInv2 : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_mid, ∀ u ∈ Metric.ball u_s r_mid, conjVec (Φ (h4ConjParamV1 pbar) (conjVec (Φ_bar pbar u))) = u) :
    let p₀bar := h4ConjParamV1 p₀
    let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ p) (c p)
    let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => f1ContactSymplect (fun w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
        (fun w => (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))))⁻¹)
    let Φ_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar => f1ContactSymplect (Φ_bar pbar) (c_bar pbar)
    let ΦInv_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun pbar => f1ContactSymplect (fun w => conjVec (Φ (h4ConjParamV1 pbar) (conjVec w)))
        (fun w => (c_bar pbar (conjVec (Φ (h4ConjParamV1 pbar) (conjVec w))))⁻¹)
    ∃ (Ω_q1 Ω_q2 : Set (H1PassiveParameterV1 k)) (r_in1 r_src_in1 r_in2 r_src_in2 : ℝ)
      (U_src_q U_tgt_q U_rev_q U_inv_q U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar : Set F1PhasePt)
      (kQ kInv kQ_bar kInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      IsOpen Ω_q1 ∧ p₀ ∈ Ω_q1 ∧ Ω_q1 ⊆ Ω_mid ∧ IsOpen Ω_q2 ∧ p₀bar ∈ Ω_q2 ∧ Ω_q2 ⊆ h4ConjParamV1 ⁻¹' Ω_mid ∧
      0 < r_in1 ∧ r_in1 ≤ r_mid ∧ 0 < r_src_in1 ∧ r_src_in1 ≤ r_mid ∧
      0 < r_in2 ∧ r_in2 ≤ r_mid ∧ 0 < r_src_in2 ∧ r_src_in2 ≤ r_mid ∧
      IsOpen U_src_q ∧ f1IsConic U_src_q ∧ U_src_q ⊆ f1ConicSector ∧
      IsOpen U_tgt_q ∧ f1IsConic U_tgt_q ∧ U_tgt_q ⊆ f1ConicSector ∧
      IsOpen U_rev_q ∧ f1IsConic U_rev_q ∧ U_rev_q ⊆ U_src_q ∧
      IsOpen U_inv_q ∧ f1IsConic U_inv_q ∧ U_inv_q ⊆ U_tgt_q ∧
      h2ConicTube (p9ToH2Pt y_s) r_in1 ⊆ U_inv_q ∧ h2ConicTube (p9ToH2Pt (conjVec u_s)) r_src_in1 ⊆ U_rev_q ∧
      IsOpen U_src_q_bar ∧ f1IsConic U_src_q_bar ∧ U_src_q_bar ⊆ f1ConicSector ∧
      IsOpen U_tgt_q_bar ∧ f1IsConic U_tgt_q_bar ∧ U_tgt_q_bar ⊆ f1ConicSector ∧
      IsOpen U_rev_q_bar ∧ f1IsConic U_rev_q_bar ∧ U_rev_q_bar ⊆ U_src_q_bar ∧
      IsOpen U_inv_q_bar ∧ f1IsConic U_inv_q_bar ∧ U_inv_q_bar ⊆ U_tgt_q_bar ∧
      h2ConicTube (p9ToH2Pt u_s) r_in2 ⊆ U_inv_q_bar ∧ h2ConicTube (p9ToH2Pt (conjVec y_s)) r_src_in2 ⊆ U_rev_q_bar ∧
      s32b1_SingleQuant Ω_q1 Φ_sym ΦInv_sym U_src_q U_tgt_q U_rev_q U_inv_q kQ kInv ∧
      s32b1_SingleQuant Ω_q2 Φ_bar_sym ΦInv_bar_sym U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar kQ_bar kInv_bar ∧
      (P_self → r_in2 = r_in1 ∧ r_src_in2 = r_src_in1 ∧
        U_src_q_bar = U_src_q ∧ U_tgt_q_bar = U_tgt_q ∧
        U_rev_q_bar = U_rev_q ∧ U_inv_q_bar = U_inv_q ∧ kQ_bar = kQ ∧ kInv_bar = kInv) := by
  let p₀bar := h4ConjParamV1 p₀
  let ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt := fun p w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))
  let ΦInv_bar : H1PassiveParameterV1 k → P9Pt → P9Pt := fun pbar w => conjVec (Φ (h4ConjParamV1 pbar) (conjVec w))
  have hΦInv_an1 : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => ΦInv q.1 q.2)
      (Ω_mid ×ˢ Metric.ball (Φ p₀ y_s) r_mid) := by
    rw [hΦ0]
    refine hS2a.1.2.2 (Ω_mid ×ˢ Metric.ball (conjVec u_s) r_mid) (fun q => Φ_bar q.1 q.2) ?_
    have hpre : (fun q : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 q.1, conjVec q.2)) ⁻¹'
        (Ω_mid ×ˢ Metric.ball (conjVec u_s) r_mid) = (h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball u_s r_mid := by
      ext ⟨p, u⟩; simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_ball]
      exact ⟨fun ⟨a, b⟩ => ⟨a, by rwa [s32b1_conjVec_dist] at b⟩, fun ⟨a, b⟩ => ⟨a, by rwa [s32b1_conjVec_dist]⟩⟩
    rwa [hpre]
  have hInvEv1a : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y_s), ΦInv q.1 (Φ q.1 q.2) = q.2 :=
    Filter.eventually_of_mem ((hΩ_mid_o.prod Metric.isOpen_ball).mem_nhds ⟨hp₀_mid, Metric.mem_ball_self hr_mid⟩)
      fun q hq => hInv1 q.1 hq.1 q.2 hq.2
  have hInvEv1b : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, Φ p₀ y_s), Φ q.1 (ΦInv q.1 q.2) = q.2 :=
    Filter.eventually_of_mem ((hΩ_mid_o.prod Metric.isOpen_ball).mem_nhds ⟨hp₀_mid, Metric.mem_ball_self hr_mid⟩)
      fun q hq => by
        have hu : conjVec q.2 ∈ Metric.ball u_s r_mid := by
          have := hq.2; rw [hΦ0, Metric.mem_ball, ← s32b1_conjVec_dist, s32b1_conjVec_invol] at this; exact this
        have hqbar : h4ConjParamV1 q.1 ∈ h4ConjParamV1 ⁻¹' Ω_mid := by
          simpa [Set.mem_preimage, s32b1_conjParam_invol] using hq.1
        have h2 := congrArg conjVec (hInv2 (h4ConjParamV1 q.1) hqbar (conjVec q.2) hu)
        simpa [ΦInv, s32b1_conjParam_invol, s32b1_conjVec_invol] using h2
  obtain ⟨Ω_q1, r_in1, r_src_in1, U_src_q, U_tgt_q, U_rev_q, U_inv_q, kQ, kInv,
      hΩq1_o, hp₀_q1, hΩq1_sub, hr_in1, hr_in1_le, hr_src_in1, hr_src_in1_le,
      hUsrc_o, hUsrc_c, hUsrc_sub, hUtgt_o, hUtgt_c, hUtgt_sub,
      hUrev_o, hUrev_c, hUrev_cov, hUrev_sub, hUinv_o, hUinv_c, hUinv_cov, hUinv_sub,
      hMapQ1, hMapInv1, hMapQInv1, hSymL1, hSymR1, hSheafQ1, hSheafInv1, hInvKL1, hInvKR1, hAnQ1, hAnInv1⟩ :=
    hS2a.2.2.2.1 Ω_mid p₀ y_s r_mid Φ ΦInv c hΩ_mid_o hp₀_mid hr_mid
      hΦ_an hΦInv_an1 hc_an hc0 hForm1 hInvEv1a hInvEv1b
  by_cases hSelf : P_self
  · obtain ⟨hp_eq, hyu, hΦ_eq, hc_eq⟩ := hSelf_eq hSelf
    have hSingle1 : s32b1_SingleQuant Ω_q1 (fun p => f1ContactSymplect (Φ p) (c p))
        (fun p => f1ContactSymplect (ΦInv p) (fun w => (c p (ΦInv p w))⁻¹))
        U_src_q U_tgt_q U_rev_q U_inv_q kQ kInv :=
      ⟨fun p hp => ⟨hMapQ1 p hp, hMapInv1 p hp, hMapQInv1 p hp, hSymL1 p hp, hSymR1 p hp,
        hSheafQ1 p hp, hSheafInv1 p hp, hInvKL1 p hp, hInvKR1 p hp⟩, hAnQ1, hAnInv1⟩
    have hSym1 : (fun pbar => f1ContactSymplect (Φ_bar pbar) (c_bar pbar)) = (fun p => f1ContactSymplect (Φ p) (c p)) := by
      funext p q; rw [hΦ_eq, hc_eq]
    have hSym2 : (fun pbar => f1ContactSymplect (fun w => conjVec (Φ (h4ConjParamV1 pbar) (conjVec w)))
          (fun w => (c_bar pbar (conjVec (Φ (h4ConjParamV1 pbar) (conjVec w))))⁻¹)) =
        (fun p => f1ContactSymplect (ΦInv p) (fun w => (c p (ΦInv p w))⁻¹)) := by
      funext p q; dsimp only [ΦInv]; rw [hΦ_eq, hc_eq]
    refine ⟨Ω_q1, Ω_q1, r_in1, r_src_in1, r_in1, r_src_in1,
      U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q, U_tgt_q, U_rev_q, U_inv_q, kQ, kInv, kQ, kInv,
      hΩq1_o, hp₀_q1, hΩq1_sub,
      hΩq1_o, hp_eq.symm ▸ hp₀_q1, by rw [hΩ_mid_sym hp_eq]; exact hΩq1_sub,
      hr_in1, hr_in1_le, hr_src_in1, hr_src_in1_le, hr_in1, hr_in1_le, hr_src_in1, hr_src_in1_le,
      hUsrc_o, hUsrc_c, hUsrc_sub.trans s32b1_h2ConicTube_sub_sector,
      hUtgt_o, hUtgt_c, hUtgt_sub.trans s32b1_h2ConicTube_sub_sector,
      hUrev_o, hUrev_c, hUrev_sub, hUinv_o, hUinv_c, hUinv_sub, hUinv_cov, hΦ0 ▸ hUrev_cov,
      hUsrc_o, hUsrc_c, hUsrc_sub.trans s32b1_h2ConicTube_sub_sector,
      hUtgt_o, hUtgt_c, hUtgt_sub.trans s32b1_h2ConicTube_sub_sector,
      hUrev_o, hUrev_c, hUrev_sub, hUinv_o, hUinv_c, hUinv_sub,
      hyu ▸ hUinv_cov, by simpa [hΦ0, hyu] using hUrev_cov, hSingle1,
      by rw [hSym1, hSym2]; exact hSingle1,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hΦInv_an2 : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => ΦInv_bar q.1 q.2)
        ((h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball (Φ_bar p₀bar u_s) r_mid) := by
      rw [hΦb0]
      refine hS2a.1.2.2 ((h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball (conjVec y_s) r_mid) (fun q => Φ q.1 q.2) ?_
      have hpre : (fun q : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 q.1, conjVec q.2)) ⁻¹'
          ((h4ConjParamV1 ⁻¹' Ω_mid) ×ˢ Metric.ball (conjVec y_s) r_mid) = Ω_mid ×ˢ Metric.ball y_s r_mid := by
        ext ⟨p, y⟩; simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_ball, s32b1_conjParam_invol]
        exact ⟨fun ⟨a, b⟩ => ⟨a, by rwa [s32b1_conjVec_dist] at b⟩, fun ⟨a, b⟩ => ⟨a, by rwa [s32b1_conjVec_dist]⟩⟩
      rwa [hpre]
    have hp₀bar_mid : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_mid := by
      simpa [Set.mem_preimage, p₀bar, s32b1_conjParam_invol] using hp₀_mid
    have hInvEv2a : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀bar, u_s), ΦInv_bar q.1 (Φ_bar q.1 q.2) = q.2 :=
      Filter.eventually_of_mem
        (((hΩ_mid_o.preimage s32b1_conjParam_cont).prod Metric.isOpen_ball).mem_nhds
          ⟨hp₀bar_mid, Metric.mem_ball_self hr_mid⟩)
        fun q hq => hInv2 q.1 hq.1 q.2 hq.2
    have hInvEv2b : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀bar, Φ_bar p₀bar u_s),
        Φ_bar q.1 (ΦInv_bar q.1 q.2) = q.2 :=
      Filter.eventually_of_mem
        (((hΩ_mid_o.preimage s32b1_conjParam_cont).prod Metric.isOpen_ball).mem_nhds
          ⟨hp₀bar_mid, Metric.mem_ball_self hr_mid⟩)
        fun q hq => by
          have hy : conjVec q.2 ∈ Metric.ball y_s r_mid := by
            have := hq.2; rw [hΦb0, Metric.mem_ball, ← s32b1_conjVec_dist, s32b1_conjVec_invol] at this; exact this
          have h2 := congrArg conjVec (hInv1 (h4ConjParamV1 q.1) hq.1 (conjVec q.2) hy)
          simpa [ΦInv_bar, s32b1_conjParam_invol, s32b1_conjVec_invol] using h2
    obtain ⟨Ω_q2, r_in2, r_src_in2, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar, kQ_bar, kInv_bar,
        hΩq2_o, hp₀_q2, hΩq2_sub, hr_in2, hr_in2_le, hr_src_in2, hr_src_in2_le,
        hUsrc2_o, hUsrc2_c, hUsrc2_sub, hUtgt2_o, hUtgt2_c, hUtgt2_sub,
        hUrev2_o, hUrev2_c, hUrev2_cov, hUrev2_sub, hUinv2_o, hUinv2_c, hUinv2_cov, hUinv2_sub,
        hMapQ2, hMapInv2, hMapQInv2, hSymL2, hSymR2, hSheafQ2, hSheafInv2, hInvKL2, hInvKR2, hAnQ2, hAnInv2⟩ :=
      hS2a.2.2.2.1 (h4ConjParamV1 ⁻¹' Ω_mid) p₀bar u_s r_mid Φ_bar ΦInv_bar c_bar
        (hΩ_mid_o.preimage s32b1_conjParam_cont) hp₀bar_mid hr_mid
        hΦb_an hΦInv_an2 hcb_an hcb0 hForm2 hInvEv2a hInvEv2b
    exact ⟨Ω_q1, Ω_q2, r_in1, r_src_in1, r_in2, r_src_in2,
      U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar,
      kQ, kInv, kQ_bar, kInv_bar,
      hΩq1_o, hp₀_q1, hΩq1_sub, hΩq2_o, hp₀_q2, hΩq2_sub,
      hr_in1, hr_in1_le, hr_src_in1, hr_src_in1_le, hr_in2, hr_in2_le, hr_src_in2, hr_src_in2_le,
      hUsrc_o, hUsrc_c, hUsrc_sub.trans s32b1_h2ConicTube_sub_sector,
      hUtgt_o, hUtgt_c, hUtgt_sub.trans s32b1_h2ConicTube_sub_sector,
      hUrev_o, hUrev_c, hUrev_sub, hUinv_o, hUinv_c, hUinv_sub, hUinv_cov, hΦ0 ▸ hUrev_cov,
      hUsrc2_o, hUsrc2_c, hUsrc2_sub.trans s32b1_h2ConicTube_sub_sector,
      hUtgt2_o, hUtgt2_c, hUtgt2_sub.trans s32b1_h2ConicTube_sub_sector,
      hUrev2_o, hUrev2_c, hUrev2_sub, hUinv2_o, hUinv2_c, hUinv2_sub, hUinv2_cov, hΦb0 ▸ hUrev2_cov,
      ⟨fun p hp => ⟨hMapQ1 p hp, hMapInv1 p hp, hMapQInv1 p hp, hSymL1 p hp, hSymR1 p hp,
        hSheafQ1 p hp, hSheafInv1 p hp, hInvKL1 p hp, hInvKR1 p hp⟩, hAnQ1, hAnInv1⟩,
      ⟨fun pbar hpbar => ⟨hMapQ2 pbar hpbar, hMapInv2 pbar hpbar, hMapQInv2 pbar hpbar,
        hSymL2 pbar hpbar, hSymR2 pbar hpbar, hSheafQ2 pbar hpbar, hSheafInv2 pbar hpbar,
        hInvKL2 pbar hpbar, hInvKR2 pbar hpbar⟩, hAnQ2, hAnInv2⟩,
      fun h => (hSelf h).elim⟩

/-- Final solution theorem for S3 Helper S3.2b1. -/
theorem S_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1_v1
    (hS2a : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hS2b0 : T_h_4c2d_lorentz_family_sky_homeo_and_overlap_v1_projective_v1)
    (hSkyBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1) :
    T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base J_aff_orig J_aff_orig_bar
    p₀ ab1 ab2 z ab1' ab2' z' i j
  dsimp only
  intro hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar hIn_i hIn_j hMap0 hMap0bar
  obtain ⟨P_sky, hPcore, hRel⟩ := s32b1_sky_rel hSkyBridge F
  let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
  let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
  let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
  let y_s : P9Pt := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i
  let u_s : P9Pt := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z') j
  have hInvPre : h4ConjParamV1 ⁻¹' Ωbar_m = Ω_m := by
    ext p; simp [Ωbar_m, Set.mem_preimage, s32b1_conjParam_invol]
  have hp₀bar_mem : p₀bar ∈ Ωbar_m := by simpa [Ωbar_m, Set.mem_preimage, p₀bar, s32b1_conjParam_invol] using hp₀
  -- Step 1: Forward & bar one-sided Darboux charts (exact reuse in self-conjugate fixed-point case)
  obtain ⟨Ω₁, r₁, Φ, c, hΩ₁o, hp₀₁, hΩ₁sub, hr₁, hΦ_an, hc_an, hΦ0, hΦ_prop⟩ :=
    s32b1_one_side_darboux hS2a hS2b0 F hRel.overlap_open Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀
      hΩsub hΩbar_sub hp₀ hPaired ab1 ab2 z ab1' ab2' z' i j hIn_i hIn_j hMap0
  have hΦ_an' : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω₁ ×ˢ Metric.ball y_s r₁) := hΦ_an
  have hc_an' : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => c q.1 q.2) (Ω₁ ×ˢ Metric.ball y_s r₁) := hc_an
  have hΦ0' : Φ p₀ y_s = conjVec u_s := hΦ0
  have hΦ_prop' : ∀ p ∈ Ω₁, ∀ y ∈ Metric.ball y_s r₁,
      AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
      c p y ≠ 0 ∧ ∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v := hΦ_prop
  have hBarChart : ∃ (Ω₂ : Set (H1PassiveParameterV1 k)) (r₂ : ℝ)
      (Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt) (c_bar : H1PassiveParameterV1 k → P9Pt → ℂ),
      IsOpen Ω₂ ∧ p₀bar ∈ Ω₂ ∧ Ω₂ ⊆ Ωbar_m ∧ 0 < r₂ ∧
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar q.1 q.2) (Ω₂ ×ˢ Metric.ball u_s r₂) ∧
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => c_bar q.1 q.2) (Ω₂ ×ˢ Metric.ball u_s r₂) ∧
      Φ_bar p₀bar u_s = conjVec y_s ∧
      (∀ pbar ∈ Ω₂, ∀ u ∈ Metric.ball u_s r₂,
        AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
          (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (j, u) (i, Φ_bar pbar u) ∧
        c_bar pbar u ≠ 0 ∧
        ∀ w : P9Pt, p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u w) = c_bar pbar u * p81ContactForm u w) ∧
      (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig → ab1' = ab1 → ab2' = ab2 → z' = z → i = j →
        r₂ = r₁ ∧ Φ_bar = Φ ∧ c_bar = c) := by
    by_cases hSelf : p₀bar = p₀ ∧ J_aff_orig_bar = J_aff_orig ∧ ab1' = ab1 ∧ ab2' = ab2 ∧ z' = z ∧ i = j
    · rcases hSelf with ⟨hp_eq, hJ_eq, h1, h2, h3, hij⟩
      have hyu : u_s = y_s := by dsimp only [u_s, y_s]; rw [hp_eq, h1, h2, h3, hij]
      refine ⟨Ω₁ ∩ Ωbar_m, r₁, Φ, c, hΩ₁o.inter (hPaired.1.preimage s32b1_conjParam_cont),
        ⟨hp_eq.symm ▸ hp₀₁, hp₀bar_mem⟩, fun _ h => h.2, hr₁,
        hΦ_an'.mono (by rw [hyu]; exact Set.prod_mono (fun _ h => h.1) subset_rfl),
        hc_an'.mono (by rw [hyu]; exact Set.prod_mono (fun _ h => h.1) subset_rfl),
        by rw [hp_eq, hyu, hΦ0', hyu],
        fun pbar hpbar u hu => by have hP := hΦ_prop' pbar hpbar.1 u (hyu ▸ hu); simpa [hJ_eq, ← hij] using hP,
        fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨Ω₂, r₂, Φ_bar, c_bar, hΩ₂o, hp₀₂, hΩ₂sub, hr₂, hΦb_an, hcb_an, hΦb0, hΦb_prop⟩ :=
        s32b1_one_side_darboux hS2a hS2b0 F hRel.overlap_open Ωbar_m ρ_base J_aff_orig_bar J_aff_orig p₀bar
          hΩbar_sub (by rwa [hInvPre]) hp₀bar_mem hPairedBar ab1' ab2' z' ab1 ab2 z j i hIn_j
          (by simpa [p₀bar, s32b1_conjParam_invol] using hIn_i)
          (by simpa [p₀bar, s32b1_conjParam_invol] using hMap0bar)
      exact ⟨Ω₂, r₂, Φ_bar, c_bar, hΩ₂o, hp₀₂, hΩ₂sub, hr₂, hΦb_an, hcb_an,
        by simpa [p₀bar, s32b1_conjParam_invol] using hΦb0, hΦb_prop,
        fun a b c' d e f => (hSelf ⟨a, b, c', d, e, f⟩).elim⟩
  obtain ⟨Ω₂, r₂, Φ_bar, c_bar, hΩ₂o, hp₀₂, hΩ₂sub, hr₂, hΦb_an, hcb_an, hΦb0, hΦb_prop, hBarSelf⟩ := hBarChart
  -- Step 2: Shrink to `(Ω_mid, r_mid)` where `Φ` maps into `conjVec⁻¹(ball u_s r₂)`,
  -- `Φ_bar` maps into `conjVec⁻¹(ball y_s r₁)`, and moving sky points stay inside the balls.
  have hMapEv1 : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 p₀ ×ˢ 𝓝 y_s,
      q.1 ∈ Ω₁ ∧ q.2 ∈ Metric.ball y_s r₁ ∧ conjVec (Φ q.1 q.2) ∈ Metric.ball u_s r₂ := by
    rw [← nhds_prod_eq]
    have hCont1 : ContinuousAt (fun q : H1PassiveParameterV1 k × P9Pt => conjVec (Φ q.1 q.2)) (p₀, y_s) :=
      s32b1_conjVec_cont.continuousAt.comp (hΦ_an' (p₀, y_s) ⟨hp₀₁, Metric.mem_ball_self hr₁⟩).continuousAt
    have hIn1 : conjVec (Φ p₀ y_s) ∈ Metric.ball u_s r₂ := by
      rw [hΦ0', s32b1_conjVec_invol]; exact Metric.mem_ball_self hr₂
    filter_upwards [(hΩ₁o.prod Metric.isOpen_ball).mem_nhds ⟨hp₀₁, Metric.mem_ball_self hr₁⟩,
      hCont1.eventually (Metric.isOpen_ball.mem_nhds hIn1)] with q h1 h2 using ⟨h1.1, h1.2, h2⟩
  obtain ⟨P1, hP1, Q1, hQ1, hPQ1⟩ := Filter.eventually_prod_iff.mp hMapEv1
  obtain ⟨r_m1, hr_m1, hB1⟩ := Metric.mem_nhds_iff.mp hQ1
  have hMapEv2 : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 p₀bar ×ˢ 𝓝 u_s,
      q.1 ∈ Ω₂ ∧ q.2 ∈ Metric.ball u_s r₂ ∧ conjVec (Φ_bar q.1 q.2) ∈ Metric.ball y_s r₁ := by
    rw [← nhds_prod_eq]
    have hCont2 : ContinuousAt (fun q : H1PassiveParameterV1 k × P9Pt => conjVec (Φ_bar q.1 q.2)) (p₀bar, u_s) :=
      s32b1_conjVec_cont.continuousAt.comp (hΦb_an (p₀bar, u_s) ⟨hp₀₂, Metric.mem_ball_self hr₂⟩).continuousAt
    have hIn2 : conjVec (Φ_bar p₀bar u_s) ∈ Metric.ball y_s r₁ := by
      rw [hΦb0, s32b1_conjVec_invol]; exact Metric.mem_ball_self hr₁
    filter_upwards [(hΩ₂o.prod Metric.isOpen_ball).mem_nhds ⟨hp₀₂, Metric.mem_ball_self hr₂⟩,
      hCont2.eventually (Metric.isOpen_ball.mem_nhds hIn2)] with q h1 h2 using ⟨h1.1, h1.2, h2⟩
  obtain ⟨P2, hP2, Q2, hQ2, hPQ2⟩ := Filter.eventually_prod_iff.mp hMapEv2
  obtain ⟨r_m2, hr_m2, hB2⟩ := Metric.mem_nhds_iff.mp hQ2
  let r_mid : ℝ := min (min r_m1 r₁) (min r_m2 r₂)
  have hr_mid : 0 < r_mid := lt_min (lt_min hr_m1 hr₁) (lt_min hr_m2 hr₂)
  have hr_mid_le1 : r_mid ≤ r₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_mid_le2 : r_mid ≤ r₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hSky1 := s32b1_moving_sky_pt_cont hRel (hPcore hp₀_core) ab1 ab2 z i hIn_i
  have hSky2 := s32b1_moving_sky_pt_cont hRel (hPcore hp₀bar_core) ab1' ab2' z' j hIn_j
  have hEvSky1 : ∀ᶠ p in 𝓝 p₀,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∈ Metric.ball y_s r_mid :=
    hSky1.1.and (hSky1.2.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_mid)))
  have hEvSky2 : ∀ᶠ pbar in 𝓝 p₀bar,
      AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') j ∧
      atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') j ∈ Metric.ball u_s r_mid :=
    hSky2.1.and (hSky2.2.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_mid)))
  let Ω_mid_raw : Set (H1PassiveParameterV1 k) :=
    Ω₁ ∩ interior {p | P1 p} ∩
      interior {p | AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∈ Metric.ball y_s r_mid} ∩
      h4ConjParamV1 ⁻¹' (Ω₂ ∩ interior {pbar | P2 pbar} ∩
        interior {pbar | AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') j ∧
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') j ∈ Metric.ball u_s r_mid})
  obtain ⟨Ω_mid, hΩ_mid_o, hp₀_mid, hΩ_mid_sub_raw, hΩ_mid_sym⟩ := s32b1_sym_open p₀ Ω_mid_raw
    (((hΩ₁o.inter isOpen_interior).inter isOpen_interior).inter
      (((hΩ₂o.inter isOpen_interior).inter isOpen_interior).preimage s32b1_conjParam_cont))
    ⟨⟨⟨hp₀₁, mem_interior_iff_mem_nhds.mpr hP1⟩, mem_interior_iff_mem_nhds.mpr hEvSky1⟩,
     ⟨⟨hp₀₂, mem_interior_iff_mem_nhds.mpr hP2⟩, mem_interior_iff_mem_nhds.mpr hEvSky2⟩⟩
  have hΩ_mid_sub1 : Ω_mid ⊆ Ω₁ := fun p hp => (hΩ_mid_sub_raw hp).1.1.1
  have hΩ_mid_bar_sub2 : h4ConjParamV1 ⁻¹' Ω_mid ⊆ Ω₂ := fun pbar hpbar => by
    simpa [Set.mem_preimage, s32b1_conjParam_invol] using (hΩ_mid_sub_raw hpbar).2.1.1
  -- Step 3: Identity-Theorem mutual inversion on BOTH sides!
  have hInv1 := s32b1_mutual_inv_one_side hS2a F Ω_m Ω_mid ρ_base J_aff_orig J_aff_orig_bar
    hΩsub hΩbar_sub (fun _ h => hΩ₁sub (hΩ_mid_sub1 h)) hΩ_mid_o hPaired ab1 ab2 z i j y_s u_s r_mid r₂ hr_mid
    Φ Φ_bar c c_bar
    (hΦ_an'.mono (Set.prod_mono hΩ_mid_sub1 (Metric.ball_subset_ball hr_mid_le1)))
    (hΦb_an.mono (Set.prod_mono hΩ_mid_bar_sub2 subset_rfl))
    (fun p hp y hy => (hPQ1 (interior_subset (hΩ_mid_sub_raw hp).1.1.2)
      (hB1 (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hy))).2.2)
    (fun p hp => interior_subset (s := {p : H1PassiveParameterV1 k | AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i ∈ Metric.ball y_s r_mid}) (hΩ_mid_sub_raw hp).1.2)
    (fun p hp y hy => ⟨(hΦ_prop' p (hΩ_mid_sub1 hp) y (Metric.ball_subset_ball hr_mid_le1 hy)).1,
      (hΦ_prop' p (hΩ_mid_sub1 hp) y (Metric.ball_subset_ball hr_mid_le1 hy)).2.2⟩)
    (fun pbar hpbar u hu => ⟨(hΦb_prop pbar (hΩ_mid_bar_sub2 hpbar) u hu).1,
      (hΦb_prop pbar (hΩ_mid_bar_sub2 hpbar) u hu).2.2⟩)
  have hInv2 := s32b1_mutual_inv_one_side hS2a F Ωbar_m (h4ConjParamV1 ⁻¹' Ω_mid) ρ_base J_aff_orig_bar J_aff_orig
    hΩbar_sub (by rwa [hInvPre]) (fun _ h => hΩ₂sub (hΩ_mid_bar_sub2 h)) (hΩ_mid_o.preimage s32b1_conjParam_cont)
    hPairedBar ab1' ab2' z' j i u_s y_s r_mid r₁ hr_mid Φ_bar Φ c_bar c
    (hΦb_an.mono (Set.prod_mono hΩ_mid_bar_sub2 (Metric.ball_subset_ball hr_mid_le2)))
    (hΦ_an'.mono (Set.prod_mono (fun p hp => hΩ_mid_sub1 (by simpa [Set.mem_preimage, s32b1_conjParam_invol] using hp)) subset_rfl))
    (fun pbar hpbar u hu => (hPQ2 (interior_subset (s := {pbar | P2 pbar})
      (by simpa [Set.mem_preimage, s32b1_conjParam_invol] using (hΩ_mid_sub_raw hpbar).2.1.2))
      (hB2 (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu))).2.2)
    (fun pbar hpbar => interior_subset (s := {pbar : H1PassiveParameterV1 k | AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') j ∧
      atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') j ∈ Metric.ball u_s r_mid})
      (by simpa [Set.mem_preimage, s32b1_conjParam_invol] using (hΩ_mid_sub_raw hpbar).2.2))
    (fun pbar hpbar u hu => ⟨(hΦb_prop pbar (hΩ_mid_bar_sub2 hpbar) u (Metric.ball_subset_ball hr_mid_le2 hu)).1,
      (hΦb_prop pbar (hΩ_mid_bar_sub2 hpbar) u (Metric.ball_subset_ball hr_mid_le2 hu)).2.2⟩)
    (fun p hp y hy =>
      have hp1 : p ∈ Ω₁ := hΩ_mid_sub1 (by simpa [Set.mem_preimage, s32b1_conjParam_invol] using hp)
      ⟨(hΦ_prop' p hp1 y hy).1, (hΦ_prop' p hp1 y hy).2.2⟩)
  -- Step 4: Paired 4-tube contact quantization via `s32b1_paired_quant_core`!
  let P_self : Prop := p₀bar = p₀ ∧ J_aff_orig_bar = J_aff_orig ∧ ab1' = ab1 ∧ ab2' = ab2 ∧ z' = z ∧ i = j
  obtain ⟨Ω_q1, Ω_q2, r_in1, r_src_in1, r_in2, r_src_in2,
      U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar,
      kQ, kInv, kQ_bar, kInv_bar,
      hΩq1_o, hp₀_q1, hΩq1_sub, hΩq2_o, hp₀_q2, hΩq2_sub,
      hr_in1, _, hr_src_in1, _, hr_in2, _, hr_src_in2, _,
      hUsrc_o, hUsrc_c, hUsrc_sub, hUtgt_o, hUtgt_c, hUtgt_sub,
      hUrev_o, hUrev_c, hUrev_sub, hUinv_o, hUinv_c, hUinv_sub, hUinv_cov, hUrev_cov,
      hUsrc2_o, hUsrc2_c, hUsrc2_sub, hUtgt2_o, hUtgt2_c, hUtgt2_sub,
      hUrev2_o, hUrev2_c, hUrev2_sub, hUinv2_o, hUinv2_c, hUinv2_sub, hUinv2_cov, hUrev2_cov,
      ⟨hQ1_pt, hAnQ1, hAnInv1⟩, ⟨hQ2_pt, hAnQ2, hAnInv2⟩, hQ2Self⟩ :=
    s32b1_paired_quant_core hS2a Ω_mid p₀ y_s u_s r_mid Φ Φ_bar c c_bar P_self
      hΩ_mid_o hp₀_mid hr_mid hΩ_mid_sym
      (fun ⟨hp_eq, hJ_eq, h1, h2, h3, hij⟩ => by
        obtain ⟨_, hΦe, hce⟩ := hBarSelf hp_eq hJ_eq h1 h2 h3 hij
        exact ⟨hp_eq, by dsimp only [u_s, y_s]; rw [hp_eq, h1, h2, h3, hij], hΦe, hce⟩)
      (hΦ_an'.mono (Set.prod_mono hΩ_mid_sub1 (Metric.ball_subset_ball hr_mid_le1)))
      (hΦb_an.mono (Set.prod_mono hΩ_mid_bar_sub2 (Metric.ball_subset_ball hr_mid_le2)))
      (hc_an'.mono (Set.prod_mono hΩ_mid_sub1 (Metric.ball_subset_ball hr_mid_le1)))
      (hcb_an.mono (Set.prod_mono hΩ_mid_bar_sub2 (Metric.ball_subset_ball hr_mid_le2)))
      hΦ0' hΦb0
      (hΦ_prop' p₀ hp₀₁ y_s (Metric.mem_ball_self hr₁)).2.1
      (hΦb_prop p₀bar hp₀₂ u_s (Metric.mem_ball_self hr₂)).2.1
      (fun p hp y hy => (hΦ_prop' p (hΩ_mid_sub1 hp) y (Metric.ball_subset_ball hr_mid_le1 hy)).2.2)
      (fun pbar hpbar u hu => (hΦb_prop pbar (hΩ_mid_bar_sub2 hpbar) u (Metric.ball_subset_ball hr_mid_le2 hu)).2.2)
      (fun p hp y hy => (hInv1 p hp y hy).1)
      (fun pbar hpbar u hu => (hInv2 pbar hpbar u hu).1)
  -- Step 5: Torsor tubes for `UOp i` and `UOp j` (reusing verbatim when `P_self`!)
  have hAt0 := (F.base.fibre p₀ (F.param_subset (hΩsub hp₀))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hy_s_U : y_s ∈ (O p₀.1 p₀.2).UY i := (hAt0.2.1 i _).2 (hAt0.2.2.2.2.1 _ i hIn_i)
  obtain ⟨Ω_t1, r_t1, hΩt1_o, hp₀_t1, _, hr_t1, hT1⟩ := s32b1_torsor_tube F p₀ (hΩsub hp₀) i y_s hy_s_U
  have hT2Data : ∃ (Ω_t2 : Set (H1PassiveParameterV1 k)) (r_t2 : ℝ),
      IsOpen Ω_t2 ∧ p₀bar ∈ Ω_t2 ∧ 0 < r_t2 ∧
      (∀ pbar ∈ Ω_t2, Metric.ball u_s r_t2 ⊆ (O pbar.1 pbar.2).UY j ∧
        h2ConicTube (p9ToH2Pt u_s) r_t2 ⊆ (O pbar.1 pbar.2).UOp j) ∧
      (P_self → r_t2 = r_t1) := by
    by_cases hSelf : P_self
    · rcases hSelf with ⟨hp_eq, _, h1, h2, h3, hij⟩
      have hyu : u_s = y_s := by dsimp only [u_s, y_s]; rw [hp_eq, h1, h2, h3, hij]
      exact ⟨Ω_t1, r_t1, hΩt1_o, hp_eq.symm ▸ hp₀_t1, hr_t1,
        fun pbar hpbar => by rw [hyu, ← hij]; exact hT1 pbar hpbar, fun _ => rfl⟩
    · have hAt0bar := (F.base.fibre p₀bar (F.param_subset (hΩbar_sub hp₀bar_mem))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      have hu_s_U : u_s ∈ (O p₀bar.1 p₀bar.2).UY j := (hAt0bar.2.1 j _).2 (hAt0bar.2.2.2.2.1 _ j hIn_j)
      obtain ⟨Ω_t2, r_t2, hΩt2_o, hp₀_t2, _, hr_t2, hT2⟩ := s32b1_torsor_tube F p₀bar (hΩbar_sub hp₀bar_mem) j u_s hu_s_U
      exact ⟨Ω_t2, r_t2, hΩt2_o, hp₀_t2, hr_t2, hT2, fun h => (hSelf h).elim⟩
  obtain ⟨Ω_t2, r_t2, hΩt2_o, hp₀_t2, hr_t2, hT2, hT2Self⟩ := hT2Data
  -- Step 6: Assemble final `(Ω_loc, r_big, r_big_bar)` opaquely and discharge all conjuncts!
  obtain ⟨Ω_loc, hΩ_loc_o, hp₀_loc, hΩ_loc_sub_raw, hΩ_loc_sym⟩ := s32b1_sym_open p₀
    (Ω_mid ∩ Ω_q1 ∩ Ω_t1 ∩ h4ConjParamV1 ⁻¹' (Ω_q2 ∩ Ω_t2))
    (((hΩ_mid_o.inter hΩq1_o).inter hΩt1_o).inter ((hΩq2_o.inter hΩt2_o).preimage s32b1_conjParam_cont))
    ⟨⟨⟨hp₀_mid, hp₀_q1⟩, hp₀_t1⟩, ⟨hp₀_q2, hp₀_t2⟩⟩
  have hΩ_loc_sub_mid : Ω_loc ⊆ Ω_mid := fun p hp => (hΩ_loc_sub_raw hp).1.1.1
  have hΩ_loc_sub_q1 : Ω_loc ⊆ Ω_q1 := fun p hp => (hΩ_loc_sub_raw hp).1.1.2
  have hΩ_loc_sub_t1 : Ω_loc ⊆ Ω_t1 := fun p hp => (hΩ_loc_sub_raw hp).1.2
  have hΩ_loc_bar_sub_q2 : h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ω_q2 := fun pbar hpbar => by
    simpa [Set.mem_preimage, s32b1_conjParam_invol] using (hΩ_loc_sub_raw hpbar).2.1
  have hΩ_loc_bar_sub_t2 : h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ω_t2 := fun pbar hpbar => by
    simpa [Set.mem_preimage, s32b1_conjParam_invol] using (hΩ_loc_sub_raw hpbar).2.2
  have hΩ_loc_bar_sub_mid : h4ConjParamV1 ⁻¹' Ω_loc ⊆ h4ConjParamV1 ⁻¹' Ω_mid := fun _ h => hΩ_loc_sub_mid h
  obtain ⟨r_big, r_big_bar, hr_big, hr_big_bar, hrb_le_in1, hrb_le_src2, hrb_le_t1, hrb_le_mid,
      hrbb_le_in2, hrbb_le_src1, hrbb_le_t2, hrbb_le_mid, hr_self⟩ :
      ∃ r_big r_big_bar : ℝ, 0 < r_big ∧ 0 < r_big_bar ∧
        r_big ≤ r_in1 ∧ r_big ≤ r_src_in2 ∧ r_big ≤ r_t1 ∧ r_big ≤ r_mid ∧
        r_big_bar ≤ r_in2 ∧ r_big_bar ≤ r_src_in1 ∧ r_big_bar ≤ r_t2 ∧ r_big_bar ≤ r_mid ∧
        (P_self → r_big_bar = r_big) :=
    ⟨min r_in1 (min r_src_in2 (min r_t1 r_mid)), min r_in2 (min r_src_in1 (min r_t2 r_mid)),
      lt_min hr_in1 (lt_min hr_src_in2 (lt_min hr_t1 hr_mid)),
      lt_min hr_in2 (lt_min hr_src_in1 (lt_min hr_t2 hr_mid)),
      min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
      min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
      fun h => by obtain ⟨hrin, hrsrc, _⟩ := hQ2Self h; rw [hrin, hrsrc, hT2Self h]⟩
  have hPt1 : ∀ p ∈ Ω_loc, Metric.ball y_s r_big ⊆ (O p.1 p.2).UY i ∧ h2ConicTube (p9ToH2Pt y_s) r_big ⊆ (O p.1 p.2).UOp i ∧
      ∀ y ∈ Metric.ball y_s r_big,
        AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
        AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
          (conjCalibratedAffineHom (J_aff_orig_bar (h4ConjParamV1 p))).Vtgt
          (conjCalibratedAffineHom (J_aff_orig_bar (h4ConjParamV1 p))).fInv (i, y) (j, Φ p y) ∧
        c p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v) ∧
        conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (Φ p y))) = y ∧ star (c_bar (h4ConjParamV1 p) (conjVec (Φ p y))) * c p y = 1 := by
    intro p hp
    refine ⟨(Metric.ball_subset_ball hrb_le_t1).trans (hT1 p (hΩ_loc_sub_t1 hp)).1,
      (s32b1_h2ConicTube_mono hrb_le_t1).trans (hT1 p (hΩ_loc_sub_t1 hp)).2, fun y hy => ?_⟩
    have hP := hΦ_prop' p (hΩ_mid_sub1 (hΩ_loc_sub_mid hp)) y (Metric.ball_subset_ball (hrb_le_mid.trans hr_mid_le1) hy)
    have hI := hInv1 p (hΩ_loc_sub_mid hp) y (Metric.ball_subset_ball hrb_le_mid hy)
    exact ⟨hP.1, hI.2.1, hP.2.1, hP.2.2, hI.1, hI.2.2⟩
  have hPt2 : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_loc,
      Metric.ball u_s r_big_bar ⊆ (O pbar.1 pbar.2).UY j ∧ h2ConicTube (p9ToH2Pt u_s) r_big_bar ⊆ (O pbar.1 pbar.2).UOp j ∧
      ∀ u ∈ Metric.ball u_s r_big_bar,
        AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (j, u) (i, Φ_bar pbar u) ∧
        AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
          (conjCalibratedAffineHom (J_aff_orig (h4ConjParamV1 pbar))).Vtgt
          (conjCalibratedAffineHom (J_aff_orig (h4ConjParamV1 pbar))).fInv (j, u) (i, Φ_bar pbar u) ∧
        c_bar pbar u ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u v) = c_bar pbar u * p81ContactForm u v) ∧
        conjVec (Φ (h4ConjParamV1 pbar) (conjVec (Φ_bar pbar u))) = u ∧ star (c (h4ConjParamV1 pbar) (conjVec (Φ_bar pbar u))) * c_bar pbar u = 1 := by
    intro pbar hpbar
    refine ⟨(Metric.ball_subset_ball hrbb_le_t2).trans (hT2 pbar (hΩ_loc_bar_sub_t2 hpbar)).1,
      (s32b1_h2ConicTube_mono hrbb_le_t2).trans (hT2 pbar (hΩ_loc_bar_sub_t2 hpbar)).2, fun u hu => ?_⟩
    have hP := hΦb_prop pbar (hΩ_mid_bar_sub2 (hΩ_loc_bar_sub_mid hpbar)) u (Metric.ball_subset_ball (hrbb_le_mid.trans hr_mid_le2) hu)
    have hI := hInv2 pbar (hΩ_loc_bar_sub_mid hpbar) u (Metric.ball_subset_ball hrbb_le_mid hu)
    exact ⟨hP.1, hI.2.1, hP.2.1, hP.2.2, hI.1, hI.2.2⟩
  clear hS2a hS2b0 hSkyBridge hPaired hPairedBar hRel hSky1 hSky2 hPQ1 hPQ2 hMapEv1 hMapEv2 hEvSky1 hEvSky2 hInv1 hInv2 hT1 hT2 hΦ_prop hΦ_prop' hΦb_prop
  refine ⟨Ω_loc, r_big, r_big_bar, Φ, Φ_bar, c, c_bar,
    U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar,
    kQ, kInv, kQ_bar, kInv_bar,
    hΩ_loc_o, hp₀_loc, fun p hp => hΩ₁sub (hΩ_mid_sub1 (hΩ_loc_sub_mid hp)), hΩ_loc_sym,
    fun h1 h2 h3 h4 h5 h6 => by
      obtain ⟨_, hΦe, hce⟩ := hBarSelf h1 h2 h3 h4 h5 h6
      obtain ⟨_, _, hu1, hu2, hu3, hu4, hkq, hki⟩ := hQ2Self ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨hr_self ⟨h1, h2, h3, h4, h5, h6⟩, hΦe, hce, hu1, hu2, hu3, hu4, hkq, hki⟩,
    hr_big, hr_big_bar,
    hΦ_an'.mono (Set.prod_mono (fun p hp => hΩ_mid_sub1 (hΩ_loc_sub_mid hp)) (Metric.ball_subset_ball (hrb_le_mid.trans hr_mid_le1))),
    hΦb_an.mono (Set.prod_mono (fun pbar hpbar => hΩ_mid_bar_sub2 (hΩ_loc_bar_sub_mid hpbar)) (Metric.ball_subset_ball (hrbb_le_mid.trans hr_mid_le2))),
    hc_an'.mono (Set.prod_mono (fun p hp => hΩ_mid_sub1 (hΩ_loc_sub_mid hp)) (Metric.ball_subset_ball (hrb_le_mid.trans hr_mid_le1))),
    hcb_an.mono (Set.prod_mono (fun pbar hpbar => hΩ_mid_bar_sub2 (hΩ_loc_bar_sub_mid hpbar)) (Metric.ball_subset_ball (hrbb_le_mid.trans hr_mid_le2))),
    hΦ0', hΦb0, hPt1, hPt2,
    hUsrc_o, hUsrc_c, hUsrc_sub, hUtgt_o, hUtgt_c, hUtgt_sub, hUrev_o, hUrev_c, hUrev_sub, hUinv_o, hUinv_c, hUinv_sub,
    (s32b1_h2ConicTube_mono hrb_le_in1).trans hUinv_cov, (s32b1_h2ConicTube_mono hrbb_le_src1).trans hUrev_cov,
    hUsrc2_o, hUsrc2_c, hUsrc2_sub, hUtgt2_o, hUtgt2_c, hUtgt2_sub, hUrev2_o, hUrev2_c, hUrev2_sub, hUinv2_o, hUinv2_c, hUinv2_sub,
    (s32b1_h2ConicTube_mono hrbb_le_in2).trans hUinv2_cov, (s32b1_h2ConicTube_mono hrb_le_src2).trans hUrev2_cov,
    fun p hp => hQ1_pt p (hΩ_loc_sub_q1 hp),
    fun Ω'' V_src V_tgt m P hO hSub => hAnQ1 Ω'' V_src V_tgt m P hO (hSub.trans hΩ_loc_sub_q1),
    fun Ω'' V_tgt V_rev m P hO hSub => hAnInv1 Ω'' V_tgt V_rev m P hO (hSub.trans hΩ_loc_sub_q1),
    fun pbar hpbar => hQ2_pt pbar (hΩ_loc_bar_sub_q2 hpbar),
    fun Ω'' V_src V_tgt m P hO hSub => hAnQ2 Ω'' V_src V_tgt m P hO (hSub.trans hΩ_loc_bar_sub_q2),
    fun Ω'' V_tgt V_rev m P hO hSub => hAnInv2 Ω'' V_tgt V_rev m P hO (hSub.trans hΩ_loc_bar_sub_q2)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
