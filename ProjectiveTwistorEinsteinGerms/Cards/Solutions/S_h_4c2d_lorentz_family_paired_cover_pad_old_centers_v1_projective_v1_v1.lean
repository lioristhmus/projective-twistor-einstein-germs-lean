module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4b2a (`S_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1_v1`)

Builds a finite `h4ConjParamV1`-paired ball cover `(Ω_raw, Ω_mid)` of compact `K_sym` inside `Ω₀`
with radii `< ε_ov` (`s3-4b1a` Clause 3), uniformly pads all charts to `n = ∏ n_raw` via `s3-4b1b`
(preserving literal self-conjugacy, `∀ Ω''` chart shrinking, B8, base-map identity, and closed
sky-cores `InCore`), and verifies all-pairs `F.base.opParent` coverage on every `Ω_raw m₁ ∩ Ω_raw m₂`
via `s3-4b1a` Clause (3) and `s3-4a1a2` Clause (1d).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Conjugation Isometry, Atlas, and Phase Helpers -/

private lemma s34pc_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma s34pc_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s34pc_conjVec_invol p.1) (star_star p.2)

private lemma s34pc_h4ConjParam_dist {k : ℕ} (p q : H1PassiveParameterV1 k) :
    dist (h4ConjParamV1 p) (h4ConjParamV1 q) = dist p q := by
  simp only [h4ConjParamV1, Prod.dist_eq, dist_pi_def, conjVec, Complex.star_def,
    Complex.dist_conj_conj, Complex.nndist_conj_conj]

private lemma s34pc_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  Isometry.continuous (isometry_iff_dist_eq.mpr s34pc_h4ConjParam_dist)

private lemma s34pc_h4ConjParam_ball {k : ℕ} (c : H1PassiveParameterV1 k) (r : ℝ) :
    h4ConjParamV1 ⁻¹' Metric.ball c r = Metric.ball (h4ConjParamV1 c) r := by
  ext p; simp only [Set.mem_preimage, Metric.mem_ball]
  rw [← s34pc_h4ConjParam_dist p (h4ConjParamV1 c), s34pc_h4ConjParam_invol]

private lemma s34pc_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34pc_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private lemma s34pc_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s34pc_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s34pc_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]

private lemma s34pc_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private lemma s34pc_f1ConjPhaseSet_sector {U : Set F1PhasePt} (hUs : U ⊆ f1ConicSector) :
    f1ConjPhaseSet U ⊆ f1ConicSector := fun _ hq => star_ne_zero.mp (hUs hq)

/-! ### Section 2: Finite Paired Ball Cover of Compact `K_sym` -/

private lemma s34pc_paired_ball_cover {k : ℕ}
    {K_sym : Set (H1PassiveParameterV1 k)} (hK : IsCompact K_sym)
    (radOf : H1PassiveParameterV1 k → ℝ) (hrad_pos : ∀ p ∈ K_sym, 0 < radOf p) :
    ∃ (N_real N_pair : ℕ)
      (cR : Fin N_real → H1PassiveParameterV1 k) (rR : Fin N_real → ℝ)
      (cP : Fin N_pair → H1PassiveParameterV1 k) (rP : Fin N_pair → ℝ),
      (∀ l, cR l ∈ K_sym ∧ h4ConjParamV1 (cR l) = cR l ∧ 0 < rR l ∧ rR l ≤ radOf (cR l)) ∧
      (∀ s, cP s ∈ K_sym ∧ h4ConjParamV1 (cP s) ≠ cP s ∧ 0 < rP s ∧
        rP s ≤ radOf (cP s) ∧ rP s ≤ dist (cP s) (h4ConjParamV1 (cP s)) / 2) ∧
      K_sym ⊆ (⋃ l : Fin N_real, Metric.ball (cR l) (rR l / 2)) ∪
        (⋃ s : Fin N_pair, Metric.ball (cP s) (rP s / 2) ∪
          Metric.ball (h4ConjParamV1 (cP s)) (rP s / 2)) := by
  have hFix_cl : IsClosed {p : H1PassiveParameterV1 k | h4ConjParamV1 p = p} :=
    isClosed_eq s34pc_h4ConjParam_cont continuous_id
  have hKreal : IsCompact (K_sym ∩ {p | h4ConjParamV1 p = p}) := hK.inter_right hFix_cl
  obtain ⟨sR, hsR_sub, hsR_cov⟩ := hKreal.elim_nhds_subcover (fun p => Metric.ball p (radOf p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hrad_pos p hp.1)))
  let eR := sR.equivFin
  let cR : Fin sR.card → H1PassiveParameterV1 k := fun l => (eR.symm l).1
  let rR : Fin sR.card → ℝ := fun l => radOf (cR l)
  have hcR : ∀ l, cR l ∈ K_sym ∧ h4ConjParamV1 (cR l) = cR l ∧ 0 < rR l ∧ rR l ≤ radOf (cR l) := by
    intro l; have hm := hsR_sub _ (eR.symm l).2; exact ⟨hm.1, hm.2, hrad_pos _ hm.1, le_rfl⟩
  let U_real : Set (H1PassiveParameterV1 k) := ⋃ l : Fin sR.card, Metric.ball (cR l) (rR l / 2)
  have hKoff : IsCompact (K_sym \ U_real) := hK.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hoff_ne : ∀ p ∈ K_sym \ U_real, h4ConjParamV1 p ≠ p := by
    intro p ⟨hpK, hpU⟩ heq
    rcases Set.mem_iUnion₂.mp (hsR_cov ⟨hpK, heq⟩) with ⟨q, hq, hpB⟩
    exact hpU (Set.mem_iUnion.mpr ⟨eR ⟨q, hq⟩, by simpa only [cR, rR, Equiv.symm_apply_apply] using hpB⟩)
  let rOff : H1PassiveParameterV1 k → ℝ := fun p => min (radOf p) (dist p (h4ConjParamV1 p) / 2)
  have hrOff_pos : ∀ p ∈ K_sym \ U_real, 0 < rOff p := fun p hp =>
    lt_min (hrad_pos p hp.1) (half_pos (dist_pos.mpr (hoff_ne p hp).symm))
  obtain ⟨sP, hsP_sub, hsP_cov⟩ := hKoff.elim_nhds_subcover (fun p => Metric.ball p (rOff p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hrOff_pos p hp)))
  let eP := sP.equivFin
  let cP : Fin sP.card → H1PassiveParameterV1 k := fun s => (eP.symm s).1
  let rP : Fin sP.card → ℝ := fun s => rOff (cP s)
  refine ⟨sR.card, sP.card, cR, rR, cP, rP, hcR, ?_, ?_⟩
  · intro s; have hm := hsP_sub _ (eP.symm s).2
    exact ⟨hm.1, hoff_ne _ hm, hrOff_pos _ hm, min_le_left _ _, min_le_right _ _⟩
  · intro p hpK
    by_cases hpU : p ∈ U_real
    · exact Or.inl hpU
    · rcases Set.mem_iUnion₂.mp (hsP_cov ⟨hpK, hpU⟩) with ⟨q, hq, hpB⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨eP ⟨q, hq⟩, Or.inl (by simpa only [cP, rP, Equiv.symm_apply_apply] using hpB)⟩)

/-! ### Section 3: Bundled Chart Structure, Single-Side Predicate, and All-Pairs `opParent` -/

private structure S34PCChart {k : ℕ} {ι : Type} (n : ℕ) where
  center : H1PassiveParameterV1 k
  rad : ℝ
  ref : Fin n → ι
  chartSwap : Fin n → Fin n
  R : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)
  h_to : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n)
  h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι
  J_aff_orig : H1PassiveParameterV1 k → CalibratedAffineHom ι ι
  J_aff : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)
  U_tgt : Fin n → Set F1PhasePt
  U_sq : Fin n → Set F1PhasePt
  U_ov : Fin n → Fin n → Set F1PhasePt
  JOp : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym
  TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym
  ZOp : H1PassiveParameterV1 k → Fin n → F1ZSym
  jMod : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n)
  V_mod : Fin n → Set H3ModQ
  V_mid : Fin n → Set H3ModQ
  V_sq : Fin n → Set H3ModQ
  q0 : Fin n → ℂ × ℂ
  rZ : ℝ
  rTh : ℝ
  ρ_base : ℝ
  phi_st : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt
  straight : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym
  iso : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  isoInv : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  τ_J : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  InCore : H1PassiveParameterV1 k → Fin n → Bool → Bool → ℂ × ℂ → Prop

private def S34PCSideProp {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (Ω_s : Set (H1PassiveParameterV1 k)) (ε_ov : ℝ)
    {n : ℕ} (C C' : S34PCChart (k := k) (ι := ι) n) : Prop :=
  (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_s →
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' C.ρ_base n C.ref C'.ref
      C.chartSwap C'.chartSwap C.R C'.R C.h_to C'.h_to C.h_from
      C.J_aff_orig C'.J_aff_orig C.J_aff C'.J_aff C.U_tgt C'.U_tgt C.U_sq C'.U_sq C.U_ov
      C.JOp C'.JOp C.TOp C.ZOp C'.ZOp C.jMod C'.jMod C.comp
      C.V_mod C'.V_mod C.V_mid C'.V_mid C.V_sq C.q0 C.rZ C.rTh
      C.phi_st C.straight C.iso C.isoInv C'.isoInv C.τ_J C'.τ_J) ∧
  (∀ p ∈ Ω_s, (C.J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
    (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
  (∀ p ∈ Ω_s, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
    AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (C.ref j, y) →
    y ∈ (C.R p).UY j → AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1' ab2' z') j) ∧
  (∀ (j : Fin n) (ab1 ab2 : Bool),
    IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_s ∧ ¬ C.InCore x.1 j ab1 ab2 x.2}) ∧
  (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
    ∃ j : Fin n, C.InCore p j ab1 ab2 z) ∧
  (∀ p ∈ Ω_s, ∀ (j : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ), C.InCore p j ab1 ab2 z →
    let i := C'.chartSwap j
    let q₁ := f1ContactToPhase (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j) 1
    let qbar₁ := opCompPhaseMap (conjOpTuple (C'.R (h4ConjParamV1 p)))
      (conjCalibratedAffineHom (C'.J_aff (h4ConjParamV1 p))) i j q₁
    AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1 ab2 z) j ∧
    q₁ ∈ C.U_sq j ∧
    qbar₁ ∈ f1ConjPhaseSet (C'.U_sq i ∩ C'.U_tgt j) ∧
    (∃ v₁ : H3ModQ, ((C.center, (0 : MPt)), v₁) ∈ F.base.labelledCore (C.ref j) ∧
      dist (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j)
        (atlasCoord (O C.center.1 C.center.2).phiY
          ((O C.center.1 C.center.2).Q 0 ((O C.center.1 C.center.2).modPatch (C.ref j)).1
            ((O C.center.1 C.center.2).modPatch (C.ref j)).2 (v₁ 0, v₁ 1)) (C.ref j)) < ε_ov) ∧
    (∃ v₂ : H3ModQ, ((C'.center, (0 : MPt)), v₂) ∈ F.base.labelledCore (C'.ref i) ∧
      dist (conjVec (f1PhaseToContact qbar₁))
        (atlasCoord (O C'.center.1 C'.center.2).phiY
          ((O C'.center.1 C'.center.2).Q 0 ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).1
            ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).2 (v₂ 0, v₂ 1)) (C'.ref i)) < ε_ov))

private lemma s34pc_allpairs_opParent
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k)) {ε_ov : ℝ}
    (hEpsOv : ∀ (a₁ a₂ : ι) (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
      p ∈ Ω₀ → p₁ ∈ K_sym → p₂ ∈ K_sym →
      ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ →
      ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ →
      dist p p₁ < ε_ov → dist p p₂ < ε_ov →
      y₁ ∈ (O p.1 p.2).OY a₁ a₂ → (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ →
      dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
        ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) < ε_ov →
      dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
        ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) < ε_ov →
      ∃ b : β, (F.base.opParent b).i = a₁ ∧ (F.base.opParent b).j = a₂ ∧
        p ∈ (F.base.opParent b).param ∧
        f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i ∧
        f1ContactToPhase y₂ 1 ∈ (F.base.opParent b).U_j)
    {n : ℕ} (C₁ C₁' C₂ C₂' : S34PCChart (k := k) (ι := ι) n)
    (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k))
    (hΩ₁_o : IsOpen Ω₁) (hΩ₂_o : IsOpen Ω₂)
    (hΩ₁_sub : Ω₁ ⊆ Ω₀) (hΩ₀_sym : ∀ p ∈ Ω₀, h4ConjParamV1 p ∈ Ω₀)
    (hc1K : C₁.center ∈ K_sym) (hc1'K : C₁'.center ∈ K_sym)
    (hc2K : C₂.center ∈ K_sym) (hc2'K : C₂'.center ∈ K_sym)
    (hS1 : S34PCSideProp F f₁ φ_exp ψ_exp Ω₁ ε_ov C₁ C₁')
    (hS1' : S34PCSideProp F f₁ φ_exp ψ_exp (h4ConjParamV1 ⁻¹' Ω₁) ε_ov C₁' C₁)
    (hS2 : S34PCSideProp F f₁ φ_exp ψ_exp Ω₂ ε_ov C₂ C₂')
    (hS2' : S34PCSideProp F f₁ φ_exp ψ_exp (h4ConjParamV1 ⁻¹' Ω₂) ε_ov C₂' C₂)
    {p₀ : H1PassiveParameterV1 k} (hp₀ : p₀ ∈ Ω₁ ∩ Ω₂)
    (hd1 : dist p₀ C₁.center < ε_ov) (hd2 : dist p₀ C₂.center < ε_ov)
    (hd1' : dist (h4ConjParamV1 p₀) C₁'.center < ε_ov) (hd2' : dist (h4ConjParamV1 p₀) C₂'.center < ε_ov)
    {j₁ j₂ : Fin n} {ab1 ab2 : Bool} {z : ℂ × ℂ}
    (hIC1 : C₁.InCore p₀ j₁ ab1 ab2 z) (hIC2 : C₂.InCore p₀ j₂ ab1 ab2 z) :
    ∃ (β₁ β₂ : β),
      let i₁ := C₁'.chartSwap j₁; let i₂ := C₂'.chartSwap j₂; let p₀bar := h4ConjParamV1 p₀
      let q₁ := f1ContactToPhase (atlasCoord (C₁.R p₀).phiY ((C₁.R p₀).Q 0 ab1 ab2 z) j₁) 1
      let q₂ := f1ContactToPhase (atlasCoord (C₂.R p₀).phiY ((C₂.R p₀).Q 0 ab1 ab2 z) j₂) 1
      let qbar₁ := opCompPhaseMap (conjOpTuple (C₁'.R p₀bar))
        (conjCalibratedAffineHom (C₁'.J_aff p₀bar)) i₁ j₁ q₁
      let qbar₂ := opCompPhaseMap (conjOpTuple (C₂'.R p₀bar))
        (conjCalibratedAffineHom (C₂'.J_aff p₀bar)) i₂ j₂ q₂
      AtlasInChart (C₁.R p₀).OY ((C₁.R p₀).Q 0 ab1 ab2 z) j₁ ∧
      AtlasInChart (C₂.R p₀).OY ((C₂.R p₀).Q 0 ab1 ab2 z) j₂ ∧
      q₁ ∈ C₁.U_sq j₁ ∧ q₂ ∈ C₂.U_sq j₂ ∧
      qbar₁ ∈ f1ConjPhaseSet (C₁'.U_sq i₁ ∩ C₁'.U_tgt j₁) ∧
      qbar₂ ∈ f1ConjPhaseSet (C₂'.U_sq i₂ ∩ C₂'.U_tgt j₂) ∧
      (F.base.opParent β₁).i = C₁.ref j₁ ∧ (F.base.opParent β₁).j = C₂.ref j₂ ∧
      p₀ ∈ (F.base.opParent β₁).param ∧
      q₁ ∈ (F.base.opParent β₁).U_i ∧ q₂ ∈ (F.base.opParent β₁).U_j ∧
      (F.base.opParent β₂).i = C₁'.ref i₁ ∧ (F.base.opParent β₂).j = C₂'.ref i₂ ∧
      p₀bar ∈ (F.base.opParent β₂).param ∧
      (conjVec qbar₁.1, conjVec qbar₁.2) ∈ (F.base.opParent β₂).U_i ∧
      (conjVec qbar₂.1, conjVec qbar₂.2) ∈ (F.base.opParent β₂).U_j := by
  let p₀bar := h4ConjParamV1 p₀
  let i₁ := C₁'.chartSwap j₁; let i₂ := C₂'.chartSwap j₂
  let y₁ := atlasCoord (C₁.R p₀).phiY ((C₁.R p₀).Q 0 ab1 ab2 z) j₁
  let y₂ := atlasCoord (C₂.R p₀).phiY ((C₂.R p₀).Q 0 ab1 ab2 z) j₂
  let q₁ := f1ContactToPhase y₁ 1; let q₂ := f1ContactToPhase y₂ 1
  let qbar₁ := opCompPhaseMap (conjOpTuple (C₁'.R p₀bar))
    (conjCalibratedAffineHom (C₁'.J_aff p₀bar)) i₁ j₁ q₁
  let qbar₂ := opCompPhaseMap (conjOpTuple (C₂'.R p₀bar))
    (conjCalibratedAffineHom (C₂'.J_aff p₀bar)) i₂ j₂ q₂
  have hCh1 := hS1.1 Ω₁ hΩ₁_o subset_rfl
  have hCh1' := hS1'.1 (h4ConjParamV1 ⁻¹' Ω₁) (hΩ₁_o.preimage s34pc_h4ConjParam_cont) subset_rfl
  have hCh2 := hS2.1 Ω₂ hΩ₂_o subset_rfl
  have hCh2' := hS2'.1 (h4ConjParamV1 ⁻¹' Ω₂) (hΩ₂_o.preimage s34pc_h4ConjParam_cont) subset_rfl
  rcases hS1.2.2.2.2.2 p₀ hp₀.1 j₁ ab1 ab2 z hIC1 with ⟨hIn1, hq1_sq, hqb1_sq, ⟨v₁, hv₁_core, hv₁_d⟩, ⟨w₁, hw₁_core, hw₁_d⟩⟩
  rcases hS2.2.2.2.2.2 p₀ hp₀.2 j₂ ab1 ab2 z hIC2 with ⟨hIn2, hq2_sq, hqb2_sq, ⟨v₂, hv₂_core, hv₂_d⟩, ⟨w₂, hw₂_core, hw₂_d⟩⟩
  have hCh1_0 := hCh1.2.2.2.2.2.2.2.1; have hCh1'_0 := hCh1'.2.2.2.2.2.2.2.1
  have hCh2_0 := hCh2.2.2.2.2.2.2.2.1; have hCh2'_0 := hCh2'.2.2.2.2.2.2.2.1
  have hpb1 : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω₁ := by
    change h4ConjParamV1 p₀bar ∈ Ω₁; rw [s34pc_h4ConjParam_invol]; exact hp₀.1
  have hpb2 : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω₂ := by
    change h4ConjParamV1 p₀bar ∈ Ω₂; rw [s34pc_h4ConjParam_invol]; exact hp₀.2
  have hOp0 := F.base.fibre p₀ (F.param_subset (hCh1.2.1 hp₀.1))
  have hLam : L p₀bar.1 p₀bar.2 = star (L p₀.1 p₀.2) :=
    hRefRig.1 (hCh1'_0 p₀bar hpb1).1 (hCh1_0 p₀ hp₀.1).2.1
  have hOpBar_src : IsIndependentOperatorObjectV2 (star (L p₀.1 p₀.2)) (O p₀bar.1 p₀bar.2) := by
    have h := F.base.fibre p₀bar (F.param_subset (hCh1.2.2.1 p₀ hp₀.1)); rwa [hLam] at h
  have hS1_a := (((hCh1_0 p₀ hp₀.1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hIn1).1
  have hS2_a := (((hCh2_0 p₀ hp₀.2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₂ hIn2).1
  have hS12 := s34pc_atlas_trans hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS1_a
    (s34pc_atlas_symm hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS2_a)
  obtain ⟨β₁, hβ1_i, hβ1_j, hβ1_p, hβ1_Ui, hβ1_Uj⟩ :=
    hEpsOv (C₁.ref j₁) (C₂.ref j₂) p₀ C₁.center C₂.center v₁ v₂ y₁ y₂
      (hΩ₁_sub hp₀.1) hc1K hc2K hv₁_core hv₂_core hd1 hd2 hS12.1 hS12.2 hv₁_d hv₂_d
  have hR1' : IsIndependentOperatorObjectV2 (star (L p₀.1 p₀.2)) (C₁'.R p₀bar) := by
    have h := (hCh1'_0 p₀bar hpb1).1; rwa [hLam] at h
  have hR2' : IsIndependentOperatorObjectV2 (star (L p₀.1 p₀.2)) (C₂'.R p₀bar) := by
    have h := (hCh2'_0 p₀bar hpb2).1; rwa [hLam] at h
  have hJorig : IsCalibratedAffineComparison (opToCalibratedAffine (O p₀bar.1 p₀bar.2))
      (conjCalibratedAffineTuple (opToCalibratedAffine (O p₀.1 p₀.2))) (C₁'.J_aff_orig p₀bar) := by
    have h := (hCh1'.2.2.2.2.1.2.2.2.1 p₀bar hpb1).1; simp only [p₀bar, s34pc_h4ConjParam_invol] at h ⊢; exact h
  have hJ1' : IsCalibratedAffineComparison (opToCalibratedAffine (C₁'.R p₀bar))
      (conjCalibratedAffineTuple (opToCalibratedAffine (C₁.R p₀))) (C₁'.J_aff p₀bar) := by
    have h := (hCh1'_0 p₀bar hpb1).2.2.2.2.2.2.2.2.2.2.1
    simp only [p₀bar, s34pc_h4ConjParam_invol, s34pc_opToCal_conj] at h ⊢; exact h
  have hJ2' : IsCalibratedAffineComparison (opToCalibratedAffine (C₂'.R p₀bar))
      (conjCalibratedAffineTuple (opToCalibratedAffine (C₂.R p₀))) (C₂'.J_aff p₀bar) := by
    have h := (hCh2'_0 p₀bar hpb2).2.2.2.2.2.2.2.2.2.2.1
    simp only [p₀bar, s34pc_h4ConjParam_invol, s34pc_opToCal_conj] at h ⊢; exact h
  obtain ⟨W₁, W₂, _, _, hW1s, hW2s, hCoc⟩ :=
    hJrevCoc.2 hOp0 hOpBar_src (hCh1_0 p₀ hp₀.1).1 hR1' (hCh2_0 p₀ hp₀.2).1 hR2'
      (hCh1_0 p₀ hp₀.1).2.2.1 (hCh1_0 p₀ hp₀.1).2.2.2.1 (hCh2_0 p₀ hp₀.2).2.2.1 (hCh2_0 p₀ hp₀.2).2.2.2.1
      (hCh1_0 p₀ hp₀.1).2.2.2.2.2.2.2.1 (hCh1'_0 p₀bar hpb1).2.2.2.2.2.2.2.1
      (hCh2_0 p₀ hp₀.2).2.2.2.2.2.2.2.1 (hCh2'_0 p₀bar hpb2).2.2.2.2.2.2.2.1
      hJorig (hCh1_0 p₀ hp₀.1).2.2.2.2.2.2.2.2.2.2.1 hJ1' (hCh2_0 p₀ hp₀.2).2.2.2.2.2.2.2.2.2.2.1 hJ2'
  have hDt1 : q₁ ∈ opCompDtgt (conjOpTuple (C₁'.R p₀bar)) (C₁.R p₀)
      (conjCalibratedAffineHom (C₁'.J_aff p₀bar)) i₁ j₁ := by
    have hIn : q₁ ∈ C₁.U_tgt i₁ := (hCh1.2.2.2.2.2.2.2.2.2.1 j₁).2.2.2.1 hq1_sq
    simpa only [i₁, p₀bar, (hCh1.2.2.2.1 j₁).1] using (hCh1.2.2.2.2.2.2.2.2.1 i₁).2.2.2 p₀ hp₀.1 hIn
  have hDt2 : q₂ ∈ opCompDtgt (conjOpTuple (C₂'.R p₀bar)) (C₂.R p₀)
      (conjCalibratedAffineHom (C₂'.J_aff p₀bar)) i₂ j₂ := by
    have hIn : q₂ ∈ C₂.U_tgt i₂ := (hCh2.2.2.2.2.2.2.2.2.2.1 j₂).2.2.2.1 hq2_sq
    simpa only [i₂, p₀bar, (hCh2.2.2.2.1 j₂).1] using (hCh2.2.2.2.2.2.2.2.2.1 i₂).2.2.2 p₀ hp₀.2 hIn
  have hPC1 : f1PhaseToContact q₁ = y₁ := s34pc_phaseToContact_contactToPhase y₁ one_ne_zero
  have hPC2 : f1PhaseToContact q₂ = y₂ := s34pc_phaseToContact_contactToPhase y₂ one_ne_zero
  have hS12e : (O p₀.1 p₀.2).phiY (C₁.ref j₁) (C₂.ref j₂) y₁ = y₂ := hS12.2
  have hC := hCoc i₁ j₁ i₂ j₂ y₁ (hW1s ab1 ab2 z j₁ hIn1) hS12.1 (hS12e ▸ hW2s ab1 ab2 z j₂ hIn2)
    (hPC1 ▸ hDt1.2.1) (hS12e ▸ hPC2 ▸ hDt2.2.1)
    (hPC1 ▸ hDt1.2.2.1) (hS12e ▸ hPC2 ▸ hDt2.2.2.1)
  have hqb1_sec : qbar₁ ∈ f1ConicSector :=
    s34pc_f1ConjPhaseSet_sector (hCh1'.2.2.2.2.2.2.2.2.2.1 i₁).2.2.1 hqb1_sq.1
  have hqb2_sec : qbar₂ ∈ f1ConicSector :=
    s34pc_f1ConjPhaseSet_sector (hCh2'.2.2.2.2.2.2.2.2.2.1 i₂).2.2.1 hqb2_sq.1
  have hPC_qb1 : f1PhaseToContact qbar₁ =
      atlasCoord (conjOpTuple (C₁'.R p₀bar)).phiY ((conjCalibratedAffineHom (C₁'.J_aff p₀bar)).fInv (j₁, y₁)) i₁ := by
    exact (s34pc_phaseToContact_contactToPhase (atlasCoord (conjOpTuple (C₁'.R p₀bar)).phiY
      ((conjCalibratedAffineHom (C₁'.J_aff p₀bar)).fInv (j₁, f1PhaseToContact q₁)) i₁) hqb1_sec).trans (by rw [hPC1])
  have hPC_qb2 : f1PhaseToContact qbar₂ =
      atlasCoord (conjOpTuple (C₂'.R p₀bar)).phiY ((conjCalibratedAffineHom (C₂'.J_aff p₀bar)).fInv (j₂, y₂)) i₂ := by
    exact (s34pc_phaseToContact_contactToPhase (atlasCoord (conjOpTuple (C₂'.R p₀bar)).phiY
      ((conjCalibratedAffineHom (C₂'.J_aff p₀bar)).fInv (j₂, f1PhaseToContact q₂)) i₂) hqb2_sec).trans (by rw [hPC2])
  have hOY_bar : conjVec (f1PhaseToContact qbar₁) ∈ (O p₀bar.1 p₀bar.2).OY (C₁'.ref i₁) (C₂'.ref i₂) := by
    rw [hPC_qb1]; exact hC.2.1
  have hPhi_bar : (O p₀bar.1 p₀bar.2).phiY (C₁'.ref i₁) (C₂'.ref i₂) (conjVec (f1PhaseToContact qbar₁)) =
      conjVec (f1PhaseToContact qbar₂) := by
    rw [hPC_qb1, hPC_qb2]
    have h := congrArg conjVec hC.2.2.1
    rw [hS12e] at h
    exact (s34pc_conjVec_invol _).symm.trans h
  obtain ⟨β₂, hβ2_i, hβ2_j, hβ2_p, hβ2_Ui, hβ2_Uj⟩ :=
    hEpsOv (C₁'.ref i₁) (C₂'.ref i₂) p₀bar C₁'.center C₂'.center w₁ w₂
      (conjVec (f1PhaseToContact qbar₁)) (conjVec (f1PhaseToContact qbar₂))
      (hΩ₀_sym p₀ (hΩ₁_sub hp₀.1)) hc1'K hc2'K hw₁_core hw₂_core hd1' hd2' hOY_bar hPhi_bar hw₁_d hw₂_d
  have hScale : ∀ {U : Set F1PhasePt} (hUc : f1IsConic U) {q : F1PhasePt} (hq : q ∈ f1ConicSector),
      f1ContactToPhase (conjVec (f1PhaseToContact q)) 1 ∈ U → (conjVec q.1, conjVec q.2) ∈ U := by
    intro U hUc q hq hMem
    have hSec : (conjVec q.1, conjVec q.2) ∈ f1ConicSector := star_ne_zero.mpr hq
    have hT := s34pc_tube_eq hSec; rw [s34pc_phaseToContact_conj] at hT
    have hS := hUc _ hMem ((conjVec q.1, conjVec q.2).2 0) hSec; rwa [hT] at hS
  exact ⟨β₁, β₂, hIn1, hIn2, hq1_sq, hq2_sq, hqb1_sq, hqb2_sq,
    hβ1_i, hβ1_j, hβ1_p, hβ1_Ui, hβ1_Uj, hβ2_i, hβ2_j, hβ2_p,
    hScale (F.base.opParent β₂).U_i_conic hqb1_sec hβ2_Ui,
    hScale (F.base.opParent β₂).U_j_conic hqb2_sec hβ2_Uj⟩

/-! ### Section 4: Main Proof (`S_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1_v1`) -/

set_option maxHeartbeats 1200000 in
theorem S_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1_v1
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hTriGev : T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1)
    (hPad : T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1) :
    T_h_4c2d_lorentz_family_paired_cover_pad_old_centers_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_sym Ω₀ f₁ φ_exp ψ_exp
    hK hK_ne hK_sym hΩ₀_o hK_sub hΩ₀_sub hΩ₀_sym hHaus hLocal
  -- Step 1: Uniform `F.base.opParent` overlap radius `ε_ov > 0`.
  obtain ⟨ε_ov, hε_ov, hEpsOv⟩ := hTriGev F K_sym Ω₀ hΩ₀_o hΩ₀_sub hK hK_sub hHaus
  -- Step 2: Choose local paired chart and ball radius `< ε_ov` at every `p ∈ K_sym`.
  have hLocBall : ∀ p ∈ K_sym,
      ∃ (r : ℝ) (n₀ : ℕ) (Cf Cb : S34PCChart (k := k) (ι := ι) n₀),
        let Ω_g := Metric.ball p r
        let Ω_gb := h4ConjParamV1 ⁻¹' Ω_g
        0 < r ∧ r < ε_ov ∧ 0 < n₀ ∧ Ω_g ⊆ Ω₀ ∧
        Cf.center = p ∧ Cb.center = h4ConjParamV1 p ∧ Cf.rad = r ∧ Cb.rad = r ∧
        (h4ConjParamV1 p = p → Cb = Cf) ∧
        S34PCSideProp F f₁ φ_exp ψ_exp Ω_g ε_ov Cf Cb ∧
        S34PCSideProp F f₁ φ_exp ψ_exp Ω_gb ε_ov Cb Cf := by
    intro p hp
    have hL₀ := hLocal p hp ε_ov hε_ov
    obtain ⟨Ω_p, ρ_p, ρ_bar, n₀, ref, hL₀⟩ := hL₀
    obtain ⟨refBar, chartSwap, chartSwapBar, R, R_bar, hL₀⟩ := hL₀
    obtain ⟨h_to, h_to_bar, h_from, h_from_bar, J_aff_orig, hL₀⟩ := hL₀
    obtain ⟨J_aff_orig_bar, J_aff, J_aff_bar, U_tgt, U_tgt_bar, hL₀⟩ := hL₀
    obtain ⟨U_sq, U_sq_bar, U_ov, U_ov_bar, JOp, hL₀⟩ := hL₀
    obtain ⟨JOp_bar, TOp, TOp_bar, ZOp, ZOp_bar, hL₀⟩ := hL₀
    obtain ⟨jMod, jMod_bar, comp, comp_bar, V_mod, hL₀⟩ := hL₀
    obtain ⟨V_mod_bar, V_mid, V_mid_bar, V_sq, V_sq_bar, hL₀⟩ := hL₀
    obtain ⟨q0, q0_bar, rZ, rTh, rZ_bar, hL₀⟩ := hL₀
    obtain ⟨rTh_bar, phi_st, phi_st_bar, straight, straight_bar, hL₀⟩ := hL₀
    obtain ⟨iso, isoInv, iso_bar, isoInv_bar, τ_J, hL₀⟩ := hL₀
    obtain ⟨τ_J_bar, InCore, InCore_bar, hΩp_o, hp_Ωp, hL₀⟩ := hL₀
    obtain ⟨hΩp_sub, hn₀, hSelf, hCh_f, hCh_b, hL₀⟩ := hL₀
    obtain ⟨hBase_f, hBase_b, hB8_f, hB8_b, hICo_f, hL₀⟩ := hL₀
    obtain ⟨hICo_b, hICc_f, hICc_b, hICp_f, hICp_b⟩ := hL₀
    obtain ⟨r0, hr0, hB0⟩ := Metric.isOpen_iff.mp hΩp_o p hp_Ωp
    let r := min (r0 / 2) (ε_ov / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr0) (half_pos hε_ov)
    have hr_eps : r < ε_ov := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_ov)
    have hB_sub : Metric.ball p r ⊆ Ω_p :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (le_of_lt (half_lt_self hr0)))).trans hB0
    have hBb_sub : h4ConjParamV1 ⁻¹' Metric.ball p r ⊆ h4ConjParamV1 ⁻¹' Ω_p := Set.preimage_mono hB_sub
    let Cf : S34PCChart (k := k) (ι := ι) n₀ :=
      ⟨p, r, ref, chartSwap, R, h_to, h_from, J_aff_orig, J_aff, U_tgt, U_sq, U_ov,
       JOp, TOp, ZOp, jMod, comp, V_mod, V_mid, V_sq, q0, rZ, rTh, ρ_p,
       phi_st, straight, iso, isoInv, τ_J, InCore⟩
    let Cb : S34PCChart (k := k) (ι := ι) n₀ :=
      ⟨h4ConjParamV1 p, r, refBar, chartSwapBar, R_bar, h_to_bar, h_from_bar,
       J_aff_orig_bar, J_aff_bar, U_tgt_bar, U_sq_bar, U_ov_bar,
       JOp_bar, TOp_bar, ZOp_bar, jMod_bar, comp_bar, V_mod_bar, V_mid_bar, V_sq_bar, q0_bar,
       rZ_bar, rTh_bar, ρ_bar, phi_st_bar, straight_bar, iso_bar, isoInv_bar, τ_J_bar, InCore_bar⟩
    refine ⟨r, n₀, Cf, Cb, hr_pos, hr_eps, hn₀, hB_sub.trans hΩp_sub, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro hEq
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hSelf hEq
      dsimp only [Cf, Cb]
      rw [hEq]
    · exact ⟨fun Ω'' hO hSub => hCh_f Ω'' hO (hSub.trans hB_sub),
        fun q hq => hBase_f q (hB_sub hq), fun q hq => hB8_f q (hB_sub hq),
        fun j a1 a2 => by
          have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Metric.ball p r ∧ ¬ InCore x.1 j a1 a2 x.2} =
              (Metric.ball p r ×ˢ Set.univ) ∩
                {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_p ∧ ¬ InCore x.1 j a1 a2 x.2} := by
            ext x; exact ⟨fun h => ⟨⟨h.1, trivial⟩, ⟨hB_sub h.1, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
          rw [hEq]; exact (Metric.isOpen_ball.prod isOpen_univ).inter (hICo_f j a1 a2),
        fun q hq => hICc_f q (hB_sub hq), fun q hq => hICp_f q (hB_sub hq)⟩
    · exact ⟨fun Ω'' hO hSub => hCh_b Ω'' hO (hSub.trans hBb_sub),
        fun qb hqb => hBase_b qb (hBb_sub hqb), fun qb hqb => hB8_b qb (hBb_sub hqb),
        fun j a1 a2 => by
          have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ h4ConjParamV1 ⁻¹' Metric.ball p r ∧ ¬ InCore_bar x.1 j a1 a2 x.2} =
              ((h4ConjParamV1 ⁻¹' Metric.ball p r) ×ˢ Set.univ) ∩
                {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ h4ConjParamV1 ⁻¹' Ω_p ∧ ¬ InCore_bar x.1 j a1 a2 x.2} := by
            ext x; exact ⟨fun h => ⟨⟨h.1, trivial⟩, ⟨hBb_sub h.1, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
          rw [hEq]; exact ((Metric.isOpen_ball.preimage s34pc_h4ConjParam_cont).prod isOpen_univ).inter (hICo_b j a1 a2),
        fun qb hqb => hICc_b qb (hBb_sub hqb), fun qb hqb => hICp_b qb (hBb_sub hqb)⟩
  let rChoice : H1PassiveParameterV1 k → ℝ := fun p =>
    @dite _ (p ∈ K_sym) (Classical.propDecidable _) (fun hp => (hLocBall p hp).choose) (fun _ => 1)
  have hrChoice_pos : ∀ p ∈ K_sym, 0 < rChoice p := fun p hp => by
    dsimp only [rChoice]; rw [dite_eq_left hp]; exact (hLocBall p hp).choose_spec.choose_spec.choose_spec.choose_spec.1
  -- Step 3: Finite paired ball cover `(N_real, N_pair, cR, rR, cP, rP)`.
  obtain ⟨N_real, N_pair, cR, rR, cP, rP, hcR, hcP, hCov⟩ :=
    s34pc_paired_ball_cover hK rChoice hrChoice_pos
  -- Step 4: Generator family indexed by `G := N_real + N_pair`, uniformly padded to `n := ∏ nRaw`.
  let G := N_real + N_pair
  let cGen : Fin G → H1PassiveParameterV1 k := fun g =>
    if hg : g.1 < N_real then cR ⟨g.1, hg⟩ else cP ⟨g.1 - N_real, by omega⟩
  let rGen : Fin G → ℝ := fun g =>
    if hg : g.1 < N_real then rR ⟨g.1, hg⟩ else rP ⟨g.1 - N_real, by omega⟩
  have hcGen_K : ∀ g : Fin G, cGen g ∈ K_sym := fun g => by
    dsimp only [cGen]; split_ifs with hg
    · exact (hcR ⟨g.1, hg⟩).1
    · exact (hcP ⟨g.1 - N_real, by omega⟩).1
  have hrGen_pos : ∀ g : Fin G, 0 < rGen g := fun g => by
    dsimp only [rGen]; split_ifs with hg
    · exact (hcR ⟨g.1, hg⟩).2.2.1
    · exact (hcP ⟨g.1 - N_real, by omega⟩).2.2.1
  have hrGen_le : ∀ g : Fin G, rGen g ≤ (hLocBall (cGen g) (hcGen_K g)).choose := fun g => by
    have h1 : rGen g ≤ rChoice (cGen g) := by
      dsimp only [cGen, rGen]; split_ifs with hg
      · exact (hcR ⟨g.1, hg⟩).2.2.2
      · exact (hcP ⟨g.1 - N_real, by omega⟩).2.2.2.1
    simpa only [rChoice, dite_eq_left (hcGen_K g)] using h1
  let nRaw : Fin G → ℕ := fun g => (hLocBall (cGen g) (hcGen_K g)).choose_spec.choose
  let n : ℕ := ∏ g : Fin G, nRaw g
  have hn_pos : 0 < n := Finset.prod_pos fun g _ =>
    (hLocBall (cGen g) (hcGen_K g)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hSide_sub : ∀ {m : ℕ} {C C' : S34PCChart (k := k) (ι := ι) m}
      {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} (hO₂ : IsOpen Ω₂) (hSub : Ω₂ ⊆ Ω₁),
      S34PCSideProp F f₁ φ_exp ψ_exp Ω₁ ε_ov C C' → S34PCSideProp F f₁ φ_exp ψ_exp Ω₂ ε_ov C C' := by
    intro m C C' Ω₁ Ω₂ hO₂ hSub hS
    exact ⟨fun Ω'' hO hS' => hS.1 Ω'' hO (hS'.trans hSub),
      fun p hp => hS.2.1 p (hSub hp), fun p hp => hS.2.2.1 p (hSub hp),
      fun j a1 a2 => by
        have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω₂ ∧ ¬ C.InCore x.1 j a1 a2 x.2} =
            (Ω₂ ×ˢ Set.univ) ∩ {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω₁ ∧ ¬ C.InCore x.1 j a1 a2 x.2} := by
          ext x; exact ⟨fun h => ⟨⟨h.1, trivial⟩, ⟨hSub h.1, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
        rw [hEq]; exact (hO₂.prod isOpen_univ).inter (hS.2.2.2.1 j a1 a2),
      fun p hp => hS.2.2.2.2.1 p (hSub hp), fun p hp => hS.2.2.2.2.2 p (hSub hp)⟩
  have hGenPad : ∀ g : Fin G,
      ∃ (Cf Cb : S34PCChart (k := k) (ι := ι) n),
        let Ω_g := Metric.ball (cGen g) (rGen g)
        let Ω_gb := h4ConjParamV1 ⁻¹' Ω_g
        Cf.center = cGen g ∧ Cb.center = h4ConjParamV1 (cGen g) ∧
        Cf.rad = rGen g ∧ Cb.rad = rGen g ∧ rGen g < ε_ov ∧ Ω_g ⊆ Ω₀ ∧
        (h4ConjParamV1 (cGen g) = cGen g → Cb = Cf) ∧
        S34PCSideProp F f₁ φ_exp ψ_exp Ω_g ε_ov Cf Cb ∧
        S34PCSideProp F f₁ φ_exp ψ_exp Ω_gb ε_ov Cb Cf := by
    intro g
    rcases (hLocBall (cGen g) (hcGen_K g)).choose_spec.choose_spec with
      ⟨Cf0, Cb0, _, hr0_eps, hn0, hΩ0_sub, hc_f, hc_b, _, _, hSelf0, hSf0_big, hSb0_big⟩
    have hBall_sub : Metric.ball (cGen g) (rGen g) ⊆ Metric.ball (cGen g) (hLocBall (cGen g) (hcGen_K g)).choose :=
      Metric.ball_subset_ball (hrGen_le g)
    have hSf0 := hSide_sub Metric.isOpen_ball hBall_sub hSf0_big
    have hSb0 := hSide_sub (Metric.isOpen_ball.preimage s34pc_h4ConjParam_cont) (Set.preimage_mono hBall_sub) hSb0_big
    have hdiv : nRaw g ∣ n := Finset.dvd_prod_of_mem nRaw (Finset.mem_univ g)
    have hL₀ := hPad F f₁ (Metric.ball (cGen g) (rGen g)) Cf0.ρ_base Cb0.ρ_base (nRaw g) n Cf0.ref
        Cb0.ref Cf0.chartSwap Cb0.chartSwap Cf0.R Cb0.R Cf0.h_to Cb0.h_to Cf0.h_from Cb0.h_from
        Cf0.J_aff_orig Cb0.J_aff_orig Cf0.J_aff Cb0.J_aff Cf0.U_tgt Cb0.U_tgt Cf0.U_sq Cb0.U_sq
        Cf0.U_ov Cb0.U_ov Cf0.JOp Cb0.JOp Cf0.TOp Cb0.TOp Cf0.ZOp Cb0.ZOp Cf0.jMod Cb0.jMod
        Cf0.comp Cb0.comp Cf0.V_mod Cb0.V_mod Cf0.V_mid Cb0.V_mid Cf0.V_sq Cb0.V_sq Cf0.q0 Cb0.q0
        Cf0.rZ Cf0.rTh Cb0.rZ Cb0.rTh Cf0.phi_st Cb0.phi_st Cf0.straight Cb0.straight Cf0.iso
        Cf0.isoInv Cb0.iso Cb0.isoInv Cf0.τ_J Cb0.τ_J hn0 hn_pos hdiv
        (hSf0.1 _ Metric.isOpen_ball subset_rfl)
        (hSb0.1 _ (Metric.isOpen_ball.preimage s34pc_h4ConjParam_cont) subset_rfl)
    obtain ⟨ref_p, refBar_p, sw_p, swBar_p, R_p, hL₀⟩ := hL₀
    obtain ⟨R_bar_p, h_to_p, h_to_bar_p, h_from_p, h_from_bar_p, hL₀⟩ := hL₀
    obtain ⟨J_aff_p, J_aff_bar_p, U_tgt_p, U_tgt_bar_p, U_sq_p, hL₀⟩ := hL₀
    obtain ⟨U_sq_bar_p, U_ov_p, U_ov_bar_p, JOp_p, JOp_bar_p, hL₀⟩ := hL₀
    obtain ⟨TOp_p, TOp_bar_p, ZOp_p, ZOp_bar_p, jMod_p, hL₀⟩ := hL₀
    obtain ⟨jMod_bar_p, comp_p, comp_bar_p, V_mod_p, V_mod_bar_p, hL₀⟩ := hL₀
    obtain ⟨V_mid_p, V_mid_bar_p, V_sq_p, V_sq_bar_p, q0_p, hL₀⟩ := hL₀
    obtain ⟨q0_bar_p, phi_st_p, phi_st_bar_p, straight_p, straight_bar_p, hL₀⟩ := hL₀
    obtain ⟨iso_p, isoInv_p, iso_bar_p, isoInv_bar_p, τ_J_p, hL₀⟩ := hL₀
    obtain ⟨τ_J_bar_p, π, hπ_surj, _, _, hL₀⟩ := hL₀
    obtain ⟨hPull_i, hPull_Q, _, hPull_UY, hPull_op, hL₀⟩ := hL₀
    obtain ⟨hPad_f, hPad_b, hPad_self⟩ := hL₀
    let Cf : S34PCChart (k := k) (ι := ι) n :=
      ⟨Cf0.center, rGen g, ref_p, sw_p, R_p, h_to_p, h_from_p, Cf0.J_aff_orig, J_aff_p,
       U_tgt_p, U_sq_p, U_ov_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p,
       V_mod_p, V_mid_p, V_sq_p, q0_p, Cf0.rZ, Cf0.rTh, Cf0.ρ_base,
       phi_st_p, straight_p, iso_p, isoInv_p, τ_J_p,
       fun p j a1 a2 z => Cf0.InCore p (π j) a1 a2 z⟩
    let Cb : S34PCChart (k := k) (ι := ι) n :=
      ⟨Cb0.center, rGen g, refBar_p, swBar_p, R_bar_p, h_to_bar_p, h_from_bar_p, Cb0.J_aff_orig, J_aff_bar_p,
       U_tgt_bar_p, U_sq_bar_p, U_ov_bar_p, JOp_bar_p, TOp_bar_p, ZOp_bar_p, jMod_bar_p, comp_bar_p,
       V_mod_bar_p, V_mid_bar_p, V_sq_bar_p, q0_bar_p, Cb0.rZ, Cb0.rTh, Cb0.ρ_base,
       phi_st_bar_p, straight_bar_p, iso_bar_p, isoInv_bar_p, τ_J_bar_p,
       fun p j a1 a2 z => Cb0.InCore p (π j) a1 a2 z⟩
    refine ⟨Cf, Cb, hc_f, hc_b, rfl, rfl, lt_of_le_of_lt (hrGen_le g) hr0_eps, hBall_sub.trans hΩ0_sub, ?_, ?_, ?_⟩
    · intro hEqc
      have h0 := hSelf0 hEqc
      subst h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPad_self ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    · refine ⟨fun Ω'' hO hSub => hPad_f Ω'' (hSf0.1 Ω'' hO hSub), hSf0.2.1,
        fun p hp a1 a2 z j y hS hy => (hPull_Q p a1 a2 z j).1.mpr
          (hSf0.2.2.1 p hp a1 a2 z (π j) y ((hPull_i j).1 ▸ hS) ((hPull_UY p j).1 ▸ hy)),
        fun j a1 a2 => hSf0.2.2.2.1 (π j) a1 a2,
        fun p hp a1 a2 z h1 h2 => by
          obtain ⟨j0, hj0⟩ := hSf0.2.2.2.2.1 p hp a1 a2 z h1 h2
          obtain ⟨j, rfl⟩ := hπ_surj j0
          exact ⟨j, hj0⟩,
        fun p hp j a1 a2 z hIC => ?_⟩
      have h0 := hSf0.2.2.2.2.2 p hp (π j) a1 a2 z hIC
      have hQ := hPull_Q p a1 a2 z j; have hPi := hPull_i j; have hPi_sw := hPull_i (swBar_p j)
      have hOpEq := congrFun (hPull_op (h4ConjParamV1 p) (swBar_p j) j).1
        (f1ContactToPhase (atlasCoord (Cf0.R p).phiY ((Cf0.R p).Q 0 a1 a2 z) (π j)) 1)
      rw [hPi.2.2.2.2.2.2.2] at hOpEq
      dsimp only [Cf, Cb]
      refine ⟨hQ.1.mpr h0.1, by rw [hPi.2.2.1, hQ.2.1]; exact h0.2.1,
        by rw [hQ.2.1, hOpEq, hPi_sw.2.2.2.1, hPi.2.2.2.2.2.1, hPi.2.2.2.2.2.2.2]; exact h0.2.2.1,
        ?_, ?_⟩
      · rcases h0.2.2.2.1 with ⟨v₁, hv₁, hd⟩
        exact ⟨v₁, by rw [hPi.1]; exact hv₁, by rw [hQ.2.1, hPi.1]; exact hd⟩
      · rcases h0.2.2.2.2 with ⟨v₂, hv₂, hd⟩
        exact ⟨v₂, by rw [hPi_sw.2.1, hPi.2.2.2.2.2.2.2]; exact hv₂,
          by rw [hQ.2.1, hOpEq, hPi_sw.2.1, hPi.2.2.2.2.2.2.2]; exact hd⟩
    · refine ⟨fun Ω'' hO hSub => hPad_b Ω'' (hSb0.1 Ω'' hO hSub), hSb0.2.1,
        fun pb hpb a1 a2 z j y hS hy => (hPull_Q pb a1 a2 z j).2.2.1.mpr
          (hSb0.2.2.1 pb hpb a1 a2 z (π j) y ((hPull_i j).2.1 ▸ hS) ((hPull_UY pb j).2 ▸ hy)),
        fun j a1 a2 => hSb0.2.2.2.1 (π j) a1 a2,
        fun pb hpb a1 a2 z h1 h2 => by
          obtain ⟨j0, hj0⟩ := hSb0.2.2.2.2.1 pb hpb a1 a2 z h1 h2
          obtain ⟨j, rfl⟩ := hπ_surj j0
          exact ⟨j, hj0⟩,
        fun pb hpb i a1 a2 z hIC => ?_⟩
      have h0 := hSb0.2.2.2.2.2 pb hpb (π i) a1 a2 z hIC
      have hQ := hPull_Q pb a1 a2 z i; have hPi := hPull_i i; have hPi_sw := hPull_i (sw_p i)
      have hOpEq := congrFun (hPull_op (h4ConjParamV1 pb) (sw_p i) i).2
        (f1ContactToPhase (atlasCoord (Cb0.R pb).phiY ((Cb0.R pb).Q 0 a1 a2 z) (π i)) 1)
      rw [hPi.2.2.2.2.2.2.1] at hOpEq
      dsimp only [Cf, Cb]
      refine ⟨hQ.2.2.1.mpr h0.1, by rw [hPi.2.2.2.1, hQ.2.2.2]; exact h0.2.1,
        by rw [hQ.2.2.2, hOpEq, hPi_sw.2.2.1, hPi.2.2.2.2.1, hPi.2.2.2.2.2.2.1]; exact h0.2.2.1,
        ?_, ?_⟩
      · rcases h0.2.2.2.1 with ⟨v₁, hv₁, hd⟩
        exact ⟨v₁, by rw [hPi.2.1]; exact hv₁, by rw [hQ.2.2.2, hPi.2.1]; exact hd⟩
      · rcases h0.2.2.2.2 with ⟨v₂, hv₂, hd⟩
        exact ⟨v₂, by rw [hPi_sw.1, hPi.2.2.2.2.2.2.1]; exact hv₂,
          by rw [hQ.2.2.2, hOpEq, hPi_sw.1, hPi.2.2.2.2.2.2.1]; exact hd⟩
  have hGenKey : ∀ a b : Fin G, a.1 = b.1 →
      (hGenPad a).choose_spec.choose = (hGenPad b).choose_spec.choose := fun a b h => by
    obtain rfl := Fin.ext h; rfl
  -- Step 5: Assemble the `M₀ := N_real + N_pair + N_pair` paired family `(swap₀, C_arr)`.
  let M₀ := N_real + N_pair + N_pair
  let swap₀ : Fin M₀ → Fin M₀ := fun m =>
    if h1 : m.1 < N_real then m
    else if h2 : m.1 < N_real + N_pair then ⟨m.1 + N_pair, by omega⟩
    else ⟨m.1 - N_pair, by omega⟩
  have hSwap_invol : ∀ m : Fin M₀, swap₀ (swap₀ m) = m := fun m => by
    apply Fin.ext
    by_cases h1 : m.1 < N_real
    · have e : swap₀ m = m := by dsimp only [swap₀]; rw [dite_eq_left h1]
      rw [e, e]
    · by_cases h2 : m.1 < N_real + N_pair
      · have e : swap₀ m = ⟨m.1 + N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_left h2]
        have e2 : swap₀ ⟨m.1 + N_pair, by omega⟩ = ⟨m.1 + N_pair - N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [e, e2]; exact Nat.add_sub_cancel m.1 N_pair
      · have e : swap₀ m = ⟨m.1 - N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_right h2]
        have e2 : swap₀ ⟨m.1 - N_pair, by omega⟩ = ⟨m.1 - N_pair + N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [e, e2]; exact Nat.sub_add_cancel (by omega)
  let C_arr : Fin M₀ → S34PCChart (k := k) (ι := ι) n := fun m =>
    if h1 : m.1 < N_real + N_pair then (hGenPad ⟨m.1, h1⟩).choose
    else (hGenPad ⟨m.1 - N_pair, by omega⟩).choose_spec.choose
  let Ω_raw : Fin M₀ → Set (H1PassiveParameterV1 k) := fun m =>
    Metric.ball (C_arr m).center (C_arr m).rad
  let Ω_mid : Fin M₀ → Set (H1PassiveParameterV1 k) := fun m =>
    Metric.ball (C_arr m).center ((C_arr m).rad / 2)
  have hCarr_props : ∀ m : Fin M₀,
      let m' := swap₀ m
      (C_arr m).center ∈ K_sym ∧ 0 < (C_arr m).rad ∧ (C_arr m).rad < ε_ov ∧
      Ω_raw m ⊆ Ω₀ ∧ Ω_raw m' = h4ConjParamV1 ⁻¹' (Ω_raw m) ∧
      Ω_mid m' = h4ConjParamV1 ⁻¹' (Ω_mid m) ∧
      (∀ p ∈ Ω_raw m, h4ConjParamV1 p = p → m' = m) ∧
      S34PCSideProp F f₁ φ_exp ψ_exp (Ω_raw m) ε_ov (C_arr m) (C_arr m') := by
    intro m
    by_cases h1 : m.1 < N_real
    · let g : Fin G := ⟨m.1, by omega⟩
      have hSw : swap₀ m = m := by dsimp only [swap₀]; rw [dite_eq_left h1]
      have hCm : C_arr m = (hGenPad g).choose := by dsimp only [C_arr]; rw [dite_eq_left (by omega : m.1 < N_real + N_pair)]
      rcases (hGenPad g).choose_spec.choose_spec with ⟨hc_f, _, hr_f, _, hr_eps, hΩsub, hSelf, hSf, _⟩
      have hFix : h4ConjParamV1 (cGen g) = cGen g := by dsimp only [cGen]; rw [dite_eq_left h1]; exact (hcR ⟨m.1, h1⟩).2.1
      have hCbEq : (hGenPad g).choose_spec.choose = (hGenPad g).choose := hSelf hFix
      have hΩeq : Ω_raw m = Metric.ball (cGen g) (rGen g) := by dsimp only [Ω_raw]; rw [hCm, hc_f, hr_f]
      have hΩmeq : Ω_mid m = Metric.ball (cGen g) (rGen g / 2) := by dsimp only [Ω_mid]; rw [hCm, hc_f, hr_f]
      rw [hSw]
      refine ⟨by rw [hCm, hc_f]; exact hcGen_K g, by rw [hCm, hr_f]; exact hrGen_pos g,
        by rw [hCm, hr_f]; exact hr_eps, hΩeq ▸ hΩsub,
        by rw [hΩeq, s34pc_h4ConjParam_ball, hFix], by rw [hΩmeq, s34pc_h4ConjParam_ball, hFix],
        fun _ _ _ => rfl, ?_⟩
      rw [hΩeq, hCm]; have h := hSf; rw [hCbEq] at h; exact h
    · by_cases h2 : m.1 < N_real + N_pair
      · let g : Fin G := ⟨m.1, h2⟩; let s : Fin N_pair := ⟨m.1 - N_real, by omega⟩
        have hSw : swap₀ m = ⟨m.1 + N_pair, by omega⟩ := by dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_left h2]
        have hCm : C_arr m = (hGenPad g).choose := by dsimp only [C_arr]; rw [dite_eq_left h2]
        have hCm' : C_arr (swap₀ m) = (hGenPad g).choose_spec.choose := by
          rw [hSw]; dsimp only [C_arr]; rw [dite_eq_right (by omega : ¬ m.1 + N_pair < N_real + N_pair)]
          exact hGenKey _ _ (by simp only [g]; omega)
        rcases (hGenPad g).choose_spec.choose_spec with ⟨hc_f, hc_b, hr_f, hr_b, hr_eps, hΩsub, _, hSf, _⟩
        have hΩeq : Ω_raw m = Metric.ball (cGen g) (rGen g) := by dsimp only [Ω_raw]; rw [hCm, hc_f, hr_f]
        have hΩeq' : Ω_raw (swap₀ m) = Metric.ball (h4ConjParamV1 (cGen g)) (rGen g) := by
          dsimp only [Ω_raw]; rw [hCm', hc_b, hr_b]
        have hΩmeq : Ω_mid m = Metric.ball (cGen g) (rGen g / 2) := by dsimp only [Ω_mid]; rw [hCm, hc_f, hr_f]
        have hΩmeq' : Ω_mid (swap₀ m) = Metric.ball (h4ConjParamV1 (cGen g)) (rGen g / 2) := by
          dsimp only [Ω_mid]; rw [hCm', hc_b, hr_b]
        have hr_half : rGen g ≤ dist (cGen g) (h4ConjParamV1 (cGen g)) / 2 := by
          dsimp only [cGen, rGen]; rw [dite_eq_right h1, dite_eq_right h1]; exact (hcP s).2.2.2.2
        refine ⟨by rw [hCm, hc_f]; exact hcGen_K g, by rw [hCm, hr_f]; exact hrGen_pos g,
          by rw [hCm, hr_f]; exact hr_eps, hΩeq ▸ hΩsub,
          by rw [hΩeq, hΩeq', s34pc_h4ConjParam_ball], by rw [hΩmeq, hΩmeq', s34pc_h4ConjParam_ball],
          fun p hp hFix => by
            rw [hΩeq, Metric.mem_ball] at hp
            have h1' := dist_triangle (cGen g) p (h4ConjParamV1 (cGen g))
            have h2' : dist p (h4ConjParamV1 (cGen g)) = dist p (cGen g) := by
              conv_lhs => rw [← hFix]
              exact s34pc_h4ConjParam_dist p (cGen g)
            rw [dist_comm (cGen g) p, h2'] at h1'; linarith,
          by rw [hΩeq, hCm, hCm']; exact hSf⟩
      · let g : Fin G := ⟨m.1 - N_pair, by omega⟩; let s : Fin N_pair := ⟨m.1 - N_pair - N_real, by omega⟩
        have hg_ge : ¬ g.1 < N_real := by dsimp only [g]; omega
        have hSw : swap₀ m = ⟨m.1 - N_pair, by omega⟩ := by dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_right h2]
        have hCm : C_arr m = (hGenPad g).choose_spec.choose := by dsimp only [C_arr]; rw [dite_eq_right h2]
        have hCm' : C_arr (swap₀ m) = (hGenPad g).choose := by
          rw [hSw]; dsimp only [C_arr]; rw [dite_eq_left (by omega : m.1 - N_pair < N_real + N_pair)]
        rcases (hGenPad g).choose_spec.choose_spec with ⟨hc_f, hc_b, hr_f, hr_b, hr_eps, hΩsub, _, _, hSb⟩
        have hΩeq : Ω_raw m = h4ConjParamV1 ⁻¹' Metric.ball (cGen g) (rGen g) := by
          dsimp only [Ω_raw]; rw [hCm, hc_b, hr_b, s34pc_h4ConjParam_ball]
        have hΩeq' : Ω_raw (swap₀ m) = Metric.ball (cGen g) (rGen g) := by dsimp only [Ω_raw]; rw [hCm', hc_f, hr_f]
        have hΩmeq : Ω_mid m = h4ConjParamV1 ⁻¹' Metric.ball (cGen g) (rGen g / 2) := by
          dsimp only [Ω_mid]; rw [hCm, hc_b, hr_b, s34pc_h4ConjParam_ball]
        have hΩmeq' : Ω_mid (swap₀ m) = Metric.ball (cGen g) (rGen g / 2) := by
          dsimp only [Ω_mid]; rw [hCm', hc_f, hr_f]
        have hr_half : rGen g ≤ dist (cGen g) (h4ConjParamV1 (cGen g)) / 2 := by
          dsimp only [cGen, rGen]; rw [dite_eq_right hg_ge, dite_eq_right hg_ge]; exact (hcP s).2.2.2.2
        refine ⟨by rw [hCm, hc_b]; exact hK_sym _ (hcGen_K g), by rw [hCm, hr_b]; exact hrGen_pos g,
          by rw [hCm, hr_b]; exact hr_eps,
          fun p hp => by rw [hΩeq] at hp; have h := hΩ₀_sym _ (hΩsub hp); rwa [s34pc_h4ConjParam_invol] at h,
          by rw [hΩeq, hΩeq']; ext p; simp only [Set.mem_preimage, s34pc_h4ConjParam_invol],
          by rw [hΩmeq, hΩmeq']; ext p; simp only [Set.mem_preimage, s34pc_h4ConjParam_invol],
          fun p hp hFix => by
            rw [hΩeq, Set.mem_preimage, hFix, Metric.mem_ball] at hp
            have h1' := dist_triangle (cGen g) p (h4ConjParamV1 (cGen g))
            have h2' : dist p (h4ConjParamV1 (cGen g)) = dist p (cGen g) := by
              conv_lhs => rw [← hFix]
              exact s34pc_h4ConjParam_dist p (cGen g)
            rw [dist_comm (cGen g) p, h2'] at h1'; linarith,
          by rw [hΩeq, hCm, hCm']; exact hSb⟩
  have hMid_cov : K_sym ⊆ ⋃ m : Fin M₀, Ω_mid m := by
    intro p hpK
    rcases hCov hpK with hR | hP
    · rcases Set.mem_iUnion.mp hR with ⟨l, hl⟩
      let m : Fin M₀ := ⟨l.1, by omega⟩
      have hCm : C_arr m = (hGenPad ⟨l.1, by omega⟩).choose := by
        dsimp only [C_arr]; rw [dite_eq_left (by omega : l.1 < N_real + N_pair)]
      have hSpec := (hGenPad ⟨l.1, by omega⟩).choose_spec.choose_spec
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      dsimp only [Ω_mid]; rw [hCm, hSpec.1, hSpec.2.2.1]; simpa only [cGen, rGen, dite_eq_left l.2] using hl
    · rcases Set.mem_iUnion.mp hP with ⟨s, hs | hsb⟩
      · let m : Fin M₀ := ⟨N_real + s.1, by omega⟩
        have hCm : C_arr m = (hGenPad ⟨N_real + s.1, by omega⟩).choose := by
          dsimp only [C_arr]; rw [dite_eq_left (by omega : N_real + s.1 < N_real + N_pair)]
        have hSpec := (hGenPad ⟨N_real + s.1, by omega⟩).choose_spec.choose_spec
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        dsimp only [Ω_mid]; rw [hCm, hSpec.1, hSpec.2.2.1]
        have hEqc : cGen ⟨N_real + s.1, by omega⟩ = cP s := by
          dsimp only [cGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        have hEqr : rGen ⟨N_real + s.1, by omega⟩ = rP s := by
          dsimp only [rGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        rwa [hEqc, hEqr]
      · let m : Fin M₀ := ⟨N_real + N_pair + s.1, by omega⟩
        have hCm : C_arr m = (hGenPad ⟨N_real + s.1, by omega⟩).choose_spec.choose := by
          dsimp only [C_arr]; rw [dite_eq_right (by omega : ¬ N_real + N_pair + s.1 < N_real + N_pair)]
          exact hGenKey _ _ (by dsimp only [m]; omega)
        have hSpec := (hGenPad ⟨N_real + s.1, by omega⟩).choose_spec.choose_spec
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        dsimp only [Ω_mid]; rw [hCm, hSpec.2.1, hSpec.2.2.2.1]
        have hEqc : cGen ⟨N_real + s.1, by omega⟩ = cP s := by
          dsimp only [cGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        have hEqr : rGen ⟨N_real + s.1, by omega⟩ = rP s := by
          dsimp only [rGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        rwa [hEqc, hEqr]
  have hM0_ne : (Finset.univ : Finset (Fin M₀)).Nonempty := by
    rcases hK_ne with ⟨p0, hp0⟩; rcases Set.mem_iUnion.mp (hMid_cov hp0) with ⟨m0, _⟩
    exact ⟨m0, Finset.mem_univ m0⟩
  let d_pad : ℝ := Finset.univ.inf' hM0_ne (fun m => (C_arr m).rad / 2)
  have hd_pad_pos : 0 < d_pad :=
    (Finset.lt_inf'_iff hM0_ne).mpr fun m _ => half_pos (hCarr_props m).2.1
  -- Step 6: Package all conclusions!
  refine ⟨M₀, swap₀, Ω_raw, Ω_mid, fun m => (C_arr m).ρ_base, n,
    fun m => (C_arr m).ref, fun m => (C_arr m).chartSwap, fun m => (C_arr m).R,
    fun m => (C_arr m).h_to, fun m => (C_arr m).h_from, fun m => (C_arr m).J_aff_orig,
    fun m => (C_arr m).J_aff, fun m => (C_arr m).U_tgt, fun m => (C_arr m).U_sq,
    fun m => (C_arr m).U_ov, fun m => (C_arr m).JOp, fun m => (C_arr m).TOp,
    fun m => (C_arr m).ZOp, fun m => (C_arr m).jMod, fun m => (C_arr m).comp,
    fun m => (C_arr m).V_mod, fun m => (C_arr m).V_mid, fun m => (C_arr m).V_sq,
    fun m => (C_arr m).q0, fun m => (C_arr m).rZ, fun m => (C_arr m).rTh,
    fun m => (C_arr m).phi_st, fun m => (C_arr m).straight, fun m => (C_arr m).iso,
    fun m => (C_arr m).isoInv, fun m => (C_arr m).τ_J, fun m => (C_arr m).InCore,
    d_pad, hn_pos, hd_pad_pos, hMid_cov, ?_, ?_⟩
  · intro m; have hP := hCarr_props m
    refine ⟨hSwap_invol m, Metric.isOpen_ball, Metric.isOpen_ball, hP.2.2.2.1,
      hP.2.2.2.2.1, hP.2.2.2.2.2.1, ?_, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.2.2.2.2.1⟩
    intro x hx y hy
    have hle : d_pad ≤ (C_arr m).rad / 2 := Finset.inf'_le (fun u => (C_arr u).rad / 2) (Finset.mem_univ m)
    rw [Metric.mem_ball] at hx hy ⊢
    calc dist y (C_arr m).center ≤ dist y x + dist x (C_arr m).center := dist_triangle _ _ _
      _ < d_pad + (C_arr m).rad / 2 := add_lt_add hy hx
      _ ≤ (C_arr m).rad / 2 + (C_arr m).rad / 2 := by linarith
      _ = (C_arr m).rad := add_halves _
  · intro m₁ m₂ p₀ hp₀ _ _ _ j₁ j₂ ab1 ab2 z hIC1 hIC2
    have hP1 := hCarr_props m₁; have hP1' := hCarr_props (swap₀ m₁)
    have hP2 := hCarr_props m₂; have hP2' := hCarr_props (swap₀ m₂)
    have hpb1 : h4ConjParamV1 p₀ ∈ Ω_raw (swap₀ m₁) := by rw [hP1.2.2.2.2.1, Set.mem_preimage, s34pc_h4ConjParam_invol]; exact hp₀.1
    have hpb2 : h4ConjParamV1 p₀ ∈ Ω_raw (swap₀ m₂) := by rw [hP2.2.2.2.2.1, Set.mem_preimage, s34pc_h4ConjParam_invol]; exact hp₀.2
    have hS1' : S34PCSideProp F f₁ φ_exp ψ_exp (h4ConjParamV1 ⁻¹' Ω_raw m₁) ε_ov (C_arr (swap₀ m₁)) (C_arr m₁) := by
      have h := hP1'.2.2.2.2.2.2.2; rwa [hSwap_invol m₁, hP1.2.2.2.2.1] at h
    have hS2' : S34PCSideProp F f₁ φ_exp ψ_exp (h4ConjParamV1 ⁻¹' Ω_raw m₂) ε_ov (C_arr (swap₀ m₂)) (C_arr m₂) := by
      have h := hP2'.2.2.2.2.2.2.2; rwa [hSwap_invol m₂, hP2.2.2.2.2.1] at h
    exact s34pc_allpairs_opParent hRefRig hJrevCoc F f₁ φ_exp ψ_exp K_sym Ω₀ hEpsOv
      (C_arr m₁) (C_arr (swap₀ m₁)) (C_arr m₂) (C_arr (swap₀ m₂)) (Ω_raw m₁) (Ω_raw m₂)
      Metric.isOpen_ball Metric.isOpen_ball hP1.2.2.2.1 hΩ₀_sym hP1.1 hP1'.1 hP2.1 hP2'.1
      hP1.2.2.2.2.2.2.2 hS1' hP2.2.2.2.2.2.2.2 hS2' hp₀
      ((Metric.mem_ball.mp hp₀.1).trans hP1.2.2.1) ((Metric.mem_ball.mp hp₀.2).trans hP2.2.2.1)
      ((Metric.mem_ball.mp hpb1).trans hP1'.2.2.1) ((Metric.mem_ball.mp hpb2).trans hP2'.2.2.1)
      hIC1 hIC2

end ProjectiveTwistorEinsteinGerms.Cards

end
