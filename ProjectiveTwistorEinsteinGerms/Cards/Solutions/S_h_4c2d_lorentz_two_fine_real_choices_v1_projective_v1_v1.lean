module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_two_fine_real_choices_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/- Elementary chart and cone identities used also in the old-center
cover construction. No common padding of the two chart sets is needed. -/
private theorem twoChoices_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private theorem twoChoices_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (twoChoices_conjVec_invol p.1) (star_star p.2)

private theorem twoChoices_atlas_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem twoChoices_atlas_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  ⟨h1.1, h1.2.symm.trans (by rw [hpq.2]; exact hqr.2)⟩

private theorem twoChoices_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem twoChoices_tube_eq {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem twoChoices_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]

private theorem twoChoices_opToCal_conj {ι : Type} (O : IndependentOperatorTuple ι) :
    opToCalibratedAffine (conjOpTuple O) = conjCalibratedAffineTuple (opToCalibratedAffine O) := rfl

private theorem twoChoices_f1ConjPhaseSet_sector {U : Set F1PhasePt} (hUs : U ⊆ f1ConicSector) :
    f1ConjPhaseSet U ⊆ f1ConicSector := fun _ hq => star_ne_zero.mp (hUs hq)

private theorem twoChoices_p1p1_to_unit_disk (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (z' : ℂ × ℂ), ‖z'.1‖ ≤ 1 ∧ ‖z'.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' z' := by
  have h1 : ∀ (b : Bool) (u : ℂ), ∃ (b' : Bool) (u' : ℂ), ‖u'‖ ≤ 1 ∧ P1Same b u b' u' := by
    intro b u
    by_cases hle : ‖u‖ ≤ 1
    · exact ⟨b, u, hle, Or.inl ⟨rfl, rfl⟩⟩
    · have hgt : 1 < ‖u‖ := lt_of_not_ge hle
      have hu : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hgt)
      exact ⟨!b, u⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt hgt),
        Or.inr ⟨by cases b <;> decide, hu, rfl⟩⟩
  obtain ⟨a', z1', hz1', hP1⟩ := h1 ab1 z.1
  obtain ⟨b', z2', hz2', hP2⟩ := h1 ab2 z.2
  exact ⟨a', b', (z1', z2'), hz1', hz2', ⟨hP1, hP2⟩⟩

private theorem twoChoices_q0_atlasSame_inChart {ι : Type} {Lam : ℂ} (R : IndependentOperatorTuple ι)
    (hR : IsIndependentOperatorObjectV2 Lam R) {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ}
    (hP : P1P1Same ab1 ab2 z ab1' ab2' z') {j : ι}
    (hIn : AtlasInChart R.OY (R.Q 0 ab1' ab2' z') j) :
    AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j ∧
      atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j = atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j := by
  have hA := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hS := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 ab1 ab2 z ab1' ab2' z' hP
  have hT := twoChoices_atlas_trans hA hS
    (show AtlasSame R.OY R.phiY (R.Q 0 ab1' ab2' z') (j, atlasCoord R.phiY (R.Q 0 ab1' ab2' z') j) from ⟨hIn, rfl⟩)
  exact ⟨hT.1, hT.2⟩


/-- Two relatively closed active loci give a relatively closed active
pair, even when the two open domains differ. -/
private theorem mixedCoresClosed {k : ℕ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)}
    {I J : Type} {A : H1PassiveParameterV1 k → I → Bool → Bool → ℂ × ℂ → Prop}
    {B : H1PassiveParameterV1 k → J → Bool → Bool → ℂ × ℂ → Prop}
    (h₁ : IsOpen Ω₁) (h₂ : IsOpen Ω₂)
    (ha : ∀ i a b, IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω₁ ∧ ¬ A x.1 i a b x.2})
    (hb : ∀ j a b, IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω₂ ∧ ¬ B x.1 j a b x.2})
    (i : I) (j : J) (a b : Bool) :
    IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
      x.1 ∈ Ω₁ ∩ Ω₂ ∧ ¬ (A x.1 i a b x.2 ∧ B x.1 j a b x.2)} := by
  have he : {x : H1PassiveParameterV1 k × (ℂ × ℂ) |
        x.1 ∈ Ω₁ ∩ Ω₂ ∧ ¬ (A x.1 i a b x.2 ∧ B x.1 j a b x.2)} =
      ((Ω₁ ∩ Ω₂) ×ˢ Set.univ) ∩
        ({x | x.1 ∈ Ω₁ ∧ ¬ A x.1 i a b x.2} ∪ {x | x.1 ∈ Ω₂ ∧ ¬ B x.1 j a b x.2}) := by
    ext x
    constructor
    · rintro ⟨⟨h1,h2⟩,hn⟩
      refine ⟨⟨⟨h1,h2⟩,trivial⟩,?_⟩
      by_cases h : A x.1 i a b x.2
      · exact Or.inr ⟨h2,fun h' => hn ⟨h,h'⟩⟩
      · exact Or.inl ⟨h1,h⟩
    · rintro ⟨⟨h12,_⟩,⟨_,hn⟩ | ⟨_,hn⟩⟩
      · exact ⟨h12,fun h => hn h.1⟩
      · exact ⟨h12,fun h => hn h.2⟩
  rw [he]
  exact ((h₁.inter h₂).prod isOpen_univ).inter ((ha i a b).union (hb j a b))

/- Extend the old-center argument to independently chosen finite
refinements. The original atlas identifies the direct pair. The reverse
comparison cocycle identifies the conjugate pair. Return to the actual
nonzero phase scale before using the conjugate parent. -/
set_option maxHeartbeats 1200000 in
private theorem twoChoices_allpairs_opParent
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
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
    {n₁ n₂ : ℕ}
    {C₁ C₁' : H4FineRealChartV1 (k := k) (ι := ι) n₁}
    {C₂ C₂' : H4FineRealChartV1 (k := k) (ι := ι) n₂}
    {Ω₁ Ω₁' Ω₂ Ω₂' : Set (H1PassiveParameterV1 k)}
    (hS1 : IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ ε_ov Ω₁ C₁ C₁')
    (hS1' : IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ ε_ov Ω₁' C₁' C₁)
    (hS2 : IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ ε_ov Ω₂ C₂ C₂')
    (hS2' : IsH4FineRealSideV1Projective F f₁ K_sym Ω₀ ε_ov Ω₂' C₂' C₂)
    {p₀ : H1PassiveParameterV1 k} (hp₀ : p₀ ∈ Ω₁ ∩ Ω₂)
    (hpb : h4ConjParamV1 p₀ ∈ Ω₁' ∩ Ω₂')
    {j₁ : Fin n₁} {j₂ : Fin n₂} {ab1 ab2 : Bool} {z : ℂ × ℂ}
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
  have hCh1 := hS1.2.2.2.1
  have hCh1' := hS1'.2.2.2.1
  have hCh2 := hS2.2.2.2.1
  have hCh2' := hS2'.2.2.2.1
  rcases hS1.2.2.2.2.2.2.2 p₀ hp₀.1 j₁ ab1 ab2 z hIC1 with ⟨hIn1, hq1_sq, hqb1_sq, ⟨v₁, hv₁_core, hv₁_d⟩, ⟨w₁, hw₁_core, hw₁_d⟩⟩
  rcases hS2.2.2.2.2.2.2.2 p₀ hp₀.2 j₂ ab1 ab2 z hIC2 with ⟨hIn2, hq2_sq, hqb2_sq, ⟨v₂, hv₂_core, hv₂_d⟩, ⟨w₂, hw₂_core, hw₂_d⟩⟩
  have hCh1_0 := hCh1.2.2.2.2.2.2.2.1; have hCh1'_0 := hCh1'.2.2.2.2.2.2.2.1
  have hCh2_0 := hCh2.2.2.2.2.2.2.2.1; have hCh2'_0 := hCh2'.2.2.2.2.2.2.2.1
  have hpb1 := hpb.1
  have hpb2 := hpb.2
  have hOp0 := F.base.fibre p₀ (F.param_subset (hCh1.2.1 hp₀.1))
  have hLam : L p₀bar.1 p₀bar.2 = star (L p₀.1 p₀.2) :=
    hRefRig.1 (hCh1'_0 p₀bar hpb1).1 (hCh1_0 p₀ hp₀.1).2.1
  have hOpBar_src : IsIndependentOperatorObjectV2 (star (L p₀.1 p₀.2)) (O p₀bar.1 p₀bar.2) := by
    have h := F.base.fibre p₀bar (F.param_subset (hCh1.2.2.1 p₀ hp₀.1)); rwa [hLam] at h
  have hS1_a := (((hCh1_0 p₀ hp₀.1).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₁ hIn1).1
  have hS2_a := (((hCh2_0 p₀ hp₀.2).2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j₂ hIn2).1
  have hS12 := twoChoices_atlas_trans hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS1_a
    (twoChoices_atlas_symm hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hS2_a)
  obtain ⟨β₁, hβ1_i, hβ1_j, hβ1_p, hβ1_Ui, hβ1_Uj⟩ :=
    hEpsOv (C₁.ref j₁) (C₂.ref j₂) p₀ C₁.center C₂.center v₁ v₂ y₁ y₂
      (hS1.2.1 hp₀.1) hS1.1 hS2.1 hv₁_core hv₂_core
      (hS1.2.2.1 _ hp₀.1) (hS2.2.2.1 _ hp₀.2) hS12.1 hS12.2 hv₁_d hv₂_d
  have hR1' : IsIndependentOperatorObjectV2 (star (L p₀.1 p₀.2)) (C₁'.R p₀bar) := by
    have h := (hCh1'_0 p₀bar hpb1).1; rwa [hLam] at h
  have hR2' : IsIndependentOperatorObjectV2 (star (L p₀.1 p₀.2)) (C₂'.R p₀bar) := by
    have h := (hCh2'_0 p₀bar hpb2).1; rwa [hLam] at h
  have hJorig : IsCalibratedAffineComparison (opToCalibratedAffine (O p₀bar.1 p₀bar.2))
      (conjCalibratedAffineTuple (opToCalibratedAffine (O p₀.1 p₀.2))) (C₁'.J_aff_orig p₀bar) := by
    have h := (hCh1'.2.2.2.2.1.2.2.2.1 p₀bar hpb1).1; simp only [p₀bar, twoChoices_h4ConjParam_invol] at h ⊢; exact h
  have hJ1' : IsCalibratedAffineComparison (opToCalibratedAffine (C₁'.R p₀bar))
      (conjCalibratedAffineTuple (opToCalibratedAffine (C₁.R p₀))) (C₁'.J_aff p₀bar) := by
    have h := (hCh1'_0 p₀bar hpb1).2.2.2.2.2.2.2.2.2.2.1
    simp only [p₀bar, twoChoices_h4ConjParam_invol, twoChoices_opToCal_conj] at h ⊢; exact h
  have hJ2' : IsCalibratedAffineComparison (opToCalibratedAffine (C₂'.R p₀bar))
      (conjCalibratedAffineTuple (opToCalibratedAffine (C₂.R p₀))) (C₂'.J_aff p₀bar) := by
    have h := (hCh2'_0 p₀bar hpb2).2.2.2.2.2.2.2.2.2.2.1
    simp only [p₀bar, twoChoices_h4ConjParam_invol, twoChoices_opToCal_conj] at h ⊢; exact h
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
  have hPC1 : f1PhaseToContact q₁ = y₁ := twoChoices_phaseToContact_contactToPhase y₁ one_ne_zero
  have hPC2 : f1PhaseToContact q₂ = y₂ := twoChoices_phaseToContact_contactToPhase y₂ one_ne_zero
  have hS12e : (O p₀.1 p₀.2).phiY (C₁.ref j₁) (C₂.ref j₂) y₁ = y₂ := hS12.2
  have hC := hCoc i₁ j₁ i₂ j₂ y₁ (hW1s ab1 ab2 z j₁ hIn1) hS12.1 (hS12e ▸ hW2s ab1 ab2 z j₂ hIn2)
    (hPC1 ▸ hDt1.2.1) (hS12e ▸ hPC2 ▸ hDt2.2.1)
    (hPC1 ▸ hDt1.2.2.1) (hS12e ▸ hPC2 ▸ hDt2.2.2.1)
  have hqb1_sec : qbar₁ ∈ f1ConicSector :=
    twoChoices_f1ConjPhaseSet_sector (hCh1'.2.2.2.2.2.2.2.2.2.1 i₁).2.2.1 hqb1_sq.1
  have hqb2_sec : qbar₂ ∈ f1ConicSector :=
    twoChoices_f1ConjPhaseSet_sector (hCh2'.2.2.2.2.2.2.2.2.2.1 i₂).2.2.1 hqb2_sq.1
  have hPC_qb1 : f1PhaseToContact qbar₁ =
      atlasCoord (conjOpTuple (C₁'.R p₀bar)).phiY ((conjCalibratedAffineHom (C₁'.J_aff p₀bar)).fInv (j₁, y₁)) i₁ := by
    exact (twoChoices_phaseToContact_contactToPhase (atlasCoord (conjOpTuple (C₁'.R p₀bar)).phiY
      ((conjCalibratedAffineHom (C₁'.J_aff p₀bar)).fInv (j₁, f1PhaseToContact q₁)) i₁) hqb1_sec).trans (by rw [hPC1])
  have hPC_qb2 : f1PhaseToContact qbar₂ =
      atlasCoord (conjOpTuple (C₂'.R p₀bar)).phiY ((conjCalibratedAffineHom (C₂'.J_aff p₀bar)).fInv (j₂, y₂)) i₂ := by
    exact (twoChoices_phaseToContact_contactToPhase (atlasCoord (conjOpTuple (C₂'.R p₀bar)).phiY
      ((conjCalibratedAffineHom (C₂'.J_aff p₀bar)).fInv (j₂, f1PhaseToContact q₂)) i₂) hqb2_sec).trans (by rw [hPC2])
  have hOY_bar : conjVec (f1PhaseToContact qbar₁) ∈ (O p₀bar.1 p₀bar.2).OY (C₁'.ref i₁) (C₂'.ref i₂) := by
    rw [hPC_qb1]; exact hC.2.1
  have hPhi_bar : (O p₀bar.1 p₀bar.2).phiY (C₁'.ref i₁) (C₂'.ref i₂) (conjVec (f1PhaseToContact qbar₁)) =
      conjVec (f1PhaseToContact qbar₂) := by
    rw [hPC_qb1, hPC_qb2]
    have h := congrArg conjVec hC.2.2.1
    rw [hS12e] at h
    exact (twoChoices_conjVec_invol _).symm.trans h
  obtain ⟨β₂, hβ2_i, hβ2_j, hβ2_p, hβ2_Ui, hβ2_Uj⟩ :=
    hEpsOv (C₁'.ref i₁) (C₂'.ref i₂) p₀bar C₁'.center C₂'.center w₁ w₂
      (conjVec (f1PhaseToContact qbar₁)) (conjVec (f1PhaseToContact qbar₂))
      (hS1'.2.1 hpb1) hS1'.1 hS2'.1 hw₁_core hw₂_core
      (hS1'.2.2.1 _ hpb1) (hS2'.2.2.1 _ hpb2) hOY_bar hPhi_bar hw₁_d hw₂_d
  have hScale : ∀ {U : Set F1PhasePt} (hUc : f1IsConic U) {q : F1PhasePt} (hq : q ∈ f1ConicSector),
      f1ContactToPhase (conjVec (f1PhaseToContact q)) 1 ∈ U → (conjVec q.1, conjVec q.2) ∈ U := by
    intro U hUc q hq hMem
    have hSec : (conjVec q.1, conjVec q.2) ∈ f1ConicSector := star_ne_zero.mpr hq
    have hT := twoChoices_tube_eq hSec; rw [twoChoices_phaseToContact_conj] at hT
    have hS := hUc _ hMem ((conjVec q.1, conjVec q.2).2 0) hSec; rwa [hT] at hS
  exact ⟨β₁, β₂, hIn1, hIn2, hq1_sq, hq2_sq, hqb1_sq, hqb2_sq,
    hβ1_i, hβ1_j, hβ1_p, hβ1_Ui, hβ1_Uj, hβ2_i, hβ2_j, hβ2_p,
    hScale (F.base.opParent β₂).U_i_conic hqb1_sec hβ2_Ui,
    hScale (F.base.opParent β₂).U_j_conic hqb2_sec hβ2_Uj⟩

/- Choose the radius once. For every active pair use the direct and
conjugate parent results, reduce arbitrary angular inputs to the closed
bidisc, then glue with the very same operators and module maps. -/
set_option maxHeartbeats 1200000 in
theorem S_h_4c2d_lorentz_two_fine_real_choices_v1_projective_v1_v1
    (hRadius : T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1)
    (hRefRig : T_h_4c2d_lorentz_family_refinement_rigidity_v1)
    (hJrevCoc : T_h_4c2d_lorentz_family_paired_jrev_cocycle_v1)
    (hGlue : T_h_4c2d_lorentz_family_overlap_gluing_v1_projective_v1) :
    T_h_4c2d_lorentz_two_fine_real_choices_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K Ω₀ hΩ hΩF hK hKΩ hB2
  obtain ⟨ε,hε,hr⟩ := hRadius F K Ω₀ hΩ hΩF hK hKΩ hB2
  refine ⟨ε,hε,?_⟩
  intro f₁ Ω₁ Ω₂ n₁ n₂ A A' B B' hA hA' hB hB' p hp
  have hp' : h4ConjParamV1 p ∈ (h4ConjParamV1 ⁻¹' Ω₁) ∩ (h4ConjParamV1 ⁻¹' Ω₂) := by
    change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₁ ∩ Ω₂
    rwa [twoChoices_h4ConjParam_invol]
  have hpp : h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₁ ∩ Ω₂ := by
    rwa [twoChoices_h4ConjParam_invol]
  have ha := hA.2.2.2.1
  have ha' := hA'.2.2.2.1
  have hb := hB.2.2.2.1
  have hb' := hB'.2.2.2.1
  obtain ⟨G,W,W',P,P',hG,hpG,hSub,hSym,hSelf,hPos,hNeg,hCov,hCov'⟩ :=
    hGlue.2 F f₁ Ω₁ Ω₂ A.ρ_base A'.ρ_base B.ρ_base B'.ρ_base n₁ n₂
      A.ref A'.ref B.ref B'.ref A.chartSwap A'.chartSwap B.chartSwap B'.chartSwap
      A.R A'.R B.R B'.R
      A.h_to A'.h_to A.h_from A'.h_from B.h_to B'.h_to B.h_from B'.h_from
      A.J_aff_orig A'.J_aff_orig B.J_aff_orig B'.J_aff_orig
      A.J_aff A'.J_aff B.J_aff B'.J_aff
      A.U_tgt A'.U_tgt A.U_sq A'.U_sq A.U_ov A'.U_ov
      B.U_tgt B'.U_tgt B.U_sq B'.U_sq B.U_ov B'.U_ov
      A.JOp A'.JOp A.TOp A'.TOp A.ZOp A'.ZOp A.jMod A'.jMod A.comp A'.comp
      B.JOp B'.JOp B.TOp B'.TOp B.ZOp B'.ZOp B.jMod B'.jMod B.comp B'.comp
      A.V_mod A'.V_mod A.V_mid A'.V_mid A.V_sq A'.V_sq A.q0 A'.q0 A.rZ A.rTh A'.rZ A'.rTh
      A.phi_st A'.phi_st A.straight A'.straight A.iso A.isoInv A'.iso A'.isoInv A.τ_J A'.τ_J
      B.V_mod B'.V_mod B.V_mid B'.V_mid B.V_sq B'.V_sq B.q0 B'.q0 B.rZ B.rTh B'.rZ B'.rTh
      B.phi_st B'.phi_st B.straight B'.straight B.iso B.isoInv B'.iso B'.isoInv B.τ_J B'.τ_J
      p A.InCore B.InCore A'.InCore B'.InCore ha ha' hb hb'
      hA.2.2.2.2.1 hA'.2.2.2.2.1 hB.2.2.2.2.1 hB'.2.2.2.2.1 hp
      (by
        intro a₁ a₂ z
        obtain ⟨b₁,b₂,u,hu₁,hu₂,hAng⟩ := twoChoices_p1p1_to_unit_disk a₁ a₂ z
        obtain ⟨i,hi⟩ := hA.2.2.2.2.2.2.1 p hp.1 b₁ b₂ u hu₁ hu₂
        obtain ⟨j,hj⟩ := hB.2.2.2.2.2.2.1 p hp.2 b₁ b₂ u hu₁ hu₂
        obtain ⟨c,d,hIn₁,hIn₂,hRest⟩ :=
          twoChoices_allpairs_opParent hRefRig hJrevCoc F f₁ K Ω₀ hr hA hA' hB hB' hp hp' hi hj
        have h₁ := twoChoices_q0_atlasSame_inChart (A.R p) (ha.2.2.2.2.2.2.2.1 p hp.1).1 hAng hIn₁
        have h₂ := twoChoices_q0_atlasSame_inChart (B.R p) (hb.2.2.2.2.2.2.2.1 p hp.2).1 hAng hIn₂
        exact ⟨i,j,c,d,h₁.1,h₂.1,by simpa only [h₁.2,h₂.2] using hRest⟩)
      (mixedCoresClosed (A := A.InCore) (B := B.InCore) ha.1 hb.1
        hA.2.2.2.2.2.1 hB.2.2.2.2.2.1)
      (mixedCoresClosed (A := A'.InCore) (B := B'.InCore) ha'.1 hb'.1
        hA'.2.2.2.2.2.1 hB'.2.2.2.2.2.1)
      (fun _ _ _ _ _ _ _ hi hj =>
        twoChoices_allpairs_opParent hRefRig hJrevCoc F f₁ K Ω₀ hr hA hA' hB hB' hp hp' hi hj)
      (fun _ _ _ _ _ _ _ hi hj => by
        have h :=
          twoChoices_allpairs_opParent hRefRig hJrevCoc F f₁ K Ω₀ hr hA' hA hB' hB hp' hpp hi hj
        simpa only [twoChoices_h4ConjParam_invol] using h)
  refine ⟨G,W,W',P,P',hG,hpG,hSub,hSym,?_,hPos,hNeg,hCov,hCov'⟩
  intro hFix hEqA hEqB
  subst A'
  subst B'
  exact hSelf hFix rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end ProjectiveTwistorEinsteinGerms.Cards

end
