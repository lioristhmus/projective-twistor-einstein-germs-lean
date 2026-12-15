module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_cohomologous_equivalence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_form_descent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_quotient_contour_rigidity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_short_leaf_e2_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_universal_calibration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_neg_massless_free_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Proof of Proposition 7.3 (`S_7_3_ordinary_registration_v1`)

Constructs the Proposition 7.3 registration rule `Γ : 𝒜_Λ → 𝔚_Λ` (`ordinaryRegister`) for every
`Λ : ℂ` (including `Λ = 0`) and arbitrary Weyl type:
1. Characterizes `OriginalInputEquiv` via exact agreement of flat-contour free records
   `(generationPlus, generationMinus)` using Theorem 3.1;
2. Forms the bounded 1-parameter Cartan family `t ↦ (U⁺, t U⁻; Λ)` via `T_6_1_cartan_family_uniform_geometry_v1`,
   extracts `(g_+, E_+, ψ = ∂_t|_{t=0} Ψ⁻)` via `T_7_3_neg_massless_free_records`, builds the
   normalized two-chart short-leaf quotient `Z(g_+)` via `T_7_2_alpha_integrable`,
   `T_7_2_alpha_quotient_ordinary_core`, `T_7_2_alpha_form_descent`, `T_7_2_universal_calibration`,
   and `T_7_2_short_leaf_e2_bridge`, and installs `β := e1TwoChartCocycle (e1PenroseInverse ... ψ)`;
3. Proves `IsOrdinaryRegisteredObj`, `IsOrdinaryTuple`, the first counit `d_rec ∘ Γ = 1`,
   `OriginalInputEquiv`-invariance up to `OrdinaryTupleComparable`, compact `K_Z` derivative-linear
   bounds, and §E.5 finite-jet filtration preservation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Original-input Čech equivalence and residue encoders -/

private theorem reg_cechOverlap_mono {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') :
    cechOverlapDomain δ ρ ⊆ cechOverlapDomain δ' ρ' := by
  intro p hp
  refine ⟨⟨lt_of_lt_of_le hp.1.1 hδ, lt_of_lt_of_le hp.1.2 hρ⟩, hp.2.1,
    ⟨lt_of_lt_of_le hp.2.2.1 hδ, lt_of_lt_of_le hp.2.2.2 hρ⟩⟩

private theorem reg_cechChart_mono {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') :
    cechChartDomain δ ρ ⊆ cechChartDomain δ' ρ' := by
  intro p hp
  exact ⟨lt_of_lt_of_le hp.1 hδ, lt_of_lt_of_le hp.2 hρ⟩

private theorem reg_cech_same_fun {m : ℤ} {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (h1 : IsCechRep δ₁ ρ₁ F) (h2 : IsCechRep δ₂ ρ₂ F) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min h1.1 h2.1, lt_min h1.2.1 h2.2.1,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private theorem reg_plus_factorial_and_encode
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    {c : CechClassRep} (hc : IsCechClassRep c) :
    let U := residueFlatRecordPlus (residueFlatContourPlus c.2.2)
    ResidueFactorialPlus U ∧
    IsCechClassRep (ordinaryEncodePlusRep U) ∧
    CechClassRepEquiv 2 (ordinaryEncodePlusRep U) c ∧
    CechClassRepEquiv 2 c (ordinaryEncodePlusRep U) := by
  obtain ⟨U, hU_fac, δ', ρ', hδ'_pos, hρ'_gt, hδ'_le, hρ'_le, aN, aS, haN, haS, hsum1⟩ :=
    hCorr.1.1 c.1 c.2.1 c.2.2 hc
  obtain ⟨δe, ρe, hrep_e, hsum2⟩ := hCorr.1.2.2 U hU_fac
  have hcoh_c_e : CechCohomologous 2 c.1 c.2.1 c.2.2 δe ρe (residueEncoderPlus U) := by
    refine ⟨min δ' δe, min ρ' ρe, lt_min hδ'_pos hrep_e.1, lt_min hρ'_gt hrep_e.2.1,
      le_trans (min_le_left _ _) hδ'_le, min_le_right _ _,
      le_trans (min_le_left _ _) hρ'_le, min_le_right _ _,
      aN, aS, haN.mono (reg_cechChart_mono (min_le_left _ _) (min_le_left _ _)),
      haS.mono (reg_cechChart_mono (min_le_left _ _) (min_le_left _ _)), ?_⟩
    intro p hp
    have h1 := hsum1 p (reg_cechOverlap_mono (min_le_left _ _) (min_le_left _ _) hp)
    have h2 := hsum2 p (reg_cechOverlap_mono (min_le_right _ _) (min_le_right _ _) hp)
    have heq : c.2.2 p - cechDiff 2 aN aS p = residueEncoderPlus U p := h1.unique h2
    linear_combination heq
  obtain ⟨_, _, _, hrec⟩ := hRepInd.1.2 U hU_fac c.1 c.2.1 c.2.2 δe ρe hc hcoh_c_e
  have hU_eq : residueFlatRecordPlus (residueFlatContourPlus c.2.2) = U := funext hrec
  rw [hU_eq]
  have hex : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderPlus U) := ⟨(δe, ρe), hrep_e⟩
  have hrep_enc : IsCechClassRep (ordinaryEncodePlusRep U) := by
    unfold IsCechClassRep ordinaryEncodePlusRep
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hcoh_e_enc : CechCohomologous 2 δe ρe (residueEncoderPlus U)
      (ordinaryEncodePlusRep U).1 (ordinaryEncodePlusRep U).2.1 (ordinaryEncodePlusRep U).2.2 := by
    have hfn : (ordinaryEncodePlusRep U).2.2 = residueEncoderPlus U := by
      unfold ordinaryEncodePlusRep; rw [dite_eq_left hex]
    rw [hfn]
    exact reg_cech_same_fun hrep_e (by rwa [← hfn])
  have hce : CechClassRepEquiv 2 c (ordinaryEncodePlusRep U) :=
    (hEquiv 2).trans (x := ⟨c, hc⟩) (y := ⟨(δe, ρe, residueEncoderPlus U), hrep_e⟩)
      (z := ⟨ordinaryEncodePlusRep U, hrep_enc⟩) hcoh_c_e hcoh_e_enc
  have hec : CechClassRepEquiv 2 (ordinaryEncodePlusRep U) c :=
    (hEquiv 2).symm (x := ⟨c, hc⟩) (y := ⟨ordinaryEncodePlusRep U, hrep_enc⟩) hce
  exact ⟨hU_fac, hrep_enc, hec, hce⟩

private theorem reg_minus_factorial_and_encode
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    {c : CechClassRep} (hc : IsCechClassRep c) :
    let U := residueFlatRecordMinus (residueFlatContourMinus c.2.2)
    ResidueFactorialMinus U ∧
    IsCechClassRep (ordinaryEncodeMinusRep U) ∧
    CechClassRepEquiv (-6) (ordinaryEncodeMinusRep U) c ∧
    CechClassRepEquiv (-6) c (ordinaryEncodeMinusRep U) := by
  obtain ⟨U, hU_fac, δ', ρ', hδ'_pos, hρ'_gt, hδ'_le, hρ'_le, aN, aS, haN, haS, hsum1⟩ :=
    hCorr.2.1 c.1 c.2.1 c.2.2 hc
  obtain ⟨δe, ρe, hrep_e, hsum2⟩ := hCorr.2.2.2 U hU_fac
  have hcoh_c_e : CechCohomologous (-6) c.1 c.2.1 c.2.2 δe ρe (residueEncoderMinus U) := by
    refine ⟨min δ' δe, min ρ' ρe, lt_min hδ'_pos hrep_e.1, lt_min hρ'_gt hrep_e.2.1,
      le_trans (min_le_left _ _) hδ'_le, min_le_right _ _,
      le_trans (min_le_left _ _) hρ'_le, min_le_right _ _,
      aN, aS, haN.mono (reg_cechChart_mono (min_le_left _ _) (min_le_left _ _)),
      haS.mono (reg_cechChart_mono (min_le_left _ _) (min_le_left _ _)), ?_⟩
    intro p hp
    have h1 := hsum1 p (reg_cechOverlap_mono (min_le_left _ _) (min_le_left _ _) hp)
    have h2 := hsum2 p (reg_cechOverlap_mono (min_le_right _ _) (min_le_right _ _) hp)
    have heq : c.2.2 p - cechDiff (-6) aN aS p = residueEncoderMinus U p := h1.unique h2
    linear_combination heq
  obtain ⟨_, _, _, hrec⟩ := hRepInd.2.2 U hU_fac c.1 c.2.1 c.2.2 δe ρe hc hcoh_c_e
  have hU_eq : residueFlatRecordMinus (residueFlatContourMinus c.2.2) = U := funext hrec
  rw [hU_eq]
  have hex : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus U) := ⟨(δe, ρe), hrep_e⟩
  have hrep_enc : IsCechClassRep (ordinaryEncodeMinusRep U) := by
    unfold IsCechClassRep ordinaryEncodeMinusRep
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hcoh_e_enc : CechCohomologous (-6) δe ρe (residueEncoderMinus U)
      (ordinaryEncodeMinusRep U).1 (ordinaryEncodeMinusRep U).2.1 (ordinaryEncodeMinusRep U).2.2 := by
    have hfn : (ordinaryEncodeMinusRep U).2.2 = residueEncoderMinus U := by
      unfold ordinaryEncodeMinusRep; rw [dite_eq_left hex]
    rw [hfn]
    exact reg_cech_same_fun hrep_e (by rwa [← hfn])
  have hce : CechClassRepEquiv (-6) c (ordinaryEncodeMinusRep U) :=
    (hEquiv (-6)).trans (x := ⟨c, hc⟩) (y := ⟨(δe, ρe, residueEncoderMinus U), hrep_e⟩)
      (z := ⟨ordinaryEncodeMinusRep U, hrep_enc⟩) hcoh_c_e hcoh_e_enc
  have hec : CechClassRepEquiv (-6) (ordinaryEncodeMinusRep U) c :=
    (hEquiv (-6)).symm (x := ⟨c, hc⟩) (y := ⟨ordinaryEncodeMinusRep U, hrep_enc⟩) hce
  exact ⟨hU_fac, hrep_enc, hec, hce⟩

private theorem reg_originalInputEquiv_iff
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    {a₁ a₂ : OriginalInputRep} (ha₁ : IsOriginalInput a₁) (ha₂ : IsOriginalInput a₂) :
    OriginalInputEquiv a₁ a₂ ↔
      residueFlatRecordPlus (residueFlatContourPlus a₁.1.2.2) =
        residueFlatRecordPlus (residueFlatContourPlus a₂.1.2.2) ∧
      residueFlatRecordMinus (residueFlatContourMinus a₁.2.2.2) =
        residueFlatRecordMinus (residueFlatContourMinus a₂.2.2.2) := by
  constructor
  · intro heq
    obtain ⟨_, _, _, hrec_p⟩ := hRepInd.1.1 _ _ _ _ _ _ ha₁.1 ha₂.1 heq.1
    obtain ⟨_, _, _, hrec_m⟩ := hRepInd.2.1 _ _ _ _ _ _ ha₁.2 ha₂.2 heq.2
    exact ⟨funext hrec_p, funext hrec_m⟩
  · rintro ⟨hp, hm⟩
    have h1p := reg_plus_factorial_and_encode hEquiv hRepInd hCorr ha₁.1
    have h2p := reg_plus_factorial_and_encode hEquiv hRepInd hCorr ha₂.1
    have h1m := reg_minus_factorial_and_encode hEquiv hRepInd hCorr ha₁.2
    have h2m := reg_minus_factorial_and_encode hEquiv hRepInd hCorr ha₂.2
    have heq_p : CechClassRepEquiv 2 a₁.1 a₂.1 := by
      have h1' : CechClassRepEquiv 2 a₁.1
          (ordinaryEncodePlusRep (residueFlatRecordPlus (residueFlatContourPlus a₂.1.2.2))) := by
        rw [← hp]; exact h1p.2.2.2
      exact (hEquiv 2).trans (x := ⟨a₁.1, ha₁.1⟩)
        (y := ⟨ordinaryEncodePlusRep (residueFlatRecordPlus (residueFlatContourPlus a₂.1.2.2)), h2p.2.1⟩)
        (z := ⟨a₂.1, ha₂.1⟩) h1' h2p.2.2.1
    have heq_m : CechClassRepEquiv (-6) a₁.2 a₂.2 := by
      have h1' : CechClassRepEquiv (-6) a₁.2
          (ordinaryEncodeMinusRep (residueFlatRecordMinus (residueFlatContourMinus a₂.2.2.2))) := by
        rw [← hm]; exact h1m.2.2.2
      exact (hEquiv (-6)).trans (x := ⟨a₁.2, ha₁.2⟩)
        (y := ⟨ordinaryEncodeMinusRep (residueFlatRecordMinus (residueFlatContourMinus a₂.2.2.2)), h2m.2.1⟩)
        (z := ⟨a₂.2, ha₂.2⟩) h1' h2m.2.2.1
    exact ⟨heq_p, heq_m⟩

/-! ### Section 2: Background helpers and `lam`-congruence for ordinary data -/

private theorem reg_shrink_normal {Λ : ℂ} {h : MetricField} {ρ ρ' : ℝ}
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    IsMarkedNormalEinsteinOn Λ h ρ' :=
  ⟨hρ', hh.2.1, fun x hx => hh.2.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem reg_shrink_radial {h : MetricField} {ρ ρ' : ℝ} {E : Point → Matrix Index Index ℂ}
    (hE : IsRadialFrameOn h ρ E) (hle : ρ' ≤ ρ) :
    IsRadialFrameOn h ρ' E :=
  ⟨hE.1, fun x hx => hE.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem reg_markScalarCurvature_eq {Λ : ℂ} {h : MetricField} {ρ : ℝ}
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) :
    Λ = markScalarCurvature h / 4 := by
  have h0 := hh.2.2 0 (mem_ball_self hh.1)
  unfold markScalarCurvature
  have hric : ∀ b c : Index, WaveMetricGeometry.ricci h
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) 0 b c = Λ * h 0 b c :=
    h0.2.2.2.1
  simp_rw [hric]
  have hinv_mul : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h 0 * h 0 = 1 :=
    Matrix.nonsing_inv_mul (h 0) (isUnit_iff_ne_zero.mpr h0.2.1)
  have htr : (∑ b : Index, ∑ c : Index,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h 0 b c * h 0 b c) = 4 := by
    have h1 : ∀ b : Index, (∑ c : Index,
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h 0 b c * h 0 b c) = 1 := by
      intro b
      have hsym : ∀ c : Index, h 0 b c = h 0 c b := fun c => h0.2.2.1 b c
      simp_rw [hsym]
      have hmul := congrFun (congrFun hinv_mul b) b
      simpa [Matrix.mul_apply] using hmul
    simp [h1]
  calc Λ = (Λ * 4) / 4 := by ring
    _ = (∑ b : Index, ∑ c : Index,
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h 0 b c * (Λ * h 0 b c)) / 4 := by
      congr 1
      rw [← htr, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      ring

private theorem reg_atlasInChart_mem_O {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by rw [h2]; exact hj
  exact (hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h3).1

private theorem reg_isLineCentralCalibration_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {σ : Bool → ℂ → ι × (Fin 3 → ℂ)} {k : Bool → ℂ → ι → ℂ}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hk : IsLineCentralCalibration O φ lam₁ τ σ k) :
    IsLineCentralCalibration O φ lam₂ τ σ k :=
  ⟨hk.1, fun a ζ i j hi hj => by
    rw [← hlam i j _ (reg_atlasInChart_mem_O hAtlas hi hj)]
    exact hk.2.1 a ζ i j hi hj,
    hk.2.2⟩

private theorem reg_isOrdinaryPhysicalScale_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {h : MetricField}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hPhys : IsOrdinaryPhysicalScale O φ ℓ lam₁ aK τ h) :
    IsOrdinaryPhysicalScale O φ ℓ lam₂ aK τ h := by
  refine ⟨hPhys.1, hPhys.2.mono fun x hx => ?_⟩
  obtain ⟨Ex, m, k, u, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  exact ⟨Ex, m, k, u, h1, h2, h3, h4, h5,
    reg_isLineCentralCalibration_lam_congr hAtlas hlam h6, h7⟩

private theorem reg_isOrdinaryObject_lam_congr {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hObj : IsOrdinaryObject Λ U O φ ℓ lam₁ aK τ β κ) :
    IsOrdinaryObject Λ U O φ ℓ lam₂ aK τ β κ := by
  have hAtlas : IsHoloAtlas 3 U O φ := hObj.1.1.1
  have hL1 : IsHoloLineBundle U O φ lam₁ := hObj.1.1.2.1
  have hL2 : IsHoloLineBundle U O φ lam₂ := by
    refine ⟨fun i j => (hL1.1 i j).congr (fun z hz => (hlam i j z hz).symm),
      fun i z hz => ?_, fun i j l z hij hjl => ?_⟩
    · have hzO : z ∈ O i i := by rw [(hAtlas.2.2.1 i).1]; exact hz
      rw [← hlam i i z hzO]; exact hL1.2.1 i z hz
    · have hil : z ∈ O i l := (hAtlas.2.2.2.2.2.2.1 i j l z hij hjl).1
      rw [← hlam i j z hij, ← hlam j l _ hjl, ← hlam i l z hil]
      exact hL1.2.2 i j l z hij hjl
  have hP := hObj.1.1
  refine ⟨⟨⟨hAtlas, hL2, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1,
    fun i j y hy => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.1 i j y hy,
    hP.2.2.2.2.2.2.2.1,
    fun i j y hy w => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.2.2.1 i j y hy w,
    hP.2.2.2.2.2.2.2.2.2.1,
    fun i j l y hij hjl => by rw [← hlam i j y hij]; exact hP.2.2.2.2.2.2.2.2.2.2.1 i j l y hij hjl,
    hP.2.2.2.2.2.2.2.2.2.2.2.1,
    fun a ζ i j hi hj => by
      rw [← hlam i j _ (reg_atlasInChart_mem_O hAtlas hi hj)]
      exact hP.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hi hj,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, ?_⟩
  obtain ⟨g, hgPhys, hgΛ⟩ := hObj.2
  exact ⟨g, reg_isOrdinaryPhysicalScale_lam_congr hAtlas hlam hgPhys, hgΛ⟩

private theorem reg_isOrdinaryObject_zero_cocycle {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hObj : IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ) :
    IsOrdinaryObject Λ U O φ ℓ lam aK τ (fun _ _ _ => 0) κ := by
  have hP := hObj.1.1
  exact ⟨⟨⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
    fun _ _ => differentiableOn_const 0,
    fun _ _ _ _ _ _ => by ring,
    hP.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, hObj.2⟩

/-! ### Section 3: Linearity of flat contour records and massless fields -/

private theorem reg_minusProjection_smul {r : ℕ} (t : ℂ) (T : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (fun u p => t * T u p) = t • HighestSpinor.minusProjection T := by
  have havg : HighestSpinor.average (fun u p => t * T u p) =
      fun u p => t * HighestSpinor.average T u p := by
    funext u p
    unfold HighestSpinor.average
    simp_rw [← Finset.mul_sum]
    ring
  have hrec : HighestSpinor.record (HighestSpinor.average (fun u p => t * T u p)) =
      t • HighestSpinor.record (HighestSpinor.average T) := by
    funext k
    simp only [HighestSpinor.record, havg, Pi.smul_apply, smul_eq_mul]
  unfold HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [hrec, map_smul, map_smul]

private theorem reg_minusProjection_sub {r : ℕ} (T₁ T₂ : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (fun u p => T₁ u p - T₂ u p) =
      HighestSpinor.minusProjection T₁ - HighestSpinor.minusProjection T₂ := by
  have havg : HighestSpinor.average (fun u p => T₁ u p - T₂ u p) =
      fun u p => HighestSpinor.average T₁ u p - HighestSpinor.average T₂ u p := by
    funext u p
    unfold HighestSpinor.average
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hrec : HighestSpinor.record (HighestSpinor.average (fun u p => T₁ u p - T₂ u p)) =
      HighestSpinor.record (HighestSpinor.average T₁) -
        HighestSpinor.record (HighestSpinor.average T₂) := by
    funext k
    simp only [HighestSpinor.record, havg, Pi.sub_apply]
  unfold HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [hrec, map_sub, map_sub]

private theorem reg_residueFlatContourMinus_const_mul (t : ℂ) (F : CechPt → ℂ)
    (x : ResidueFlatPoint) (B : Fin 4 → Fin 2) :
    residueFlatContourMinus (fun z => t * F z) x B = t * residueFlatContourMinus F x B := by
  unfold residueFlatContourMinus
  have hfun : (fun z : ℂ => (∏ i : Fin 4, residueNorthSpinor z (B i)) *
      (t * F (residueFlatIncidence x z, z))) =
      fun z => t * ((∏ i : Fin 4, residueNorthSpinor z (B i)) *
        F (residueFlatIncidence x z, z)) := by
    funext z; ring
  rw [hfun, circleIntegral.integral_const_mul]
  ring

private theorem reg_residueFlatRecordMinus_const_mul
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    {δ ρ : ℝ} {F : CechPt → ℂ} (hF : IsCechRep δ ρ F) (t : ℂ) (r : ℕ) :
    residueFlatRecordMinus (residueFlatContourMinus (fun z => t * F z)) r =
      t • residueFlatRecordMinus (residueFlatContourMinus F) r := by
  have hfac := reg_minus_factorial_and_encode hEquiv hRepInd hCorr (c := (δ, ρ, F)) hF
  set U := residueFlatRecordMinus (residueFlatContourMinus F)
  have hU_fac : ResidueFactorialMinus U := hfac.1
  obtain ⟨ε₁, hε₁_pos, hEq_enc, _⟩ :=
    hRepInd.2.2 U hU_fac δ ρ F
      (ordinaryEncodeMinusRep U).1 (ordinaryEncodeMinusRep U).2.1 hF
      (by
        have hfn : (ordinaryEncodeMinusRep U).2.2 = residueEncoderMinus U := by
          unfold ordinaryEncodeMinusRep
          have hex : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus U) := by
            obtain ⟨δe, ρe, hre, _⟩ := hCorr.2.2.2 U hU_fac; exact ⟨(δe, ρe), hre⟩
          rw [dite_eq_left hex]
        simpa [CechClassRepEquiv, hfn] using hfac.2.2.2)
  obtain ⟨ε₂, hε₂_pos, hSmooth, _, _, _⟩ := hFlatRec.2 U hU_fac
  have hcd : ∀ B : Fin 4 → Fin 2, ContDiffAt ℂ r (fun x => residueFlatContourMinus F x B) 0 := by
    intro B
    have hev : (fun x => residueFlatContourMinus F x B) =ᶠ[𝓝 (0 : ResidueFlatPoint)]
        fun x => residueFlatContourMinus (residueEncoderMinus U) x B :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε₁_pos)) fun x hx =>
        hEq_enc x hx B
    exact ((hSmooth B r).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε₂_pos))).congr_of_eventuallyEq hev
  have harr : residueFlatArrayMinus (residueFlatContourMinus (fun z => t * F z)) r =
      fun u p => t * residueFlatArrayMinus (residueFlatContourMinus F) r u p := by
    funext u p
    unfold residueFlatArrayMinus
    have hfn : (fun x => residueFlatContourMinus (fun z => t * F z) x (fun i => u (Sum.inr i))) =
        fun x => t • residueFlatContourMinus F x (fun i => u (Sum.inr i)) := by
      funext x
      exact reg_residueFlatContourMinus_const_mul t F x (fun i => u (Sum.inr i))
    rw [hfn, iteratedFDeriv_const_smul_apply' (hcd (fun i => u (Sum.inr i)))]
    rfl
  unfold residueFlatRecordMinus
  rw [harr, reg_minusProjection_smul]
  rfl

private theorem reg_negMasslessFreeRecord_congr_germ
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex, ψ₁ x B = ψ₂ x B) :
    negMasslessFreeRecord ψ₁ = negMasslessFreeRecord ψ₂ := by
  funext r
  unfold negMasslessFreeRecord
  congr 1
  funext u p
  unfold negMasslessArray
  have hev : (fun x => ψ₁ x (fun i => u (Sum.inr i))) =ᶠ[𝓝 (0 : Point)]
      fun x => ψ₂ x (fun i => u (Sum.inr i)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun x hx =>
      heq x hx (fun i => u (Sum.inr i))
  rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]

private theorem reg_isNegMasslessOn_congr_bg
    {h₁ h₂ : MetricField} {E₁ E₂ : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (heq_h : ∀ y ∈ ball (0 : Point) ρ₀, h₁ y = h₂ y)
    (heq_E : ∀ y ∈ ball (0 : Point) ρ₀, E₁ y = E₂ y)
    (hψ : IsNegMasslessOn h₂ E₂ ρ₀ ψ) :
    IsNegMasslessOn h₁ E₁ ρ₀ ψ := by
  refine ⟨hψ.1, hψ.2.1, hψ.2.2.1, fun x hx A B => ?_⟩
  have hnbhd : ball (0 : Point) ρ₀ ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hcp_congr : ∀ {f₁ f₂ : Point → ℂ} (m : Index),
      (∀ y ∈ ball (0 : Point) ρ₀, f₁ y = f₂ y) →
      coordPartial m f₁ x = coordPartial m f₂ x := by
    intro f₁ f₂ m hf
    have hsh_cont : Continuous (shift x m) := by
      have hseq : shift x m = fun s : ℂ => x + s • (Pi.single m (1 : ℂ) : Point) := by
        funext s j; by_cases hj : j = m
        · subst hj; simp [shift]
        · simp [shift, hj]
      rw [hseq]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hpre : (shift x m) ⁻¹' ball (0 : Point) ρ₀ ∈ 𝓝 (0 : ℂ) := by
      apply hsh_cont.continuousAt.preimage_mem_nhds
      rw [shift_zero]; exact hnbhd
    have hev : (fun s => f₁ (shift x m s)) =ᶠ[𝓝 (0 : ℂ)] fun s => f₂ (shift x m s) :=
      Filter.eventually_of_mem hpre fun s hs => hf (shift x m s) hs
    exact hev.deriv_eq
  have hconn_eq : ∀ m : Index, e1FrameConnMatrix h₁ E₁ x m = e1FrameConnMatrix h₂ E₂ x m := by
    intro m
    unfold e1FrameConnMatrix
    rw [heq_E x hx]
    congr 1
    congr 1
    · ext r c
      exact hcp_congr m fun y hy => congrFun (congrFun (heq_E y hy) r) c
    · congr 1
      ext r c
      unfold e1CoordConnMatrix connection CoordinateCurvature.lowerConnection metricFirst
      rw [show ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x by
        unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse; rw [heq_h x hx]]
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro k _
      congr 1
      have h1 := hcp_congr m fun y hy => congrFun (congrFun (heq_h y hy) c) k
      have h2 := hcp_congr c fun y hy => congrFun (congrFun (heq_h y hy) m) k
      have h3 := hcp_congr k fun y hy => congrFun (congrFun (heq_h y hy) m) c
      rw [h1, h2, h3]
  have hcov_eq : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
      e1FrameCovDeriv h₁ E₁ ψ x A A' B' = e1FrameCovDeriv h₂ E₂ ψ x A A' B' := by
    intro A' B'
    unfold e1FrameCovDeriv e1FrameVec e1PrimedSpinConnDir e1PrimedSpinConn
    rw [heq_E x hx]
    simp_rw [hconn_eq]
  unfold e1MasslessDiv
  rw [hcov_eq, hcov_eq]
  exact hψ.2.2.2 x hx A B

private theorem reg_isNegMasslessOn_sub
    {h : MetricField} {E : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ}
    (h₁ : IsNegMasslessOn h E ρ₀ ψ₁) (h₂ : IsNegMasslessOn h E ρ₀ ψ₂) :
    IsNegMasslessOn h E ρ₀ (fun x B => ψ₁ x B - ψ₂ x B) := by
  refine ⟨h₁.1, fun B x hx => (h₁.2.1 B x hx).fun_sub (h₂.2.1 B x hx),
    fun x hx B σ => by dsimp only; rw [h₁.2.2.1 x hx B σ, h₂.2.2.1 x hx B σ],
    fun x hx A B => ?_⟩
  have hcov_sub : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
      e1FrameCovDeriv h E (fun y C => ψ₁ y C - ψ₂ y C) x A A' B' =
        e1FrameCovDeriv h E ψ₁ x A A' B' - e1FrameCovDeriv h E ψ₂ x A A' B' := by
    intro A' B'
    dsimp only [e1FrameCovDeriv]
    have hd1 : DifferentiableAt ℂ (fun y => ψ₁ y B') x := (h₁.2.1 B' x hx).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => ψ₂ y B') x := (h₂.2.1 B' x hx).differentiableAt
    have hfd : fderiv ℂ (fun y => ψ₁ y B' - ψ₂ y B') x =
        fderiv ℂ (fun y => ψ₁ y B') x - fderiv ℂ (fun y => ψ₂ y B') x :=
      (hd1.hasFDerivAt.fun_sub hd2.hasFDerivAt).fderiv
    rw [hfd, sub_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  unfold e1MasslessDiv
  rw [hcov_sub, hcov_sub]
  have hdiv1 := h₁.2.2.2 x hx A B
  have hdiv2 := h₂.2.2.2 x hx A B
  unfold e1MasslessDiv at hdiv1 hdiv2
  linear_combination hdiv1 - hdiv2

private theorem reg_negMasslessFreeRecord_sub
    {ρ₀ : ℝ} {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ B, AnalyticOnNhd ℂ (fun x => ψ₁ x B) (ball (0 : Point) ρ₀))
    (h₂ : ∀ B, AnalyticOnNhd ℂ (fun x => ψ₂ x B) (ball (0 : Point) ρ₀)) (r : ℕ) :
    negMasslessFreeRecord (fun x B => ψ₁ x B - ψ₂ x B) r =
      negMasslessFreeRecord ψ₁ r - negMasslessFreeRecord ψ₂ r := by
  have harr : negMasslessArray (fun x B => ψ₁ x B - ψ₂ x B) r =
      fun u p => negMasslessArray ψ₁ r u p - negMasslessArray ψ₂ r u p := by
    funext u p
    unfold negMasslessArray
    have hcd1 : ContDiffAt ℂ r (fun x => ψ₁ x (fun i => u (Sum.inr i))) 0 :=
      (h₁ _ 0 (mem_ball_self hρ₀)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ r (fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 :=
      (h₂ _ 0 (mem_ball_self hρ₀)).contDiffAt.of_le le_top
    have hsub : iteratedFDeriv ℂ r ((fun x => ψ₁ x (fun i => u (Sum.inr i))) -
        fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 =
        iteratedFDeriv ℂ r (fun x => ψ₁ x (fun i => u (Sum.inr i))) 0 -
          iteratedFDeriv ℂ r (fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 :=
      iteratedFDeriv_sub_apply hcd1 hcd2
    exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ =>
      M (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))) hsub
  unfold negMasslessFreeRecord
  rw [harr, reg_minusProjection_sub]

/-! ### Section 4: Bounded 1-parameter deformation input `t ↦ (U⁺, t U⁻; Λ)` -/

private theorem reg_exists_one_param_input (Λ : ℂ) {a : OriginalInputRep}
    (ha : IsOriginalInput a) :
    ∃ (δ ρ : ℝ), 0 < δ ∧ 1 < ρ ∧
      cechOverlapDomain δ ρ ⊆ cechOverlapDomain a.1.1 a.1.2.1 ∧
      cechOverlapDomain δ ρ ⊆ cechOverlapDomain a.2.1 a.2.2.1 ∧
      let fam : GenerationInput 1 :=
        { base := ball (0 : Fin 1 → ℂ) 2
          retained := closedBall (0 : Fin 1 → ℂ) 1
          label := fun _ => Λ
          input := fun p => ((δ, ρ, a.1.2.2), (δ, ρ, fun z => p 0 * a.2.2.2 z))
          spin := fun _ _ => 1
          spinInv := fun _ _ => 1 }
      IsGenerationInput fam := by
  set δ₀ : ℝ := min a.1.1 a.2.1
  set ρ₀ : ℝ := min a.1.2.1 a.2.2.1
  have hδ₀_pos : 0 < δ₀ := lt_min ha.1.1 ha.2.1
  have hρ₀_gt : 1 < ρ₀ := lt_min ha.1.2.1 ha.2.2.1
  set ρ : ℝ := (1 + ρ₀) / 2
  set δ : ℝ := δ₀ / (2 * (ρ₀ + 1))
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < ρ₀ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hδ_pos : 0 < δ := div_pos hδ₀_pos (by positivity)
  have hδ_lt : δ < δ₀ := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hδρ_lt : δ * ρ < δ₀ := by
    dsimp only [δ]
    have h1 : δ₀ / (2 * (ρ₀ + 1)) * ρ < δ₀ / (2 * (ρ₀ + 1)) * (ρ₀ + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hδ_pos
    have h2 : δ₀ / (2 * (ρ₀ + 1)) * (ρ₀ + 1) = δ₀ / 2 := by
      have hne : ρ₀ + 1 ≠ 0 := by linarith
      field_simp
    linarith
  let K : Set CechPt := {p : CechPt | ‖p.1‖ ≤ δ ∧ ρ⁻¹ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ ρ}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))
  have hK_sub_ball : K ⊆ closedBall (0 : CechPt) (max δ ρ) := by
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max hp.1 hp.2.2
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : CechPt) (max δ ρ)).of_isClosed_subset
    hK_closed hK_sub_ball
  have hov_sub_K : cechOverlapDomain δ ρ ⊆ K := by
    intro p hp
    refine ⟨le_of_lt hp.1.1, ?_, le_of_lt hp.1.2⟩
    have hinv : ‖p.2‖⁻¹ < ρ := by simpa [cechSouthCoord, cechChartDomain] using hp.2.2.2
    have hp2_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp.2.1
    rw [inv_lt_comm₀ hp2_pos hρ_pos] at hinv
    exact le_of_lt hinv
  have hK_sub : ∀ {δ' ρ' : ℝ}, δ₀ ≤ δ' → ρ₀ ≤ ρ' → K ⊆ cechOverlapDomain δ' ρ' := by
    intro δ' ρ' hδ' hρ' p hp
    have hp2_pos : 0 < ‖p.2‖ := lt_of_lt_of_le (inv_pos.mpr hρ_pos) hp.2.1
    have hp2_ne : p.2 ≠ 0 := norm_pos_iff.mp hp2_pos
    refine ⟨⟨lt_of_le_of_lt hp.1 (lt_of_lt_of_le hδ_lt hδ'),
      lt_of_le_of_lt hp.2.2 (lt_of_lt_of_le hρ_lt hρ')⟩, hp2_ne, ?_, ?_⟩
    · show ‖fun i : Fin 2 => p.1 i / p.2‖ < δ'
      rw [pi_norm_lt_iff (lt_of_lt_of_le hδ₀_pos hδ')]
      intro i
      rw [norm_div]
      have h1 : ‖p.1 i‖ ≤ δ := le_trans (norm_le_pi_norm p.1 i) hp.1
      have h2 : ‖p.1 i‖ / ‖p.2‖ ≤ δ / ρ⁻¹ :=
        div_le_div₀ (le_of_lt hδ_pos) h1 (inv_pos.mpr hρ_pos) hp.2.1
      rw [div_inv_eq_mul] at h2
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le hδρ_lt hδ')
    · show ‖p.2⁻¹‖ < ρ'
      rw [norm_inv]
      have h1 : ‖p.2‖⁻¹ ≤ ρ := (inv_le_comm₀ hρ_pos hp2_pos).mp hp.2.1
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hρ_lt hρ')
  have hK_sub1 : K ⊆ cechOverlapDomain a.1.1 a.1.2.1 := hK_sub (min_le_left _ _) (min_le_left _ _)
  have hK_sub2 : K ⊆ cechOverlapDomain a.2.1 a.2.2.1 := hK_sub (min_le_right _ _) (min_le_right _ _)
  have hov_sub1 : cechOverlapDomain δ ρ ⊆ cechOverlapDomain a.1.1 a.1.2.1 := hov_sub_K.trans hK_sub1
  have hov_sub2 : cechOverlapDomain δ ρ ⊆ cechOverlapDomain a.2.1 a.2.2.1 := hov_sub_K.trans hK_sub2
  obtain ⟨M₁, hM₁⟩ := hK_compact.exists_bound_of_continuousOn (ha.1.2.2.continuousOn.mono hK_sub1)
  obtain ⟨M₂, hM₂⟩ := hK_compact.exists_bound_of_continuousOn (ha.2.2.2.continuousOn.mono hK_sub2)
  refine ⟨δ, ρ, hδ_pos, hρ_gt, hov_sub1, hov_sub2, ?_⟩
  refine ⟨isOpen_ball, isCompact_closedBall _ _, ⟨0, mem_closedBall_self (by norm_num)⟩,
    closedBall_subset_ball (by norm_num), ?_, Or.inr ?_⟩
  · intro p _
    refine ⟨⟨hδ_pos, hρ_gt, ha.1.2.2.mono hov_sub1⟩, ⟨hδ_pos, hρ_gt, ?_⟩⟩
    exact (differentiableOn_const (p 0)).mul (ha.2.2.2.mono hov_sub2)
  · refine ⟨δ, ρ, max ‖Λ‖ 1, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_,
      differentiableOn_const Λ,
      fun _ i j => ⟨differentiableOn_const _, differentiableOn_const _⟩, ?_⟩
    · refine ⟨isOpen_ball, hδ_pos, hρ_gt, ?_, M₁, fun _ _ z hz => hM₁ z (hov_sub_K hz)⟩
      exact (ha.1.2.2.mono hov_sub1).comp differentiableOn_snd (fun _ h => h.2)
    · refine ⟨isOpen_ball, hδ_pos, hρ_gt, ?_, 2 * max M₂ 0, fun p hp z hz => ?_⟩
      · have hp0 : DifferentiableOn ℂ (fun q : (Fin 1 → ℂ) × CechPt => q.1 0)
            (ball (0 : Fin 1 → ℂ) 2 ×ˢ cechOverlapDomain δ ρ) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).comp
            (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) CechPt)).differentiable.differentiableOn
        exact hp0.mul ((ha.2.2.2.mono hov_sub2).comp differentiableOn_snd (fun _ h => h.2))
      · rw [norm_mul]
        have hp_lt : ‖p 0‖ ≤ 2 := le_of_lt (lt_of_le_of_lt (norm_le_pi_norm p 0) (by simpa [mem_ball_zero_iff] using hp))
        have hz_le : ‖a.2.2.2 z‖ ≤ max M₂ 0 := le_trans (hM₂ z (hov_sub_K hz)) (le_max_left _ _)
        exact mul_le_mul hp_lt hz_le (norm_nonneg _) (by norm_num)
    · intro p _
      refine ⟨le_max_left _ _, fun _ => ⟨Matrix.det_one, Matrix.mul_one 1, Matrix.one_mul 1, fun i j => ?_⟩⟩
      have h1 : ‖(1 : P57Matrix ℂ) i j‖ ≤ 1 := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      exact ⟨le_trans h1 (le_max_right _ _), le_trans h1 (le_max_right _ _)⟩

/-! ### Section 5: Existence of registered normalized short-leaf object `Γ(a)` -/

private theorem reg_exists_linearized_field
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hCartan : T_6_1_cartan_family_uniform_geometry_v1)
    (hNMFR : T_7_3_neg_massless_free_records)
    (Λ : ℂ) {a : OriginalInputRep} (ha : IsOriginalInput a) :
    ∃ (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      IsMarkedNormalEinsteinOn Λ h ρ ∧
      IsRadialFrameOn h ρ E_q ∧
      (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
        negativeWeylSpinor Λ h E_q x A B C D = 0) ∧
      IsNegMasslessOn h E_q ρ ψ ∧
      germPlusRecord Λ h = residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) ∧
      negMasslessFreeRecord ψ = residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) := by
  let P : GenerationPresentation :=
    ⟨Equiv.refl _, fun _ => id, fun _ => id, fun _ _ => False,
      fun _ _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  obtain ⟨δ, ρ_c, _, _, _, _, hfam_in⟩ := reg_exists_one_param_input Λ ha
  let fam : GenerationInput 1 :=
    { base := ball (0 : Fin 1 → ℂ) 2
      retained := closedBall (0 : Fin 1 → ℂ) 1
      label := fun _ => Λ
      input := fun p => ((δ, ρ_c, a.1.2.2), (δ, ρ_c, fun z => p 0 * a.2.2.2 z))
      spin := fun _ _ => 1
      spinInv := fun _ _ => 1 }
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, Wc, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hWc_Tb, hWc_Tin, hWc_wit, _⟩ :=
    hCartan (2 : ℝ) (3 : ℝ) (by norm_num) (by norm_num) P 1 fam hfam_in
  let g : ℂ → MetricField := fun t => Wc.metric ![t] 1
  let E : ℂ → Point → Matrix Index Index ℂ := fun t => Wc.frame ![t] 1
  have h1_mem_Tb : (1 : ℂ) ∈ closedBall (0 : ℂ) Wc.Tb := by
    rw [hWc_Tb, mem_closedBall_zero_iff]; norm_num
  have h1_mem_Tin : (1 : ℂ) ∈ ball (0 : ℂ) Wc.Tin := by
    rw [hWc_Tin, mem_ball_zero_iff]; norm_num
  have hvec_mem : ∀ t ∈ ball (0 : ℂ) 2, (![t] : GenerationParam 1) ∈ fam.base := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [pi_norm_lt_iff (by norm_num)]
    intro i; fin_cases i; simpa using ht
  have hmap_an : AnalyticOnNhd ℂ (fun q : ℂ × Point => ((![q.1] : GenerationParam 1), (1 : ℂ), q.2))
      (ball (0 : ℂ) 2 ×ˢ ball (0 : Point) Wc.radius) := by
    intro q _
    have hfst : AnalyticAt ℂ (fun z : ℂ × Point => (![z.1] : GenerationParam 1)) q := by
      let L : (ℂ × Point) →L[ℂ] (Fin 1 → ℂ) :=
        ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℂ ℂ Point
      have hL : (fun z : ℂ × Point => (![z.1] : GenerationParam 1)) = fun z => L z := by
        funext z; funext i; fin_cases i; rfl
      rw [hL]
      exact L.analyticAt q
    exact hfst.prod (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ Point).analyticAt q))
  have hg_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => g q.1 q.2 i j)
      (ball (0 : ℂ) 2 ×ˢ ball (0 : Point) Wc.radius) := by
    intro i j q hq
    exact (hWc_wit.2.2.2.1 i j (![q.1], 1, q.2) ⟨hvec_mem q.1 hq.1, h1_mem_Tin, hq.2⟩).comp_of_eq
      (hmap_an q hq) rfl
  have hE_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : ℂ × Point => E q.1 q.2 i j)
      (ball (0 : ℂ) 2 ×ˢ ball (0 : Point) Wc.radius) := by
    intro i j q hq
    exact (hWc_wit.2.2.2.2.1 i j (![q.1], 1, q.2) ⟨hvec_mem q.1 hq.1, h1_mem_Tin, hq.2⟩).comp_of_eq
      (hmap_an q hq) rfl
  have hME : ∀ t ∈ ball (0 : ℂ) 2,
      IsMarkedNormalEinsteinOn Λ (g t) Wc.radius ∧ IsRadialFrameOn (g t) Wc.radius (E t) := by
    intro t ht
    obtain ⟨_, hNorm, hRad, _, _, _, _, _, _, _, _, _⟩ :=
      hWc_wit.2.2.2.2.2 ![t] (hvec_mem t ht) 1 h1_mem_Tb
    simp only [one_mul, fam] at hNorm
    exact ⟨hNorm, hRad⟩
  have hg_recs : ∀ t ∈ ball (0 : ℂ) 2,
      germPlusRecord Λ (g t) = generationPlus a ∧
      germMinusRecord Λ (g t) = fun r => t • generationMinus a r := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hPlus, hMinus⟩ :=
      hWc_wit.2.2.2.2.2 ![t] (hvec_mem t ht) 1 h1_mem_Tb
    have hp : germPlusRecord Λ (g t) = generationPlus a := by
      funext r
      have h1 := congrFun hPlus r
      simpa [g, fam, generationPlus] using h1
    have hm : germMinusRecord Λ (g t) = fun r => t • generationMinus a r := by
      have h1 : germMinusRecord Λ (g t) =
          residueFlatRecordMinus (residueFlatContourMinus (fun z => t * a.2.2.2 z)) := by
        simpa [g, fam, generationMinus] using hMinus
      rw [h1]
      funext r
      exact reg_residueFlatRecordMinus_const_mul hEquiv hRepInd hCorr hFlatRec ha.2 t r
    exact ⟨hp, hm⟩
  have hME0 := hME 0 (mem_ball_self (by norm_num : (0 : ℝ) < 2))
  have hΨ0 : ∀ x ∈ ball (0 : Point) Wc.radius, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ (g 0) (E 0) x A B C D = 0 := by
    have hm0 : ∀ r, germMinusRecord Λ (g 0) r = 0 := by
      intro r
      rw [(hg_recs 0 (mem_ball_self (by norm_num : (0 : ℝ) < 2))).2]
      simp
    exact (hNMFR.1 Λ (g 0) Wc.radius (E 0) hME0.1 hME0.2).2.2 hm0
  have hLin := hNMFR.2.2.2 Λ (2 : ℝ) Wc.radius g E (by norm_num) hWc_wit.2.2.1
    hg_an hE_an hME hΨ0
  let ψ := linearizedNegWeyl Λ g E
  have hψ_rec : negMasslessFreeRecord ψ = residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) := by
    funext r
    apply Spinor.mixedComponent_ext
    intro a_idx j_idx
    rw [hLin.2 r a_idx j_idx]
    have hev : (fun t : ℂ => Spinor.mixedComponent ℂ r (r + 4) a_idx j_idx (germMinusRecord Λ (g t) r)) =ᶠ[𝓝 (0 : ℂ)]
        fun t => t * Spinor.mixedComponent ℂ r (r + 4) a_idx j_idx (generationMinus a r) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))
        fun t ht => by
          dsimp only
          rw [(hg_recs t ht).2]
          simp only [map_smul, smul_eq_mul]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℂ => t * Spinor.mixedComponent ℂ r (r + 4) a_idx j_idx (generationMinus a r))
        (Spinor.mixedComponent ℂ r (r + 4) a_idx j_idx (generationMinus a r)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const
        (Spinor.mixedComponent ℂ r (r + 4) a_idx j_idx (generationMinus a r))
    exact hd.deriv
  exact ⟨g 0, Wc.radius, E 0, ψ, hME0.1, hME0.2, hΨ0, hLin.1,
    (hg_recs 0 (mem_ball_self (by norm_num : (0 : ℝ) < 2))).1, hψ_rec⟩

private theorem reg_exists_registered_obj
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hCartan : T_6_1_cartan_family_uniform_geometry_v1)
    (hFormDesc : T_7_2_alpha_form_descent)
    (hAlphaInt : T_7_2_alpha_integrable)
    (hQuotCore : T_7_2_alpha_quotient_ordinary_core)
    (hE2Bridge : T_7_2_short_leaf_e2_bridge)
    (hUnivCal : T_7_2_universal_calibration)
    (hNMFR : T_7_3_neg_massless_free_records)
    (hPenInv : T_e_1_penrose_inverse)
    (Λ : ℂ) {a : OriginalInputRep} (ha : IsOriginalInput a) :
    ∃ W : OrdinaryTuple Bool, IsOrdinaryRegisteredObj Λ a W := by
  obtain ⟨h, ρ, E_q, ψ, hhNorm, hEqRad, hΨ0, hψ_ml, hPlus_eq, hψ_rec⟩ :=
    reg_exists_linearized_field hEquiv hRepInd hCorr hFlatRec hCartan hNMFR Λ ha
  have hAlphaInt_h := hAlphaInt Λ h ρ E_q hhNorm hEqRad hΨ0
  obtain ⟨R_int, hR_int_pos, hR_int_le_ρ, hAlphaInt_parent⟩ := hAlphaInt_h.2.2.2.2.2
  have hhNorm' : IsMarkedNormalEinsteinOn Λ h R_int := reg_shrink_normal hhNorm hR_int_pos hR_int_le_ρ
  have hEqRad' : IsRadialFrameOn h R_int E_q := reg_shrink_radial hEqRad hR_int_le_ρ
  have hΨ0' : ∀ x ∈ ball (0 : Point) R_int, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E_q x A B C D = 0 :=
    fun x hx => hΨ0 x (Metric.ball_subset_ball hR_int_le_ρ hx)
  obtain ⟨R₀, r, U_q, O_q, φ_q, Ψ_q, H_q, Γ_q, ℓ_q, _, _, _, _, _,
    hR₀_pos, hR₀_le_Rint, hSLQ, _, hOrdCore, _⟩ :=
    hQuotCore Λ h R_int E_q hhNorm' hEqRad' hΨ0'
  have hR₀_le_ρ : R₀ ≤ ρ := le_trans hR₀_le_Rint hR_int_le_ρ
  obtain ⟨tFactor, lam_q, aK_q, τ_q, htF_diff, htF_base, hLamQ, hLamQ_sl,
    hτQ_diff, hτQ_tr, hτQ_desc, hAKQ_diff, hAKQ_tr, hAKQ_desc⟩ :=
    hFormDesc Λ h R_int E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q hhNorm' hEqRad' hΨ0'
      hR₀_pos hR₀_le_Rint
      (fun a p hp1 hp2 =>
        let hP := hAlphaInt_parent a p (Metric.ball_subset_ball hR₀_le_Rint hp1) hp2
        ⟨hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.2.2⟩)
      hSLQ
  have hUniv := hUnivCal Λ h R_int E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
    hhNorm' hEqRad' hR₀_pos hR₀_le_Rint hSLQ htF_diff htF_base hLamQ hLamQ_sl
    hτQ_tr hτQ_desc hAKQ_tr hAKQ_desc
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨Ex₀, m₀, κ_q, u₀, hEx₀_eq, _, hm₀_eq, _, _, _, _, hMarkQ₀, hCalQ₀, hRootQ₀⟩ :=
    hUniv (0 : MPt) (by simpa using hr_pos)
  have hm₀_is_ℓq : m₀ = ℓ_q := by
    funext y a ζ
    rw [hm₀_eq y a ζ, hEx₀_eq y, hEqRad.1, Matrix.one_mulVec, zero_add]
  rw [hm₀_is_ℓq] at hMarkQ₀ hCalQ₀ hRootQ₀
  have hPhysQ : IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h := by
    refine ⟨fun i j => (hhNorm.2.2 0 (mem_ball_self hhNorm.1)).1 i j, ?_⟩
    have hL2_open : IsOpen {x : MPt | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} :=
      isOpen_Iio.preimage ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).norm)
    have hL2_nhds : {x : MPt | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ∈ 𝓝 (0 : MPt) :=
      hL2_open.mem_nhds (by simpa using hr_pos)
    refine Filter.mem_of_superset hL2_nhds fun x hx => ?_
    obtain ⟨Ex, m, k, u, _, _, _, hOrth, hHol, hSame, hEmb, hMark, hCal, hRoot⟩ := hUniv x hx
    exact ⟨Ex, m, k, u, hOrth, hHol, hSame, hEmb, hMark, hCal, hRoot⟩
  have hLabelQ : IsOrdinaryLabel O_q φ_q ℓ_q lam_q aK_q τ_q Λ :=
    ⟨h, hPhysQ, reg_markScalarCurvature_eq hhNorm⟩
  have hOrdZero : IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q (fun _ _ _ => 0) κ_q :=
    ⟨⟨⟨hAtlasQ, hLamQ, hOrdCore.1.1.2.2.1, hOrdCore.1.1.2.2.2.1, hOrdCore.1.1.2.2.2.2.1,
      hAKQ_diff, hAKQ_tr, hτQ_diff, hτQ_tr,
      fun _ _ => differentiableOn_const 0, fun _ _ _ _ _ _ => by ring,
      hCalQ₀.1, hCalQ₀.2.1, hCalQ₀.2.2.1, hCalQ₀.2.2.2.1, hCalQ₀.2.2.2.2⟩,
      ⟨u₀, hMarkQ₀, hRootQ₀⟩⟩, hLabelQ⟩
  have hFlatComm : HasFlatCommutingAlpha h E_q R₀ := by
    refine ⟨hR₀_pos, fun a p hp1 hp2 => ?_⟩
    have hP := hAlphaInt_parent a p (Metric.ball_subset_ball hR₀_le_Rint hp1) hp2
    exact ⟨hP.1, fun A => ⟨(hP.2.1 A).1, (hP.2.1 A).2.1⟩, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
  obtain ⟨U', O', ε, hU'_sub, _, _, hE2, _, hLam_eq, _, hCoc_hol, _, _, hRestr⟩ :=
    hE2Bridge Λ h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
      hhNorm hEqRad hΨ0 hR₀_pos hR₀_le_ρ hFlatComm hSLQ htF_diff htF_base hLamQ hLamQ_sl hτQ_desc
  have hPI := hPenInv Λ h ρ E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q hhNorm hEqRad hR₀_le_ρ hE2
  let b_reg : (Fin 3 → ℂ) → ℂ := e1PenroseInverse h E_q φ_q Γ_q ψ
  have hb_diff : DifferentiableOn ℂ b_reg (O' false true) :=
    (hPI.2.2.1.2.1 ρ ψ hR₀_le_ρ le_rfl hψ_ml).1.differentiableOn
  let β_reg : Bool → Bool → (Fin 3 → ℂ) → ℂ := e1TwoChartCocycle h E_q φ_q Γ_q b_reg
  have hβ_hol := hCoc_hol b_reg hb_diff
  have hR := hRestr κ_q (fun _ _ _ => 0) β_reg hOrdZero hPhysQ hβ_hol.1 hβ_hol.2
  have hObj_norm : IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_reg κ_q :=
    reg_isOrdinaryObject_lam_congr hLam_eq hR.1
  have hPhys_norm : IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q h :=
    reg_isOrdinaryPhysicalScale_lam_congr hR.1.1.1.1 hLam_eq hR.2.1
  have hτ_sec : ∀ c : Bool, ∀ z ∈ U' c, ∀ W : Point × ℂ,
      alphaThetaForm h E_q c (e1AlphaSection c z) W =
        τ_q c z (fderiv ℂ (H_q c) (e1AlphaSection c z) W) := by
    intro c z hz W
    have hz_q : z ∈ U_q c := (hU'_sub c).2 hz
    have h0_mem : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := mem_ball_self (by linarith)
    have hdesc := hτQ_desc c z hz_q 0 h0_mem W
    have ht0 : tFactor c 0 z = 1 := (htF_base c z hz_q).1
    have hΓ0 : Γ_q c 0 z = e1AlphaSection c z := ((hE2.2.2.2.2.2.1 c).2.2.1 z hz).1
    rw [ht0, hΓ0] at hdesc
    simpa using hdesc
  let W_reg : OrdinaryTuple Bool :=
    { U := U'
      O := O'
      φ := φ_q
      ℓ := e1QuotientSkyLine H_q
      lam := e1TwoChartBundleTrans h E_q φ_q Γ_q
      aK := aK_q
      τ := τ_q
      β := β_reg
      κ := κ_q }
  refine ⟨W_reg, h, ρ, E_q, R₀, r / 2, ε, H_q, Γ_q, ψ,
    ⟨hhNorm, hEqRad, hΨ0, hR₀_le_ρ, hE2, hObj_norm, hPhys_norm, hτ_sec⟩,
    rfl, rfl, hψ_ml, fun _ _ => rfl, hPlus_eq, hψ_rec⟩

/-! ### Section 6: Main theorem assembly (Proposition 7.3) -/

theorem S_7_3_ordinary_registration_v1
    (hT_2_3_ordinary_comparable_equiv : T_2_3_ordinary_comparable_equiv)
    (hT_3_1_cech_cohomologous_equivalence : T_3_1_cech_cohomologous_equivalence)
    (hT_3_1_residue_contour_rep_independent : T_3_1_residue_contour_rep_independent)
    (hT_3_1_residue_correspondence : T_3_1_residue_correspondence)
    (hT_3_1_residue_flat_contour_records : T_3_1_residue_flat_contour_records)
    (hT_6_1_cartan_family_uniform_geometry_v1 : T_6_1_cartan_family_uniform_geometry_v1)
    (hT_7_2_alpha_form_descent : T_7_2_alpha_form_descent)
    (hT_7_2_alpha_integrable : T_7_2_alpha_integrable)
    (hT_7_2_alpha_quotient_ordinary_core : T_7_2_alpha_quotient_ordinary_core)
    (hT_7_2_quotient_contour_rigidity : T_7_2_quotient_contour_rigidity)
    (hT_7_2_short_leaf_e2_bridge : T_7_2_short_leaf_e2_bridge)
    (hT_7_2_universal_calibration : T_7_2_universal_calibration)
    (hT_7_3_neg_massless_free_records : T_7_3_neg_massless_free_records)
    (hT_e_1_penrose_inverse : T_e_1_penrose_inverse)
    (hT_e_5_filtration_families : T_e_5_filtration_families) :
    T_7_3_ordinary_registration := by
  have hInputIff : ∀ (a₁ a₂ : OriginalInputRep), IsOriginalInput a₁ → IsOriginalInput a₂ →
      (OriginalInputEquiv a₁ a₂ ↔
        residueFlatRecordPlus (residueFlatContourPlus a₁.1.2.2) =
          residueFlatRecordPlus (residueFlatContourPlus a₂.1.2.2) ∧
        residueFlatRecordMinus (residueFlatContourMinus a₁.2.2.2) =
          residueFlatRecordMinus (residueFlatContourMinus a₂.2.2.2)) :=
    fun _ _ ha₁ ha₂ =>
      reg_originalInputEquiv_iff hT_3_1_cech_cohomologous_equivalence
        hT_3_1_residue_contour_rep_independent hT_3_1_residue_correspondence ha₁ ha₂
  have hRegSpec : ∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
      IsOrdinaryRegisteredObj Λ a (ordinaryRegister Λ a) := by
    intro Λ a ha
    have hex := reg_exists_registered_obj
      hT_3_1_cech_cohomologous_equivalence
      hT_3_1_residue_contour_rep_independent hT_3_1_residue_correspondence
      hT_3_1_residue_flat_contour_records hT_6_1_cartan_family_uniform_geometry_v1
      hT_7_2_alpha_form_descent hT_7_2_alpha_integrable hT_7_2_alpha_quotient_ordinary_core
      hT_7_2_short_leaf_e2_bridge hT_7_2_universal_calibration
      hT_7_3_neg_massless_free_records hT_e_1_penrose_inverse Λ ha
    unfold ordinaryRegister
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  refine ⟨hInputIff, ?_, ?_, ?_⟩
  · -- Clause (2): Registration properties and first counit `d_rec ∘ Γ = 1`
    intro Λ a ha
    set W := ordinaryRegister Λ a
    have hW_reg : IsOrdinaryRegisteredObj Λ a W := hRegSpec Λ a ha
    obtain ⟨h, ρ, E_q, R₀, r, ε, H_q, Γ_q, ψ, hNorm, hℓ_eq, hlam_eq, hψ_ml, hβ_eq, hPlus_eq, hMinus_eq⟩ :=
      hRegSpec Λ a ha
    have hW_obj : IsOrdinaryTuple Λ W := by
      unfold IsOrdinaryTuple
      rw [hℓ_eq, hlam_eq]
      exact hNorm.2.2.2.2.2.1
    have hPI := hT_e_1_penrose_inverse Λ h ρ E_q R₀ r ε W.U W.O W.φ H_q Γ_q
      hNorm.1 hNorm.2.1 hNorm.2.2.2.1 hNorm.2.2.2.2.1
    have hPZ_eq : ∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h E_q H_q Γ_q (W.β false true) x B = ψ x B := by
      intro x hx B
      have hβft : W.β false true = e1PenroseInverse h E_q W.φ Γ_q ψ := hβ_eq false true
      rw [hβft]
      exact (hPI.2.2.1.2.1 ρ ψ hNorm.2.2.2.1 le_rfl hψ_ml).2.2 x hx B
    have hUminus_eq : negMasslessFreeRecord (e1CurvedContour2Chart h E_q H_q Γ_q (W.β false true)) =
        residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) := by
      rw [reg_negMasslessFreeRecord_congr_germ hNorm.2.2.2.2.1.2.1 hPZ_eq, hMinus_eq]
    have hDec : IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
        (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2))
        (residueFlatRecordMinus (residueFlatContourMinus a.2.2.2)) := by
      refine ⟨h, ρ, E_q, R₀, r, ε, W.U, W.O, W.φ, H_q, Γ_q, W.aK, W.τ, W.β, W.κ,
        hNorm, ?_, hPlus_eq.symm, hUminus_eq.symm⟩
      rw [hℓ_eq, hlam_eq]
      exact hT_2_3_ordinary_comparable_equiv.2.2.2.1 hNorm.2.2.2.2.2.1.1.1
    have hDec_uniq : ∀ Uplus' Uminus',
        IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ Uplus' Uminus' →
        Uplus' = residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) ∧
        Uminus' = residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) := by
      intro Uplus' Uminus' ⟨h', ρ', E', R₀', r', ε', U', O', φ', H', Γ', aK', τ', β', κ',
        hNorm', hComp', hUplus', hUminus'⟩
      rw [hℓ_eq, hlam_eq] at hComp'
      have hRig := (hT_7_2_quotient_contour_rigidity Λ
        h ρ R₀ r ε E_q W.U W.O W.φ H_q Γ_q
          (e1TwoChartBundleTrans h E_q W.φ Γ_q) W.aK W.τ W.β W.κ
        h' ρ' R₀' r' ε' E' U' O' φ' H' Γ'
          (e1TwoChartBundleTrans h' E' φ' Γ') aK' τ' β' κ'
        hNorm.1 hNorm.2.1 hNorm.2.2.2.1
        hNorm'.1 hNorm'.2.1 hNorm'.2.2.2.1
        hNorm.2.2.2.2.1 hNorm'.2.2.2.2.1
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        hNorm.2.2.2.2.2.2.2 hNorm'.2.2.2.2.2.2.2
        hNorm.2.2.2.2.2.1 hNorm'.2.2.2.2.2.1
        hNorm.2.2.2.2.2.2.1 hNorm'.2.2.2.2.2.2.1).1 hComp'
      obtain ⟨ε₀, hε₀_pos, _, hP_eq⟩ := hRig.2.2.2
      refine ⟨hUplus'.trans (hRig.1.symm.trans hPlus_eq), ?_⟩
      rw [hUminus', ← reg_negMasslessFreeRecord_congr_germ hε₀_pos hP_eq, hUminus_eq]
    have hex_dec : ∃ Uplus' Uminus', IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ Uplus' Uminus' :=
      ⟨_, _, hDec⟩
    have hFP : ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
        residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) := by
      unfold ordinaryFreePlus
      rw [dite_eq_left hex_dec]
      exact (hDec_uniq _ _ (Classical.choose_spec (Classical.choose_spec hex_dec))).1
    have hFM : ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
        residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) := by
      unfold ordinaryFreeMinus
      rw [dite_eq_left hex_dec]
      exact (hDec_uniq _ _ (Classical.choose_spec (Classical.choose_spec hex_dec))).2
    have hp_enc := reg_plus_factorial_and_encode hT_3_1_cech_cohomologous_equivalence
      hT_3_1_residue_contour_rep_independent hT_3_1_residue_correspondence ha.1
    have hm_enc := reg_minus_factorial_and_encode hT_3_1_cech_cohomologous_equivalence
      hT_3_1_residue_contour_rep_independent hT_3_1_residue_correspondence ha.2
    have hd_eq : ordinaryTupleDecodeInput Λ W =
        (ordinaryEncodePlusRep (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2)),
         ordinaryEncodeMinusRep (residueFlatRecordMinus (residueFlatContourMinus a.2.2.2))) := by
      unfold ordinaryTupleDecodeInput ordinaryDecodeInput
      rw [hFP, hFM]
    refine ⟨hW_reg, hW_obj, hDec, hFP, hFM, ?_, ?_, ?_⟩
    · rw [hd_eq]; exact ⟨hp_enc.2.1, hm_enc.2.1⟩
    · rw [hd_eq]; exact ⟨hp_enc.2.2.1, hm_enc.2.2.1⟩
    · rw [hd_eq]; exact ⟨hp_enc.2.2.2, hm_enc.2.2.2⟩
  · -- Clause (3): `OriginalInputEquiv`-invariance of `Γ`
    intro Λ a₁ a₂ ha₁ ha₂ heq
    obtain ⟨hp_eq, hm_eq⟩ := (hInputIff a₁ a₂ ha₁ ha₂).mp heq
    set W₁ := ordinaryRegister Λ a₁
    set W₂ := ordinaryRegister Λ a₂
    obtain ⟨h₁, ρ₁, E₁, R₀₁, r₁, ε₁, H₁, Γ₁, ψ₁, hNorm₁, hℓ₁, hlam₁, hψ₁_ml, hβ₁, hP₁, hM₁⟩ :=
      hRegSpec Λ a₁ ha₁
    obtain ⟨h₂, ρ₂, E₂, R₀₂, r₂, ε₂, H₂, Γ₂, ψ₂, hNorm₂, hℓ₂, hlam₂, hψ₂_ml, hβ₂, hP₂, hM₂⟩ :=
      hRegSpec Λ a₂ ha₂
    have hplus_eq : germPlusRecord Λ h₁ = germPlusRecord Λ h₂ :=
      hP₁.trans (hp_eq.trans hP₂.symm)
    -- Compare `(Z₁, 0)` and `(Z₂, 0)` via Card 5b to deduce `h₁ =ᶠ[𝓝 0] h₂` and `E₁ =ᶠ[𝓝 0] E₂`
    have hPI₁ := hT_e_1_penrose_inverse Λ h₁ ρ₁ E₁ R₀₁ r₁ ε₁ W₁.U W₁.O W₁.φ H₁ Γ₁
      hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1 hNorm₁.2.2.2.2.1
    have hPI₂ := hT_e_1_penrose_inverse Λ h₂ ρ₂ E₂ R₀₂ r₂ ε₂ W₂.U W₂.O W₂.φ H₂ Γ₂
      hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1 hNorm₂.2.2.2.2.1
    have hP0₁ : ∀ x ∈ ball (0 : Point) ε₁, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (fun _ => 0) x B = 0 := by
      intro x hx B
      have hcob := hPI₁.2.2.2.1.2.2 (fun _ => 0) (fun _ => 0)
        (differentiableOn_const 0) (differentiableOn_const 0) x hx B
      simpa using hcob
    have hP0₂ : ∀ x ∈ ball (0 : Point) ε₂, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (fun _ => 0) x B = 0 := by
      intro x hx B
      have hcob := hPI₂.2.2.2.1.2.2 (fun _ => 0) (fun _ => 0)
        (differentiableOn_const 0) (differentiableOn_const 0) x hx B
      simpa using hcob
    have hRig0 := hT_7_2_quotient_contour_rigidity Λ
      h₁ ρ₁ R₀₁ r₁ ε₁ E₁ W₁.U W₁.O W₁.φ H₁ Γ₁
        (e1TwoChartBundleTrans h₁ E₁ W₁.φ Γ₁) W₁.aK W₁.τ (fun _ _ _ => 0) W₁.κ
      h₂ ρ₂ R₀₂ r₂ ε₂ E₂ W₂.U W₂.O W₂.φ H₂ Γ₂
        (e1TwoChartBundleTrans h₂ E₂ W₂.φ Γ₂) W₂.aK W₂.τ (fun _ _ _ => 0) W₂.κ
      hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1
      hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1
      hNorm₁.2.2.2.2.1 hNorm₂.2.2.2.2.1
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hNorm₁.2.2.2.2.2.2.2 hNorm₂.2.2.2.2.2.2.2
      (reg_isOrdinaryObject_zero_cocycle hNorm₁.2.2.2.2.2.1)
      (reg_isOrdinaryObject_zero_cocycle hNorm₂.2.2.2.2.2.1)
      hNorm₁.2.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.2.1
    have hComp0 : OrdinaryComparable W₁.U W₁.O W₁.φ (e1QuotientSkyLine H₁)
        (e1TwoChartBundleTrans h₁ E₁ W₁.φ Γ₁) W₁.aK W₁.τ (fun _ _ _ => 0) W₁.κ
        W₂.U W₂.O W₂.φ (e1QuotientSkyLine H₂)
        (e1TwoChartBundleTrans h₂ E₂ W₂.φ Γ₂) W₂.aK W₂.τ (fun _ _ _ => 0) W₂.κ :=
      (hRig0.2 hplus_eq ⟨min ε₁ ε₂, lt_min hNorm₁.2.2.2.2.1.2.1 hNorm₂.2.2.2.2.1.2.1,
        fun x hx B => by
          rw [hP0₁ x (Metric.ball_subset_ball (min_le_left _ _) hx) B,
            hP0₂ x (Metric.ball_subset_ball (min_le_right _ _) hx) B]⟩).1
    have hbg_eq := hRig0.1 hComp0
    obtain ⟨δ_bg, hδ_bg_pos, hbg_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hbg_eq.2.1.and hbg_eq.2.2.1)
    set ρ₀ : ℝ := min δ_bg (min ρ₁ ρ₂)
    have hρ₀_pos : 0 < ρ₀ := lt_min hδ_bg_pos (lt_min hNorm₁.1.1 hNorm₂.1.1)
    have hρ₀_le₁ : ρ₀ ≤ ρ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ₀_le₂ : ρ₀ ≤ ρ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hρ₀_le_bg : ρ₀ ≤ δ_bg := min_le_left _ _
    have hψ₁_ρ₀ : IsNegMasslessOn h₁ E₁ ρ₀ ψ₁ :=
      ⟨hρ₀_pos, fun B x hx => hψ₁_ml.2.1 B x (Metric.ball_subset_ball hρ₀_le₁ hx),
        fun x hx B σ => hψ₁_ml.2.2.1 x (Metric.ball_subset_ball hρ₀_le₁ hx) B σ,
        fun x hx A B => hψ₁_ml.2.2.2 x (Metric.ball_subset_ball hρ₀_le₁ hx) A B⟩
    have hψ₂_ρ₀ : IsNegMasslessOn h₁ E₁ ρ₀ ψ₂ :=
      reg_isNegMasslessOn_congr_bg
        (fun y hy => (hbg_ball y (Metric.ball_subset_ball hρ₀_le_bg hy)).1)
        (fun y hy => (hbg_ball y (Metric.ball_subset_ball hρ₀_le_bg hy)).2)
        ⟨hρ₀_pos, fun B x hx => hψ₂_ml.2.1 B x (Metric.ball_subset_ball hρ₀_le₂ hx),
          fun x hx B σ => hψ₂_ml.2.2.1 x (Metric.ball_subset_ball hρ₀_le₂ hx) B σ,
          fun x hx A B => hψ₂_ml.2.2.2 x (Metric.ball_subset_ball hρ₀_le₂ hx) A B⟩
    have hdiff_ml : IsNegMasslessOn h₁ E₁ ρ₀ (fun x B => ψ₁ x B - ψ₂ x B) :=
      reg_isNegMasslessOn_sub hψ₁_ρ₀ hψ₂_ρ₀
    have hdiff_zero : ∀ r : ℕ, negMasslessFreeRecord (fun x B => ψ₁ x B - ψ₂ x B) r = 0 := by
      intro r
      rw [reg_negMasslessFreeRecord_sub hρ₀_pos hψ₁_ρ₀.2.1 hψ₂_ρ₀.2.1 r, hM₁, hM₂, hm_eq, sub_self]
    have hψ_eq : ∀ x ∈ ball (0 : Point) ρ₀, ∀ B : Fin 4 → SpinIndex, ψ₁ x B = ψ₂ x B := by
      intro x hx B
      exact sub_eq_zero.mp (hT_7_3_neg_massless_free_records.2.2.1 Λ h₁ ρ₁ ρ₀ E₁
        (fun y C => ψ₁ y C - ψ₂ y C) hNorm₁.1 hNorm₁.2.1 hρ₀_pos hρ₀_le₁ hdiff_ml hdiff_zero x hx B)
    have hε₀_pos : 0 < min ρ₀ (min ε₁ ε₂) :=
      lt_min hρ₀_pos (lt_min hNorm₁.2.2.2.2.1.2.1 hNorm₂.2.2.2.2.1.2.1)
    have hP_match : ∀ x ∈ ball (0 : Point) (min ρ₀ (min ε₁ ε₂)), ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (W₁.β false true) x B =
          e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (W₂.β false true) x B := by
      intro x hx B
      have hβ₁' : W₁.β false true = e1PenroseInverse h₁ E₁ W₁.φ Γ₁ ψ₁ := hβ₁ false true
      have hβ₂' : W₂.β false true = e1PenroseInverse h₂ E₂ W₂.φ Γ₂ ψ₂ := hβ₂ false true
      rw [hβ₁', hβ₂']
      have h1 := (hPI₁.2.2.1.2.1 ρ₁ ψ₁ hNorm₁.2.2.2.1 le_rfl hψ₁_ml).2.2 x
        (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hx) B
      have h2 := (hPI₂.2.2.1.2.1 ρ₂ ψ₂ hNorm₂.2.2.2.1 le_rfl hψ₂_ml).2.2 x
        (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hx) B
      rw [h1, h2]
      exact hψ_eq x (Metric.ball_subset_ball (min_le_left _ _) hx) B
    have hComp_both := (hT_7_2_quotient_contour_rigidity Λ
      h₁ ρ₁ R₀₁ r₁ ε₁ E₁ W₁.U W₁.O W₁.φ H₁ Γ₁
        (e1TwoChartBundleTrans h₁ E₁ W₁.φ Γ₁) W₁.aK W₁.τ W₁.β W₁.κ
      h₂ ρ₂ R₀₂ r₂ ε₂ E₂ W₂.U W₂.O W₂.φ H₂ Γ₂
        (e1TwoChartBundleTrans h₂ E₂ W₂.φ Γ₂) W₂.aK W₂.τ W₂.β W₂.κ
      hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1
      hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1
      hNorm₁.2.2.2.2.1 hNorm₂.2.2.2.2.1
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hNorm₁.2.2.2.2.2.2.2 hNorm₂.2.2.2.2.2.2.2
      hNorm₁.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.1
      hNorm₁.2.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.2.1).2 hplus_eq ⟨min ρ₀ (min ε₁ ε₂), hε₀_pos, hP_match⟩
    unfold OrdinaryTupleComparable
    rw [hℓ₁, hlam₁, hℓ₂, hlam₂]
    exact hComp_both
  · -- Clause (4): Right-inverse, compact `K_Z` norm bound, and §E.5 filtration preservation
    intro Λ W h ρ E_q R₀ r ε H_q Γ_q ψ hNorm _ _ hψ_ml hβ_eq
    have hPI := hT_e_1_penrose_inverse Λ h ρ E_q R₀ r ε W.U W.O W.φ H_q Γ_q
      hNorm.1 hNorm.2.1 hNorm.2.2.2.1 hNorm.2.2.2.2.1
    have hFilt := hT_e_5_filtration_families.1 Λ h ρ E_q R₀ r ε W.U W.O W.φ H_q Γ_q
      hNorm.1 hNorm.2.1 hNorm.2.2.2.1 hNorm.2.2.2.2.1
    have hβft : W.β false true = e1PenroseInverse h E_q W.φ Γ_q ψ := hβ_eq false true
    refine ⟨fun x hx B => ?_, fun K hK_comp hK_sub => ?_, fun n hn => ?_⟩
    · rw [hβft]
      exact (hPI.2.2.1.2.1 ρ ψ hNorm.2.2.2.1 le_rfl hψ_ml).2.2 x hx B
    · obtain ⟨r₁, C, hr₁_pos, hr₁_lt, hC_pos, hbd⟩ := hPI.2.2.1.2.2 K hK_comp hK_sub
      exact ⟨r₁, C, hr₁_pos, hr₁_lt, hC_pos, fun M₀ M₁ hM₀ hM₁ hM z hz => by
        rw [hβft]; exact hbd ρ ψ M₀ M₁ hNorm.2.2.2.1 le_rfl hψ_ml hM₀ hM₁ hM z hz⟩
    · rw [hβft]
      exact hFilt.2.1 n ρ ψ hNorm.2.2.2.1 le_rfl hψ_ml hn

end ProjectiveTwistorEinsteinGerms.Cards
