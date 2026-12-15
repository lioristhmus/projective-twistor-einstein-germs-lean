module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_incidence_quotient_contour_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_transverse_cochain_descent_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_transport_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_short_leaf_e2_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_fibre_chart_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_common_quotient_primitive_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_quotient_contour_rigidity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
open Set
open scoped Classical

private def qbToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem dec_atlasInChart_mem_O {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by rw [h2]; exact hj
  exact (hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h3).1

private theorem dec_isLineCentralCalibration_lam_congr {ι : Type}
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
    rw [← hlam i j _ (dec_atlasInChart_mem_O hAtlas hi hj)]
    exact hk.2.1 a ζ i j hi hj,
    hk.2.2⟩

private theorem dec_isOrdinaryPhysicalScale_lam_congr {ι : Type}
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
    dec_isLineCentralCalibration_lam_congr hAtlas hlam h6, h7⟩

private theorem dec_isOrdinaryObject_lam_congr {ι : Type} {Λ : ℂ}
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
      rw [← hlam i j _ (dec_atlasInChart_mem_O hAtlas hi hj)]
      exact hP.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hi hj,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, ?_⟩
  obtain ⟨g, hgPhys, hgΛ⟩ := hObj.2
  exact ⟨g, dec_isOrdinaryPhysicalScale_lam_congr hAtlas hlam hgPhys, hgΛ⟩

private theorem dec_ordinaryComparable_lam_congr_target {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₁' lam₂' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hAtlas' : IsHoloAtlas 3 U' O' φ')
    (hlam' : ∀ i' j', ∀ z ∈ O' i' j', lam₁' i' j' z = lam₂' i' j' z)
    (hC : OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam₁' aK' τ' β' κc') :
    OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam₂' aK' τ' β' κc' := by
  obtain ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hC
  refine ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16⟩
  intro i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'
  have hsame' : AtlasSame O' φ' (f (i, y)) (f (i₂, y₂)) := h6.1 (i, y) (i₂, y₂) hy hy₂ hsame
  have hi₂'_of_i : AtlasInChart O' (f (i, y)) i₂' :=
    (hAtlas'.2.2.2.2.2.2.1 (f (i, y)).1 (f (i₂, y₂)).1 i₂' (f (i, y)).2
      hsame'.1 (by rw [hsame'.2]; exact hi₂')).1
  rw [← hlam' i' i₂' _ (dec_atlasInChart_mem_O hAtlas' hi' hi₂'_of_i)]
  exact h13 i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'

private theorem qb_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private theorem qb_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {k : ι}
    (hsame : AtlasSame O φ p q) (hk : AtlasInChart O p k) :
    AtlasInChart O q k ∧ atlasCoord φ p k = atlasCoord φ q k := by
  have hsym := qb_atlasSame_symm hA hsame
  have hcoc := hA.2.2.2.2.2.2.1 q.1 p.1 k q.2 hsym.1 (hsym.2.symm ▸ hk)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hsym.2, hcoc.2]⟩

private theorem biq_atlasInChart_transition {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 := qb_atlasSame_inChart hA h1 hj
  exact ⟨h2.1, h2.2.symm⟩

private abbrev dProj3 (i : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
private def dAlphaSectionCLM (a : Bool) : (Fin 3 → ℂ) →L[ℂ] (Point × ℂ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun idx : Index =>
      if a then
        if idx.2 = 0 then 0
        else if idx.1 = 0 then dProj3 0
        else dProj3 1
      else
        if idx.2 = 0 then
          if idx.1 = 0 then dProj3 0
          else dProj3 1
        else 0)
    (dProj3 2)

private theorem dAlphaSectionCLM_apply (a : Bool) (z : Fin 3 → ℂ) :
    dAlphaSectionCLM a z = alphaSection a z := by
  apply Prod.ext
  · ext ⟨A, A'⟩
    cases a <;> fin_cases A <;> fin_cases A' <;>
      simp [dAlphaSectionCLM, alphaSection, alphaMkPoint]
  · cases a <;> rfl

private theorem d_alphaSectionVec_eq (a : Bool) (j : Fin 3) :
    alphaSectionVec a j = dAlphaSectionCLM a (Pi.single j 1) :=
  (dAlphaSectionCLM_apply a (Pi.single j 1)).symm

private theorem d_det5_section_false (R₀ R₁ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, ![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 1]]).det =
      -(R₀ 1 * R₁ 3 - R₀ 3 * R₁ 1) := by
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_five, Matrix.cons_val]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private theorem d_det5_section_true (R₀ R₁ : Fin 5 → ℂ) :
    (Matrix.of ![R₀, R₁, ![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]).det =
      -(R₀ 0 * R₁ 2 - R₀ 2 * R₁ 0) := by
  rw [Matrix.det_succ_row _ 4]
  norm_num [Fin.sum_univ_five, Matrix.cons_val]
  rw [Matrix.det_succ_row _ 3]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

private def dAKForm (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) : ℂ :=
  alphaThreeForm h E a (alphaSection a z)
    (alphaSectionVec a 0) (alphaSectionVec a 1) (alphaSectionVec a 2)

private theorem d_ak_formula (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (z : Fin 3 → ℂ) :
    dAKForm h E a z = (if a then (1 : ℂ) else -1) * ((E (alphaSection a z).1)⁻¹).det *
      (alphaFreeMinor E a (alphaSection a z)).det := by
  unfold dAKForm alphaThreeForm
  cases a
  · have h0 : alphaVec5 (alphaSectionVec false 0) = ![1, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : alphaVec5 (alphaSectionVec false 1) = ![0, 0, 1, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : alphaVec5 (alphaSectionVec false 2) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hv1 (w : Point × ℂ) : alphaVec5 w 1 = w.1 (0, 1) := rfl
    have hv3 (w : Point × ℂ) : alphaVec5 w 3 = w.1 (1, 1) := rfl
    rw [h0, h1, h2, d_det5_section_false, Matrix.det_fin_two]
    simp only [hv1, hv3, alphaFreeMinor, alphaFree, alphaV, alphaField, alphaHorizLift,
      Bool.false_eq_true, ↓reduceIte]
    ring
  · have h0 : alphaVec5 (alphaSectionVec true 0) = ![0, 1, 0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : alphaVec5 (alphaSectionVec true 1) = ![0, 0, 0, 1, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : alphaVec5 (alphaSectionVec true 2) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hv0 (w : Point × ℂ) : alphaVec5 w 0 = w.1 (0, 0) := rfl
    have hv2 (w : Point × ℂ) : alphaVec5 w 2 = w.1 (1, 0) := rfl
    rw [h0, h1, h2, d_det5_section_true, Matrix.det_fin_two]
    simp only [hv0, hv2, alphaFreeMinor, alphaFree, alphaU, alphaField, alphaHorizLift,
      ↓reduceIte]
    ring
private theorem qp4_e1AlphaSection_cont (a : Bool) : Continuous (e1AlphaSection a) := by
  have hproj : ∀ k : Fin 3, Continuous (fun w : Fin 3 → ℂ => w k) := fun k => continuous_apply k
  cases a
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1
    · exact continuous_const
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact continuous_const
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1

private theorem qp4_e1AlphaSection_zero_fst (a : Bool) (ζ : ℂ) :
    (e1AlphaSection a ![0, 0, ζ]).1 = 0 := by
  cases a <;> ext ⟨i₁, i₂⟩ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [e1AlphaSection, e1AlphaMkPoint]

private theorem qp4_e1QuotientBox_open (δ ρ : ℝ) : IsOpen (e1QuotientBox δ ρ) := by
  have heq : e1QuotientBox δ ρ =
      ((fun z : Fin 3 → ℂ => ‖z 0‖) ⁻¹' Set.Iio δ) ∩
      (((fun z : Fin 3 → ℂ => ‖z 1‖) ⁻¹' Set.Iio δ) ∩
        ((fun z : Fin 3 → ℂ => ‖z 2‖) ⁻¹' Set.Iio ρ)) := by
    ext z; simp [e1QuotientBox]
  rw [heq]
  exact (isOpen_Iio.preimage (continuous_apply 0).norm).inter
    ((isOpen_Iio.preimage (continuous_apply 1).norm).inter
      (isOpen_Iio.preimage (continuous_apply 2).norm))

private theorem qp4_e1QuotientBox_central {δ ρ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : ‖ζ‖ < ρ) :
    ![0, 0, ζ] ∈ e1QuotientBox δ ρ := by
  simp [e1QuotientBox, hδ, hζ]
private theorem qp4_local_fields_eq {h₁ h₂ : MetricField}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    (hh : ∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x)
    (hE : ∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x) :
    ∀ x ∈ ball (0 : Point) ρ₀,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x ∧
      connection h₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁) x =
        connection h₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂) x ∧
      e1FrameConnMatrix h₁ E₁ x = e1FrameConnMatrix h₂ E₂ x ∧
      (∀ a A ζ, e1AlphaFieldNorm h₁ E₁ a A (x, ζ) = e1AlphaFieldNorm h₂ E₂ a A (x, ζ)) ∧
      (∀ a A ζ, e1AlphaRelConn h₁ E₁ a A (x, ζ) = e1AlphaRelConn h₂ E₂ a A (x, ζ)) ∧
      (∀ a ζ W, alphaThetaForm h₁ E₁ a (x, ζ) W = alphaThetaForm h₂ E₂ a (x, ζ) W) := by
  intro x hx
  have hnbhd : ball (0 : Point) ρ₀ ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hinv : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x := by
    unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hh x hx]
  have hfirst : metricFirst h₁ x = metricFirst h₂ x := by
    funext i b c
    unfold metricFirst coordPartial
    have hcont : ContinuousAt (shift x i) 0 := (continuous_shift x i).continuousAt
    have h0 : shift x i 0 = x := shift_zero x i
    have hev : (fun t : ℂ => h₁ (shift x i t) b c) =ᶠ[𝓝 0] fun t : ℂ => h₂ (shift x i t) b c := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), shift x i t ∈ ball (0 : Point) ρ₀ :=
        hcont.eventually (by rwa [h0])
      exact hmem.mono fun t ht => congrFun (congrFun (hh _ ht) b) c
    exact hev.deriv_eq
  have hconn : connection h₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁) x =
      connection h₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂) x := by
    funext b c m
    unfold connection
    rw [hinv, hfirst]
  have hmatPart : ∀ m, ActualMatrixGaugeCurvature.matrixPartial m E₁ x =
      ActualMatrixGaugeCurvature.matrixPartial m E₂ x := by
    intro m; ext i j
    unfold ActualMatrixGaugeCurvature.matrixPartial coordPartial
    have hcont : ContinuousAt (shift x m) 0 := (continuous_shift x m).continuousAt
    have h0 : shift x m 0 = x := shift_zero x m
    have hev : (fun t : ℂ => E₁ (shift x m t) i j) =ᶠ[𝓝 0] fun t : ℂ => E₂ (shift x m t) i j := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), shift x m t ∈ ball (0 : Point) ρ₀ :=
        hcont.eventually (by rwa [h0])
      exact hmem.mono fun t ht => congrFun (congrFun (hE _ ht) i) j
    exact hev.deriv_eq
  have hfc : e1FrameConnMatrix h₁ E₁ x = e1FrameConnMatrix h₂ E₂ x := by
    funext m
    unfold e1FrameConnMatrix e1CoordConnMatrix
    rw [hE x hx, hmatPart m, hconn]
  have hprim : ∀ v, e1PrimedSpinConnDir h₁ E₁ x v = e1PrimedSpinConnDir h₂ E₂ x v := by
    intro v; unfold e1PrimedSpinConnDir e1PrimedSpinConn
    simp_rw [congrFun hfc]
  have hsp : ∀ a C ζ, e1AlphaSpaceVec E₁ a C (x, ζ) = e1AlphaSpaceVec E₂ a C (x, ζ) := by
    intro a C ζ; unfold e1AlphaSpaceVec; rw [hE x hx]
  have hfm : ∀ a ζ, e1AlphaFreeMinor E₁ a (x, ζ) = e1AlphaFreeMinor E₂ a (x, ζ) := by
    intro a ζ; ext B C; unfold e1AlphaFreeMinor; rw [hsp]
  have hfld : ∀ a C ζ, e1AlphaField h₁ E₁ a C (x, ζ) = e1AlphaField h₂ E₂ a C (x, ζ) := by
    intro a C ζ; unfold e1AlphaField e1AlphaHorizLift; rw [hsp, hprim]
  have hnorm : ∀ a A ζ, e1AlphaFieldNorm h₁ E₁ a A (x, ζ) = e1AlphaFieldNorm h₂ E₂ a A (x, ζ) := by
    intro a A ζ; unfold e1AlphaFieldNorm; rw [hfm]; simp_rw [hfld]
  have hrel : ∀ a A ζ, e1AlphaRelConn h₁ E₁ a A (x, ζ) = e1AlphaRelConn h₂ E₂ a A (x, ζ) := by
    intro a A ζ; unfold e1AlphaRelConn; rw [hnorm, hprim]
  have hθ : ∀ a ζ W, alphaThetaForm h₁ E₁ a (x, ζ) W = alphaThetaForm h₂ E₂ a (x, ζ) W := by
    intro a ζ W
    unfold alphaThetaForm
    have hpr : primedSpinConnDir h₁ E₁ x W.1 = primedSpinConnDir h₂ E₂ x W.1 := hprim W.1
    rw [hpr]
  exact ⟨hinv, hconn, hfc, hnorm, hrel, hθ⟩

private theorem onc_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {f : E → ι × (Fin 3 → ℂ)} {x : E} {i j : ι}
    (hA : IsHoloAtlas 3 U O φ) (hf : IsAtlasHolAt O φ f x j) (hi : AtlasInChart O (f x) i) :
    IsAtlasHolAt O φ f x i := by
  have hxj : AtlasInChart O (f x) j := hf.1.self_of_nhds
  have hji : atlasCoord φ (f x) j ∈ O j i := (biq_atlasInChart_transition hA hxj hi).1
  have hmem : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) j ∈ O j i :=
    hf.2.continuousAt.eventually ((hA.2.1 j i).1.mem_nhds hji)
  have hni : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) i ∧
      atlasCoord φ (f y) i = φ j i (atlasCoord φ (f y) j) := by
    filter_upwards [hf.1, hmem] with y hyj hyji
    have htr := hA.2.2.2.2.2.2.1 (f y).1 j i (f y).2 hyj hyji
    exact ⟨htr.1, by dsimp only [atlasCoord]; exact htr.2.symm⟩
  refine ⟨hni.mono fun _ h => h.1, ?_⟩
  have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f x) j) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hji)
  exact (hφ_diff.comp x hf.2).congr_of_eventuallyEq (hni.mono fun _ h => h.2)

private theorem section_right {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hE2 : IsE2ShortLeafData g E R r ε U O φ H Γ)
    (a : Bool) (z : Fin 3 → ℂ) (hz' : z ∈ U a) (j : Fin 3) :
    fderiv ℂ (H a) (alphaSection a z) (alphaSectionVec a j) = Pi.single j 1 := by
    have hs0 := (hE2.2.2.2.2.2.1 a).2.2.1 z hz'
    have hdH := ((hE2.2.2.2.2.2.1 a).2.1 (e1AlphaSection a z)
      ⟨hs0.2.1,hs0.2.2.1⟩).differentiableAt.hasFDerivAt
    have hId : id =ᶠ[𝓝 z] (fun w => H a (dAlphaSectionCLM a w)) := by
      filter_upwards [(hE2.2.2.2.2.1.1 a).mem_nhds hz'] with w hw
      rw [dAlphaSectionCLM_apply]
      exact ((hE2.2.2.2.2.2.1 a).2.2.1 w hw).2.2.2.symm
    have hComp : (fderiv ℂ (H a) (alphaSection a z)).comp (dAlphaSectionCLM a) =
        ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have hd' : HasFDerivAt (H a) (fderiv ℂ (H a) (alphaSection a z)) (dAlphaSectionCLM a z) := by
        rw [dAlphaSectionCLM_apply]
        exact hdH
      exact ((hd'.comp z (dAlphaSectionCLM a).hasFDerivAt).congr_of_eventuallyEq hId).unique
        (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)).hasFDerivAt
    rw [d_alphaSectionVec_eq]
    exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single j 1)) hComp

theorem S_7_4_fibre_chart_forms_v5_v1
    (hOrdEq : T_2_3_ordinary_comparable_equiv)
    (hB1 : T_7_1_ordinary_transport_forms_v5)
    (hE2Bridge : T_7_2_short_leaf_e2_bridge)
    (hM : T_7_4_ordinary_counits_and_cross_inverses)
    (hRig : T_7_2_quotient_contour_rigidity)
    (hQP : T_7_4_common_quotient_primitive_v4)
    (hC : T_7_1_incidence_quotient_contour_v4)
    (hDC : T_7_4_transverse_cochain_descent_v4) :
    T_7_4_fibre_chart_forms_v5 := by
  classical
  intro ι Λ W hW
  obtain ⟨g,h,ρ,R₀,r,E_q,U_q,O_q,φ_q,Ψ_q,H_q,Γ_q,ℓ_q,tFactor,lam_q,aK_q,τ_q,β_pulled,κ_q,
    χ,A,B,E_W,u_W,k_W,f',b₀,
    hg,hGEin,-,-,hhEin,hhNorm,hEqRad,-,-,hΨ0,
    hR₀_pos,hR₀_le,hFlat_body,hSLQ,htF_diff,htF_base,hLamQ_sl,hτQ_desc,
    -,hOrdPull,hPhysQ,hComp_fwd,hComp_bwd,hχ,hχ0,hχd,hpb,hB,hBa,hAB,hW',hk₀,hAK,hfMap,hd,⟨A₀,s,hs,hsK,hdA,htr,hpr,-⟩,hL,hK,hβ⟩ := hB1 hW
  have hFlatComm : HasFlatCommutingAlpha h E_q R₀ := ⟨hR₀_pos, hFlat_body⟩
  obtain ⟨U', O', ε, hU'_sub, hO'_eq, _, hE2, hTE, hLam_eq, _, _, _, _, hRestr⟩ :=
    hE2Bridge Λ h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
      hhNorm hEqRad hΨ0 hR₀_pos hR₀_le hFlatComm hSLQ htF_diff htF_base
      hOrdPull.1.1.2.1 hLamQ_sl hτQ_desc
  have hO'_sub : ∀ i j, O' i j ⊆ O_q i j := fun i j z hz => by
    rw [hO'_eq i j] at hz; exact hz.1
  have hβ_diff' : ∀ i j, DifferentiableOn ℂ (β_pulled i j) (O' i j) :=
    fun i j => (hOrdPull.1.1.2.2.2.2.2.2.2.2.2.1 i j).mono (hO'_sub i j)
  have hβ_coc' : ∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
      β_pulled i l z = β_pulled i j z + lam_q i j z ^ 6 * β_pulled j l (φ_q i j z) :=
    fun i j l z hij hjl =>
      hOrdPull.1.1.2.2.2.2.2.2.2.2.2.2.1 i j l z (hO'_sub i j hij) (hO'_sub j l hjl)
  have hR := hRestr κ_q β_pulled β_pulled hOrdPull hPhysQ hβ_diff' hβ_coc'
  have ⟨_, hε_pos, _, _, hAtlas', hΓH, _, _, hH_in_U, _, _⟩ := hE2
  have hSky_mem : ∀ a ζ, (e1QuotientSkyLine H_q 0 a ζ).2 ∈ U' (e1QuotientSkyLine H_q 0 a ζ).1 := by
    intro a ζ
    unfold e1QuotientSkyLine
    by_cases hζ : ‖ζ‖ ≤ 1
    · simp only [hζ, ↓reduceIte]
      exact (hH_in_U a 0 (mem_ball_self hε_pos) ζ (by rw [mem_ball_zero_iff]; linarith)).1
    · simp only [hζ, ↓reduceIte]
      push Not at hζ
      have hinv : ‖ζ⁻¹‖ < (4 / 3 : ℝ) := by
        rw [norm_inv]
        have h1 : ‖ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ
        linarith
      exact (hH_in_U (!a) 0 (mem_ball_self hε_pos) ζ⁻¹ (by simpa [mem_ball_zero_iff] using hinv)).1
  have hClassRefl : OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β_pulled β_pulled :=
    hOrdEq.1 hAtlas' hSky_mem
  have hComp_restr := hR.2.2 hClassRefl
  have hObj_norm : IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q :=
    dec_isOrdinaryObject_lam_congr hLam_eq hR.1
  have hPhys_norm : IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q h :=
    dec_isOrdinaryPhysicalScale_lam_congr hAtlas' hLam_eq hR.2.1
  have hτ_sec : ∀ c : Bool, ∀ z ∈ U' c, ∀ v : Point × ℂ,
      alphaThetaForm h E_q c (e1AlphaSection c z) v =
        τ_q c z (fderiv ℂ (H_q c) (e1AlphaSection c z) v) := by
    intro c z hz v
    have hz_q : z ∈ U_q c := (hU'_sub c).2 hz
    have h0_mem : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_self (by linarith [hSLQ.1])
    have hdesc := hτQ_desc c z hz_q 0 h0_mem v
    have ht0 : tFactor c 0 z = 1 := (htF_base c z hz_q).1
    have hΓ0 : Γ_q c 0 z = e1AlphaSection c z := ((hΓH c).2.2.1 z hz).1
    rw [ht0, hΓ0] at hdesc
    simpa using hdesc
  have hW_to_norm : OrdinaryComparable W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q :=
    dec_ordinaryComparable_lam_congr_target hAtlas' hLam_eq
      (hOrdEq.2.2.2.2.2 hW.1.1 hOrdPull.1.1 hR.1.1.1 hComp_fwd hComp_restr.2)
  let Ψ := e1CurvedContour2Chart h E_q H_q Γ_q (β_pulled false true)
  obtain ⟨hu,hdc,-,hp,hm⟩ := hM.1 Λ ι W hW
  have hx : IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      (germPlusRecord Λ h) (negMasslessFreeRecord Ψ) :=
    ⟨h,ρ,E_q,R₀,r/2,ε,U',O',φ_q,H_q,Γ_q,aK_q,τ_q,β_pulled,κ_q,
      ⟨hhNorm,hEqRad,hΨ0,hR₀_le,hE2,hObj_norm,hPhys_norm,hτ_sec⟩,hW_to_norm,rfl,rfl⟩
  have e := hu.unique (y₁ := (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ,
    ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ))
    (y₂ := (germPlusRecord Λ h,negMasslessFreeRecord Ψ)) hdc hx
  refine ⟨g,h,ρ,E_q,χ,A,B,E_W,u_W,k_W,Ψ,hg,hGEin,hhNorm,hEqRad,
    hp.trans (congrArg Prod.fst e), hm.trans (congrArg Prod.snd e),hχ,hχ0,hχd,hpb,hB,hBa,hAB,hW',hk₀,?_⟩
  intro Z h' ρ' E' R' r' ε' H' Γ' hN hℓ hlam hZW
  have hC₁ : OrdinaryComparable Z.U Z.O Z.φ (e1QuotientSkyLine H')
      (e1TwoChartBundleTrans h' E' Z.φ Γ') Z.aK Z.τ Z.β Z.κ
      W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
    rw [← hℓ, ← hlam]
    exact hZW
  have hc := hOrdEq.2.2.2.2.2 hN.2.2.2.2.2.1.1.1 hW.1.1 hObj_norm.1.1 hC₁ hW_to_norm
  have hi := hRig Λ h' ρ' R' r' ε' E' Z.U Z.O Z.φ H' Γ'
    (e1TwoChartBundleTrans h' E' Z.φ Γ') Z.aK Z.τ Z.β Z.κ
    h ρ R₀ (r/2) ε E_q U' O' φ_q H_q Γ_q
    (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q
    hN.1 hN.2.1 hN.2.2.2.1 hhNorm hEqRad hR₀_le hN.2.2.2.2.1 hE2
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    hN.2.2.2.2.2.2.2 hτ_sec hN.2.2.2.2.2.1 hObj_norm hN.2.2.2.2.2.2.1 hPhys_norm
  obtain ⟨-,e₀,e₁,d,hd₀,-,hdc⟩ := hi.1 hc
  refine ⟨⟨e₀.symm,e₁.symm,eventually_of_mem (ball_mem_nhds _ hd₀)
    (fun x hx => funext fun i => (hdc x hx i).symm)⟩,?_⟩

  intro L K
  have hn : ∀ᶠ x in 𝓝 (0 : Point), ‖qbToLp2CLM x‖ < r :=
    (qbToLp2CLM.continuous.continuousAt.norm.eventually_lt continuousAt_const
      (by simp only [map_zero,norm_zero]; exact hSLQ.1))
  have diag (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U_q a) : β_pulled a a z = 0 := by
    have ho : z ∈ O_q a a := by rw [(hOrdPull.1.1.1.2.2.1 a).1]; exact hz
    have θ := (hOrdPull.1.1.1.2.2.1 a).2 z hz
    have eq := hOrdPull.1.1.2.2.2.2.2.2.2.2.2.2.1 a a a z ho (by rw [θ]; exact ho)
    rw [θ,hOrdPull.1.1.2.1.2.1 a z hz,one_pow,one_mul] at eq
    exact (add_eq_left.mp eq.symm)
  constructor
  · filter_upwards [ball_mem_nhds (0 : Point) hε_pos,hn] with x hx hx'
    exact hC (β := W.β) (f := f') (d := b₀) (L := L) (K := K)
      (t := tFactor) hW.1.1.1 hOrdPull.1.1.1 hOrdPull.1.1.2.1 diag hE2
      (fun a => (hU'_sub a).2) hO'_sub htF_diff (fun a z hz => (htF_base a z hz).2)
      hTE (hLamQ_sl false) hd hL hK hβ x hx hx'
  intro Y M N Fc
  obtain ⟨δ,P,R,u,hδ,hR,hRP,hR6,hbox,hqb,he⟩ :=
    hQP Λ h ρ R₀ (r/2) ε E_q U' O' φ_q H_q Γ_q
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q
      h' ρ' R' r' ε' E' Z.U Z.O Z.φ H' Γ'
      (e1TwoChartBundleTrans h' E' Z.φ Γ') Z.aK Z.τ Z.β Z.κ
      hhNorm hEqRad hR₀_le hN.1 hN.2.1 hN.2.2.2.1 hE2 hN.2.2.2.2.1
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hτ_sec hN.2.2.2.2.2.2.2 hObj_norm hN.2.2.2.2.2.1 hPhys_norm hN.2.2.2.2.2.2.1
      (hOrdEq.2.2.2.2.1 hN.2.2.2.2.2.1.1.1 hObj_norm.1.1 hc)
  have h34 : R ≤ (4 / 3 : ℝ) := by linarith
  have hsrc (a : Bool) (y) (hy : y ∈ e1QuotientBox δ P) : y ∈ U_q a :=
    (hU'_sub a).2 ((hbox a).1 hy).1
  have hY (a : Bool) (y) (hy : y ∈ e1QuotientBox δ P) (i) (hi : AtlasInChart W.O (Y a y) i) :
      AtlasInChart W.O (f' (a,y)) i ∧
       atlasCoord W.φ (Y a y) i = atlasCoord W.φ (f' (a,y)) i := by
    have eq := hL a y (hsrc a y hy) 0 (mem_ball_self (by linarith [hSLQ.1]))
    rw [((hΓH a).2.2.1 y ((hbox a).1 hy).1).1] at eq
    exact qb_atlasSame_inChart hW.1.1.1 eq hi
  have hN₀ (a i y) : A₀ a i y = s * N a i y := hsK a i y
  have hsn : s ≠ 0 := by intro h0; rw [h0,zero_pow (by decide : 2 ≠ 0)] at hs; exact zero_ne_one hs
  have hNs (a i y) : N a i y = s * A₀ a i y := by
    rw [hN₀,← mul_assoc,← sq,hs,one_mul]
  have pow₂ (a i y) : A₀ a i y ^ 2 = N a i y ^ 2 := by rw [hN₀,mul_pow,hs,one_mul]
  have pow₄ (a i y) : A₀ a i y ^ 4 = N a i y ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, pow₂, pow_mul]
  have tr (a b i j y w) (hy : y ∈ e1QuotientBox δ P) (hw : w ∈ e1QuotientBox δ P)
      (h : AtlasSame O_q φ_q (a,y) (b,w))
      (hi : AtlasInChart W.O (Y a y) i) (hj : AtlasInChart W.O (Y b w) j) :
      N b j w * lam_q a b y = W.lam i j (Fc a i y) * N a i y := by
    have hi' := hY a y hy i hi
    have hj' := hY b w hw j hj
    have e := htr a b i j y w (hsrc _ _ hy) (hsrc _ _ hw) h hi'.1 hj'.1
    rw [hN₀,hN₀,← hi'.2] at e
    apply mul_left_cancel₀ hsn
    dsimp only [Fc]
    rw [← mul_assoc,e,mul_left_comm]
  refine ⟨δ,P,R,fun a i y => b₀ a i y - u a y,hδ,hR,hRP,hR6,
    fun a _ hy => ((hbox a).1 hy).2,?_,?_,?_,?_,?_⟩
  · intro a i
    exact ((hd a i).mono (fun y hy => ⟨hsrc a y hy.1,(hY a y hy.1 i hy.2).1⟩)).sub
      ((hbox a).2.mono (fun _ hy => hy.1))
  · filter_upwards [ball_mem_nhds (0 : Point) hε_pos,he] with x hx he'
    intro a z hz
    have h4 : z ∈ ball (0 : ℂ) (4/3) := mem_ball_zero_iff.mpr (by linarith)
    have hy := (hH_in_U a x hx z h4).1
    have hh := (hΓH a).2.2.2.2.2 (x,z)
      ⟨ball_subset_ball hE2.2.2.1.le hx,ball_subset_ball (by norm_num) h4⟩ hy
    rw [show 2*(r/2) = r by ring] at hh
    rw [← he'.2.1 a z (by linarith)]
    have ht := hL a _ ((hU'_sub a).2 hy) _ (ball_subset_ball (by linarith [hSLQ.1]) hh.1)
    rw [hh.2] at ht
    have h0 := hL a _ ((hU'_sub a).2 hy) 0 (mem_ball_self (by linarith [hSLQ.1]))
    rw [((hΓH a).2.2.1 _ hy).1] at h0
    have hback := qb_atlasSame_symm hW.1.1.1 h0
    have e := hW.1.1.1.2.2.2.2.2.2.1 _ _ _ _ ht.1 (ht.2.symm ▸ hback.1)
    exact ⟨e.1,by rw [← e.2,ht.2,hback.2]⟩
  · intro a i z hz hi
    let y₀ : Fin 3 → ℂ := ![0,0,z]
    have hy₀ : y₀ ∈ e1QuotientBox δ P := qp4_e1QuotientBox_central hδ (by linarith)
    have hi₀ := hY a y₀ hy₀ i hi
    obtain ⟨j,hj⟩ := hfMap.2 (a,y₀) (hsrc _ _ hy₀)
    have ha := onc_isAtlasHolAt_change_chart hW.1.1.1 hj hi₀.1
    have hi' : ∀ᶠ y in 𝓝 y₀, AtlasInChart W.O (Y a y) i := by
      filter_upwards [(qp4_e1QuotientBox_open δ P).eventually_mem hy₀,ha.1] with y hy hw
      have e := hL a y (hsrc _ _ hy) 0 (mem_ball_self (by linarith [hSLQ.1]))
      rw [((hΓH a).2.2.1 y ((hbox a).1 hy).1).1] at e
      exact (qb_atlasSame_inChart hW.1.1.1 (qb_atlasSame_symm hW.1.1.1 e) hw).1
    have eqc : Fc a i =ᶠ[𝓝 y₀] fun w => atlasCoord W.φ (f' (a,w)) i := by
      filter_upwards [(qp4_e1QuotientBox_open δ P).eventually_mem hy₀,hi'] with y hy hw
      exact (hY a y hy i hw).2
    obtain ⟨d,hd₀,hde⟩ := Metric.eventually_nhds_iff_ball.mp (e₀.symm.and e₁.symm)
    have ht : Tendsto (fun y => (alphaSection a y).1) (𝓝 y₀) (𝓝 0) := by
      have h := (qp4_e1AlphaSection_cont a).fst.continuousAt (x := y₀)
      rw [ContinuousAt, show (e1AlphaSection a y₀).1 = 0 from qp4_e1AlphaSection_zero_fst a z] at h
      exact h
    filter_upwards [(qp4_e1QuotientBox_open δ P).eventually_mem hy₀,hi',eqc.eventuallyEq_nhds,
      ht.eventually (ball_mem_nhds _ hd₀)] with y hy hiy eqy hx
    have hiw := (hY a y hy i hiy).1
    have hyq := hsrc a y hy
    have hyp := ((hbox a).1 hy).1
    have h₀ : Γ_q a 0 y = alphaSection a y := ((hΓH a).2.2.1 y hyp).1
    have h1 := (htF_base a y hyq).1
    have hz₀ : (0 : Fin 2 → ℂ) ∈ ball 0 (2*r) := mem_ball_self (by linarith [hSLQ.1])
    have e := hde _ hx
    have hθ := (qp4_local_fields_eq (fun x h => (hde x h).1) (fun x h => (hde x h).2) _ hx).2.2.2.2.2
    have hv := section_right hE2 a y hyp
    obtain ⟨hne,hdet,hτ⟩ := hpr a i y hyq hiw
    have hdiff : DifferentiableAt ℂ (A₀ a i) y := by
      have h' := (hfMap.2 (a,y) hyq)
      obtain ⟨j,hj⟩ := h'
      exact (hdA a i).differentiableAt (inter_mem ((hOrdPull.1.1.1.1 a).mem_nhds hyq)
        (onc_isAtlasHolAt_change_chart hW.1.1.1 hj hiw).1)
    refine ⟨hiy,?_,?_,?_,?_,?_⟩
    · rw [show N a i = fun w => s * A₀ a i w from funext (hNs a i)]
      exact (differentiableAt_const s).mul hdiff
    · rw [hNs]; exact mul_ne_zero hsn hne
    · have hd := hAK a y hyq 0 hz₀ (alphaSectionVec a 0) (alphaSectionVec a 1) (alphaSectionVec a 2)
      have hmat : Matrix.of ![Pi.single (0 : Fin 3) (1 : ℂ),Pi.single 1 1,Pi.single 2 1] =
          (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1,h₀,hv,hv,hv,hmat,Matrix.det_one,one_pow,one_mul,mul_one] at hd
      have hf : alphaFreeMinor E_q a (alphaSection a y) = alphaFreeMinor E' a (alphaSection a y) := by
        ext m n; unfold alphaFreeMinor alphaSpaceVec; rw [e.2]
      have hv' := hd.symm.trans (d_ak_formula h E_q a y)
      rw [e.2,hf] at hv'
      unfold transJac at hdet ⊢
      rw [eqy.eq_of_nhds,eqy.fderiv_eq,hdet,pow₄,hv']
    · intro j
      have hθ' := hθ a (alphaSection a y).2 (alphaSectionVec a j)
      have eθ := hτ_sec a y hyp (alphaSectionVec a j)
      rw [show e1AlphaSection a y = alphaSection a y from rfl,hv] at eθ
      rw [eqy.eq_of_nhds,eqy.fderiv_eq,hτ,pow₂,← eθ]
      exact congrArg (fun w => N a i y ^ 2 * w) hθ'
    · intro j hj
      have hO : y ∈ O_q a a := by rw [(hOrdPull.1.1.1.2.2.1 a).1]; exact hyq
      have hφ := (hOrdPull.1.1.1.2.2.1 a).2 y hyq
      have hl := hOrdPull.1.1.2.1.2.1 a y hyq
      have et := tr a a i j y y hy hy ⟨hO,hφ⟩ hiy hj
      rw [hl,mul_one] at et
      refine ⟨et,?_⟩
      have hβ' := hβ a a i j y hO hiw (by rw [hφ]; exact (hY a y hy j hj).1)
      rw [diag a y hyq,hl,one_pow,one_mul,hφ] at hβ'
      rw [eqy.eq_of_nhds]
      change 0 - (K a i (alphaSection a y))⁻¹ ^ 6 * W.β i j (atlasCoord W.φ (f' (a,y)) i) = _
      linear_combination hβ'
  · intro z hzl hzu
    have hz4 := hzu.trans_le h34
    have hz4' : (4/3 : ℝ)⁻¹ < ‖z‖ := by
      rw [← one_div] at hzl ⊢
      exact (one_div_le_one_div_of_le (by linarith) h34).trans_lt hzl
    have hi : ‖z⁻¹‖ < P := by
      rw [norm_inv]
      exact ((inv_lt_comm₀ (by linarith : 0 < R) ((inv_pos.mpr (by linarith : 0 < R)).trans hzl)).mp hzl).trans hRP
    have ho := hE2.2.2.2.2.2.2.2.2.2.2 z hz4' hz4
    have ho' := hN.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 z hz4' hz4
    have hboxopen : IsOpen (e1QuotientBox δ P) :=
      (isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (1 : Fin 3)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (2 : Fin 3)).norm continuous_const))
    have hmem : ∀ w : ℂ, ‖w‖ < P → (![0,0,w] : Fin 3 → ℂ) ∈ e1QuotientBox δ P := by
      intro w hw
      exact ⟨by change ‖(0:ℂ)‖ < δ; simpa only [norm_zero] using hδ,by change ‖(0:ℂ)‖ < δ; simpa only [norm_zero] using hδ,hw⟩
    have hθ := (hAtlas'.2.2.2.1 false true).continuousOn.continuousAt
      ((hAtlas'.2.1 false true).1.mem_nhds ho.1)
    have hp' := hboxopen.mem_nhds (hmem z (hzu.trans hRP))
    have hθ' := hθ.preimage_mem_nhds (hboxopen.mem_nhds
      (show φ_q false true ![0,0,z] ∈ e1QuotientBox δ P from by rw [ho.2]; exact hmem _ hi))
    filter_upwards [hp',hθ',(hAtlas'.2.1 false true).1.mem_nhds ho.1,
      (hN.2.2.2.2.1.2.2.2.2.1.2.1 false true).1.mem_nhds ho'.1] with y hy hθy ho₁ ho₂
    obtain ⟨hφ,hl,hbq⟩ := hqb y hy ho₁ ho₂ hθy
    have hy' : Z.φ false true y ∈ e1QuotientBox δ P := hφ ▸ (show φ_q false true y ∈ _ from hθy)
    refine ⟨hy,ho₂,hy',?_⟩
    intro i j hi hj
    obtain ⟨hnj,ej⟩ := hY true _ hy' j hj
    rw [← hφ] at hnj
    obtain ⟨hni,ei⟩ := hY false _ hy i hi
    have hmap := hfMap.1 (false,y) (true,Z.φ false true y)
      (hsrc false y hy) (hsrc true _ hy') ⟨hO'_sub _ _ ho₁,hφ⟩
    have hj' := (hY true _ hy' j hj).1
    obtain ⟨hj₀,ej₀⟩ := qb_atlasSame_inChart hW.1.1.1
      (qb_atlasSame_symm hW.1.1.1 hmap) hj'
    obtain ⟨hoj,heij⟩ := biq_atlasInChart_transition hW.1.1.1 hni hj₀
    refine ⟨ei.symm ▸ hoj,?_,?_,?_⟩
    · rw [ei,ej,heij,ej₀]
    · have e := tr false true i j y _ hy hy' ⟨hO'_sub _ _ ho₁,hφ⟩ hi hj
      rw [hLam_eq false true y ho₁,hl,← hlam] at e
      exact e
    have eq := hβ false true i j y (hO'_sub _ _ ho₁) hni hnj
    rw [hLam_eq false true y ho₁] at eq
    rw [← hφ,hlam,← hl,ei]
    change Z.β false true y - (K false i (alphaSection false y))⁻¹ ^ 6 *
      W.β i j (atlasCoord W.φ (f' (false,y)) i) = _
    rw [eq] at hbq
    linear_combination -hbq


  filter_upwards [ball_mem_nhds (0 : Point) hε_pos,hn,he] with x hx hx' he'
  intro F b V hV hcov hb c hloc hann v hv hsplit
  let J (a : Bool) (z : ℂ) := e1ParallelFactor6 h E_q Γ_q a (e1AlphaFree a x) (H_q a (x,z))
  let Bx (a : Bool) (z : ℂ) := J a z * u a (H_q a (x,z))
  obtain ⟨hbx,heH,heJ,heB⟩ := he'
  have hs (z : ℂ) (hl : R⁻¹ < ‖z‖) (hu' : ‖z‖ < R) :
      e1QuotientPullback h E_q H_q Γ_q (β_pulled false true) (x,z) - F z =
        z ^ (-6 : ℤ) * (v true z⁻¹ + Bx true z⁻¹) - (v false z + Bx false z) := by
    have H1 : e1QuotientPullback h E_q H_q Γ_q (β_pulled false true) (x,z) -
        e1QuotientPullback h' E' H' Γ' (Z.β false true) (x,z) =
          z ^ (-6 : ℤ) * Bx true z⁻¹ - Bx false z := heB z hl hu'
    linear_combination H1 + hsplit z hl hu'
  have vread := hDC (β := W.β) (f := f') (d := b₀)
    (L := L) (K := K)
    (t := tFactor) hW.1.1.1 hOrdPull.1.1.1 hOrdPull.1.1.2.1 diag hE2
    (fun a => (hU'_sub a).2) hO'_sub htF_diff (fun a z hz => (htF_base a z hz).2)
    hTE (hLamQ_sl false) hd hL hK hβ x hx hx' F b V hV hcov hb hloc hann
    R hR h34 (fun a z => v a z + Bx a z) (fun a => (hv a).add (hbx a)) hs
  intro a i z hz hi
  have vz := vread a i z hz hi
  have h4 : z ∈ ball (0 : ℂ) (4/3) := ball_subset_ball h34 hz
  have hy := (hH_in_U a x hx z h4).1
  have hh := (hΓH a).2.2.2.2.2 (x,z)
    ⟨ball_subset_ball hE2.2.2.1.le hx,ball_subset_ball (by norm_num) h4⟩ hy
  rw [show 2*(r/2) = r by ring] at hh
  have ht : tFactor a (alphaFree a x) (H_q a (x,z)) ^ 6 = J a z :=
    congrArg (· ^ 6) (hTE a _ hy _ hh.1)
  change (v a z + Bx a z) - b a i z =
    tFactor a (alphaFree a x) (H_q a (x,z)) ^ 6 * b₀ a i (H_q a (x,z)) at vz
  rw [ht] at vz
  have hz' := mem_ball_zero_iff.mp hz
  rw [← heJ a z hz', ← heH a z hz']
  change v a z - b a i z = J a z * (b₀ a i (H_q a (x,z)) - u a (H_q a (x,z)))
  unfold Bx at vz
  linear_combination vz

end ProjectiveTwistorEinsteinGerms.Cards
end
