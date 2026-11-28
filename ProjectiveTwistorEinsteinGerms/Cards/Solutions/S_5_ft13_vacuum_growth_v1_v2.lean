module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_vacuum_growth_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_3_radial_vacuum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_corrected_atlas_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Metric Set Amplitude Filter
open scoped Matrix NNReal ComplexInnerProductSpace Topology

private class FT13VacGrowthHyp (P : Prop) : Prop where
  out : P

private abbrev C_3_1_residue_component_ev_bounds [FT13VacGrowthHyp T_3_1_residue_component_ev_bounds] : T_3_1_residue_component_ev_bounds := FT13VacGrowthHyp.out (P := T_3_1_residue_component_ev_bounds)
private abbrev C_3_1_residue_contour_family_radius [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] : T_3_1_residue_contour_family_radius := FT13VacGrowthHyp.out (P := T_3_1_residue_contour_family_radius)
private abbrev C_3_1_residue_contour_rep_independent [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] : T_3_1_residue_contour_rep_independent := FT13VacGrowthHyp.out (P := T_3_1_residue_contour_rep_independent)
private abbrev C_3_1_residue_correspondence [FT13VacGrowthHyp T_3_1_residue_correspondence] : T_3_1_residue_correspondence := FT13VacGrowthHyp.out (P := T_3_1_residue_correspondence)
private abbrev C_5_double_primitive [FT13VacGrowthHyp T_5_double_primitive] : T_5_double_primitive := FT13VacGrowthHyp.out (P := T_5_double_primitive)
private abbrev C_5_flat_charts_cocycle [FT13VacGrowthHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13VacGrowthHyp.out (P := T_5_flat_charts_cocycle)
private abbrev C_5_jet_coeff_basic [FT13VacGrowthHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT13VacGrowthHyp.out (P := T_5_jet_coeff_basic)
private abbrev C_5_poly_pderiv_hom [FT13VacGrowthHyp T_5_poly_pderiv_hom] : T_5_poly_pderiv_hom := FT13VacGrowthHyp.out (P := T_5_poly_pderiv_hom)
private abbrev C_5_symbol_correction [FT13VacGrowthHyp T_5_symbol_correction] : T_5_symbol_correction := FT13VacGrowthHyp.out (P := T_5_symbol_correction)
private abbrev C_5_trial_ray_derivative [FT13VacGrowthHyp T_5_trial_ray_derivative] : T_5_trial_ray_derivative := FT13VacGrowthHyp.out (P := T_5_trial_ray_derivative)
private abbrev C_6_3_taylor_coeff_bound [FT13VacGrowthHyp T_6_3_taylor_coeff_bound] : T_6_3_taylor_coeff_bound := FT13VacGrowthHyp.out (P := T_6_3_taylor_coeff_bound)
private abbrev C_c_1_ray_moore_penrose [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] : T_c_1_ray_moore_penrose.{0} := FT13VacGrowthHyp.out (P := T_c_1_ray_moore_penrose.{0})
private theorem vg_moorePenroseTypeZero.{u} (moorePenrose : T_c_1_ray_moore_penrose.{u}) : T_c_1_ray_moore_penrose.{0} := by
  intro lower
  refine ⟨(moorePenrose lower).1, ?_, (moorePenrose lower).2.2⟩
  intro m X _ k a ka hk b hb e
  have down : Continuous (ULift.down : ULift.{u} X → X) := continuous_uliftDown
  have up : Continuous (ULift.up : X → ULift.{u} X) := continuous_uliftUp
  have lifted := (moorePenrose lower).2.1 m
    (fun q : ULift.{u} X => k q.down) a (fun q => ka q.down)
    (fun i => (hk i).comp down) (fun q => b q.down) (fun j => (hb j).comp down) e
  exact lifted.comp up
private abbrev C_c_3_radial_vacuum [FT13VacGrowthHyp T_c_3_radial_vacuum] : T_c_3_radial_vacuum := FT13VacGrowthHyp.out (P := T_c_3_radial_vacuum)
private theorem fixedOpticalWeight_eq_guarded [FT13VacGrowthHyp T_5_ft13_corrected_atlas_core_v1] [FT13VacGrowthHyp T_5_poly_pderiv_hom]
    {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation) (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (δ r : ℝ) (nested : r ≤ R) (m : ℕ) (i j : K5Chart) {w : P9Pt}
    (hw : w ∈ sec5TubeOverlap δ r j i) :
    fixedOpticalWeight n a p C P R m i j w =
      P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w :=
  (FT13VacGrowthHyp.out (P := T_5_ft13_corrected_atlas_core_v1)).1 n a p C P R C_5_poly_pderiv_hom hLift δ r nested m i j hw
private theorem fixed_corrected_contact_atlas_guarded [FT13VacGrowthHyp T_5_ft13_corrected_atlas_core_v1] [FT13VacGrowthHyp T_5_poly_pderiv_hom]
    {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (δ r M B : ℝ) (pos : 0 < δ) (wide : 1 < r) (nested : r ≤ R) (nonneg : 0 ≤ B)
    (good : IsFiniteContactStage C) (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n + 1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z)
    (oldAllGauge : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) :
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    (∀ m i j, ∀ z ∈ sec5TubeOverlap δ r j i, ‖L m i j z‖ ≤ M * B ^ m) →
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      let D := addOpticalContactClass n P C H e r
      OpticalContactUpdateLawsIndependent n P C D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, P.independent i j → ∀ w ∈ D.overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w)
          (D.logCoeff i j (n + 1) w - C.logCoeff i j (n + 1) w)) ∧
      ∀ i j z, z ∈ D.overlap i j → ∀ d,
        HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n + 1) (D.point i j z d - C.point i j z d) (n + 1)) :=
  (FT13VacGrowthHyp.out (P := T_5_ft13_corrected_atlas_core_v1)).2 n a p C P pres R C_5_poly_pderiv_hom hLift δ r M B pos wide nested nonneg good within flat points oldAllGauge


private theorem vg_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

private theorem vg_average_le {r : ℕ} (T : HighestSpinor.Array r) (M : ℝ)
    (h : ∀ u p, ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
      T (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ)‖ ≤ M)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    ‖HighestSpinor.average T u p‖ ≤ M := by
  have hκ : ∀ κ : Equiv.Perm (Fin r),
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ) =
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T (u ∘ ⇑σ) (p ∘ ⇑τ) := by
    intro κ
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.sumCongr κ (Equiv.refl (Fin 4)))) _ _ (fun σ => ?_)
    exact Fintype.sum_equiv (Equiv.mulRight κ) _ _ (fun τ => rfl)
  have hf : ((Nat.factorial r : ℂ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  have hsum : ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T (u ∘ ⇑σ) (p ∘ ⇑τ) =
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
          T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ) := by
    simp only [← Finset.mul_sum]
    rw [vg_swap3]
    simp only [hκ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  have hA : (0 : ℝ) < Nat.factorial (r + 4) := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos _
  have hbound : ‖∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
          T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ)‖ ≤
      (Nat.factorial (r + 4) : ℝ) * ((Nat.factorial r : ℝ) * M) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => h _ _)).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
  simp only [HighestSpinor.average]
  rw [hsum, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc (Nat.factorial (r + 4) : ℝ), ← mul_assoc, inv_mul_cancel₀ (mul_pos hA hB).ne', one_mul]

private theorem vg_readPlus_eq (C : OrderZeroCurvature.Tensor) (a b c d : SpinIndex) :
    OrderZeroCurvature.readPlus C a b c d = -(1 / 4 : ℂ) *
      (C (a, 0) (b, 1) (c, 0) (d, 1) - C (a, 0) (b, 1) (c, 1) (d, 0) -
        C (a, 1) (b, 0) (c, 0) (d, 1) + C (a, 1) (b, 0) (c, 1) (d, 0)) := by
  simp +decide only [OrderZeroCurvature.readPlus, Fin.sum_univ_two, epsilonUpper, epsilonLower, ↓reduceIte]
  ring

private theorem vg_readMinus_eq (C : OrderZeroCurvature.Tensor) (a b c d : SpinIndex) :
    OrderZeroCurvature.readMinus C a b c d = -(1 / 4 : ℂ) *
      (C (0, a) (1, b) (0, c) (1, d) - C (0, a) (1, b) (1, c) (0, d) -
        C (1, a) (0, b) (0, c) (1, d) + C (1, a) (0, b) (1, c) (0, d)) := by
  simp +decide only [OrderZeroCurvature.readMinus, Fin.sum_univ_two, epsilonUpper, epsilonLower, ↓reduceIte]
  ring

private theorem vg_lin4 {ι : Type*} (s : Finset ι) (c : ℂ) (A B C D : ι → ℂ) :
    c * ∑ κ ∈ s, -(1 / 4 : ℂ) * (A κ - B κ - C κ + D κ) =
      -(1 / 4 : ℂ) * (c * ∑ κ ∈ s, A κ - c * ∑ κ ∈ s, B κ - c * ∑ κ ∈ s, C κ + c * ∑ κ ∈ s, D κ) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

private theorem vg_four (x y z t : ℂ) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) (ht : ‖t‖ ≤ M) :
    ‖-(1 / 4 : ℂ) * (x - y - z + t)‖ ≤ M := by
  have h1 := norm_sub_le x y
  have h2 := norm_sub_le (x - y) z
  have h3 := norm_add_le (x - y - z) t
  rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  linarith

private theorem vg_plus_le {r : ℕ} (J : HighestCurvature.Jet r) (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M)
    (a j : ℕ) : ‖residuePlusComp r (HighestCurvature.plusInput J) a j‖ ≤ M := by
  unfold residuePlusComp
  split_ifs with h
  · simp only [HighestCurvature.plusInput, HighestSpinor.plusProjection, HighestSpinor.inputOf,
      Spinor.mixedComponent_inverse, HighestSpinor.record]
    apply vg_average_le
    intro u p
    have e : ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
        HighestCurvature.plusArray J (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ) =
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), -(1 / 4 : ℂ) *
          (J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 0) (u (Sum.inr 1), 1)
              (u (Sum.inr 2), 0) (u (Sum.inr 3), 1) -
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 0) (u (Sum.inr 1), 1)
              (u (Sum.inr 2), 1) (u (Sum.inr 3), 0) -
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 1) (u (Sum.inr 1), 0)
              (u (Sum.inr 2), 0) (u (Sum.inr 3), 1) +
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 1) (u (Sum.inr 1), 0)
              (u (Sum.inr 2), 1) (u (Sum.inr 3), 0)) := by
      simp only [HighestCurvature.plusArray, vg_readPlus_eq, Function.comp_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    rw [e, vg_lin4]
    exact vg_four _ _ _ _ M (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
      (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _) (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
      (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
  · simpa using hM

private theorem vg_minus_le {r : ℕ} (J : HighestCurvature.Jet r) (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M)
    (a j : ℕ) : ‖residueMinusComp r (HighestCurvature.minusInput J) a j‖ ≤ M := by
  unfold residueMinusComp
  split_ifs with h
  · simp only [HighestCurvature.minusInput, HighestSpinor.minusProjection,
      TensorProduct.comm_symm, Spinor.mixedComponent_comm, HighestSpinor.plusProjection,
      HighestSpinor.inputOf, Spinor.mixedComponent_inverse, HighestSpinor.record]
    apply vg_average_le
    intro u p
    have e : ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
        HighestCurvature.minusArray J (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ) =
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), -(1 / 4 : ℂ) *
          (J (fun i => (p (κ i), u (Sum.inl (κ i)))) (0, u (Sum.inr 0)) (1, u (Sum.inr 1))
              (0, u (Sum.inr 2)) (1, u (Sum.inr 3)) -
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (0, u (Sum.inr 0)) (1, u (Sum.inr 1))
              (1, u (Sum.inr 2)) (0, u (Sum.inr 3)) -
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (1, u (Sum.inr 0)) (0, u (Sum.inr 1))
              (0, u (Sum.inr 2)) (1, u (Sum.inr 3)) +
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (1, u (Sum.inr 0)) (0, u (Sum.inr 1))
              (1, u (Sum.inr 2)) (0, u (Sum.inr 3))) := by
      simp only [HighestCurvature.minusArray, vg_readMinus_eq, Function.comp_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    rw [e, vg_lin4]
    exact vg_four _ _ _ _ M (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
      (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _) (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
      (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
  · simpa using hM

private theorem vg_eps_le (a b : SpinIndex) : ‖epsilonLower a b‖ ≤ 1 := by
  fin_cases a <;> fin_cases b <;> simp [epsilonLower]

private def vg_iterL : List Index → D5Poly →ₗ[ℂ] D5Poly
  | [] => LinearMap.id
  | b :: l => d5PD b ∘ₗ vg_iterL l

private theorem vg_iterL_eq (l : List Index) (P : D5Poly) :
    d5IterPD l P = vg_iterL l P := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change pderiv b (d5IterPD l P) = _
    rw [ih]
    rfl

private theorem vg_c1DirectionApply (k : Index → ℂ) (p : D5Poly) :
    wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem vg_c1DirectionX (k : Index → ℂ) (i : Index) : wRayD k (X i) = C (k i) := by
  rw [vg_c1DirectionApply, Finset.sum_eq_single i]
  · simp [C_eq_smul_one]
  · intro j _ hji
    rw [pderiv_X_of_ne (Ne.symm hji), smul_zero]
  · simp

private theorem vg_c1ReturnConstantOnRay (k : Index → ℂ) (L : D5Poly) (hL : wRayD k L = 1)
    (p : D5Poly) : wRayD k (c1ReturnToSlice k L p) = 0 := by
  have coord (i : Index) : wRayD k (c1ReturnToSlice k L (X i)) = 0 := by
    rw [c1ReturnToSlice, aeval_X, map_sub, Derivation.map_smul, vg_c1DirectionX, hL, C_eq_smul_one, sub_self]
  induction p using MvPolynomial.induction_on with
  | C c => rw [c1ReturnToSlice, aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp only [map_mul, Derivation.leibniz, coord, hp, smul_zero, add_zero]

private theorem vg_c1ReturnEvalOnSlice (k : Index → ℂ) (L : D5Poly) (x : Index → ℂ)
    (hx : eval x L = 0) (p : D5Poly) : eval x (c1ReturnToSlice k L p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [c1ReturnToSlice, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, c1ReturnToSlice, aeval_X, map_sub, eval_X]
    simp [MvPolynomial.smul_eval, hx]

private theorem vg_c1FixedPrimitiveSpec (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (n : ℕ) (a : Index) (k : Index → ℂ) (ka : k a = 1)
    (L q : D5Poly) (hL : L ∈ d5Hom 1) (hLk : wRayD k L = 1) (hq : q ∈ d5Hom n) :
    c1FixedPrimitive n a k L q ∈ d5Hom (n + 1) ∧
    wRayD k (c1FixedPrimitive n a k L q) = ((n : ℂ) + 1) • q ∧
    ∀ x : Index → ℂ, eval x L = 0 → eval x (c1FixedPrimitive n a k L q) = 0 := by
  obtain ⟨hdeg, hright⟩ := (twice n a k ka).1 q hq
  let b := wRayD k (wRayI2 a k q)
  have hb : b ∈ d5Hom (n + 1) := by
    dsimp [b]
    rw [vg_c1DirectionApply]
    apply Submodule.sum_mem
    intro i _
    exact (d5Hom (n + 1)).smul_mem _ (by simpa [d5PD] using (lower (n+2) i _ hdeg).1)
  have coords (i : Index) : (X i - k i • L) ∈ d5Hom 1 :=
    (d5Hom 1).sub_mem (isHomogeneous_X ℂ i) ((d5Hom 1).smul_mem _ hL)
  have hproj : c1ReturnToSlice k L b ∈ d5Hom (n+1) := by
    have H : b.IsHomogeneous (n+1) := hb
    change ((aeval (fun i => X i - k i • L)) b).IsHomogeneous (n+1)
    simpa using H.aeval (g := fun i => X i - k i • L) coords
  refine ⟨(d5Hom _).smul_mem _ ((d5Hom _).sub_mem hb hproj), ?_, ?_⟩
  · simp only [c1FixedPrimitive, Derivation.map_smul, map_sub, hright, vg_c1ReturnConstantOnRay k L hLk, sub_zero]
  · intro x hx
    simp [c1FixedPrimitive, MvPolynomial.smul_eval, vg_c1ReturnEvalOnSlice k L x hx]

private theorem vg_appendixCProjectPolynomialCoeff (R₁ R₂ : ℝ≥0) (m : ℕ) (A : ℂ × ℂ → D5Poly)
    (q : ℂ × ℂ) (e : Index →₀ ℕ) :
    (appendixCProjectPolynomial R₁ R₂ m A q).coeff e =
      if e.degree = m then appendixCProductCauchy R₁ R₂ (fun z => (A z).coeff e) q else 0 := by
  classical
  simp [appendixCProjectPolynomial, MvPolynomial.coeff_monomial]

private theorem vg_appendixCProjectPolynomialHomogeneous (R₁ R₂ : ℝ≥0) (m : ℕ)
    (A : ℂ × ℂ → D5Poly) (q : ℂ × ℂ) :
    appendixCProjectPolynomial R₁ R₂ m A q ∈ d5Hom m := by
  classical
  unfold appendixCProjectPolynomial
  apply (d5Hom m).sum_mem
  intro e he
  have memE : e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset ↔ e.degree = m :=
    Set.Finite.mem_toFinset _
  have hedeg : e.degree = m := memE.mp he
  exact isHomogeneous_monomial _ hedeg

private theorem vg_appendixCNormalizedRayValue (lower : C1HomogeneousPartial) (m : ℕ)
    (k : Index → ℂ) (p : d5Hom (m + 1)) :
    (appendixCNormalizedRayLinear lower m k p).1 = ((m : ℂ) + 1)⁻¹ • wRayD k p.1 := by
  simp only [appendixCNormalizedRayLinear, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
    Submodule.coe_sum, vg_c1DirectionApply]
  rfl

private theorem fixed_ray_le_competitor [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] (lower : C1HomogeneousPartial) (m : ℕ) (k : Index → ℂ)
    (a : Index) (ha : k a = 1) (b : d5Hom m) (v : d5Hom (m + 1))
    (hv : wRayD k v.1 = ((m : ℂ) + 1) • b.1) :
    ‖appendixCScalarFischer (m + 1) (appendixCRayMoorePenrose lower m k b)‖ ≤
      ‖appendixCScalarFischer (m + 1) v‖ := by
  let D := appendixCNormalizedRayMatrix lower m k
  let u := appendixCRayMoorePenrose lower m k b
  let F := appendixCScalarFischer (m + 1)
  let G := appendixCScalarFischer m
  have value (x : d5Hom (m + 1)) : D.toEuclideanLin (F x) = G (appendixCNormalizedRayLinear lower m k x) := by
    simp [D, F, G, appendixCNormalizedRayMatrix]
  have same : appendixCNormalizedRayLinear lower m k v = appendixCNormalizedRayLinear lower m k u := by
    apply Subtype.ext
    rw [vg_appendixCNormalizedRayValue,
      vg_appendixCNormalizedRayValue, hv, (C_c_1_ray_moore_penrose lower).1 m k a ha b]
  have ker : D.toEuclideanLin (F v - F u) = 0 := by rw [map_sub, value, value, same, sub_self]
  let y := ((D * Dᴴ)⁻¹).toEuclideanLin (G b)
  have rep : F u = Dᴴ.toEuclideanLin y := by
    simp [F, u, appendixCRayMoorePenrose, D, y, G, Matrix.toLpLin_mul_same]
  have orth : inner ℂ (F u) (F v - F u) = 0 := by
    let z := F v - F u
    have kz : D *ᵥ (WithLp.ofLp z) = 0 := congrArg WithLp.ofLp ker
    change inner ℂ (F u) z = 0
    rw [rep, EuclideanSpace.inner_eq_star_dotProduct]
    change WithLp.ofLp z ⬝ᵥ star (Dᴴ *ᵥ WithLp.ofLp y) = 0
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
      ← Matrix.dotProduct_mulVec, kz, dotProduct_zero]
  have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [show F u + (F v - F u) = F v by abel] at pyth
  change ‖F u‖ ≤ ‖F v‖
  nlinarith [norm_nonneg (F u), norm_nonneg (F v), sq_nonneg ‖F v - F u‖]

private theorem fixed_boundary_cauchy_bound (R : ℝ≥0) (r C : ℝ) (gap : r < R)
    (_hc : 0 ≤ C) (f : ℂ → ℂ) (w : ℂ) (hw : ‖w‖ ≤ r)
    (hf : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    ‖appendixCBoundaryCauchy R f w‖ ≤ R * ((R - r)⁻¹ * C) := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const R.coe_nonneg
  intro z hz
  have nz : ‖z‖ = R := by simpa using hz
  have d : (R : ℝ) - r ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  have h := inv_anti₀ (sub_pos.mpr gap) d
  rw [norm_smul, norm_inv]
  exact mul_le_mul h (hf z hz) (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr gap).le)

private theorem fixed_product_cauchy_bound (R : ℝ≥0) (r C : ℝ) (gap : r < R)
    (hc : 0 ≤ C) (f : ℂ × ℂ → ℂ) (q : ℂ × ℂ) (hq : ‖q.1‖ ≤ r ∧ ‖q.2‖ ≤ r)
    (hf : ∀ z ∈ sphere (0 : ℂ) R ×ˢ sphere 0 R, ‖f z‖ ≤ C) :
    ‖appendixCProductCauchy R R f q‖ ≤ ((R : ℝ) / (R - r)) ^ 2 * C := by
  have nonneg : 0 ≤ (R : ℝ) * (((R : ℝ) - r)⁻¹ * C) := by positivity
  have h := fixed_boundary_cauchy_bound R r _ gap nonneg _ q.1 hq.1 (fun z hz =>
    fixed_boundary_cauchy_bound R r C gap hc (fun w => f (z, w)) q.2 hq.2 (fun w hw => hf (z, w) ⟨hz, hw⟩))
  apply h.trans_eq
  rw [div_eq_mul_inv]
  ring

private theorem unit_moment (n j : ℕ) :
    circleIntegral (fun z : ℂ => z ^ ((n : ℤ) - j - 1)) 0 1 =
      if n = j then (2 * (Real.pi : ℂ) * Complex.I) else 0 := by
  by_cases eq : n = j
  · subst j
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)
  · rw [ite_eq_right fun z => (eq z).elim]
    simpa using circleIntegral.integral_sub_zpow_of_ne (n := (n : ℤ) - j - 1) (by omega) (0 : ℂ) 0 1

private theorem frequency_bound {ι : Type} (s : Finset ι) (n : ι → ℕ) (c : ι → ℂ) (j : ℕ) (C : ℝ)
    (h : ∀ t : ℂ, ‖t‖ = 1 → ‖∑ i ∈ s, c i * t ^ (n i)‖ ≤ C) :
    ‖∑ i ∈ s.filter (fun i => n i = j), c i‖ ≤ C := by
  classical
  let f := fun t : ℂ => ∑ i ∈ s, c i * t ^ ((n i : ℤ) - j - 1)
  have weight (t : ℂ) (ht : ‖t‖ = 1) :
      f t = t ^ (-(j : ℤ) - 1) * ∑ i ∈ s, c i * t ^ (n i) := by
    have nz : t ≠ 0 := by intro e; simp [e] at ht
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (n i : ℤ) - j - 1 = (-(j : ℤ) - 1) + (n i : ℤ) by ring, zpow_add₀ nz, zpow_natCast]
    ring
  let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have ha : a ≠ 0 := by simp [a, Real.pi_ne_zero, Complex.I_ne_zero]
  have calcInt : circleIntegral f 0 1 = a * ∑ i ∈ s.filter (fun i => n i = j), c i := by
    unfold f
    rw [circleIntegral.integral_fun_sum]
    · simp_rw [circleIntegral.integral_const_mul, unit_moment]
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : n i = j <;> simp [e, a, mul_comm]
    · intro i _
      apply ContinuousOn.circleIntegrable (by norm_num)
      apply continuousOn_const.mul
      exact continuousOn_id.zpow₀ _ (fun t ht => Or.inl (by
        have ht' : ‖t‖ = 1 := by simpa using ht
        intro eq; change t = 0 at eq; rw [eq, norm_zero] at ht'; exact zero_ne_one ht'))
  have bound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (f := f)
    (c := (0 : ℂ)) (R := (1 : ℝ)) (C := C) (by norm_num) (fun t ht => by
      have ht' : ‖t‖ = 1 := by simpa using ht
      rw [weight t ht', norm_mul, norm_zpow, ht', one_zpow, one_mul]
      exact h t ht')
  change ‖a⁻¹ * circleIntegral f 0 1‖ ≤ 1 * C at bound
  simpa [calcInt, ← mul_assoc, ha] using bound

private theorem twist_weight (e : Index →₀ ℕ) (x : Index → ℂ) (j : Index) (t : ℂ) :
    (∏ i, Function.update x j (x j * t) i ^ e i) = (∏ i, x i ^ e i) * t ^ e j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, mul_pow]
  have rest : (∏ i ∈ Finset.univ.erase j, Function.update x j (x j * t) i ^ e i) =
      ∏ i ∈ Finset.univ.erase j, x i ^ e i := Finset.prod_congr rfl (fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])
  rw [rest, ← Finset.mul_prod_erase _ (fun i => x i ^ e i) (Finset.mem_univ j)]
  ring

private theorem fixed_spatial_coeff_bound (p : D5Poly) (e : Index →₀ ℕ) (C : ℝ)
    (bound : ∀ x : Index → ℂ, (∀ i, ‖x i‖ = 1) → ‖eval x p‖ ≤ C) :
    ‖p.coeff e‖ ≤ C := by
  classical
  let S := fun (J : Finset Index) => p.support.filter (fun d => ∀ i ∈ J, d i = e i)
  let V := fun (x : Index → ℂ) (d : Index →₀ ℕ) => p.coeff d * ∏ i, x i ^ d i
  have read (J : Finset Index) (x : Index → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
      ‖∑ d ∈ S J, V x d‖ ≤ C := by
    induction J using Finset.induction_on generalizing x with
    | empty =>
      have h := bound x hx
      conv at h => lhs; arg 1; rw [p.as_sum, map_sum]
      simpa [S, V, eval_monomial, Finsupp.prod_fintype] using h
    | insert i J fresh ih =>
      have cut : S (insert i J) = (S J).filter (fun d => d i = e i) := by
        ext d
        simp only [S, Finset.mem_filter, Finset.forall_mem_insert]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
      rw [cut]
      apply frequency_bound _ (fun d => d i) (V x) (e i) C
      intro t ht
      let y := Function.update x i (x i * t)
      have hy (k : Index) : ‖y k‖ = 1 := by
        by_cases eq : k = i
        · subst k; simp [y, hx, ht]
        · simp [y, Function.update_of_ne eq, hx]
      have w (d : Index →₀ ℕ) : V y d = V x d * t ^ (d i) := by
        dsimp [V, y]; rw [twist_weight]; ring
      simpa only [w] using ih y hy
  have h := read Finset.univ (fun _ => 1) (fun _ => norm_one)
  have filt : S Finset.univ = p.support.filter (fun d => d = e) := by
    ext d
    simp [S, DFunLike.ext_iff]
  by_cases he : p.coeff e = 0 <;> simpa [filt, V, Finset.sum_filter, he] using h

private theorem fixed_transversal_primitive_bound [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_trial_ray_derivative] (lower : C1HomogeneousPartial) (m : ℕ)
    (a : Index) (k x : Index → ℂ) (ha : k a = 1) (b : d5Hom m)
    (δ K C : ℝ) (hδ : 0 ≤ δ) (_hK : 0 ≤ K) (hk : ∀ i, ‖k i‖ ≤ K) (hx : ∀ i, ‖x i‖ ≤ δ)
    (hb : ∀ y : Index → ℂ, (∀ i, ‖y i‖ ≤ δ * (1 + K)) → ‖eval y b.1‖ ≤ C) :
    ‖eval x (c1FixedPrimitive m a k (X a) b.1)‖ ≤ ((m : ℝ) + 1) * C * ‖x a‖ := by
  let u := c1FixedPrimitive m a k (X a) b.1
  have one : wRayD k (X a) = 1 := by rw [vg_c1DirectionX, ha, map_one]
  obtain ⟨_, der, zero⟩ := vg_c1FixedPrimitiveSpec C_5_double_primitive lower
    m a k ha (X a) b.1 (isHomogeneous_X ℂ a) one b.2
  let f := fun t : ℂ => eval (wHitPoint x k t) u
  let v := fun t : ℂ => eval (wHitPoint x k t) (wRayD k u)
  have hf (t : ℂ) : HasDerivAt f (v t) t := C_5_trial_ray_derivative u k x t
  have bound (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) δ) : ‖v t‖ ≤ ((m : ℝ) + 1) * C := by
    have ht' : ‖t‖ ≤ δ := by simpa using ht
    have stay (i : Index) : ‖wHitPoint x k t i‖ ≤ δ * (1 + K) := by
      calc
        ‖x i + t * k i‖ ≤ ‖x i‖ + ‖t‖ * ‖k i‖ := by simpa [norm_mul] using norm_add_le (x i) (t * k i)
        _ ≤ δ + δ * K := add_le_add (hx i) (mul_le_mul ht' (hk i) (norm_nonneg _) hδ)
        _ = _ := by ring
    change ‖eval (wHitPoint x k t) (wRayD k (c1FixedPrimitive m a k (X a) b.1))‖ ≤ _
    rw [der, MvPolynomial.smul_eval, norm_mul]
    have n : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
    rw [n]
    exact mul_le_mul_of_nonneg_left (hb _ stay) (by positivity)
  have start : -x a ∈ closedBall (0 : ℂ) δ := by simpa using hx a
  have stop : (0 : ℂ) ∈ closedBall (0 : ℂ) δ := by simpa using hδ
  have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ closedBall (0 : ℂ) δ) => (hf t).hasDerivWithinAt) bound (convex_closedBall (0 : ℂ) δ) start stop
  have init : f (-x a) = 0 := zero _ (by simp [wHitPoint, ha])
  have eqx : wHitPoint x k 0 = x := by funext i; simp [wHitPoint]
  have atzero : f 0 = eval x u := congrArg (fun z => eval z u) eqx
  simpa only [atzero, init, sub_zero, zero_sub, neg_neg] using mv

private theorem spatial_card_bound (m : ℕ) : Fintype.card (AppendixCSpatialMonomial m) ≤ 16 ^ m := by
  let enc (e : AppendixCSpatialMonomial m) (i : Index) : Fin (m + 1) :=
    ⟨e.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans_eq e.2)⟩
  have inj : Function.Injective enc := by
    intro e f h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  have h := Fintype.card_le_of_injective enc inj
  have poly : Fintype.card (AppendixCSpatialMonomial m) ≤ (m + 1) ^ 4 := by
    simpa [Index, SpinIndex, Fintype.card_pi] using h
  calc
    _ ≤ (m + 1) ^ 4 := poly
    _ ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left m.lt_two_pow_self 4
    _ = 16 ^ m := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl

private theorem spatial_multinomial_bound (e : Index →₀ ℕ) :
    e.multinomial ≤ 4 ^ e.degree := by
  classical
  let s := Finset.piAntidiag (Finset.univ : Finset Index) e.degree
  have mem : (e : Index → ℕ) ∈ s := by simp [s, Finset.mem_piAntidiag, Finsupp.degree_eq_sum]
  have sum : (∑ k ∈ s, Nat.multinomial Finset.univ k) = 4 ^ e.degree := by
    simpa [s, Index, SpinIndex] using
      (Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset Index) (fun _ => (1 : ℕ)) e.degree).symm
  rw [← sum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem

private theorem spatial_weight_bounds (e : Index →₀ ℕ) :
    ‖appendixCFischerWeight e‖ ≤ 1 ∧ ‖(appendixCFischerWeight e)⁻¹‖ ≤ 2 ^ e.degree := by
  have pos : 0 < e.multinomial := by rw [Finsupp.multinomial_eq]; exact Nat.multinomial_pos _ _
  have unit : (1 : ℝ) ≤ e.multinomial := by exact_mod_cast pos
  have bound : (e.multinomial : ℝ) ≤ (4 : ℝ) ^ e.degree := by exact_mod_cast spatial_multinomial_bound e
  simp only [appendixCFischerWeight, inv_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt unit), ?_⟩
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have ex : ((2 : ℝ) ^ e.degree) ^ 2 = 4 ^ e.degree := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simpa only [ex] using bound

private theorem fixed_fischer_from_coeff (m : ℕ) (p : d5Hom m) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ e : AppendixCSpatialMonomial m, ‖p.1.coeff e.1‖ ≤ C) :
    ‖appendixCScalarFischer m p‖ ≤ 16 ^ m * C := by
  have each (e : AppendixCSpatialMonomial m) : ‖appendixCScalarFischer m p e‖ ≤ C := by
    rw [appendixCScalarFischerValue, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spatial_weight_bounds _).1).trans (h e)
  have card : (Fintype.card (AppendixCSpatialMonomial m) : ℝ) ≤ (16 : ℝ) ^ m := by
    exact_mod_cast spatial_card_bound m
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _e : AppendixCSpatialMonomial m, C ^ 2 := Finset.sum_le_sum (fun e _ =>
      pow_le_pow_left₀ (norm_nonneg _) (each e) 2)
    _ = (Fintype.card (AppendixCSpatialMonomial m) : ℝ) * C ^ 2 := by simp
    _ ≤ (16 : ℝ) ^ m * C ^ 2 := mul_le_mul_of_nonneg_right card (sq_nonneg C)
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg C)
      have one : 1 ≤ (16 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith

private theorem fixed_coeff_from_fischer (m : ℕ) (p : d5Hom m) (e : AppendixCSpatialMonomial m) :
    ‖p.1.coeff e.1‖ ≤ 2 ^ m * ‖appendixCScalarFischer m p‖ := by
  have eq : p.1.coeff e.1 = (appendixCFischerWeight e.1)⁻¹ * (appendixCScalarFischer m p e) := by
    rw [appendixCScalarFischerValue, ← mul_assoc, inv_mul_cancel₀ (appendixCScalarWeightNonzero _), one_mul]
  rw [eq, norm_mul]
  exact mul_le_mul (show ‖(appendixCFischerWeight e.1)⁻¹‖ ≤ (2 : ℝ) ^ m by
    simpa only [e.2] using (spatial_weight_bounds e.1).2) (PiLp.norm_apply_le _ _) (norm_nonneg _) (by positivity)

private theorem fixed_eval_from_coeff (m : ℕ) (p : d5Hom m) (x : Index → ℂ)
    (T C : ℝ) (ht : 0 ≤ T) (hc : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ T)
    (bound : ∀ e : AppendixCSpatialMonomial m, ‖p.1.coeff e.1‖ ≤ C) :
    ‖eval x p.1‖ ≤ (16 * T) ^ m * C := by
  classical
  have deg (d : Index →₀ ℕ) (hd : d ∈ p.1.support) : d.degree = m := by
    by_contra h
    exact (mem_support_iff.mp hd) ((show p.1.IsHomogeneous m from p.2).coeff_eq_zero h)
  let inc (e : p.1.support) : AppendixCSpatialMonomial m := ⟨e.1, deg e.1 e.2⟩
  have card : p.1.support.card ≤ 16 ^ m :=
    (show p.1.support.card ≤ Fintype.card (AppendixCSpatialMonomial m) by
      simpa only [Fintype.card_coe] using (Fintype.card_le_of_injective inc
        (fun _ _ h => Subtype.ext (congrArg (fun d : AppendixCSpatialMonomial m => d.1) h)))).trans
      (spatial_card_bound m)
  have term (d : Index →₀ ℕ) (hd : d ∈ p.1.support) :
      ‖eval x (monomial d (p.1.coeff d))‖ ≤ C * T ^ m := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_mul, norm_prod]
    apply mul_le_mul (bound ⟨d, deg d hd⟩) _ (by positivity) hc
    calc
      _ ≤ ∏ i, T ^ d i := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
      _ = T ^ m := by rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, deg d hd]
  have expand := congrArg (eval x) p.1.as_sum
  rw [expand, map_sum]
  calc
    _ ≤ ∑ d ∈ p.1.support, ‖eval x (monomial d (p.1.coeff d))‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ p.1.support, C * T ^ m := Finset.sum_le_sum term
    _ = (p.1.support.card : ℝ) * (C * T ^ m) := by simp
    _ ≤ (16 : ℝ) ^ m * (C * T ^ m) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem fixed_corrected_primitive_value [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_trial_ray_derivative] (lower : C1HomogeneousPartial) (R : ℝ≥0)
    (m : ℕ) (a : Index) (k : ℂ × ℂ → Index → ℂ) (A b : ℂ × ℂ → D5Poly)
    (q : ℂ × ℂ) (ka : k q a = 1) (hb : b q ∈ d5Hom m) (x : Index → ℂ) :
    eval x (appendixCCorrectedPrimitive R R m a k (fun _ => X a) A b q) =
      eval (wHitPoint x (k q) (-x a)) (appendixCProjectPolynomial R R (m + 1) A q) +
      eval x (c1FixedPrimitive m a (k q) (X a) (b q)) := by
  let P := appendixCProjectPolynomial R R (m + 1) A q
  let N : ℂ := (m : ℂ) + 1
  let D := wRayD (k q)
  let I := c1FixedPrimitive m a (k q) (X a)
  let E := b q - N⁻¹ • D P
  have hn : N ≠ 0 := by change (m : ℂ) + 1 ≠ 0; exact_mod_cast Nat.succ_ne_zero m
  have hp : P ∈ d5Hom (m + 1) := vg_appendixCProjectPolynomialHomogeneous _ _ _ _ _
  have he : E ∈ d5Hom m := by
    apply Submodule.sub_mem _ hb
    apply Submodule.smul_mem
    change wRayD (k q) P ∈ _
    rw [vg_c1DirectionApply]
    apply (d5Hom _).sum_mem
    intro j _
    exact (d5Hom _).smul_mem _ (by simpa [d5PD] using (lower (m + 1) j P hp).1)
  have one : D (X a) = 1 := by
    change wRayD (k q) (X a) = 1; rw [vg_c1DirectionX, ka, map_one]
  have spec (v : D5Poly) (hv : v ∈ d5Hom m) :=
    vg_c1FixedPrimitiveSpec C_5_double_primitive lower m a (k q) ka
      (X a) v (isHomogeneous_X ℂ a) one hv
  let U := P + I E - I (b q)
  have vanish : D U = 0 := by
    change D (P + I E - I (b q)) = 0
    rw [map_sub, map_add, show D (I E) = N • E from (spec E he).2.1,
      show D (I (b q)) = N • b q from (spec _ hb).2.1]
    simp only [E, smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul]
    abel
  let f := fun t : ℂ => eval (wHitPoint x (k q) t) U
  have df (t : ℂ) : HasDerivAt f 0 t := by
    have ray := C_5_trial_ray_derivative U (k q) x t
    change HasDerivAt f (eval _ (D U)) t at ray
    simpa only [vanish, map_zero] using ray
  have eq := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt) (fun t => (df t).deriv) 0 (-x a)
  let y := wHitPoint x (k q) (-x a)
  have z : eval y (X a) = 0 := by simp [y, wHitPoint, ka]
  have origin : wHitPoint x (k q) 0 = x := by funext i; simp [wHitPoint]
  change eval (wHitPoint x (k q) 0) U = eval y U at eq
  rw [origin] at eq
  change eval x (P + I E) = eval y P + eval x (I (b q))
  change eval x (P + I E - I (b q)) = eval y (P + I E - I (b q)) at eq
  rw [map_sub, map_sub, map_add (eval y), show eval y (I E) = 0 from (spec E he).2.2 y z,
    show eval y (I (b q)) = 0 from (spec _ hb).2.2 y z, add_zero, sub_zero] at eq
  exact sub_eq_iff_eq_add.mp eq

private theorem fixed_mp_coefficient_bound [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_trial_ray_derivative] [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] (lower : C1HomogeneousPartial) (m : ℕ)
    (a : Index) (k : Index → ℂ) (ha : k a = 1) (b : d5Hom m)
    (K C : ℝ) (hk0 : 0 ≤ K) (hc : 0 ≤ C) (hk : ∀ i, ‖k i‖ ≤ K)
    (hb : ∀ y : Index → ℂ, (∀ i, ‖y i‖ ≤ 1 + K) → ‖eval y b.1‖ ≤ C)
    (e : AppendixCSpatialMonomial (m + 1)) :
    ‖(appendixCRayMoorePenrose lower m k b).1.coeff e.1‖ ≤ 32 ^ (m + 1) * (((m : ℝ) + 1) * C) := by
  have one : wRayD k (X a) = 1 := by rw [vg_c1DirectionX, ha, map_one]
  obtain ⟨deg, der, _⟩ := vg_c1FixedPrimitiveSpec C_5_double_primitive lower
    m a k ha (X a) b.1 (isHomogeneous_X ℂ a) one b.2
  let u : d5Hom (m + 1) := ⟨_, deg⟩
  have coef (d : AppendixCSpatialMonomial (m + 1)) : ‖u.1.coeff d.1‖ ≤ ((m : ℝ) + 1) * C := by
    apply fixed_spatial_coeff_bound
    intro x unit
    have h := fixed_transversal_primitive_bound lower m a k x ha b 1 K C zero_le_one hk0 hk
      (fun i => (unit i).le) (fun y hy => hb y (by simpa only [one_mul] using hy))
    simpa only [unit a, mul_one] using h
  have min := fixed_ray_le_competitor lower m k a ha b u der
  calc
    _ ≤ 2 ^ (m + 1) * ‖appendixCScalarFischer (m + 1) (appendixCRayMoorePenrose lower m k b)‖ :=
      fixed_coeff_from_fischer _ _ _
    _ ≤ 2 ^ (m + 1) * (16 ^ (m + 1) * (((m : ℝ) + 1) * C)) := mul_le_mul_of_nonneg_left
      (min.trans (fixed_fischer_from_coeff _ u _ (by positivity) coef)) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

private theorem fixed_chart_primitive_estimate [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_trial_ray_derivative] [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] (lower : C1HomogeneousPartial) (m : ℕ)
    (R : ℝ≥0) (r T K C : ℝ) (gap : r < R) (hT : 1 ≤ T) (hK : 0 ≤ K) (hc : 0 ≤ C)
    (a : Index) (k : ℂ × ℂ → Index → ℂ) (b : ℂ × ℂ → d5Hom m) (q : ℂ × ℂ)
    (hq : ‖q.1‖ ≤ r ∧ ‖q.2‖ ≤ r) (x : Index → ℂ) (hx : ∀ i, ‖x i‖ ≤ T)
    (ka : ∀ z, k z a = 1) (hk : ∀ z, ‖z.1‖ ≤ R → ‖z.2‖ ≤ R → ∀ i, ‖k z i‖ ≤ K)
    (hb : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ R → ∀ y : Index → ℂ,
      (∀ i, ‖y i‖ ≤ T * (1 + K)) → ‖eval y (b z).1‖ ≤ C) :
    let A := fun z => (appendixCRayMoorePenrose lower m (k z) (b z)).1
    let Q := T * (1 + K)
    let E := 512 * Q
    let D := ((R : ℝ) / (R - r)) ^ 2
    ‖eval x (appendixCCorrectedPrimitive R R m a k (fun _ => X a) A (fun z => (b z).1) q)‖ ≤
      (D * E + T) * (2 * E) ^ m * C := by
  intro A Q E D
  let N := (m : ℝ) + 1
  have hq1 := hq.1.trans gap.le
  have hq2 := hq.2.trans gap.le
  have one : 1 + K ≤ Q := le_mul_of_one_le_left (by linarith) hT
  have qt : 1 ≤ Q := (by linarith : 1 ≤ 1 + K).trans one
  have tc : 0 ≤ T := zero_le_one.trans hT
  have ec : 1 ≤ E := by dsimp [E]; linarith
  have en : 0 ≤ E := zero_le_one.trans ec
  have dc : 0 ≤ D := sq_nonneg _
  let u : d5Hom (m + 1) := ⟨_, vg_appendixCProjectPolynomialHomogeneous R R (m + 1) A q⟩
  have proj (e : AppendixCSpatialMonomial (m + 1)) : ‖u.1.coeff e.1‖ ≤ D * (32 ^ (m + 1) * (N * C)) := by
    change ‖(appendixCProjectPolynomial R R (m + 1) A q).coeff e.1‖ ≤ _
    rw [vg_appendixCProjectPolynomialCoeff, ite_eq_left e.2]
    apply fixed_product_cauchy_bound R r _ gap (by dsimp [N]; positivity) _ q hq
    intro z hz
    have z1 : ‖z.1‖ = R := by simpa using hz.1
    have z2 : ‖z.2‖ = R := by simpa using hz.2
    exact fixed_mp_coefficient_bound lower m a (k z) (ka z) (b z) K C hK hc (hk z z1.le z2.le)
      (fun y hy => hb z z1.le z2.le y (fun i => (hy i).trans one)) e
  let y := wHitPoint x (k q) (-x a)
  have hy (i : Index) : ‖y i‖ ≤ Q := by
    calc
      _ ≤ ‖x i‖ + ‖x a‖ * ‖k q i‖ := by simpa [y, wHitPoint, norm_mul] using norm_add_le (x i) (-x a * k q i)
      _ ≤ T + T * K := add_le_add (hx i) (mul_le_mul (hx a) (hk q hq1 hq2 i) (norm_nonneg _) (by linarith))
      _ = Q := by dsimp [Q]; ring
  have hp := fixed_eval_from_coeff (m + 1) u y Q _ (zero_le_one.trans qt) (by dsimp [N]; positivity) hy proj
  have hr := fixed_transversal_primitive_bound lower m a (k q) x (ka q) (b q) T K C (by linarith) hK
    (hk q hq1 hq2) hx (hb q hq1 hq2)
  have nle : N ≤ (2 : ℝ) ^ m := by dsimp [N]; exact_mod_cast m.lt_two_pow_self
  have pow1 : 1 ≤ E ^ m := one_le_pow₀ ec
  have powers : (16 * Q) ^ (m + 1) * (D * (32 ^ (m + 1) * (N * C))) = D * E * E ^ m * (N * C) := by
    have e : (16 * Q) * 32 = E := by dsimp [E]; ring
    calc
      _ = ((16 * Q) ^ (m + 1) * 32 ^ (m + 1)) * (D * (N * C)) := by ring
      _ = _ := by rw [← mul_pow, e, pow_succ]; ring
  rw [fixed_corrected_primitive_value lower R m a k A (fun z => (b z).1) q (ka q) (b q).2 x]
  calc
    _ ≤ ‖eval y u.1‖ + ‖eval x (c1FixedPrimitive m a (k q) (X a) (b q).1)‖ := norm_add_le _ _
    _ ≤ D * E * E ^ m * (N * C) + N * C * T := add_le_add (hp.trans_eq powers)
      (hr.trans (mul_le_mul_of_nonneg_left (hx a) (by positivity)))
    _ ≤ D * E * E ^ m * (N * C) + N * C * (T * E ^ m) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) pow1) (by dsimp [N]; positivity)
    _ = (D * E + T) * E ^ m * N * C := by ring
    _ ≤ (D * E + T) * E ^ m * 2 ^ m * C := by
      apply mul_le_mul_of_nonneg_right _ hc
      apply mul_le_mul_of_nonneg_left nle
      positivity
    _ = _ := by rw [mul_pow (2 : ℝ) E]; ring

private theorem fixed_class_ray_input_bound (P : GenerationPresentation) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (z : ℂ × ℂ) (T K : ℝ) (ht : 0 ≤ T) (hk : 0 ≤ K)
    (ray : ∀ i, ‖appendixCUnitChartRay P s z i‖ ≤ K) (x : Index → ℂ) (hx : ∀ i, ‖x i‖ ≤ T) :
    let h := appendixCFischerClassSection m c
    ‖eval x (appendixCClassRayInput P m c s z).1‖ ≤
      (16 * K ^ 2) * (32 * T) ^ m * ‖appendixCFischerCoordinates m h‖ := by
  intro h
  let F := appendixCFischerCoordinates m h
  let k := appendixCUnitChartRay P s z
  have evalEntry (i j : Index) : ‖eval x (h.1 i j)‖ ≤ (32 * T) ^ m * ‖F‖ := by
    have hom : h.1 i j ∈ d5Hom m := Submodule.mem_comap.mp
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h.2.1.1 i) j)
    have cc (e : AppendixCSpatialMonomial m) : ‖(h.1 i j).coeff e.1‖ ≤ 2 ^ m * ‖F‖ := by
      let d : AppendixCFischerIndex m := ((i, j), e)
      have eq : (h.1 i j).coeff e.1 = (appendixCFischerWeight e.1)⁻¹ * F d := by
        dsimp [F, d]; rw [appendixCFischerCoordinateValue, ← mul_assoc, inv_mul_cancel₀ (appendixCScalarWeightNonzero e.1), one_mul]
      rw [eq, norm_mul]
      exact mul_le_mul (show ‖(appendixCFischerWeight e.1)⁻¹‖ ≤ (2 : ℝ) ^ m by
        simpa only [e.2] using (spatial_weight_bounds e.1).2) (PiLp.norm_apply_le _ _) (norm_nonneg _) (by positivity)
    have h1 := fixed_eval_from_coeff m ⟨_, hom⟩ x T _ ht (by positivity) hx cc
    apply h1.trans_eq
    rw [← mul_assoc, ← mul_pow]
    congr 2; ring
  have term (i j : Index) : ‖(k i * k j) * eval x (h.1 i j)‖ ≤ K ^ 2 * ((32 * T) ^ m * ‖F‖) := by
    rw [norm_mul, norm_mul, pow_two]
    exact mul_le_mul (mul_le_mul (ray i) (ray j) (norm_nonneg _) hk) (evalEntry i j) (norm_nonneg _) (mul_nonneg hk hk)
  have contracted : ‖eval x (wTensorValue h.1 k)‖ ≤ (16 * K ^ 2) * (32 * T) ^ m * ‖F‖ := by
    simp only [wTensorValue, map_sum, MvPolynomial.smul_eval]
    calc
      _ ≤ ∑ i : Index, ∑ j : Index, ‖(k i * k j) * eval x (h.1 i j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _i : Index, ∑ _j : Index, K ^ 2 * ((32 * T) ^ m * ‖F‖) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => term i j))
      _ = _ := by simp [Index, SpinIndex]; ring
  have sign : ‖generationHilbertFrameSign s.swap‖ = 1 := by
    unfold generationHilbertFrameSign; split <;> simp
  have n : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
  have fac : ‖generationHilbertFrameSign s.swap / (2 * ((m : ℂ) + 1))‖ ≤ 1 := by
    rw [norm_div, norm_mul, sign, n, Complex.norm_two, one_div]
    apply inv_le_one_of_one_le₀; linarith [Nat.cast_nonneg (α := ℝ) m]
  change ‖eval x ((generationHilbertFrameSign s.swap / (2 * ((m : ℂ) + 1))) • wTensorValue h.1 k)‖ ≤ _
  rw [MvPolynomial.smul_eval, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) fac).trans contracted

private theorem fixed_chart_ray_bound (P : GenerationPresentation) (s : P1P1Chart) (z : ℂ × ℂ) (R : ℝ)
    (big : 1 ≤ R) (z1 : ‖z.1‖ ≤ R) (z2 : ‖z.2‖ ≤ R) (i : Index) :
    ‖appendixCUnitChartRay P s z i‖ ≤ R ^ 2 := by
  have spin (a : Bool) (t : ℂ) (j : SpinIndex) (ht : ‖t‖ ≤ R) : ‖p1Spinor a (-t) j‖ ≤ R := by
    unfold p1Spinor
    split
    · simpa only [norm_one] using big
    · simpa only [norm_neg] using ht
  change ‖_ * _‖ ≤ R ^ 2
  rw [norm_mul, pow_two]
  exact mul_le_mul (spin _ _ _ z1) (spin _ _ _ z2) (norm_nonneg _) (zero_le_one.trans big)

private theorem fixed_parent_cut_bound (P : GenerationPresentation) (i : K5Chart) {z : P9Pt}
    {δ r : ℝ} (positive : 0 ≤ δ) (large : 1 ≤ r) (hz : z ∈ k5Tube δ r) (d : Index) :
    ‖hitBase (P.physicalChart i) (generationFlatToPhysical z) d‖ ≤ 1 + δ * (1 + r) := by
  have dom : δ ≤ 1 + δ * (1 + r) := by nlinarith
  have last : ‖z 0 + z 4 * z 3‖ ≤ 1 + δ * (1 + r) := by
    calc
      _ ≤ ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by simpa [norm_mul] using norm_add_le (z 0) (z 4 * z 3)
      _ ≤ δ + r * δ := add_le_add hz.1.le (mul_le_mul hz.2.2.2.2.le hz.2.2.1.le (norm_nonneg _) (by linarith))
      _ ≤ _ := by linarith
  unfold hitBase
  split
  · simp only [norm_zero]; linarith
  · split
    · change ‖-(z 3)‖ ≤ _; rw [norm_neg]; exact hz.2.2.1.le.trans dom
    · split
      · exact hz.2.1.le.trans dom
      · exact last

private theorem fixed_parent_multiplier_bound (i j : K5Chart) {w : P9Pt} {δ r : ℝ}
    (large : 1 ≤ r) (hw : w ∈ k5Tube δ r) :
    ‖k5Multiplier i j (k5Transition j i w)‖ ≤ r ^ 2 := by
  by_cases p : i.1 = j.1 <;> by_cases k : i.2 = j.2
  · simpa only [k5Multiplier, ite_eq_left p, ite_eq_left k, one_mul, norm_one] using (one_le_pow₀ large (n := 2))
  · simpa [k5Multiplier, k5Transition, k5FlipPi, k5FlipKappa, p, k, Ne.symm k] using
      hw.2.2.2.1.le.trans (show r ≤ r ^ 2 by nlinarith)
  · simpa [k5Multiplier, k5Transition, k5FlipPi, k5FlipKappa, p, Ne.symm p, k] using
      hw.2.2.2.2.le.trans (show r ≤ r ^ 2 by nlinarith)
  · simpa [k5Multiplier, k5Transition, k5FlipPi, k5FlipKappa, p, Ne.symm p, k, Ne.symm k,
      norm_mul, pow_two] using mul_le_mul hw.2.2.2.2.le hw.2.2.2.1.le (norm_nonneg _) (by linarith : 0 ≤ r)

private theorem fixed_tensor_minimum_le (m : ℕ) (h : d5SymTF m) :
    ‖appendixCFischerCoordinates m (appendixCFischerClassSection m (Submodule.Quotient.mk h))‖ ≤
      ‖appendixCFischerCoordinates m h‖ := by
  let S := appendixCKillingOnFischer m
  let x := appendixCFischerCoordinates m h
  have sel (c : D5C m) : appendixCFischerCoordinates m (appendixCFischerClassSection m c) =
      appendixCFischerSelection m c := by
    unfold appendixCFischerClassSection
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofInjective_symm_apply]
    rfl
  rw [sel, appendixCFischerSelectionAt, appendixCLeastNormRepresentativeAt]
  change ‖x - S.starProjection x‖ ≤ ‖x‖
  have eq : Sᗮ.starProjection x = x - S.starProjection x := by rw [S.starProjection_orthogonal]; rfl
  rw [← eq]
  exact (Sᗮ.starProjection.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) Sᗮ.starProjection_norm_le)

private theorem fixed_class_lift_parent_estimate [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_trial_ray_derivative] [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (R : ℝ≥0) (r δ : ℝ) (wide : 1 < r) (gap : r < R) (pos : 0 < δ) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ m (h : d5SymTF m) i j w,
      w ∈ k5Tube δ r → k5Transition j i w ∈ k5Tube δ r →
      ‖(appendixCFischerMoorePenrosePresentation P lower R).liftCorrection m
          (Submodule.Quotient.mk h) i j w‖ ≤ M * B ^ m * ‖appendixCFischerCoordinates m h‖ := by
  let K := (R : ℝ) ^ 2
  let T := 1 + δ * (1 + r)
  let Q := T * (1 + K)
  let E := 512 * Q
  let D := ((R : ℝ) / (R - r)) ^ 2
  let U := (D * E + T) * (16 * K ^ 2)
  let V := (2 * E) * (32 * Q)
  have rpos : 0 < r := zero_lt_one.trans wide
  have KT : 0 ≤ K := sq_nonneg _
  have T1 : 1 ≤ T := by dsimp [T]; nlinarith
  have TT : 0 ≤ T := zero_le_one.trans T1
  have QQ : 0 ≤ Q := mul_nonneg TT (by linarith)
  have EE : 0 ≤ E := mul_nonneg (by norm_num) QQ
  have DD : 0 ≤ D := sq_nonneg _
  have U0 : 0 ≤ U := by dsimp only [U]; positivity
  have V0 : 0 ≤ V := by dsimp only [V]; positivity
  refine ⟨(r ^ 2 + 1) * U, V, by positivity, V0, ?_⟩
  intro m h i j w hw hz
  let c : D5C m := Submodule.Quotient.mk h
  let S := appendixCFischerClassSection m c
  let F := ‖appendixCFischerCoordinates m S‖
  let bnd := (16 * K ^ 2) * (32 * Q) ^ m * F
  have F0 : 0 ≤ F := norm_nonneg _
  have b0 : 0 ≤ bnd := by dsimp only [bnd]; positivity
  have cap (s : P1P1Chart) (q : ℂ × ℂ) (hq : ‖q.1‖ ≤ r ∧ ‖q.2‖ ≤ r)
      (x : Index → ℂ) (hx : ∀ d, ‖x d‖ ≤ T) :
      ‖eval x (appendixCComputedClassPrimitives P lower R m c s q)‖ ≤ U * V ^ m * F := by
    let k := appendixCUnitChartRay P s
    let b := appendixCClassRayInput P m c s
    have rk (z : ℂ × ℂ) (h1 : ‖z.1‖ ≤ R) (h2 : ‖z.2‖ ≤ R) (d : Index) : ‖k z d‖ ≤ K :=
      fixed_chart_ray_bound P s z R (wide.le.trans gap.le) h1 h2 d
    have input (z : ℂ × ℂ) (h1 : ‖z.1‖ ≤ R) (h2 : ‖z.2‖ ≤ R) (y : Index → ℂ) (hy : ∀ d, ‖y d‖ ≤ Q) :
        ‖eval y (b z).1‖ ≤ bnd :=
      fixed_class_ray_input_bound P m c s z Q K QQ KT (rk z h1 h2) y hy
    have p := fixed_chart_primitive_estimate lower m R r T K bnd gap T1 KT b0
      (appendixCUnitChartPivot P s) k b q hq x hx
      (fun z => by simp [k, appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]) rk input
    change ‖eval x (appendixCComputedClassPrimitives P lower R m c s q)‖ ≤ (D * E + T) * (2 * E) ^ m * bnd at p
    apply p.trans_eq
    dsimp only [U, V, bnd]
    rw [mul_pow (2 * E) (32 * Q)]; ring
  let z := k5Transition j i w
  let x := hitBase (P.physicalChart i) (generationFlatToPhysical z)
  have hx (d : Index) : ‖x d‖ ≤ T := fixed_parent_cut_bound P i pos.le wide.le hz d
  let A := appendixCComputedClassPrimitives P lower R m c
  have ci : ‖eval x (A i.swap (z 2, z 4))‖ ≤ U * V ^ m * F :=
    cap i.swap _ ⟨hz.2.2.2.1.le, hz.2.2.2.2.le⟩ x hx
  have cj : ‖eval x (A j.swap (w 2, w 4))‖ ≤ U * V ^ m * F :=
    cap j.swap _ ⟨hw.2.2.2.1.le, hw.2.2.2.2.le⟩ x hx
  have mn : F ≤ ‖appendixCFischerCoordinates m h‖ := fixed_tensor_minimum_le m h
  change ‖k5Multiplier i j z * eval x (A i.swap (z 2, z 4)) - eval x (A j.swap (w 2, w 4))‖ ≤ _
  calc
    _ ≤ ‖k5Multiplier i j z * eval x (A i.swap (z 2, z 4))‖ + ‖eval x (A j.swap (w 2, w 4))‖ := norm_sub_le _ _
    _ ≤ r ^ 2 * (U * V ^ m * F) + U * V ^ m * F := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul (fixed_parent_multiplier_bound i j wide.le hw) ci (norm_nonneg _) (sq_nonneg _)) cj
    _ = ((r ^ 2 + 1) * U) * V ^ m * F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mn (by positivity)

private theorem fixed_tensor_germ_disk (f : (Index → ℂ) → Index → Index → ℂ) (hol : AnalyticAt ℂ f 0) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
      DifferentiableOn ℂ (fun t : ℂ => f (t • x) i j) (ball 0 ρ) ∧
      ContinuousOn (fun t : ℂ => f (t • x) i j) (closedBall 0 ρ) ∧
      ∀ t : ℂ, ‖t‖ = ρ → ‖f (t • x) i j‖ ≤ M := by
  have near : ∀ᶠ y in 𝓝 (0 : Index → ℂ), ‖f y‖ < ‖f 0‖ + 1 :=
    hol.continuousAt.norm.eventually_lt continuousAt_const (by linarith)
  obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp (hol.eventually_analyticAt.and near)
  refine ⟨r / 2, ‖f 0‖ + 1, by positivity, by positivity, ?_⟩
  intro x unit i j
  have nx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun d => (unit d).le)
  have into (t : ℂ) (ht : ‖t‖ ≤ r / 2) : t • x ∈ ball 0 r := by
    rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg t) nx).trans_lt (by linarith)
  have diff (t : ℂ) (ht : ‖t‖ ≤ r / 2) : DifferentiableAt ℂ (fun t : ℂ => f (t • x) i j) t := by
    have h := (inside (into t ht)).1.differentiableAt.comp t
      ((differentiableAt_id (𝕜 := ℂ) (x := t)).smul (differentiableAt_const (c := x)))
    exact (ContinuousLinearMap.proj j : (Index → ℂ) →L[ℂ] ℂ).differentiableAt.comp t
      ((ContinuousLinearMap.proj i : (Index → Index → ℂ) →L[ℂ] (Index → ℂ)).differentiableAt.comp t h)
  refine ⟨fun t ht => (diff t (mem_ball_zero_iff.mp ht).le).differentiableWithinAt,
    fun t ht => (diff t (mem_closedBall_zero_iff.mp ht)).continuousAt.continuousWithinAt, ?_⟩
  intro t ht
  exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans (inside (into t ht.le)).2.le

private theorem vacuum_curvature_polynomial_bound (r : ℕ) (J : HighestCurvature.Jet r) (M B T : ℝ)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (_ht : 0 ≤ T)
    (bound : ∀ v a b c d, ‖J v a b c d‖ ≤ (r.factorial : ℝ) * M * B ^ r)
    (x : Index → ℂ) (hx : ∀ i, ‖x i‖ ≤ T) (a b c d : Index) :
    ‖eval x (d5CurvPoly r J a b c d)‖ ≤ M * (4 * B * T) ^ r := by
  have term (v : Fin r → Index) : ‖J v a b c d * ∏ i, x (v i)‖ ≤ (r.factorial : ℝ) * M * B ^ r * T ^ r := by
    rw [norm_mul, norm_prod]
    apply mul_le_mul (bound v a b c d) _ (by positivity) (by positivity)
    simpa using (Finset.prod_le_prod₀ (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => norm_nonneg (x (v i)))
      (fun i _ => hx (v i)))
  have sum : ‖∑ v : Fin r → Index, J v a b c d * ∏ i, x (v i)‖ ≤ (4 : ℝ) ^ r * ((r.factorial : ℝ) * M * B ^ r * T ^ r) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun v _ => term v)).trans_eq
    simp [Index, SpinIndex, Fintype.card_pi]
  simp only [d5CurvPoly, MvPolynomial.smul_eval, map_sum, map_prod, eval_X, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((r.factorial : ℝ)⁻¹) * ((4 : ℝ) ^ r * ((r.factorial : ℝ) * M * B ^ r * T ^ r)) :=
      mul_le_mul_of_nonneg_left sum (by positivity)
    _ = _ := by
      have nz : (r.factorial : ℝ) ≠ 0 := by positivity
      rw [mul_pow, mul_pow]; field_simp

private theorem vacuum_jet_component_bound (r : ℕ) (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) (C : ℝ)
    (up : ∀ a j, ‖residuePlusComp r U.1 a j‖ ≤ C)
    (um : ∀ a j, ‖residueMinusComp r U.2 a j‖ ≤ C)
    (v : Fin r → Index) (a b c d : Index) : ‖HighestCurvature.ofInputs U.1 U.2 v a b c d‖ ≤ 2 * C := by
  have plus (s : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
      ‖HighestSpinor.ofInput U.1 s p‖ ≤ C := by
    simpa [residuePlusComp, HighestSpinor.ofInput, Nat.le_of_lt_succ (HighestSpinor.count s).isLt,
      Nat.le_of_lt_succ (Spinor.onesCount p).isLt] using up (HighestSpinor.count s).val (Spinor.onesCount p).val
  have minus (s : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
      ‖HighestSpinor.ofNegative U.2 s p‖ ≤ C := by
    rw [HighestSpinor.ofNegative_component]
    simpa [residueMinusComp, Nat.le_of_lt_succ (HighestSpinor.count s).isLt,
      Nat.le_of_lt_succ (Spinor.onesCount p).isLt] using um (Spinor.onesCount p).val (HighestSpinor.count s).val
  have ep (i j : SpinIndex) : ‖epsilonLower i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [epsilonLower]
  have times (z : ℂ) (i j k l : SpinIndex) : ‖z * epsilonLower i j * epsilonLower k l‖ ≤ ‖z‖ := by
    simp only [norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ep _ _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ep _ _))
  rw [HighestCurvature.ofInputs, HighestCurvature.jetOfArrays_apply]
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  refine add_le_add ((times _ _ _ _ _).trans ?_) ((times _ _ _ _ _).trans ?_)
  · rw [norm_neg]; exact plus _ _
  · exact minus _ _

private theorem vacuum_radial_metric_bound (r : ℕ) (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) (M B T : ℝ)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (up : ∀ a j, ‖residuePlusComp r U.1 a j‖ ≤ (r.factorial : ℝ) * M * B ^ r)
    (um : ∀ a j, ‖residueMinusComp r U.2 a j‖ ≤ (r.factorial : ℝ) * M * B ^ r)
    (x : Index → ℂ) (hx : ∀ i, ‖x i‖ ≤ T) (a b : Index) :
    ‖eval x (d5RadialMetric r U a b)‖ ≤ 64 * T ^ 2 * M * (4 * B * T) ^ r := by
  let J := HighestCurvature.ofInputs U.1 U.2
  have jets (v : Fin r → Index) (i j k l : Index) : ‖J v i j k l‖ ≤ (r.factorial : ℝ) * (2 * M) * B ^ r :=
    (vacuum_jet_component_bound r U _ up um v i j k l).trans_eq (by ring)
  let C := 2 * M * (4 * B * T) ^ r
  have hC (i j k l : Index) : ‖eval x (d5CurvPoly r J i j k l)‖ ≤ C :=
    vacuum_curvature_polynomial_bound r J (2 * M) B T (by positivity) hb ht jets x hx i j k l
  let F := fun p q : Index => x p * x q * (eval x (d5CurvPoly r J q b p a) + eval x (d5CurvPoly r J q a p b))
  have term (p q : Index) : ‖F p q‖ ≤ T ^ 2 * (C + C) := by
    dsimp only [F]; rw [norm_mul, norm_mul, pow_two]
    exact mul_le_mul (mul_le_mul (hx _) (hx _) (norm_nonneg _) ht)
      ((norm_add_le _ _).trans (add_le_add (hC _ _ _ _) (hC _ _ _ _))) (norm_nonneg _) (mul_nonneg ht ht)
  have sum : ‖∑ p, ∑ q, F p q‖ ≤ 64 * T ^ 2 * M * (4 * B * T) ^ r := by
    calc
      _ ≤ ∑ p : Index, ∑ q : Index, ‖F p q‖ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
      _ ≤ ∑ _p : Index, ∑ _q : Index, T ^ 2 * (C + C) := Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun q _ => term p q
      _ = _ := by simp [Index, SpinIndex, C]; ring
  simp only [d5RadialMetric, MvPolynomial.smul_eval, map_sum, map_mul, eval_X, map_add]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans sum
  exact_mod_cast (show 1 ≤ (r + 2) * (r + 3) by nlinarith)

private theorem metric_unit_bounds (a b : Index) : ‖metric a b‖ ≤ 1 ∧ ‖metricInverse a b‖ ≤ 1 := by
  have ep := vg_eps_le
  simp only [metric, metricInverse, epsilonUpper, norm_mul, norm_neg]
  exact ⟨(mul_le_mul (ep _ _) (ep _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _),
    (mul_le_mul (ep _ _) (ep _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

private theorem four_sum_bound (f : Index → Index → ℂ) (H : ℝ) (bound : ∀ i j, ‖f i j‖ ≤ H) :
    ‖∑ i, ∑ j, f i j‖ ≤ 16 * H := by
  calc
    _ ≤ ∑ i : Index, ∑ j : Index, ‖f i j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Index, ∑ _j : Index, H := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j
    _ = _ := by simp [Index, SpinIndex]; ring

private theorem weyl_read_bound (L : D5Poly →ₗ[ℂ] ℂ) (h : D5Tensor) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ i j k l, ‖L (pderiv i (pderiv j (h k l)))‖ ≤ C)
    (a b c d : Index) : ‖L (d5LinWeyl h a b c d)‖ ≤ 5000 * C := by
  have sm (z v : ℂ) (hz : ‖z‖ ≤ 1) : ‖z * v‖ ≤ ‖v‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz
  have half : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
  have sixth : ‖(1 / 6 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
  have hR (i j k l : Index) : ‖L (d5LinRiemann h i j k l)‖ ≤ 4 * C := by
    change ‖L ((1 / 2 : ℂ) • (pderiv i (pderiv k (h j l)) + pderiv j (pderiv l (h i k)) -
      pderiv i (pderiv l (h j k)) - pderiv j (pderiv k (h i l))))‖ ≤ _
    rw [map_smul, smul_eq_mul, map_sub, map_sub, map_add]
    apply (sm _ _ half).trans
    apply (norm_sub_le _ _).trans
    linarith [norm_sub_le (L (pderiv i (pderiv k (h j l))) + L (pderiv j (pderiv l (h i k))))
      (L (pderiv i (pderiv l (h j k)))),
      norm_add_le (L (pderiv i (pderiv k (h j l)))) (L (pderiv j (pderiv l (h i k)))),
      hb i k j l, hb j l i k, hb i l j k, hb j k i l]
  have ric (i j : Index) : ‖L (d5LinRicci h i j)‖ ≤ 64 * C := by
    have expr : d5LinRicci h i j = ∑ u, ∑ v, metricInverse u v • d5LinRiemann h u i j v := by
      simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]
    rw [expr]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact (four_sum_bound _ (4 * C) (fun u v => (sm _ _ (metric_unit_bounds u v).2).trans (hR _ _ _ _))).trans_eq (by ring)
  have tr : ‖L (d5Trace (d5LinRicci h))‖ ≤ 1024 * C := by
    have expr (X : D5Tensor) : d5Trace X = ∑ u, ∑ v, metricInverse u v • X u v := by
      simp [d5Trace, d5Ev2, d5Ev1]
    rw [expr]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact (four_sum_bound _ (64 * C) (fun u v => (sm _ _ (metric_unit_bounds u v).2).trans (ric u v))).trans_eq (by ring)
  have sch (i j : Index) : ‖L (d5Schouten h i j)‖ ≤ 1088 * C := by
    change ‖L ((1 / 2 : ℂ) • (d5LinRicci h i j - (1 / 6 : ℂ) • (metric i j • d5Trace (d5LinRicci h))))‖ ≤ _
    simp only [map_smul, map_sub, smul_eq_mul]
    apply (sm _ _ half).trans
    apply (norm_sub_le _ _).trans
    exact (add_le_add (ric i j) ((sm _ _ sixth).trans ((sm _ _ (metric_unit_bounds i j).1).trans tr))).trans_eq (by ring)
  have piece (i j u v : Index) : ‖metric i j * L (d5Schouten h u v)‖ ≤ 1088 * C :=
    (sm _ _ (metric_unit_bounds i j).1).trans (sch u v)
  let P := d5Schouten h
  change ‖L (d5LinRiemann h a b c d -
    (metric a d • P b c - metric b d • P a c - metric a c • P b d + metric b c • P a d))‖ ≤ _
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  apply (norm_sub_le _ _).trans
  dsimp [P]
  linarith [hR a b c d, piece a d b c, piece b d a c, piece a c b d, piece b c a d,
    norm_sub_le (metric a d * L (P b c)) (metric b d * L (P a c)),
    norm_sub_le (metric a d * L (P b c) - metric b d * L (P a c)) (metric a c * L (P b d)),
    norm_add_le (metric a d * L (P b c) - metric b d * L (P a c) - metric a c * L (P b d)) (metric b c * L (P a d))]

private theorem ordered_coeff_bound (l : List Index) (p : D5Poly) (e : Index →₀ ℕ) (C : ℝ) (_hc : 0 ≤ C)
    (hp : ∀ d : Index →₀ ℕ, d.degree = e.degree + l.length → ‖p.coeff d‖ ≤ C) :
    (e.degree.factorial : ℝ) * ‖(d5IterPD l p).coeff e‖ ≤ ((e.degree + l.length).factorial : ℝ) * C := by
  induction l generalizing e with
  | nil =>
    simpa only [d5IterPD, List.foldr_nil, List.length_nil, Nat.add_zero] using
      mul_le_mul_of_nonneg_left (hp e (by simp)) (by positivity : 0 ≤ (e.degree.factorial : ℝ))
  | cons i l ih =>
    let d := e + Finsupp.single i 1
    have deg : d.degree = e.degree + 1 := by simp [d]
    have eq : d.degree + l.length = e.degree + (i :: l).length := by rw [deg]; simp; omega
    have h := ih d (fun u hu => hp u (hu.trans eq))
    change (e.degree.factorial : ℝ) * ‖(pderiv i (d5IterPD l p)).coeff e‖ ≤ _
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have z : ‖(e i : ℂ) + 1‖ = (e i : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (e i + 1)
    rw [z]
    have m : (e i : ℝ) + 1 ≤ (e.degree : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Finsupp.le_degree i e)
    rw [eq, deg, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    calc
      _ = ((e i : ℝ) + 1) * (e.degree.factorial : ℝ) * ‖(d5IterPD l p).coeff d‖ := by dsimp [d]; ring
      _ ≤ ((e.degree : ℝ) + 1) * (e.degree.factorial : ℝ) * ‖(d5IterPD l p).coeff d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by positivity)) (norm_nonneg _)
      _ ≤ _ := h

private theorem vacuum_metric_record_component_bound (r : ℕ) (h : D5Tensor) (C : ℝ) (hc : 0 ≤ C)
    (hh : ∀ i j (e : Index →₀ ℕ), e.degree = r + 2 → ‖(h i j).coeff e‖ ≤ C) :
    let U := d5RecordFun r h
    (∀ a j, ‖residuePlusComp r U.1 a j‖ ≤ 5000 * ((r + 2).factorial : ℝ) * C) ∧
    ∀ a j, ‖residueMinusComp r U.2 a j‖ ≤ 5000 * ((r + 2).factorial : ℝ) * C := by
  intro U
  let J := d5RecordJet r h
  let A := ((r + 2).factorial : ℝ) * C
  have hA : 0 ≤ A := mul_nonneg (by positivity) hc
  have jet (w : Fin r → Index) (a b c d : Index) : ‖J w a b c d‖ ≤ 5000 * A := by
    let read : D5Poly →ₗ[ℂ] ℂ := (lcoeff ℂ (0 : Index →₀ ℕ)).comp (vg_iterL (List.ofFn w))
    change ‖constantCoeff (d5IterPD (List.ofFn w) (d5LinWeyl h a b c d))‖ ≤ _
    rw [vg_iterL_eq]
    change ‖read (d5LinWeyl h a b c d)‖ ≤ _
    apply weyl_read_bound read h A hA _ a b c d
    intro i j k l
    let word := List.ofFn w ++ [i, j]
    have e : d5IterPD word (h k l) = d5IterPD (List.ofFn w) (pderiv i (pderiv j (h k l))) := by
      simp [word, d5IterPD, List.foldr_append]
    have hb := ordered_coeff_bound word (h k l) 0 C hc (fun u hu => hh k l u (by simpa [word] using hu))
    rw [e] at hb
    simpa [read, A, vg_iterL_eq, word] using hb
  have avg (w : Fin r → Index) (a b c d : Index) :
      ‖(r.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin r), J (w ∘ ⇑σ) a b c d‖ ≤ 5000 * A := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have sum := (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r)))) =>
      jet (w ∘ ⇑σ) a b c d)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at sum
    exact (mul_le_mul_of_nonneg_left sum (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])
  unfold U d5RecordFun Paper.averagedProjection
  rw [TensorCurvature.components_tensor]
  simp only [mul_assoc]
  exact ⟨vg_plus_le J _ (by positivity) avg,
    vg_minus_le J _ (by positivity) avg⟩

private theorem two_factorial_bound (r : ℕ) :
    ((r + 2).factorial : ℝ) ≤ (r.factorial : ℝ) * 2 * 4 ^ r := by
  have small (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have ha : (r : ℝ) + 1 ≤ 2 ^ r := by exact_mod_cast small r
  have hb : (r : ℝ) + 2 ≤ 2 ^ (r + 1) := by exact_mod_cast small (r + 1)
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  push_cast
  calc
    _ = (r.factorial : ℝ) * (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by ring
    _ ≤ (r.factorial : ℝ) * (2 ^ r * 2 ^ (r + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private theorem vacuum_quotient_representative_bound [FT13VacGrowthHyp T_5_symbol_correction] [FT13VacGrowthHyp T_c_3_radial_vacuum] (r : ℕ) (h : d5SymTF (r + 2))
    (Z : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) (H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (pot : ∀ x : Index → ℂ, (∀ i, ‖x i‖ = 1) → ∀ a b, ‖eval x (h.1 a b)‖ ≤ H * D ^ r)
    (zp : ∀ a j, ‖residuePlusComp r Z.1 a j‖ ≤ (r.factorial : ℝ) * H * D ^ r)
    (zm : ∀ a j, ‖residueMinusComp r Z.2 a j‖ ≤ (r.factorial : ℝ) * H * D ^ r) :
    ∃ v : d5SymTF (r + 2),
      Submodule.Quotient.mk v =
        -d5L (r + 2) (d5Obstruction (r + 2) (Submodule.Quotient.mk h)) + d5Iota (r + 2) Z ∧
      ∀ x : Index → ℂ, (∀ i, ‖x i‖ = 1) → ∀ a b,
        ‖eval x (v.1 a b)‖ ≤ (640065 * H) * (16 * D) ^ r := by
  let U := d5RecordFun r h.1
  have coeff (a b : Index) (e : Index →₀ ℕ) : ‖(h.1 a b).coeff e‖ ≤ H * D ^ r :=
    fixed_spatial_coeff_bound _ _ _ (fun x hx => pot x hx a b)
  obtain ⟨up, um⟩ := vacuum_metric_record_component_bound r h.1 _ (by positivity) (fun i j e _ => coeff i j e)
  have scale : D ^ r ≤ (4 * D) ^ r := pow_le_pow_left₀ hD (by linarith) _
  have recBound : 5000 * ((r + 2).factorial : ℝ) * (H * D ^ r) ≤ (r.factorial : ℝ) * (10000 * H) * (4 * D) ^ r := by
    calc
      _ ≤ 5000 * ((r.factorial : ℝ) * 2 * 4 ^ r) * (H * D ^ r) := by gcongr; exact two_factorial_bound r
      _ = _ := by rw [mul_pow]; ring
  have addBound {u z : ℂ} (hz : ‖z‖ ≤ (r.factorial : ℝ) * H * D ^ r)
      (hu : ‖u‖ ≤ 5000 * ((r + 2).factorial : ℝ) * (H * D ^ r)) :
      ‖z + u‖ ≤ (r.factorial : ℝ) * (10001 * H) * (4 * D) ^ r := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (hz.trans (mul_le_mul_of_nonneg_left scale (by positivity))) (hu.trans recBound)).trans_eq
    ring
  have sp (a j : ℕ) : residuePlusComp r (Z.1 + U.1) a j = residuePlusComp r Z.1 a j + residuePlusComp r U.1 a j := by
    unfold residuePlusComp; split <;> simp_all only [map_add, add_zero]
  have sm (a j : ℕ) : residueMinusComp r (Z.2 + U.2) a j = residueMinusComp r Z.2 a j + residueMinusComp r U.2 a j := by
    unfold residueMinusComp; split <;> simp_all only [map_add, add_zero]
  obtain ⟨_, _, read, includeU, _, _, _, _, _, _, _, _, _, _, _, inverse, _, _⟩ :=
    C_5_symbol_correction (r + 2) (by omega)
  obtain ⟨hv, hi⟩ := includeU (Z + U)
  let v : d5SymTF (r + 2) := ⟨d5TF (d5RadialMetric r (Z + U)), hv⟩
  have hi' : d5Iota (r + 2) (Z + U) = Submodule.Quotient.mk v := hi
  have htf : d5TF (d5RadialMetric r (Z + U)) = d5RadialMetric r (Z + U) := by
    show d5RadialMetric r (Z + U) - (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5RadialMetric r (Z + U))) = _
    rw [(C_c_3_radial_vacuum r (Z + U)).2.2, map_zero, smul_zero, sub_zero]
  refine ⟨-h + v, ?_, ?_⟩
  · have record : d5Record (r + 2) (Submodule.Quotient.mk h) = U := read h
    rw [inverse, record]
    change -(Submodule.Quotient.mk h : D5C (r + 2)) + (Submodule.Quotient.mk v : D5C (r + 2)) = _
    rw [← hi', map_add]; abel
  · intro x hx a b
    have vv := vacuum_radial_metric_bound r (Z + U) (10001 * H) (4 * D) 1 (by positivity) (by positivity) zero_le_one
      (fun a j => (sp a j) ▸ addBound (zp a j) (up a j))
      (fun a j => (sm a j) ▸ addBound (zm a j) (um a j)) x (fun i => (hx i).le) a b
    change ‖eval x (-(h.1 a b) + d5TF (d5RadialMetric r (Z + U)) a b)‖ ≤ _
    rw [htf, map_add, map_neg]
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    have d16 : D ^ r ≤ (16 * D) ^ r := pow_le_pow_left₀ hD (by linarith) _
    have q : 4 * (4 * D) * 1 = 16 * D := by ring
    rw [q] at vv
    apply (add_le_add ((pot x hx a b).trans (mul_le_mul_of_nonneg_left d16 hH)) vv).trans_eq
    ring

private theorem encoderMatch (m : ℤ) (F : CechPt → ℂ) (c : ℕ → ℕ → ℕ → ℂ)
    {δ ρ d r : ℝ} (hd : 0 < d) (hr : 1 < r) (dd : d ≤ δ) (rr : r ≤ ρ)
    (g h : CechPt → ℂ) (dg : DifferentiableOn ℂ g (cechChartDomain d r))
    (dh : DifferentiableOn ℂ h (cechChartDomain d r))
    (hs : ∀ z ∈ cechOverlapDomain d r, HasSum (fun n => cechNormalTerm m c n z) (F z - cechDiff m g h z)) :
    CechCohomologous m δ ρ F d r (cechNormalSeries m c) := by
  refine ⟨d, r, hd, hr, dd, le_rfl, rr, le_rfl, g, h, dg, dh, ?_⟩
  intro z hz
  have eq : cechNormalSeries m c z = F z - cechDiff m g h z := (hs z hz).tsum_eq
  change F z - cechNormalSeries m c z = cechDiff m g h z
  rw [eq]; abel

private theorem original_lists [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] (a : OriginalInputRep) (ha : IsOriginalInput a) :
    ResidueFactorialPlus (generationPlus a) ∧ ResidueFactorialMinus (generationMinus a) := by
  obtain ⟨U, hU, d, r, hd, hr, dd, rr, g, h, dg, dh, hs⟩ := C_3_1_residue_correspondence.1.1 _ _ _ ha.1
  obtain ⟨V, hV, e, s, he, hh, ed, sr, g', h', dg', dh', ht⟩ := C_3_1_residue_correspondence.2.1 _ _ _ ha.2
  have plus := encoderMatch 2 _ _ hd hr dd rr g h dg dh hs
  have minus := encoderMatch (-6) _ _ he hh ed sr g' h' dg' dh' ht
  obtain ⟨_, _, _, recU⟩ := C_3_1_residue_contour_rep_independent.1.2 U hU _ _ _ d r ha.1 plus
  obtain ⟨_, _, _, recV⟩ := C_3_1_residue_contour_rep_independent.2.2 V hV _ _ _ e s ha.2 minus
  have p : generationPlus a = U := funext recU
  have n : generationMinus a = V := funext recV
  rw [p, n]; exact ⟨hU, hV⟩

private theorem both_uniform [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] {k : ℕ} (a : GenerationInput k) (good : IsGenerationInput a) :
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t ∈ a.base, ∀ r,
      residueEvNormPlus r (generationPlus (a.input t) r) ≤ C * (r.factorial : ℝ) * (R ^ r)⁻¹) ∧
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t ∈ a.base, ∀ r,
      residueEvNormMinus r (generationMinus (a.input t) r) ≤ C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
  obtain zero | family := good.2.2.2.2.2
  · subst k
    obtain ⟨p, hp⟩ := good.2.2.1
    obtain ⟨⟨A, B, ha, hb, up⟩, C, D, hc, hd, um⟩ := original_lists (a.input p) (good.2.2.2.2.1 p (good.2.2.2.1 hp))
    exact ⟨⟨A, B, ha, hb, fun t _ => by simpa only [Subsingleton.elim t p] using up⟩,
      C, D, hc, hd, fun t _ => by simpa only [Subsingleton.elim t p] using um⟩
  · obtain ⟨δ, ρ, _, _, fp, fm, _⟩ := family
    obtain ⟨U, hu, matchU⟩ := (C_3_1_residue_contour_family_radius.1 k a.base δ ρ _ fp).1
    obtain ⟨V, hv, matchV⟩ := (C_3_1_residue_contour_family_radius.1 k a.base δ ρ _ fm).2
    obtain ⟨A, B, ha, hb, up⟩ := hu.2.1
    obtain ⟨C, D, hc, hd, um⟩ := hv.2.1
    exact ⟨⟨A, B, ha, hb, fun t ht r => by simpa only [generationPlus, (matchU t ht).2 r] using up t ht r⟩,
      C, D, hc, hd, fun t ht r => by simpa only [generationMinus, (matchV t ht).2 r] using um t ht r⟩

private theorem vacuum_original_records_uniform [FT13VacGrowthHyp T_3_1_residue_component_ev_bounds] [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] {k : ℕ} (a : GenerationInput k) (good : IsGenerationInput a) :
    ∃ H D : ℝ, 0 ≤ H ∧ 0 ≤ D ∧ ∀ t ∈ a.base, ∀ r i j,
      ‖residuePlusComp r (generationPlus (a.input t) r) i j‖ ≤ (r.factorial : ℝ) * H * D ^ r ∧
      ‖residueMinusComp r (generationMinus (a.input t) r) i j‖ ≤ (r.factorial : ℝ) * H * D ^ r := by
  obtain ⟨⟨A, B, ha, hb, up⟩, C, E, hc, he, um⟩ := both_uniform a good
  let H := 4 * (A + C)
  let D := 2 * (B⁻¹ + E⁻¹)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨H, D, hH, hD, ?_⟩
  intro t ht r i j
  have scalar (M R ev : ℝ) (hm : 0 ≤ M) (hr : 0 < R) (mx : 4 * M ≤ H) (rx : 2 * R⁻¹ ≤ D)
      (eq : ev ≤ M * (r.factorial : ℝ) * (R ^ r)⁻¹) : 2 ^ (r + 2) * ev ≤ (r.factorial : ℝ) * H * D ^ r := by
    calc
      _ ≤ 2 ^ (r + 2) * (M * (r.factorial : ℝ) * (R ^ r)⁻¹) := mul_le_mul_of_nonneg_left eq (by positivity)
      _ = (r.factorial : ℝ) * (4 * M) * (2 * R⁻¹) ^ r := by rw [pow_add, mul_pow, inv_pow]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left mx (by positivity))
        (pow_le_pow_left₀ (by positivity) rx r) (by positivity) (by positivity)
  exact ⟨((C_3_1_residue_component_ev_bounds.1 r _).1 i j).trans
      (scalar A B _ ha.le hb (by dsimp [H]; linarith) (by dsimp [D]; linarith [inv_pos.mpr he]) (up t ht r)),
    ((C_3_1_residue_component_ev_bounds.2 r _).1 i j).trans
      (scalar C E _ hc.le he (by dsimp [H]; linarith) (by dsimp [D]; linarith [inv_pos.mpr hb]) (um t ht r))⟩

private def vacuum_requested_difference {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (r : ℕ) : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
  let old : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r := C.trialRecord (r + 2)
  (if n = 0 then (generationPlus (a.input p) r, generationMinus (a.input p) r) else 0) - old

private theorem vacuum_stage_record_difference [FT13VacGrowthHyp T_3_1_residue_component_ev_bounds] [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] {k : ℕ} (a : GenerationInput k) (good : IsGenerationInput a) :
    ∃ S F : ℝ, 0 ≤ S ∧ 0 ≤ F ∧ ∀ p ∈ a.base, ∀ n (C : GenerationStage (n + 1)) (H D : ℝ),
      0 ≤ H → 0 ≤ D →
      (∀ r i j, ‖residuePlusComp r (C.trialRecord (r + 2)).1 i j‖ ≤ (r.factorial : ℝ) * H * D ^ r ∧
        ‖residueMinusComp r (C.trialRecord (r + 2)).2 i j‖ ≤ (r.factorial : ℝ) * H * D ^ r) →
      ∀ r i j, ‖residuePlusComp r (vacuum_requested_difference n a p C r).1 i j‖ ≤ (r.factorial : ℝ) * (S + H) * (F + D) ^ r ∧
        ‖residueMinusComp r (vacuum_requested_difference n a p C r).2 i j‖ ≤ (r.factorial : ℝ) * (S + H) * (F + D) ^ r := by
  obtain ⟨S, F, hS, hF, source⟩ := vacuum_original_records_uniform a good
  refine ⟨S, F, hS, hF, ?_⟩
  intro p hp n C H D hH hD trial r i j
  let Z : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
    if n = 0 then (generationPlus (a.input p) r, generationMinus (a.input p) r) else 0
  have bnd : ‖residuePlusComp r Z.1 i j‖ ≤ (r.factorial : ℝ) * S * F ^ r ∧
      ‖residueMinusComp r Z.2 i j‖ ≤ (r.factorial : ℝ) * S * F ^ r := by
    by_cases hn : n = 0
    · simpa [Z, hn] using source p hp r i j
    · have zp : residuePlusComp r (0 : Spinor.FreePlus ℂ r) i j = 0 := by simp [residuePlusComp]
      have zm : residueMinusComp r (0 : Spinor.FreeMinus ℂ r) i j = 0 := by simp [residueMinusComp]
      simpa [Z, hn, zp, zm] using (show 0 ≤ (r.factorial : ℝ) * S * F ^ r by positivity)
  have join {u v : ℂ} (hu : ‖u‖ ≤ (r.factorial : ℝ) * S * F ^ r) (hv : ‖v‖ ≤ (r.factorial : ℝ) * H * D ^ r) :
      ‖u - v‖ ≤ (r.factorial : ℝ) * (S + H) * (F + D) ^ r := by
    apply (norm_sub_le _ _).trans
    have s := hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF (show F ≤ F + D by linarith) r) (by positivity))
    have t := hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD (show D ≤ F + D by linarith) r) (by positivity))
    exact (add_le_add s t).trans_eq (by ring)
  have plus : residuePlusComp r (vacuum_requested_difference n a p C r).1 i j =
      residuePlusComp r Z.1 i j - residuePlusComp r (C.trialRecord (r + 2)).1 i j := by
    change residuePlusComp r (Z.1 - _) i j = _
    unfold residuePlusComp; split <;> simp_all only [map_sub, sub_zero]
  have minus : residueMinusComp r (vacuum_requested_difference n a p C r).2 i j =
      residueMinusComp r Z.2 i j - residueMinusComp r (C.trialRecord (r + 2)).2 i j := by
    change residueMinusComp r (Z.2 - _) i j = _
    unfold residueMinusComp; split <;> simp_all only [map_sub, sub_zero]
  rw [plus, minus]
  exact ⟨join bnd.1 (trial r i j).1, join bnd.2 (trial r i j).2⟩

private theorem vacuum_fischer_of_torus (m : ℕ) (h : d5SymTF m) (C : ℝ) (hc : 0 ≤ C)
    (bound : ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j, ‖eval x (h.1 i j)‖ ≤ C) :
    ‖appendixCFischerCoordinates m h‖ ≤ 4 * (16 ^ m * C) := by
  let p (ij : Index × Index) : d5Hom m := ⟨h.1 ij.1 ij.2, Submodule.mem_comap.mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h.2.1.1 ij.1) ij.2)⟩
  have coord (ij : Index × Index) : ‖appendixCScalarFischer m (p ij)‖ ≤ 16 ^ m * C := by
    apply fixed_fischer_from_coeff m _ _ hc
    intro e
    apply fixed_spatial_coeff_bound
    intro x hx
    exact bound x hx _ _
  have split : ‖appendixCFischerCoordinates m h‖ ^ 2 = ∑ ij : Index × Index,
      ‖appendixCScalarFischer m (p ij)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, AppendixCFischerIndex, Fintype.sum_prod_type,
      appendixCFischerCoordinateValue, appendixCScalarFischerValue, p]
  have sq : ‖appendixCFischerCoordinates m h‖ ^ 2 ≤ (4 * (16 ^ m * C)) ^ 2 := by
    rw [split]
    calc
      _ ≤ ∑ _ij : Index × Index, (16 ^ m * C) ^ 2 := Finset.sum_le_sum (fun ij _ =>
        pow_le_pow_left₀ (norm_nonneg _) (coord ij) 2)
      _ = _ := by simp [Index, SpinIndex]; ring
  nlinarith [norm_nonneg (appendixCFischerCoordinates m h), show 0 ≤ (16 : ℝ) ^ m * C by positivity]

private theorem vacuum_analytic_potential_growth [FT13VacGrowthHyp T_6_3_taylor_coeff_bound] (o : (r : ℕ) → D5Q (r + 2))
    (f : (Index → ℂ) → Index → Index → ℂ) (hol : AnalyticAt ℂ f 0)
    (symbol : ∀ r, ∃ h : d5SymTF (r + 2), d5Obstruction (r + 2) (Submodule.Quotient.mk h) = o r ∧
      ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
        eval x (h.1 i j) = ampTaylorCoeff (fun t : ℂ => f (t • x) i j) (r + 2)) :
    ∃ H D : ℝ, 0 ≤ H ∧ 0 ≤ D ∧ ∀ r, ∃ h : d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk h) = o r ∧
      ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j, ‖eval x (h.1 i j)‖ ≤ H * D ^ r := by
  obtain ⟨ρ, M, hr, hm, disk⟩ := fixed_tensor_germ_disk f hol
  refine ⟨M * ρ⁻¹ ^ 2, ρ⁻¹, by positivity, by positivity, ?_⟩
  intro r
  obtain ⟨h, eq, read⟩ := symbol r
  refine ⟨h, eq, ?_⟩
  intro x hx i j
  rw [read x hx i j]
  obtain ⟨df, ct, bnd⟩ := disk x hx i j
  apply (C_6_3_taylor_coeff_bound ℂ _ ρ M hr df ct bnd (r + 2)).trans_eq
  simp only [div_eq_mul_inv, pow_add]; ring

private theorem vacuum_potential_class_fischer [FT13VacGrowthHyp T_5_symbol_correction] [FT13VacGrowthHyp T_c_3_radial_vacuum] (o : (r : ℕ) → D5Q (r + 2))
    (Z : (r : ℕ) → Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r)
    (H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (pot : ∀ r, ∃ h : d5SymTF (r + 2), d5Obstruction (r + 2) (Submodule.Quotient.mk h) = o r ∧
      ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j, ‖eval x (h.1 i j)‖ ≤ H * D ^ r)
    (records : ∀ r a j, ‖residuePlusComp r (Z r).1 a j‖ ≤ (r.factorial : ℝ) * H * D ^ r ∧
      ‖residueMinusComp r (Z r).2 a j‖ ≤ (r.factorial : ℝ) * H * D ^ r) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ r, ∃ v : d5SymTF (r + 2),
      Submodule.Quotient.mk v = -d5L (r + 2) (o r) + d5Iota (r + 2) (Z r) ∧
      ‖appendixCFischerCoordinates (r + 2) v‖ ≤ A * B ^ r := by
  refine ⟨4 * 16 ^ 2 * (640065 * H), 16 * (16 * D), by positivity, by positivity, ?_⟩
  intro r
  obtain ⟨h, eq, hb⟩ := pot r
  obtain ⟨v, matchV, vb⟩ := vacuum_quotient_representative_bound r h (Z r) H D hH hD hb
    (fun a j => (records r a j).1) (fun a j => (records r a j).2)
  refine ⟨v, eq ▸ matchV, ?_⟩
  apply (vacuum_fischer_of_torus (r + 2) v _ (by positivity) vb).trans_eq
  rw [pow_add, show (16 * (16 * D)) ^ r = 16 ^ r * (16 * D) ^ r from mul_pow _ _ _]; ring

private theorem tube_overlap_annulus {e r : ℝ} (hr : 0 < r) (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ sec5TubeOverlap e r i j) :
    (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖) := by
  have h2 : i.2 ≠ j.2 → r⁻¹ < ‖z 2‖ := by
    intro hne
    have hne_z : z 2 ≠ 0 := hz.2.1.2 hne
    have hinv_lt : ‖(z 2)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.1
      have hk : k5Transition i j z 2 = (z 2)⁻¹ := by
        rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> simp_all [k5Transition, k5FlipKappa, k5FlipPi]
      rw [hk] at h
      exact h
    rw [norm_inv] at hinv_lt
    have hz_pos : 0 < ‖z 2‖ := norm_pos_iff.2 hne_z
    exact (inv_lt_comm₀ hr hz_pos).2 hinv_lt
  have h4 : i.1 ≠ j.1 → r⁻¹ < ‖z 4‖ := by
    intro hne
    have hne_z : z 4 ≠ 0 := hz.2.1.1 hne
    have hinv_lt : ‖(z 4)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.2
      have hk : k5Transition i j z 4 = (z 4)⁻¹ := by
        rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> simp_all [k5Transition, k5FlipKappa, k5FlipPi]
      rw [hk] at h
      exact h
    rw [norm_inv] at hinv_lt
    have hz_pos : 0 < ‖z 4‖ := norm_pos_iff.2 hne_z
    exact (inv_lt_comm₀ hr hz_pos).2 hinv_lt
  exact ⟨h2, h4⟩

private theorem ft13_vacuum_optical_weight_growth [FT13VacGrowthHyp T_3_1_residue_component_ev_bounds] [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_poly_pderiv_hom] [FT13VacGrowthHyp T_5_symbol_correction] [FT13VacGrowthHyp T_5_trial_ray_derivative] [FT13VacGrowthHyp T_6_3_taylor_coeff_bound] [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] [FT13VacGrowthHyp T_c_3_radial_vacuum] {k : ℕ} (n : ℕ) (a : GenerationInput k)
    (good : IsGenerationInput a) (p : GenerationParam k) (hp : p ∈ a.base)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation)
    (R : ℝ≥0) (r δ : ℝ) (wide : 1 < r) (gap : r < R) (pos : 0 < δ)
    (potential : HasVacuumOpticalPotential C) (trial : HasTrialRecordFactorialBound C) :
    ∃ M B : ℝ, 0 ≤ B ∧ ∀ m i j, ∀ w ∈ sec5TubeOverlap δ r j i,
      ‖fixedOpticalWeight n a p C P R m i j w‖ ≤ M * B ^ m := by
  obtain ⟨f, hol, sym⟩ := potential
  obtain ⟨L, J, hL, hJ, pot⟩ := vacuum_analytic_potential_growth (fun m => C.opticalClass (m + 2)) f hol sym
  obtain ⟨H, D, hH, hD, bnd⟩ := trial
  obtain ⟨S, F, hS, hF, diff⟩ := vacuum_stage_record_difference a good
  let M := L + (S + H)
  let G := J + (F + D)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have jp (m : ℕ) : L * J ^ m ≤ M * G ^ m := mul_le_mul (by dsimp [M]; linarith)
    (pow_le_pow_left₀ hJ (by dsimp [G]; linarith) m) (by positivity) hM
  have fd (m : ℕ) : (m.factorial : ℝ) * (S + H) * (F + D) ^ m ≤ (m.factorial : ℝ) * M * G ^ m :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (by positivity))
      (pow_le_pow_left₀ (add_nonneg hF hD) (by dsimp [G]; linarith) m) (by positivity) (by positivity)
  obtain ⟨A, B, hA, hB, vb⟩ := vacuum_potential_class_fischer (fun m => C.opticalClass (m + 2))
    (vacuum_requested_difference n a p C) M G hM hG (fun m => by
      obtain ⟨h, hi, hm⟩ := pot m
      exact ⟨h, hi, fun x hx i j => (hm x hx i j).trans (jp m)⟩)
    (fun m i j => ⟨((diff p hp n C H D hH hD bnd m i j).1).trans (fd m),
      ((diff p hp n C H D hH hD bnd m i j).2).trans (fd m)⟩)
  obtain ⟨K, T, hK, hT, lift⟩ := fixed_class_lift_parent_estimate P C_5_poly_pderiv_hom R r δ wide gap pos
  refine ⟨K * T ^ 2 * A, T * B, by positivity, ?_⟩
  intro m i j w hw
  obtain ⟨v, cover, bound⟩ := vb m
  have eq : Submodule.Quotient.mk v = opticalTrialClass n a p C m := cover
  change ‖(appendixCFischerMoorePenrosePresentation P C_5_poly_pderiv_hom R).liftCorrection
    (m + 2) (opticalTrialClass n a p C m) i j w‖ ≤ _
  rw [← eq]
  apply (lift (m + 2) v i j w hw.1 hw.2.2).trans
  apply (mul_le_mul_of_nonneg_left bound (show 0 ≤ K * T ^ (m + 2) by positivity)).trans_eq
  rw [pow_add, mul_pow]; ring

private theorem ft13_vacuum_corrected_contact_guarded [FT13VacGrowthHyp T_3_1_residue_component_ev_bounds] [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_poly_pderiv_hom] [FT13VacGrowthHyp T_5_symbol_correction] [FT13VacGrowthHyp T_5_trial_ray_derivative] [FT13VacGrowthHyp T_6_3_taylor_coeff_bound] [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] [FT13VacGrowthHyp T_c_3_radial_vacuum] [FT13VacGrowthHyp T_5_ft13_corrected_atlas_core_v1] {k : ℕ} (n : ℕ) (a : GenerationInput k)
    (p : GenerationParam k) (C : GenerationStage (n + 1)) (P : GenerationPresentation)
    (pres : IsGenerationPresentation P) (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (δ r : ℝ) (pos : 0 < δ) (wide : 1 < r) (gap : r < R)
    (input : IsGenerationInput a) (hp : p ∈ a.base)
    (potential : HasVacuumOpticalPotential C) (trial : HasTrialRecordFactorialBound C)
    (good : IsFiniteContactStage C) (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n + 1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      C.point i j z = generationPointFromLog (n + 1) (C.logCoeff i j) i j z)
    (oldAllGauge : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) :
    let L := fixedOpticalWeight n a p C P R
    let H := fun i j z => ∑' m, L m i j z
    ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      let D := addOpticalContactClass n P C H e r
      OpticalContactUpdateLawsIndependent n P C D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, P.independent i j → ∀ w ∈ D.overlap j i,
        HasSum (fun m => P.liftCorrection (m + 2) (opticalTrialClass n a p C m) i j w)
          (D.logCoeff i j (n + 1) w - C.logCoeff i j (n + 1) w)) ∧
      ∀ i j z, z ∈ D.overlap i j → ∀ d,
        HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n + 1) (D.point i j z d - C.point i j z d) (n + 1)) := by
  obtain ⟨M, B, nonneg, growth⟩ :=
    ft13_vacuum_optical_weight_growth n a input p hp C P R r δ wide gap pos potential trial
  exact fixed_corrected_contact_atlas_guarded n a p C P pres R hLift δ r M B pos wide gap.le nonneg
    good within flat points oldAllGauge growth

private theorem ft13_stepCorrectedAtlasCore_of_potential_and_record [FT13VacGrowthHyp T_3_1_residue_component_ev_bounds] [FT13VacGrowthHyp T_3_1_residue_contour_family_radius] [FT13VacGrowthHyp T_3_1_residue_contour_rep_independent] [FT13VacGrowthHyp T_3_1_residue_correspondence] [FT13VacGrowthHyp T_5_double_primitive] [FT13VacGrowthHyp T_5_flat_charts_cocycle] [FT13VacGrowthHyp T_5_jet_coeff_basic] [FT13VacGrowthHyp T_5_poly_pderiv_hom] [FT13VacGrowthHyp T_5_symbol_correction] [FT13VacGrowthHyp T_5_trial_ray_derivative] [FT13VacGrowthHyp T_6_3_taylor_coeff_bound] [FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0}] [FT13VacGrowthHyp T_c_3_radial_vacuum] [FT13VacGrowthHyp T_5_ft13_corrected_atlas_core_v1] {k : ℕ} (n : ℕ)
    (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k)
    (prev : GenerationStage n) (trial : GenerationStage (n + 1))
    (schouten : (m : ℕ) → d5SymTF (m - 2))
    (record : (m : ℕ) → Spinor.FreePlus ℂ (m - 2) × Spinor.FreeMinus ℂ (m - 2))
    (pres : IsGenerationPresentation P) (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (hLift0 : ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0)
    (δ r : ℝ) (pos : 0 < δ) (wide : 1 < r) (gap : r < R)
    (input : IsGenerationInput a) (hp : p ∈ a.base)
    (potential : HasVacuumOpticalPotential
      { trial with
        trialSchouten := schouten,
        trialRecord := record,
        opticalClass := fun m => Submodule.Quotient.mk (schouten m) })
    (trialRec : HasTrialRecordFactorialBound
      { trial with
        trialSchouten := schouten,
        trialRecord := record,
        opticalClass := fun m => Submodule.Quotient.mk (schouten m) })
    (good : IsFiniteContactStage trial)
    (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ trial.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j →
      stagePointJetBody (n + 1) (trial.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      trial.point i j z = generationPointFromLog (n + 1) (trial.logCoeff i j) i j z)
    (oldAllGauge : ∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i))
    (hPrevLow : ∀ i j, P.independent i j → ∀ z ∈ trial.overlap j i, ∀ m, m ≤ n →
      trial.logCoeff i j m z = prev.logCoeff i j m z)
    (hSeed0 : n = 0 →
      (∀ z ∈ trial.overlap (false, false) (true, false),
        trial.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ trial.overlap (false, false) (false, true),
        trial.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))
    (hZero0 : n = 0 → ∀ m,
      -d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
        d5Iota (m + 2)
          ((generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) -
            record (m + 2)) = 0) :
    ∃ (e : ℝ) (D : GenerationStage (n + 1)) (H : K5Chart → K5Chart → P9Pt → ℂ),
      0 < e ∧ e ≤ δ ∧
      (∀ i, D.chart i = k5Tube e r) ∧
      (∀ i j, D.overlap i j = sec5TubeOverlap e r i j) ∧
      (∀ i j, D.overlap i j ⊆ trial.overlap i j) ∧
      (∀ i j, ∀ z ∈ D.overlap i j, (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖)) ∧
      (∀ i j z d, restriction n (D.point i j z d) = restriction n (trial.point i j z d)) ∧
      OpticalContactUpdateLawsIndependent n P trial D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, ∀ z ∈ D.overlap j i,
        HasSum
          (fun m : ℕ => P.liftCorrection (m + 2)
            (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
              d5Iota (m + 2)
                ((if n = 0 then
                  (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                  else 0) - record (m + 2))) i j z)
          (H i j z)) ∧
      -- All 6 clauses of `Sec5StepCorrectedAtlasCore`
      (∀ i j, P.independent i j → ∀ z ∈ D.overlap j i,
        HasSum
          (fun m : ℕ => P.liftCorrection (m + 2)
            (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
              d5Iota (m + 2)
                ((if n = 0 then
                  (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                  else 0) - record (m + 2))) i j z)
          (D.logCoeff i j (n + 1) z - trial.logCoeff i j (n + 1) z)) ∧
      (∀ i j, P.independent i j → ∀ z ∈ D.overlap j i, ∀ m, m ≤ n →
        D.logCoeff i j m z = prev.logCoeff i j m z) ∧
      IsFiniteContactStage D ∧
      (∀ i j, P.independent i j → ∀ z ∈ D.overlap i j, ∀ q,
        D.point i j z q = generationPointFromLog (n + 1) (D.logCoeff i j) i j z q) ∧
      (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (n = 0 →
        (∀ z ∈ D.overlap (false, false) (true, false),
          D.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ D.overlap (false, false) (false, true),
          D.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z)) := by
  let C_corr : GenerationStage (n + 1) :=
    { trial with
      trialSchouten := schouten,
      trialRecord := record,
      opticalClass := fun m => Submodule.Quotient.mk (schouten m) }
  obtain ⟨e, he, hed, laws, hH_cg, hAllGauge, hSumP, hDisp⟩ :=
    ft13_vacuum_corrected_contact_guarded n a p C_corr P pres R hLift δ r pos wide gap input hp
      potential trialRec good within flat points oldAllGauge
  let L := fixedOpticalWeight n a p C_corr P R
  let H := fun i j z => ∑' m, L m i j z
  let D := addOpticalContactClass n P C_corr H e r
  have hsub : ∀ i j, sec5TubeOverlap e r i j ⊆ sec5TubeOverlap δ r i j := fun i j z hz =>
    ⟨⟨hz.1.1.trans_le hed, hz.1.2.1.trans_le hed, hz.1.2.2.1.trans_le hed, hz.1.2.2.2⟩,
     hz.2.1,
     ⟨hz.2.2.1.trans_le hed, hz.2.2.2.1.trans_le hed, hz.2.2.2.2.1.trans_le hed, hz.2.2.2.2.2⟩⟩
  have hov_sub : ∀ i j, D.overlap i j ⊆ trial.overlap i j :=
    fun i j => (hsub i j).trans (within i j)
  have hSumH : ∀ i j, ∀ w ∈ D.overlap j i,
      HasSum
        (fun m : ℕ => P.liftCorrection (m + 2)
          (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
            d5Iota (m + 2)
              ((if n = 0 then
                (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                else 0) - record (m + 2))) i j w)
        (H i j w) := by
    intro i j w hw
    have hback := C_5_flat_charts_cocycle.2.1 j i w hw.2.1
    let z : P9Pt := k5Transition j i w
    have hz : z ∈ D.overlap i j := ⟨hw.2.2, hback.1, hback.2.symm ▸ hw.1⟩
    have hzw : k5Transition i j z = w := hback.2
    have h1_hi : jetCoeff (n + 1) (highestGenerator n) (n + 1) = 1 := by
      simpa [highestGenerator] using (C_5_jet_coeff_basic (n + 1)).2.2.2.2.1 (n + 1) (n + 1) le_rfl
    have hdisp_eq : ∀ d : Fin 5,
        HasSum (fun m => -p81ContactVector (L m i j) w d) (-p81ContactVector (H i j) w d) := by
      intro d
      have htop : jetCoeff (n + 1) (D.point i j z d - C_corr.point i j z d) (n + 1) =
          -p81ContactVector (H i j) w d := by
        rw [laws.2.2.1 i j z hz d, hzw, (C_5_jet_coeff_basic (n + 1)).2.1, h1_hi, mul_one]
      have hs : HasSum (fun m => -p81ContactVector (L m i j) (k5Transition i j z) d)
          (jetCoeff (n + 1) (D.point i j z d - C_corr.point i j z d) (n + 1)) := hDisp i j z hz d
      rwa [hzw, htop] at hs
    have hcomb := ((hdisp_eq 0).add ((hdisp_eq 1).mul_left (w 2))).add ((hdisp_eq 4).mul_left (w 3))
    have hneg := hcomb.mul_left (-1 : ℂ)
    have hlim : (-1 : ℂ) * (-p81ContactVector (H i j) w 0 + w 2 * -p81ContactVector (H i j) w 1 +
        w 3 * -p81ContactVector (H i j) w 4) = H i j w := by
      simp [p81ContactVector]
      ring
    rw [hlim] at hneg
    refine hneg.congr_fun fun m => ?_
    have hm : (-1 : ℂ) * (-p81ContactVector (L m i j) w 0 + w 2 * -p81ContactVector (L m i j) w 1 +
        w 3 * -p81ContactVector (L m i j) w 4) = L m i j w := by
      simp [p81ContactVector]
      ring
    rw [hm]
    change P.liftCorrection (m + 2) (opticalTrialClass n a p C_corr m) i j w =
      fixedOpticalWeight n a p C_corr P R m i j w
    exact (fixedOpticalWeight_eq_guarded n a p C_corr P R hLift e r gap.le m i j hw).symm
  refine ⟨e, D, H, he, hed, fun _ => rfl, fun _ _ => rfl, hov_sub,
    fun i j z hz => tube_overlap_annulus (zero_lt_one.trans wide) i j hz,
    laws.2.2.2.1, laws, hH_cg, hSumH, hSumP, ?_, laws.1,
    fun i j hij z hz q => congrFun (laws.2.1 i j hij z hz) q,
    hAllGauge, ?_⟩
  · intro i j hij z hz m hm
    rw [laws.2.2.2.2.1 i j z m hm]
    exact hPrevLow i j hij z (hov_sub j i hz) m hm
  · intro hn0
    subst hn0
    have hH0 : ∀ i j, ∀ z ∈ D.overlap j i, H i j z = 0 := by
      intro i j z hz
      have hterm : ∀ m, L m i j z = 0 := by
        intro m
        dsimp only [L]
        rw [fixedOpticalWeight_eq_guarded 0 a p C_corr P R hLift e r gap.le m i j hz]
        have hcls0 : opticalTrialClass 0 a p C_corr m = 0 := by
          simpa only [opticalTrialClass, C_corr, ↓reduceIte] using hZero0 rfl m
        rw [hcls0, hLift0 (m + 2) (by omega)]
        rfl
      simp only [H, hterm, tsum_zero]
    have hlog_eq : ∀ i j, ∀ z ∈ D.overlap j i, D.logCoeff i j 1 z = trial.logCoeff i j 1 z := by
      intro i j z hz
      by_cases hij : P.independent i j
      · have hadd := laws.2.2.2.2.2.1 i j hij z
        change D.logCoeff i j 1 z = trial.logCoeff i j 1 z + H i j z at hadd
        rw [hH0 i j z hz, add_zero] at hadd
        exact hadd
      · simp [D, addOpticalContactClass, sec5RepairFromCochain, C_corr, hij]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [hlog_eq _ _ z hz]
      exact (hSeed0 rfl).1 z (hov_sub (false, false) (true, false) hz)
    · rw [hlog_eq _ _ z hz]
      exact (hSeed0 rfl).2 z (hov_sub (false, false) (false, true) hz)

@[expose] public section

theorem S_5_ft13_vacuum_growth_v1_v2
    (h_1 : T_3_1_residue_component_ev_bounds)
    (h_2 : T_3_1_residue_contour_family_radius)
    (h_3 : T_3_1_residue_contour_rep_independent)
    (h_4 : T_3_1_residue_correspondence)
    (h_5 : T_5_double_primitive)
    (h_6 : T_5_flat_charts_cocycle)
    (h_7 : T_5_jet_coeff_basic)
    (h_8 : T_5_poly_pderiv_hom)
    (h_9 : T_5_symbol_correction)
    (h_10 : T_5_trial_ray_derivative)
    (h_11 : T_6_3_taylor_coeff_bound)
    (h_12 : T_c_1_ray_moore_penrose)
    (h_13 : T_c_3_radial_vacuum)
    (h_14 : T_5_ft13_corrected_atlas_core_v1) :
    T_5_ft13_vacuum_growth_v1 := by
  have : FT13VacGrowthHyp T_3_1_residue_component_ev_bounds := ⟨h_1⟩
  have : FT13VacGrowthHyp T_3_1_residue_contour_family_radius := ⟨h_2⟩
  have : FT13VacGrowthHyp T_3_1_residue_contour_rep_independent := ⟨h_3⟩
  have : FT13VacGrowthHyp T_3_1_residue_correspondence := ⟨h_4⟩
  have : FT13VacGrowthHyp T_5_double_primitive := ⟨h_5⟩
  have : FT13VacGrowthHyp T_5_flat_charts_cocycle := ⟨h_6⟩
  have : FT13VacGrowthHyp T_5_jet_coeff_basic := ⟨h_7⟩
  have : FT13VacGrowthHyp T_5_poly_pderiv_hom := ⟨h_8⟩
  have : FT13VacGrowthHyp T_5_symbol_correction := ⟨h_9⟩
  have : FT13VacGrowthHyp T_5_trial_ray_derivative := ⟨h_10⟩
  have : FT13VacGrowthHyp T_6_3_taylor_coeff_bound := ⟨h_11⟩
  have : FT13VacGrowthHyp T_c_1_ray_moore_penrose.{0} := ⟨vg_moorePenroseTypeZero h_12⟩
  have : FT13VacGrowthHyp T_c_3_radial_vacuum := ⟨h_13⟩
  have : FT13VacGrowthHyp T_5_ft13_corrected_atlas_core_v1 := ⟨h_14⟩
  intro k n P a p prev trial schouten record pres R _ hLift hLift0 δ r pos wide gap input hp potential trialRec good within flat points oldAllGauge hPrevLow hSeed0 hZero0
  exact ft13_stepCorrectedAtlasCore_of_potential_and_record n P a p prev trial schouten record pres R hLift hLift0 δ r pos wide gap input hp potential trialRec good within flat points oldAllGauge hPrevLow hSeed0 hZero0

end

end ProjectiveTwistorEinsteinGerms.Cards

end
