module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_optical_v1
public import Mathlib.Tactic.NormNum

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter Set
open scoped NNReal Topology BigOperators

private theorem s5_stepS5Supply_of_cores
    (hSym : T_5_symbol_correction)
    (hFt5 : T_5_ft5_nine_density_v1)
    (hDenCore : T_5_ft14_step_s5_density_v1)
    (hOptCore : T_5_ft14_step_s5_optical_v1)
    {k : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P)
    (R : ℝ≥0) (lower : C1HomogeneousPartial)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P lower R).liftCorrection)
    (a : GenerationInput k) :
    FT14StepS5Supply P (R : ℝ) a := by
  intro p _hp N C R_prev hInv δ e r_t r_n zeroLift trial next H
    r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n T
    he he_le hr_n1 hr_n_le hr_tG hle_t hle_n
    _hTrCh _hTrOv _hNextCh hNextOv g_trial hRep hGraph_t hRestr_t _hNorm4_t _hT_can
    hSchZero hSchRead hH_cg hH_pt hH_tsum hS4_core hGraph_n hRestr_n _hNorm4_n
  let Δc : (m : ℕ) → D5C (m + 2) := fun m =>
    -d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
      d5Iota (m + 2)
        ((if N = 0 then
          (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
          else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))
  have hObs : ∀ m : ℕ,
      d5Obstruction (m + 2) (Δc m) =
        -(Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) := by
    intro m
    have hker : (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) ∈
        LinearMap.ker (d5SymbolD (m + 2)) :=
      LinearMap.mem_ker.2 (hSchRead (m + 2) (by omega)).2
    exact ((hSym (m + 2) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hker _).1
  have hH_hasSum : ∀ i j, P.independent i j → ∀ w ∈ next.overlap j i,
      HasSum (fun m : ℕ => P.liftCorrection (m + 2) (Δc m) i j w) (H i j w) := by
    intro i j hij w hw
    have hs := hS4_core.1 i j hij w hw
    have heq : H i j w = next.logCoeff i j (N + 1) w - trial.logCoeff i j (N + 1) w :=
      (hH_tsum i j w hw).trans hs.tsum_eq
    exact heq.symm ▸ hs
  have hr_nG : r_n < (R : ℝ) := hr_n_le.trans_lt hr_tG
  have hRestr_both : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart,
      ∀ q ∈ ball (0 : K5Dir) (min r_dir_t r_dir_n),
        restriction N (next.graph i x q) = restriction N (trial.graph i x q) := by
    intro x hx i q hq
    rw [hRestr_n x hx i q (ball_subset_ball (min_le_right _ _) hq),
      hRestr_t x (ball_subset_ball hle_n hx) i q (ball_subset_ball (min_le_left _ _) hq)]
  have hd_t : ∀ x ∈ ball (0 : MPt) r_pt_n,
      AnalyticAt ℂ (fun p : ℂ × MPt => ft4LiftedDensity C p.1 p.2) (0, x) ∧
      jetTrunc (N + 1) (fun ε => ft4LiftedDensity C ε x) = jetCoeffLift N (C.density x) :=
    fun x hx => hFt5.2.2.2.2 hInv.1.1.1 x (ball_subset_ball (hle_n.trans hle_t) hx)
  obtain ⟨den_pre, d_pre, hDen_pre, hFlatDen, hRestrDen, hSchPre, hDen0, hGrad0⟩ :=
    hDenCore P hP R lower hLift C.density (ft4LiftedDensity C) trial next H Δc
      (ft3TrialSchoutenOf N g_trial) he hr_n1 hr_nG hle_n hNextOv hRep.2.2.1
      hGraph_t hGraph_n hRestr_both hd_t hInv.2.2.1 hSchZero hSchRead hObs
      hH_cg hH_pt hH_hasSum
  refine ⟨den_pre, d_pre, hDen_pre, hFlatDen, hRestrDen, hSchPre, hDen0, hGrad0, ?_⟩
  exact hOptCore next den_pre d_pre hP hGraph_n hDen_pre hSchPre

@[expose] public section

theorem S_5_ft14_step_s5_unconditional_v1_v1
    (h1 : T_5_poly_pderiv_hom)
    (h2 : T_5_symbol_correction)
    (h3 : T_5_ft5_nine_density_v1)
    (h4 : T_5_ft14_fixed_presentation_v1)
    (h5 : T_5_ft14_step_s5_density_v1)
    (h6 : T_5_ft14_step_s5_optical_v1) :
    T_5_ft14_step_s5_unconditional_v1 := by
  have hAtThree : ∀ {k : ℕ} {P : GenerationPresentation},
      (IsGenerationPresentation P ∧
        IsFixedSec5CochainOperations P ∧
        P.repair 0 = 0 ∧
        (∀ lower : C1HomogeneousPartial,
          P.liftCorrection = (appendixCGuardedC1Presentation P lower 3).liftCorrection) ∧
        ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) →
      ∀ (a : GenerationInput k), FT14StepS5Supply P 3 a := by
    intro k P hProps a
    have h3_eq : ((3 : ℝ≥0) : ℝ) = (3 : ℝ) := by norm_num
    have hS5 := s5_stepS5Supply_of_cores h2 h3 h5 h6 hProps.1 3 h1 (hProps.2.2.2.1 h1) a
    rwa [h3_eq] at hS5
  refine ⟨fun hP R lower hLift a => s5_stepS5Supply_of_cores h2 h3 h5 h6 hP R lower hLift a,
    hAtThree, ?_⟩
  intro k a
  exact hAtThree h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a

end

end ProjectiveTwistorEinsteinGerms.Cards

end
