module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s4_of_zero_seed_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_raw_record_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_vacuum_growth_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_trial_potential_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualFullRiemannJets ActualMetricCovariantSlotCommutator MultiParameterNativeJets Amplitude Metric Matrix Filter Set
open scoped NNReal Topology BigOperators

private class FT14StepS4Hyp (P : Prop) : Prop where
  out : P

private abbrev C_5_poly_pderiv_hom [FT14StepS4Hyp T_5_poly_pderiv_hom] : T_5_poly_pderiv_hom := FT14StepS4Hyp.out (P := T_5_poly_pderiv_hom)
private abbrev C_6_3_taylor_coeff_bound [FT14StepS4Hyp T_6_3_taylor_coeff_bound] : T_6_3_taylor_coeff_bound := FT14StepS4Hyp.out (P := T_6_3_taylor_coeff_bound)
private abbrev C_c_5_trial_raw_record_bound [FT14StepS4Hyp T_c_5_trial_raw_record_bound] : T_c_5_trial_raw_record_bound := FT14StepS4Hyp.out (P := T_c_5_trial_raw_record_bound)
private abbrev ft13_stepCorrectedAtlasCore_of_potential_and_record [FT14StepS4Hyp T_5_ft13_vacuum_growth_v1] [FT14StepS4Hyp T_5_poly_pderiv_hom]
    {k : ℕ} (n : ℕ) (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k)
    (prev : GenerationStage n) (trial : GenerationStage (n + 1))
    (schouten : (m : ℕ) → d5SymTF (m - 2))
    (record : (m : ℕ) → Spinor.FreePlus ℂ (m - 2) × Spinor.FreeMinus ℂ (m - 2))
    (pres : IsGenerationPresentation P) (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (hLift0 : ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0)
    (δ r : ℝ) (pos : 0 < δ) (wide : 1 < r) (gap : r < R)
    (input : IsGenerationInput a) (hp : p ∈ a.base)
    (potential : HasVacuumOpticalPotential { trial with trialSchouten := schouten, trialRecord := record, opticalClass := fun m => Submodule.Quotient.mk (schouten m) })
    (trialRec : HasTrialRecordFactorialBound { trial with trialSchouten := schouten, trialRecord := record, opticalClass := fun m => Submodule.Quotient.mk (schouten m) })
    (good : IsFiniteContactStage trial)
    (within : ∀ i j, sec5TubeOverlap δ r i j ⊆ trial.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ r i j → stagePointJetBody (n + 1) (trial.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j, trial.point i j z = generationPointFromLog (n + 1) (trial.logCoeff i j) i j z)
    (oldAllGauge : ∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i))
    (hPrevLow : ∀ i j, P.independent i j → ∀ z ∈ trial.overlap j i, ∀ m, m ≤ n → trial.logCoeff i j m z = prev.logCoeff i j m z)
    (hSeed0 : n = 0 → (∀ z ∈ trial.overlap (false, false) (true, false), trial.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧ (∀ z ∈ trial.overlap (false, false) (false, true), trial.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))
    (hZero0 : n = 0 → ∀ m, -d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) + d5Iota (m + 2) ((generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) - record (m + 2)) = 0) :=
  (FT14StepS4Hyp.out (P := T_5_ft13_vacuum_growth_v1)) n P a p prev trial schouten record pres R C_5_poly_pderiv_hom hLift hLift0 δ r pos wide gap input hp potential trialRec good within flat points oldAllGauge hPrevLow hSeed0 hZero0
private theorem ft14j_jetLift_zero [FT14StepS4Hyp T_5_ft13_repair_gluing_v1] (N : ℕ) (a : JetAlgebra N) : jetLift N a 0 = residue N a :=
  (FT14StepS4Hyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.1 N a
private theorem ft13_trial_pot_hyp [FT14StepS4Hyp T_5_ft13_trial_potential_v1] :
    FT13TrialOpticalPotentialSpec :=
  (FT14StepS4Hyp.out (P := T_5_ft13_trial_potential_v1))
private theorem ft14_mainPresentation_s4_inputs [FT14StepS4Hyp T_5_ft14_fixed_presentation_v1] :
    IsGenerationPresentation ft14MainPresentation ∧
    IsFixedSec5CochainOperations ft14MainPresentation ∧
    ft14MainPresentation.repair 0 = 0 ∧
    (∀ lower : C1HomogeneousPartial,
      ft14MainPresentation.liftCorrection =
        (appendixCGuardedC1Presentation ft14MainPresentation lower 3).liftCorrection) ∧
    ∀ m, 2 ≤ m → ft14MainPresentation.liftCorrection m 0 = 0 :=
  (FT14StepS4Hyp.out (P := T_5_ft14_fixed_presentation_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem sca_raised_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (a b c m : Index) :
    AnalyticAt ℂ
      (fun y : ℂ × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem sca_riemann_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero =>
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun m _ => (reg _ m).fun_mul (sca_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih
      (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem sca_trace_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationEinsteinTrace (g y.1) y.2) u := by
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a b).fun_mul
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact sca_riemann_joint g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

private theorem sca_compact_finset_norm_bound {ι : Type*} [Fintype ι] {S : Set (ℂ × Point)}
    (hK : IsCompact S) (hNe : S.Nonempty) (F : ι → ℂ × Point → ℂ)
    (hC : ∀ i, ContinuousOn (F i) S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ S, ‖F i z‖ ≤ B := by
  have h1 : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ S, ‖F i z‖ ≤ b := fun i => by
    obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hNe (hC i).norm
    exact ⟨‖F i z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
  choose b hb0 hble using h1
  refine ⟨∑ i : ι, b i, Finset.sum_nonneg fun i _ => hb0 i, fun i z hz => ?_⟩
  exact (hble i z hz).trans (Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i))

private theorem sca_germRecord_analyticAt (g : ℂ → MetricField) (e : ℂ)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) (e, 0))
    (det : (g e 0).det ≠ 0) (r i j : ℕ) :
    AnalyticAt ℂ
      (fun t => residuePlusComp r (germPlusRecord (generationEinsteinTrace (g t) 0) (g t) r) i j) e ∧
    AnalyticAt ℂ
      (fun t => residueMinusComp r (germMinusRecord (generationEinsteinTrace (g t) 0) (g t) r) i j) e := by
  let J : ℂ → HighestCurvature.Jet r := fun t =>
    FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (riemannJet (g t)) 0) -
      FiniteCurvature.scalarJet r (generationEinsteinTrace (g t) 0)
  have hslice : AnalyticAt ℂ (fun t : ℂ => (t, (0 : Point))) e :=
    analyticAt_id.prod analyticAt_const
  have htr : AnalyticAt ℂ (fun t => generationEinsteinTrace (g t) 0) e :=
    AnalyticAt.comp (g := fun y : ℂ × Point => generationEinsteinTrace (g y.1) y.2)
      (f := fun t : ℂ => (t, (0 : Point))) (sca_trace_joint g (e, 0) reg det) hslice
  have hJ : ∀ v a b c d, AnalyticAt ℂ (fun t => J t v a b c d) e := fun v a b c d => by
    have h1 : AnalyticAt ℂ (fun t =>
        FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (riemannJet (g t)) 0) v a b c d) e := by
      have heq : (fun t =>
          FiniteCurvature.atOrderJet r
            (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
              (riemannJet (g t)) 0) v a b c d) =
          fun t => riemannJet (g t) r 0 (Sum.elim v ![a, b, c, d]) := funext fun t => by
        simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
          TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
          LinearEquiv.refl_apply, FrameContraction.transform_identity]
      rw [heq]
      exact AnalyticAt.comp
        (g := fun y : ℂ × Point => riemannJet (g y.1) r y.2 (Sum.elim v ![a, b, c, d]))
        (f := fun t : ℂ => (t, (0 : Point)))
        (sca_riemann_joint g (e, 0) reg det r (Sum.elim v ![a, b, c, d])) hslice
    have h2 : AnalyticAt ℂ
        (fun t => FiniteCurvature.scalarJet r (generationEinsteinTrace (g t) 0) v a b c d) e := by
      cases r with
      | zero =>
        change AnalyticAt ℂ (fun t =>
          (generationEinsteinTrace (g t) 0 / 3) *
            (metric a d * metric b c - metric b d * metric a c)) e
        exact htr.div_const.fun_mul analyticAt_const
      | succ r' =>
        change AnalyticAt ℂ (fun _ => (0 : ℂ)) e
        exact analyticAt_const
    exact h1.fun_sub h2
  constructor
  · unfold residuePlusComp
    split_ifs with h
    · let a : Fin ((r + 4) + 1) := ⟨i, Nat.lt_succ_of_le h.1⟩
      let b : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le h.2⟩
      have heq : (fun t => Spinor.mixedComponent ℂ (r + 4) r a b
            (germPlusRecord (generationEinsteinTrace (g t) 0) (g t) r)) =
          fun t => (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
            ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
              -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
                epsilonUpper a' b' * epsilonUpper c' d' *
                  J t (fun k => (HighestSpinor.canonical a (σ (Sum.inl k)),
                      Spinor.canonicalSlots b (τ k)))
                    (HighestSpinor.canonical a (σ (Sum.inr 0)), a')
                    (HighestSpinor.canonical a (σ (Sum.inr 1)), b')
                    (HighestSpinor.canonical a (σ (Sum.inr 2)), c')
                    (HighestSpinor.canonical a (σ (Sum.inr 3)), d') := funext fun t => by
        change Spinor.mixedComponent ℂ (r + 4) r a b (HighestCurvature.plusInput (J t)) = _
        rw [← FiniteCurvature.coefficientMap_projection_plus (J t) (a, b),
          FiniteCurvature.coefficientMap_projection]
        rfl
      rw [heq]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun τ _ =>
          analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
              Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
                Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
                  analyticAt_const.fun_mul (hJ _ _ _ _ _)))
    · exact analyticAt_const
  · unfold residueMinusComp
    split_ifs with h
    · let a : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le h.1⟩
      let b : Fin ((r + 4) + 1) := ⟨j, Nat.lt_succ_of_le h.2⟩
      have heq : (fun t => Spinor.mixedComponent ℂ r (r + 4) a b
            (germMinusRecord (generationEinsteinTrace (g t) 0) (g t) r)) =
          fun t => (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
            ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
              -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
                epsilonUpper a' b' * epsilonUpper c' d' *
                  J t (fun k => (Spinor.canonicalSlots a (τ k),
                      HighestSpinor.canonical b (σ (Sum.inl k))))
                    (a', HighestSpinor.canonical b (σ (Sum.inr 0)))
                    (b', HighestSpinor.canonical b (σ (Sum.inr 1)))
                    (c', HighestSpinor.canonical b (σ (Sum.inr 2)))
                    (d', HighestSpinor.canonical b (σ (Sum.inr 3))) := funext fun t => by
        change Spinor.mixedComponent ℂ r (r + 4) a b (HighestCurvature.minusInput (J t)) = _
        rw [← FiniteCurvature.coefficientMap_projection_minus (J t) (b, a),
          FiniteCurvature.coefficientMap_projection]
        rfl
      rw [heq]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun τ _ =>
          analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
              Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
                Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
                  analyticAt_const.fun_mul (hJ _ _ _ _ _)))
    · exact analyticAt_const

private theorem ft13_trial_record_factorial_bound [FT14StepS4Hyp T_6_3_taylor_coeff_bound] [FT14StepS4Hyp T_c_5_trial_raw_record_bound] (n : ℕ) (g : ℂ → MetricField)
    (reg : ∀ a b, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 a b) (0, 0))
    (det : (g 0 0).det ≠ 0)
    (record : (m : ℕ) → D5W m)
    (hRecRead : ∀ r i j,
      residuePlusComp r (record (r + 2)).1 i j =
        ampTaylorCoeff (fun ε =>
          residuePlusComp r (germPlusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j) (n + 1) ∧
      residueMinusComp r (record (r + 2)).2 i j =
        ampTaylorCoeff (fun ε =>
          residueMinusComp r (germMinusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j) (n + 1)) :
    ∃ H D : ℝ, 0 ≤ H ∧ 0 ≤ D ∧ ∀ r i j,
      ‖residuePlusComp r (record (r + 2)).1 i j‖ ≤ (r.factorial : ℝ) * H * D ^ r ∧
      ‖residueMinusComp r (record (r + 2)).2 i j‖ ≤ (r.factorial : ℝ) * H * D ^ r := by
  have hnear : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      (∀ a b, AnalyticAt ℂ (fun w : ℂ × Point => g w.1 w.2 a b) z) ∧ (g z.1 z.2).det ≠ 0 :=
    (Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (reg a b).eventually_analyticAt).and
      ((AnalyticMatrixInverse.analyticAt_det (fun w : ℂ × Point => g w.1 w.2) reg).continuousAt.eventually_ne det)
  obtain ⟨R₀, hR₀, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hRR₀ : R < R₀ := half_lt_self hR₀
  let Kset : Set (ℂ × Point) := closedBall (0 : ℂ) R ×ˢ closedBall (0 : Point) R
  have hKsub : ∀ z ∈ Kset,
      (∀ a b, AnalyticAt ℂ (fun w : ℂ × Point => g w.1 w.2 a b) z) ∧ (g z.1 z.2).det ≠ 0 := by
    intro z hz
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1) hRR₀)
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) hRR₀)
  have hKcomp : IsCompact Kset :=
    (isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : Point) R)
  have hKne : Kset.Nonempty := ⟨(0, 0), mem_closedBall_self hR.le, mem_closedBall_self hR.le⟩
  obtain ⟨M, hM, hMbd⟩ := sca_compact_finset_norm_bound hKcomp hKne
    (fun (v : Slots 0 → Index) (z : ℂ × Point) => riemannJet (g z.1) 0 z.2 v)
    (fun v z hz => (sca_riemann_joint g z (hKsub z hz).1 (hKsub z hz).2 0 v).continuousAt.continuousWithinAt)
  obtain ⟨G, hG, hGbd⟩ := sca_compact_finset_norm_bound hKcomp hKne
    (fun (abm : Index × Index × Index) (z : ℂ × Point) =>
      connection (g z.1) (ordinaryMetricInverse (g z.1)) z.2 abm.1 abm.2.1 abm.2.2)
    (fun abm z hz =>
      (GenericAnalyticGeodesic.analyticAt_connection_joint g (hKsub z hz).1 (hKsub z hz).2
        abm.1 abm.2.1 abm.2.2).continuousAt.continuousWithinAt)
  obtain ⟨K, hK, hKbd⟩ := sca_compact_finset_norm_bound hKcomp hKne
    (fun (_ : Unit) (z : ℂ × Point) => generationEinsteinTrace (g z.1) z.2)
    (fun _ z hz => (sca_trace_joint g z (hKsub z hz).1 (hKsub z hz).2).continuousAt.continuousWithinAt)
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  let H₀ : ℝ := M * Real.exp 1 + K
  let D : ℝ := 1 + Real.exp 1 * (R⁻¹ + 16 * G)
  have hH₀ : 0 ≤ H₀ := by positivity
  have hD : 0 ≤ D := by positivity
  refine ⟨H₀ / ρ ^ (n + 1), D, div_nonneg hH₀ (pow_nonneg hρ.le _), hD, fun r i j => ?_⟩
  let Fp : ℂ → ℂ := fun ε =>
    residuePlusComp r (germPlusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j
  let Fm : ℂ → ℂ := fun ε =>
    residueMinusComp r (germMinusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j
  have hAna : ∀ e ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ Fp e ∧ AnalyticAt ℂ Fm e := by
    intro e he
    have heK : (e, (0 : Point)) ∈ Kset :=
      ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp he).trans hρR.le),
       mem_closedBall_self hR.le⟩
    exact sca_germRecord_analyticAt g e (hKsub _ heK).1 (hKsub _ heK).2 r i j
  have hCirc : ∀ e : ℂ, ‖e‖ = ρ →
      ‖Fp e‖ ≤ (r.factorial : ℝ) * H₀ * D ^ r ∧ ‖Fm e‖ ≤ (r.factorial : ℝ) * H₀ * D ^ r := by
    intro e he
    have heR : ‖e‖ ≤ R := he.le.trans hρR.le
    have hK_pt : ∀ x ∈ ball (0 : Point) R, (e, x) ∈ Kset := fun x hx =>
      ⟨mem_closedBall_zero_iff.mpr heR, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx).le⟩
    have hK_e0 : (e, (0 : Point)) ∈ Kset :=
      ⟨mem_closedBall_zero_iff.mpr heR, mem_closedBall_self hR.le⟩
    exact C_c_5_trial_raw_record_bound (g e) (generationEinsteinTrace (g e) 0) R M G K
      hR hM hG (hKbd () (e, 0) hK_e0)
      (fun x hx a b => (hKsub (e, x) (hK_pt x hx)).1 a b |>.comp
        (f := fun y : Point => (e, y)) (analyticAt_const.prod analyticAt_id))
      (fun x hx => (hKsub (e, x) (hK_pt x hx)).2)
      (fun x hx v => hMbd v (e, x) (hK_pt x hx))
      (fun x hx a b m => hGbd (a, b, m) (e, x) (hK_pt x hx))
      r i j
  have hcoeff : ∀ (F : ℂ → ℂ), (∀ e ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ F e) →
      (∀ e : ℂ, ‖e‖ = ρ → ‖F e‖ ≤ (r.factorial : ℝ) * H₀ * D ^ r) →
      ‖ampTaylorCoeff F (n + 1)‖ ≤ (r.factorial : ℝ) * (H₀ / ρ ^ (n + 1)) * D ^ r := by
    intro F hF hFb
    have hb := C_6_3_taylor_coeff_bound ℂ F ρ ((r.factorial : ℝ) * H₀ * D ^ r) hρ
      (fun e he => (hF e (ball_subset_closedBall he)).differentiableAt.differentiableWithinAt)
      (fun e he => (hF e he).continuousAt.continuousWithinAt) hFb (n + 1)
    exact hb.trans_eq (by ring)
  rw [(hRecRead r i j).1, (hRecRead r i j).2]
  exact ⟨hcoeff Fp (fun e he => (hAna e he).1) (fun e he => (hCirc e he).1),
    hcoeff Fm (fun e he => (hAna e he).2) (fun e he => (hCirc e he).2)⟩

private theorem ft13_stepCorrectedAtlas_of_metric [FT14StepS4Hyp T_5_poly_pderiv_hom] [FT14StepS4Hyp T_6_3_taylor_coeff_bound] [FT14StepS4Hyp T_c_5_trial_raw_record_bound] [FT14StepS4Hyp T_5_ft13_vacuum_growth_v1]
    (hPotSpec : FT13TrialOpticalPotentialSpec)
    {k : ℕ} (n : ℕ)
    (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k)
    (prev : GenerationStage n) (trial : GenerationStage (n + 1))
    (g : ℂ → MetricField)
    (hReg : ∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 a₁ b₁) (0, 0))
    (hDet : (g 0 0).det ≠ 0)
    (schouten : (m : ℕ) → d5SymTF (m - 2))
    (hSchouten : ∀ r a₁ b₁ v,
      MvPolynomial.eval v ((schouten (r + 2)).1 a₁ b₁) =
        ampTaylorCoeff (fun ε =>
          ampTaylorCoeff (fun t : ℂ =>
            generationTraceFreeSchouten (g ε) (t • v) a₁ b₁) r) (n + 1))
    (hClosed : ∀ m, 2 ≤ m → d5SymbolD m (Submodule.Quotient.mk (schouten m) : D5Q m) = 0)
    (record : (m : ℕ) → D5W m)
    (hRecRead : ∀ r i j,
      residuePlusComp r (record (r + 2)).1 i j =
        ampTaylorCoeff (fun ε =>
          residuePlusComp r (germPlusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j) (n + 1) ∧
      residueMinusComp r (record (r + 2)).2 i j =
        ampTaylorCoeff (fun ε =>
          residueMinusComp r (germMinusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j) (n + 1))
    (pres : IsGenerationPresentation P) (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (hLift0 : ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0)
    (δ r : ℝ) (pos : 0 < δ) (wide : 1 < r) (gap : r < R)
    (input : IsGenerationInput a) (hp : p ∈ a.base)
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
  have hPot : HasVacuumOpticalPotential
      { trial with
        trialSchouten := schouten,
        trialRecord := record,
        opticalClass := fun m => Submodule.Quotient.mk (schouten m) } :=
    hPotSpec n g hReg hDet schouten hSchouten hClosed
  have hRec : HasTrialRecordFactorialBound
      { trial with
        trialSchouten := schouten,
        trialRecord := record,
        opticalClass := fun m => Submodule.Quotient.mk (schouten m) } :=
    ft13_trial_record_factorial_bound n g hReg hDet record hRecRead
  exact ft13_stepCorrectedAtlasCore_of_potential_and_record n P a p prev trial schouten record
    pres R hLift hLift0 δ r pos wide gap input hp hPot hRec good within flat points
    oldAllGauge hPrevLow hSeed0 hZero0

private theorem ft14s4_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have h := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem ft14s4_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem ft14s4_trialRecord_read (g : ℂ → MetricField) (n r i j : ℕ) :
    residuePlusComp r (trialCoefficientRecord g n r).1 i j = trialPlusCoefficient g n r i j ∧
    residueMinusComp r (trialCoefficientRecord g n r).2 i j = trialMinusCoefficient g n r i j := by
  constructor
  · by_cases h : i ≤ r + 4 ∧ j ≤ r
    · simpa only [residuePlusComp, h, and_self, ↓reduceDIte, trialCoefficientRecord] using
        Spinor.mixedComponent_inverse ℂ (r + 4) r (fun ij => trialPlusCoefficient g n r ij.1 ij.2)
          ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
    · simp [residuePlusComp, trialPlusCoefficient, h, ampTaylorCoeff]
  · by_cases h : i ≤ r ∧ j ≤ r + 4
    · simpa only [residueMinusComp, h, and_self, ↓reduceDIte, trialCoefficientRecord] using
        Spinor.mixedComponent_inverse ℂ r (r + 4) (fun ij => trialMinusCoefficient g n r ij.1 ij.2)
          ⟨i, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
    · simp [residueMinusComp, trialMinusCoefficient, h, ampTaylorCoeff]

private theorem ft14_stepS4Supply_of_correctedAtlas [FT14StepS4Hyp T_5_poly_pderiv_hom] [FT14StepS4Hyp T_5_ft13_repair_gluing_v1]
    (hAtlas : FT14StepCorrectedAtlasSpec)
    (hPotSpec : FT13TrialOpticalPotentialSpec)
    {k : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P)
    (hRep0 : P.repair 0 = 0)
    (R : ℝ≥0)
    (hLift : P.liftCorrection = (appendixCGuardedC1Presentation P C_5_poly_pderiv_hom R).liftCorrection)
    (hLift0 : ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0)
    (a : GenerationInput k) (hIn : IsGenerationInput a)
    (hZeroSeed : FT14ZeroSeedClassSpec P (R : ℝ) a) :
    FT14StepS4Supply P (R : ℝ) a := by
  intro p hp N C R_prev hInv δ r zeroLift trial D_trial r_pt_t r_dir_t ρ₀_t T
    hδ hr1 hrG hTrCh hTrOv hTrCG hD0 hRep hGraph_t hRestr_t hNorm4_t hResPt g_trial hT_can
    _hSchZero hSchRead
  have hr_pt_pos : 0 < r_pt_t := hGraph_t.2.2.1
  have hT_pr : T.pointRadius = r_pt_t := hT_can.1
  have hT_raw : T.lift.rawMetric = g_trial := hT_can.2.2.2.2.2.2.1
  have hT_sr := hT_can.2.2.2.2.2.2.2.2.2.1
  have hT_flat := hT_can.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hReg : ∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × Point => g_trial z.1 z.2 a₁ b₁) (0, 0) := by
    intro a₁ b₁
    have h0 := (hT_sr.2.2.2.1 0 (by rw [hT_pr]; exact mem_ball_self hr_pt_pos)).2 a₁ b₁
    rwa [hT_raw] at h0
  have hDet : (g_trial 0 0).det ≠ 0 := by
    have hd0 : ft4LiftedDensity C 0 0 = 1 := by
      show jetLift (N + 1) (jetCoeffLift N (C.density 0)) 0 = 1
      rw [ft14j_jetLift_zero, ft14s4_residue_jetCoeffLift, hInv.2.2.1.self_of_nhds]
    have hg0 : g_trial 0 0 = FixedTangent.metric := by
      have h := hT_flat 0 (mem_ball_self hr_pt_pos) (by rw [hd0, one_pow])
      rwa [hT_raw] at h
    rw [hg0]
    exact ft14s4_metric_det_ne_zero
  have hSchouten : ∀ r' a₁ b₁ v,
      MvPolynomial.eval v ((ft3TrialSchoutenOf N g_trial (r' + 2)).1 a₁ b₁) =
        ampTaylorCoeff (fun ε =>
          ampTaylorCoeff (fun t : ℂ =>
            generationTraceFreeSchouten (g_trial ε) (t • v) a₁ b₁) r') (N + 1) :=
    fun r' a₁ b₁ v => (hSchRead (r' + 2) (by omega)).1 a₁ b₁ v
  have hClosed : ∀ m, 2 ≤ m →
      d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0 :=
    fun m hm => (hSchRead m hm).2
  have hRecRead : ∀ r' i j,
      residuePlusComp r' (trialCoefficientRecord g_trial (N + 1) (r' + 2 - 2)).1 i j =
        ampTaylorCoeff (fun ε =>
          residuePlusComp r' (germPlusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r') i j) (N + 1) ∧
      residueMinusComp r' (trialCoefficientRecord g_trial (N + 1) (r' + 2 - 2)).2 i j =
        ampTaylorCoeff (fun ε =>
          residueMinusComp r' (germMinusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) r') i j) (N + 1) :=
    fun r' i j => ft14s4_trialRecord_read g_trial (N + 1) r' i j
  have hwithin : ∀ i j,
      {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ r} ⊆ trial.overlap i j :=
    fun i j => by rw [hTrOv]; exact Subset.rfl
  have hpoints : ∀ i j, P.independent i j →
      ∀ z ∈ {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ r},
        trial.point i j z = generationPointFromLog (N + 1) (trial.logCoeff i j) i j z :=
    fun i j hij z hz => funext fun q => hRep.2.2.2.2.2.2.1 i j hij z (hwithin i j hz) q
  have holdAll : ∀ i j m, trial.logCoeff i j m ∈
      k5CubicGauge {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap j i ∧ k5Transition j i x ∈ k5Tube δ r} :=
    fun i j m => by
      have h := hTrCG i j m
      rwa [hTrOv] at h
  have hPrevLow : ∀ i j, P.independent i j → ∀ z ∈ trial.overlap j i, ∀ m, m ≤ N →
      trial.logCoeff i j m z = C.logCoeff i j m z :=
    fun i j hij z hz m hm => (hRep.2.2.2.2.2.1 i j hij z hz).2 m hm
  have hSeed0 : N = 0 →
      (∀ z ∈ trial.overlap (false, false) (true, false),
        trial.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ trial.overlap (false, false) (false, true),
        trial.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) := by
    intro hN0
    subst hN0
    have hD0' : D_trial = 0 := hD0 rfl
    have hUnrepSeed := hRep.1.2.2.1 rfl
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h1 := (hRep.2.2.2.2.2.1 (true, false) (false, false) hP.1 z hz).1
      change trial.logCoeff (true, false) (false, false) 1 z =
        zeroLift.logCoeff (true, false) (false, false) 1 z -
          P.repair D_trial (true, false) (false, false) z at h1
      rw [h1, hD0', hRep0]
      simp only [Pi.zero_apply, sub_zero]
      exact hUnrepSeed.1 z hz
    · have h1 := (hRep.2.2.2.2.2.1 (false, true) (false, false) hP.2.1 z hz).1
      change trial.logCoeff (false, true) (false, false) 1 z =
        zeroLift.logCoeff (false, true) (false, false) 1 z -
          P.repair D_trial (false, true) (false, false) z at h1
      rw [h1, hD0', hRep0]
      simp only [Pi.zero_apply, sub_zero]
      exact hUnrepSeed.2 z hz
  have hZero0 : N = 0 → ∀ m,
      -d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
        d5Iota (m + 2)
          ((generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) -
            trialCoefficientRecord g_trial (N + 1) (m + 2 - 2)) = 0 := by
    intro hN0
    subst hN0
    have hD0' : D_trial = 0 := hD0 rfl
    have hRep0' : Sec5StepRepair P a p C
        ⟨{ trial with trialDefect := 0 }, sec5JunkReadout, zeroLift, trial,
          sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
      rwa [hD0'] at hRep
    exact hZeroSeed p hp C R_prev hInv δ r zeroLift trial r_pt_t r_dir_t ρ₀_t T
      hδ hr1 hrG hTrCh hTrOv hTrCG hRep0' hGraph_t hRestr_t hNorm4_t hT_can hSchRead
  obtain ⟨e, D, H, he, hed, hch, hov, hptShift, hH_cg, hSumH, hSumP, hLow, hFin, hPt, hAll, hSeed⟩ :=
    hAtlas hPotSpec N P a p C trial g_trial hReg hDet
      (ft3TrialSchoutenOf N g_trial) hSchouten hClosed
      (fun m => trialCoefficientRecord g_trial (N + 1) (m - 2)) hRecRead
      hP R C_5_poly_pderiv_hom hLift hLift0 δ r hδ hr1 hrG hIn hp hRep.2.1 hwithin hResPt hpoints holdAll
      hPrevLow hSeed0 hZero0
  let next : GenerationStage (N + 1) := { D with trialDefect := D_trial }
  refine ⟨e, next, H, he, hed, funext hch, funext fun i => funext fun j => hov i j, rfl,
    hH_cg, hptShift, fun i j w hw => (hSumH i j w hw).tsum_eq.symm,
    ⟨hSumP, hLow, hFin, hPt, hAll, hSeed⟩⟩

@[expose] public section

theorem S_5_ft14_step_s4_of_zero_seed_v1_v1
    (h_1 : T_5_poly_pderiv_hom)
    (h_2 : T_6_3_taylor_coeff_bound)
    (h_3 : T_c_5_trial_raw_record_bound)
    (h_4 : T_5_ft13_vacuum_growth_v1)
    (h_5 : T_5_ft13_repair_gluing_v1)
    (h_6 : T_5_ft13_trial_potential_v1)
    (h_7 : T_5_ft14_fixed_presentation_v1) :
    T_5_ft14_step_s4_of_zero_seed_v1 := by
  have : FT14StepS4Hyp T_5_poly_pderiv_hom := ⟨h_1⟩
  have : FT14StepS4Hyp T_6_3_taylor_coeff_bound := ⟨h_2⟩
  have : FT14StepS4Hyp T_c_5_trial_raw_record_bound := ⟨h_3⟩
  have : FT14StepS4Hyp T_5_ft13_vacuum_growth_v1 := ⟨h_4⟩
  have : FT14StepS4Hyp T_5_ft13_repair_gluing_v1 := ⟨h_5⟩
  have : FT14StepS4Hyp T_5_ft13_trial_potential_v1 := ⟨h_6⟩
  have : FT14StepS4Hyp T_5_ft14_fixed_presentation_v1 := ⟨h_7⟩
  have hAtlas : FT14StepCorrectedAtlasSpec := by
    intro hPotSpec k n P a p prev trial g hReg hDet schouten hSch hCl record hRec hP R _ hLift hLift0 δ r hδ hr hrR hIn hp hFin hwithin hRes hPts hAll hPrevLow hSeed0 hZero0
    obtain ⟨e, D, H, he, hed, hch, hov, -, -, -, laws, hH_cg, hSumH, hSumP, hLow, hFin', hPt, hAll', hSeed⟩ :=
      ft13_stepCorrectedAtlas_of_metric hPotSpec n P a p prev trial g hReg hDet schouten hSch hCl record hRec hP R hLift hLift0 δ r hδ hr hrR hIn hp hFin hwithin hRes hPts hAll hPrevLow hSeed0 hZero0
    exact ⟨e, D, H, he, hed, hch, hov, laws.2.2.1, hH_cg, hSumH, hSumP, hLow, hFin', hPt, hAll', hSeed⟩
  have hAt3 : ∀ {k : ℕ} {P : GenerationPresentation},
      (IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧ P.repair 0 = 0 ∧
        (∀ lower : C1HomogeneousPartial, P.liftCorrection = (appendixCGuardedC1Presentation P lower 3).liftCorrection) ∧
        ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) →
      ∀ (a : GenerationInput k), IsGenerationInput a →
        FT14ZeroSeedClassSpec P 3 a → FT14StepS4Supply P 3 a := by
    intro k P hProps a hIn hZeroSeed
    have h3 : ((3 : ℝ≥0) : ℝ) = (3 : ℝ) := by norm_num
    have hZS : FT14ZeroSeedClassSpec P ((3 : ℝ≥0) : ℝ) a := by rwa [h3]
    have hS4 := ft14_stepS4Supply_of_correctedAtlas hAtlas ft13_trial_pot_hyp
      hProps.1 hProps.2.2.1 3 (hProps.2.2.2.1 C_5_poly_pderiv_hom) hProps.2.2.2.2 a hIn hZS
    rwa [h3] at hS4
  exact ⟨hAtlas, hAt3, fun a hIn hZS => hAt3 ft14_mainPresentation_s4_inputs a hIn hZS⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
