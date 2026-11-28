module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_s4_uniform_sources_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_corrected_atlas_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_light_stage_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_trial_schouten_zero_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_schouten_eta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_exact_sequence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_explicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_raw_record_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Proof of Block I-A Card A5a (`S_5_9_family_s4_uniform_sources_v1_v1`)

Builds parameter-uniform trial canonical readout, stored trial Schouten polynomials, trial free
records, uniform optical potential growth `(L_pot, J_pot)`, uniform record factorial growth
`(H_rec, D_rec)`, and joint `(p, w)`-holomorphicity of `fixedOpticalWeight ... m i j w` on
`V' ×ˢ supplementTubeOverlap δ_t r_t j i`, with zero Cartan witness `W` dependencies.
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualSpinTaylor
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets
  Amplitude Metric Matrix Filter Set MvPolynomial
open scoped NNReal Topology BigOperators Matrix

private class P59A5aCtx : Prop where
  f_hHolo : T_5_9_family_holo_tools_v1
  f_hCRad : T_3_1_residue_contour_family_radius
  f_hCAC : T_5_ft13_corrected_atlas_core_v1
  f_hGlue : T_5_ft13_repair_gluing_v1
  f_hRead : T_5_ft14_light_stage_readout_v1
  f_hSch0 : T_5_ft14_trial_schouten_zero_v1
  f_hTSch : T_5_ft3_trial_schouten_v1
  f_hJBasic : T_5_jet_coeff_basic
  f_hJTr : T_5_jet_coeff_truncate
  f_hJLift : T_5_jet_lift
  f_hPDeriv : T_5_poly_pderiv_hom
  f_hPEta : T_5_poly_schouten_eta
  f_hSymEx : T_5_symbol_exact_sequence
  f_hTCB : T_6_3_taylor_coeff_bound
  f_hAmp : T_6_amp_coeff_spatial_deriv
  f_hJTrunc : T_6_jet_coeff_trunc_formula
  f_hTrLift : T_6_jet_trunc_lift
  f_hFixL : T_c_1_fixed_lift
  f_hPotEx : T_c_1_potential_explicit
  f_hSpRev : T_c_1_spatial_radial_eval
  f_hRecBd : T_c_5_trial_raw_record_bound
  f_hIntFd : T_holo_interval_integral_fderiv
  f_hOsg : T_holo_osgood

private abbrev hHolo [h : P59A5aCtx] : T_5_9_family_holo_tools_v1 := h.f_hHolo
private abbrev hCRad [h : P59A5aCtx] : T_3_1_residue_contour_family_radius := h.f_hCRad
private abbrev hCAC [h : P59A5aCtx] : T_5_ft13_corrected_atlas_core_v1 := h.f_hCAC
private abbrev hGlue [h : P59A5aCtx] : T_5_ft13_repair_gluing_v1 := h.f_hGlue
private abbrev hRead [h : P59A5aCtx] : T_5_ft14_light_stage_readout_v1 := h.f_hRead
private abbrev hSch0 [h : P59A5aCtx] : T_5_ft14_trial_schouten_zero_v1 := h.f_hSch0
private abbrev hTSch [h : P59A5aCtx] : T_5_ft3_trial_schouten_v1 := h.f_hTSch
private abbrev hJBasic [h : P59A5aCtx] : T_5_jet_coeff_basic := h.f_hJBasic
private abbrev hJTr [h : P59A5aCtx] : T_5_jet_coeff_truncate := h.f_hJTr
private abbrev hJLift [h : P59A5aCtx] : T_5_jet_lift := h.f_hJLift
private abbrev hPDeriv [h : P59A5aCtx] : T_5_poly_pderiv_hom := h.f_hPDeriv
private abbrev hPEta [h : P59A5aCtx] : T_5_poly_schouten_eta := h.f_hPEta
private abbrev hSymEx [h : P59A5aCtx] : T_5_symbol_exact_sequence := h.f_hSymEx
private abbrev hTCB [h : P59A5aCtx] : T_6_3_taylor_coeff_bound := h.f_hTCB
private abbrev hAmp [h : P59A5aCtx] : T_6_amp_coeff_spatial_deriv := h.f_hAmp
private abbrev hJTrunc [h : P59A5aCtx] : T_6_jet_coeff_trunc_formula := h.f_hJTrunc
private abbrev hTrLift [h : P59A5aCtx] : T_6_jet_trunc_lift := h.f_hTrLift
private abbrev hFixL [h : P59A5aCtx] : T_c_1_fixed_lift := h.f_hFixL
private abbrev hPotEx [h : P59A5aCtx] : T_c_1_potential_explicit := h.f_hPotEx
private abbrev hSpRev [h : P59A5aCtx] : T_c_1_spatial_radial_eval := h.f_hSpRev
private abbrev hRecBd [h : P59A5aCtx] : T_c_5_trial_raw_record_bound := h.f_hRecBd
private abbrev hIntFd [h : P59A5aCtx] : T_holo_interval_integral_fderiv := h.f_hIntFd
private abbrev hOsg [h : P59A5aCtx] : T_holo_osgood := h.f_hOsg

/-! ## Section 1: Basic jet, curvature, and joint analyticity helpers -/

private theorem p59a_jetLift_eq_sum [P59A5aCtx]
    (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (hJBasic M).2.2.1 a k hk

private theorem p59a_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem p59a_jetTrunc_lift_succ_eq_restriction
    [P59A5aCtx]
    (N : ℕ) (a : JetAlgebra (N + 1)) :
    jetTrunc N (fun ε => jetLift (N + 1) a ε) = restriction N a := by
  apply (hJBasic N).2.2.2.2.2
  intro k hk
  have hk1 : k ≤ N + 1 := hk.trans (Nat.le_succ N)
  rw [hJTrunc N _ k, ite_eq_left hk]
  have h1 := congrArg (fun x => jetCoeff (N + 1) x k) (hTrLift (N + 1) a)
  rw [hJTrunc (N + 1) _ k, ite_eq_left hk1] at h1
  rw [h1]
  exact ((hJTr N (N + 1) (Nat.le_succ N) a k).trans (ite_eq_left hk)).symm

private theorem p59a_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem p59a_lightConstBundle_analytic {M : ℕ} (C : GenerationStage M) :
    FT14LightBundleAnalytic C ft14LightConstBundle :=
  ⟨fun _ _ _ _ => ⟨analyticAt_const, fun _ _ => analyticAt_const⟩,
   fun _ _ _ _ => ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩⟩

private theorem p59a_trialRecord_read (g : ℂ → MetricField) (n r i j : ℕ) :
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

private theorem p59a_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ
      (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem p59a_riemann_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero =>
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun m _ => (reg _ m).fun_mul (p59a_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih
      (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem p59a_ricci_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact p59a_riemann_joint g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

private theorem p59a_trace_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun y : P × Point => generationEinsteinTrace (g y.1) y.2) u := by
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a b).fun_mul
    (p59a_ricci_joint g u reg det a b)

private theorem p59a_schouten_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationTraceFreeSchouten (g y.1) y.2 a b) u := by
  unfold generationTraceFreeSchouten
  exact ((p59a_ricci_joint g u reg det a b).fun_sub
    ((p59a_trace_joint g u reg det).fun_mul (reg a b))).div_const

private theorem p59a_germRecord_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (u, 0))
    (det : (g u 0).det ≠ 0) (r i j : ℕ) :
    AnalyticAt ℂ
      (fun t => residuePlusComp r (germPlusRecord (generationEinsteinTrace (g t) 0) (g t) r) i j) u ∧
    AnalyticAt ℂ
      (fun t => residueMinusComp r (germMinusRecord (generationEinsteinTrace (g t) 0) (g t) r) i j) u := by
  let J : P → HighestCurvature.Jet r := fun t =>
    FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (riemannJet (g t)) 0) -
      FiniteCurvature.scalarJet r (generationEinsteinTrace (g t) 0)
  have hslice : AnalyticAt ℂ (fun t : P => (t, (0 : Point))) u :=
    analyticAt_id.prod analyticAt_const
  have htr : AnalyticAt ℂ (fun t => generationEinsteinTrace (g t) 0) u :=
    AnalyticAt.comp (g := fun y : P × Point => generationEinsteinTrace (g y.1) y.2)
      (f := fun t : P => (t, (0 : Point))) (p59a_trace_joint g (u, 0) reg det) hslice
  have hJ : ∀ v a b c d, AnalyticAt ℂ (fun t => J t v a b c d) u := fun v a b c d => by
    have h1 : AnalyticAt ℂ (fun t =>
        FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (riemannJet (g t)) 0) v a b c d) u := by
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
        (g := fun y : P × Point => riemannJet (g y.1) r y.2 (Sum.elim v ![a, b, c, d]))
        (f := fun t : P => (t, (0 : Point)))
        (p59a_riemann_joint g (u, 0) reg det r (Sum.elim v ![a, b, c, d])) hslice
    have h2 : AnalyticAt ℂ
        (fun t => FiniteCurvature.scalarJet r (generationEinsteinTrace (g t) 0) v a b c d) u := by
      cases r with
      | zero =>
        change AnalyticAt ℂ (fun t =>
          (generationEinsteinTrace (g t) 0 / 3) *
            (metric a d * metric b c - metric b d * metric a c)) u
        exact htr.div_const.fun_mul analyticAt_const
      | succ _ =>
        change AnalyticAt ℂ (fun _ => (0 : ℂ)) u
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

private theorem p59a_compact_finset_norm_bound {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {K : Set E} (hK : IsCompact K) (F : ι → E → ℂ) (hC : ∀ i, ContinuousOn (F i) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ B := by
  by_cases hne : K.Nonempty
  · have h1 : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ K, ‖F i z‖ ≤ b := fun i => by
      obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hne (hC i).norm
      exact ⟨‖F i z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
    choose b hb0 hble using h1
    refine ⟨∑ i : ι, b i, Finset.sum_nonneg fun i _ => hb0 i, fun i z hz => ?_⟩
    exact (hble i z hz).trans (Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i))
  · exact ⟨0, le_rfl, fun _ z hz => absurd ⟨z, hz⟩ hne⟩

/-! ## Section 2: Fiberwise canonical readout and uniform joint analyticity of `g_trial` -/

private theorem p59a_dTrial_joint_analytic
    [P59A5aCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev) :
    AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => ft4LiftedDensity (S_prev v.1).1 v.2.1 v.2.2)
      (V ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) rPt)) ∧
    ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) rPt, ft4LiftedDensity (S_prev p).1 0 x = 1 := by
  rcases hS with ⟨hV_open, _, _, _, _, _, _, _, _, _, _, _, hDenFlat, _, _, _, _, _, hDenDiff, _, _⟩
  let W : Set (GenerationParam k × ℂ × MPt) := V ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) rPt)
  have hW_open : IsOpen W := hV_open.prod (isOpen_ball.prod isOpen_ball)
  have hdiff : DifferentiableOn ℂ
      (fun v : GenerationParam k × ℂ × MPt =>
        ∑ l ∈ Finset.range (N + 1), jetCoeff N ((S_prev v.1).1.density v.2.2) l * v.2.1 ^ l) W := by
    have hpx : Differentiable ℂ (fun v : GenerationParam k × ℂ × MPt => (v.1, v.2.2)) :=
      differentiable_fst.prodMk
        (differentiable_snd.comp (f := fun v : GenerationParam k × ℂ × MPt => v.2) differentiable_snd)
    have heps : Differentiable ℂ (fun v : GenerationParam k × ℂ × MPt => v.2.1) :=
      differentiable_fst.comp (f := fun v : GenerationParam k × ℂ × MPt => v.2) differentiable_snd
    refine DifferentiableOn.fun_sum fun l hl => ?_
    have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 : DifferentiableOn ℂ
        (fun v : GenerationParam k × ℂ × MPt => jetCoeff N ((S_prev v.1).1.density v.2.2) l) W :=
      fun v hv =>
        DifferentiableWithinAt.comp
          (g := fun u : GenerationParam k × MPt => jetCoeff N ((S_prev u.1).1.density u.2) l)
          (f := fun u : GenerationParam k × ℂ × MPt => (u.1, u.2.2))
          v (hDenDiff l hlN (v.1, v.2.2) ⟨hv.1, hv.2.2⟩) (hpx.differentiableAt.differentiableWithinAt)
          (show MapsTo (fun u : GenerationParam k × ℂ × MPt => (u.1, u.2.2)) W (V ×ˢ ball (0 : MPt) rPt) from
            fun u hu => ⟨hu.1, hu.2.2⟩)
    exact fun v hv => (h1 v hv).mul ((heps.pow l).differentiableAt.differentiableWithinAt)
  have heq : (fun v : GenerationParam k × ℂ × MPt => ft4LiftedDensity (S_prev v.1).1 v.2.1 v.2.2) =
      fun v => ∑ l ∈ Finset.range (N + 1), jetCoeff N ((S_prev v.1).1.density v.2.2) l * v.2.1 ^ l := by
    funext v
    unfold ft4LiftedDensity
    rw [p59a_jetLift_eq_sum (N + 1), Finset.sum_range_succ]
    have htop : jetCoeff (N + 1) (jetCoeffLift N ((S_prev v.1).1.density v.2.2)) (N + 1) = 0 := by
      rw [(hJLift N).2.1, (hJBasic N).2.2.1 _ (N + 1) (Nat.lt_succ_self N)]
    rw [htop, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [(hJLift N).2.1]
  refine ⟨?_, fun p hp x hx => ?_⟩
  · rw [heq]
    exact hOsg (GenerationParam k × ℂ × MPt) W _ hW_open hdiff
  · unfold ft4LiftedDensity
    show jetLift (N + 1) (jetCoeffLift N ((S_prev p).1.density x)) 0 = 1
    rw [p59a_jetLift_eq_sum (N + 1)]
    have h0 : ∑ l ∈ Finset.range (N + 2),
        jetCoeff (N + 1) (jetCoeffLift N ((S_prev p).1.density x)) l * (0 : ℂ) ^ l =
        jetCoeff (N + 1) (jetCoeffLift N ((S_prev p).1.density x)) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0; rw [zero_pow hl0, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [h0, (hJLift N).2.1]
    have hres0 : jetCoeff N ((S_prev p).1.density x) 0 = residue N ((S_prev p).1.density x) := by
      have h := congrArg (residue N) (coefficientPolynomial_represents N ((S_prev p).1.density x))
      rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero] at h
      exact h
    rw [hres0, (hDenFlat p hp x hx).1]

private theorem p59a_gTrial_joint_analytic
    [P59A5aCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {trial : GenerationParam k → GenerationStage (N + 1)}
    (_hV' : IsOpen V') (hVc : IsCompact (closure V')) (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hTr : IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial)
    (hr_pt_le : r_pt_t ≤ rPt) :
    let d_trial : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_trial : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (d_trial p)
    ∃ (V₁ : Set (GenerationParam k)) (η₁ : ℝ),
      IsOpen V₁ ∧ closure V' ⊆ V₁ ∧ IsCompact (closure V₁) ∧ closure V₁ ⊆ V ∧
      0 < η₁ ∧ η₁ ≤ 1 ∧
      (∀ p ∈ V₁, ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) (r_pt_t / 2),
        (g_trial p ε x).det ≠ 0) ∧
      ∀ a₁ b₁ : Index,
        AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
          (V₁ ×ˢ (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) (r_pt_t / 2))) := by
  dsimp only
  have hV_open : IsOpen V := hS.1
  obtain ⟨V₁, hV₁_open, hV'V₁, hV₁V, hV₁_comp⟩ := hHolo.1 hVc hV_open hV'sub
  obtain ⟨hd_ana, hd0⟩ := p59a_dTrial_joint_analytic hS
  have hr_pt_t : 0 < r_pt_t := hTr.2.1
  have hr_dir_t : 1 < r_dir_t := hTr.2.2.1
  have hd_ana' : AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => ft4LiftedDensity (S_prev v.1).1 v.2.1 v.2.2)
      (V ×ˢ (ball (0 : ℂ) 1 ×ˢ ball (0 : MPt) r_pt_t)) :=
    hd_ana.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl (ball_subset_ball hr_pt_le)))
  have hflat_tr : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_t, ∀ q : K5Dir,
      residue (N + 1) ((trial p).graph (false, false) x q) = ft2FlatScalar (false, false) x q :=
    fun p hp x hx q => (hTr.2.2.2.2.1 p hp).2.2.2.2.2.2.2.1 (false, false) x hx q
  obtain ⟨η₁, hη₁_pos, hη₁_le, hdet_all, hg_ana⟩ := hHolo.2.2.2.2.2.2.2
    hV_open hV₁_open hV₁_comp hV₁V (half_pos hr_pt_t) (half_lt_self hr_pt_t) hr_dir_t one_pos
    (hTr.2.2.2.2.2.2 (false, false)) hflat_tr hd_ana'
    (fun p hp x hx => hd0 p hp x (ball_subset_ball hr_pt_le hx))
  refine ⟨V₁, η₁, hV₁_open, hV'V₁, hV₁_comp, hV₁V, hη₁_pos, hη₁_le, fun p hp ε hε x hx => ?_, hg_ana⟩
  obtain ⟨hd_ne, _, hB_ne⟩ := hdet_all p hp ε hε x hx
  unfold ft5RawOfAux trialMetricOfGraph
  rw [Matrix.det_smul, Matrix.det_nonsing_inv]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd_ne))) ?_
  rw [Ring.inverse_eq_inv']
  exact inv_ne_zero hB_ne

private theorem p59a_fiberwise_sources
    [P59A5aCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {trial : GenerationParam k → GenerationStage (N + 1)}
    (hP : IsP59RepairPresentation P)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hTr : IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial)
    (hr_pt_le : r_pt_t ≤ rPt)
    (hRestr : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart,
      ∀ q ∈ ball (0 : K5Dir) r_dir_t,
        restriction N ((trial p).graph i x q) = (S_prev p).1.graph i x q) :
    let trial_d : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
    let d_trial : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_trial : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (d_trial p)
    let schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2) := fun p =>
      ft3TrialSchoutenOf N (g_trial p)
    let record : GenerationParam k → (m : ℕ) → D5W m := fun p m =>
      trialCoefficientRecord (g_trial p) (N + 1) (m - 2)
    ∃ T_read : GenerationParam k → SourceStageReadout,
      ∀ p ∈ V,
        FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t (d_trial p)
          ft14LightConstBundle (T_read p) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
          jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial p ε) x a₁ b₁) = 0) ∧
        (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
          g_trial p q.1 q.2 a₁ b₁ = g_trial p q.1 q.2 b₁ a₁) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), g_trial p 0 x = FixedTangent.metric) ∧
        (∀ m, 2 ≤ m →
          ft3TrialSchoutenReadout N (g_trial p) m (schouten p m) ∧
          d5SymbolD m (Submodule.Quotient.mk (schouten p m) : D5Q m) = 0) ∧
        (∀ r a₁ j : ℕ,
          residuePlusComp r (record p (r + 2)).1 a₁ j =
            ampTaylorCoeff (fun ε => residuePlusComp r
              (germPlusRecord (generationEinsteinTrace (g_trial p ε) 0)
                (g_trial p ε) r) a₁ j) (N + 1) ∧
          residueMinusComp r (record p (r + 2)).2 a₁ j =
            ampTaylorCoeff (fun ε => residueMinusComp r
              (germMinusRecord (generationEinsteinTrace (g_trial p ε) 0)
                (g_trial p ε) r) a₁ j) (N + 1)) := by
  classical
  dsimp only
  obtain ⟨hd_ana, hd0⟩ := p59a_dTrial_joint_analytic hS
  have hr_pt_t : 0 < r_pt_t := hTr.2.1
  have hr_dir_t : 1 < r_dir_t := hTr.2.2.1
  have hEx : ∀ p ∈ V, ∃ T : SourceStageReadout,
      FT14CanonicalReadoutData
        { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
        r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity (S_prev p).1) ft14LightConstBundle T := by
    intro p hp
    have hDen : FT14LightStageDensityHyp
        { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
        r_pt_t (ft4LiftedDensity (S_prev p).1) := by
      intro x hx
      have hx' : x ∈ ball (0 : MPt) rPt := ball_subset_ball hr_pt_le hx
      have hslice : AnalyticAt ℂ (fun q : ℂ × MPt => (p, q.1, q.2)) (0, x) :=
        analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
      refine ⟨(hd_ana (p, 0, x) ⟨hp, mem_ball_self one_pos, hx'⟩).comp hslice, ?_, ?_⟩
      · rw [hd0 p hp x hx']; exact one_ne_zero
      · exact (hTrLift (N + 1) (jetCoeffLift N ((S_prev p).1.density x))).symm
    exact hRead.1 { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
      (ft4LiftedDensity (S_prev p).1) ft14LightConstBundle hP.1 (hTr.2.2.2.2.1 p hp) hDen
      (p59a_lightConstBundle_analytic _)
  let T_read : GenerationParam k → SourceStageReadout := fun p =>
    if hp : p ∈ V then Classical.choose (hEx p hp) else sec5JunkReadout
  refine ⟨T_read, fun p hp => ?_⟩
  have hT_can : FT14CanonicalReadoutData
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
      r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity (S_prev p).1) ft14LightConstBundle (T_read p) := by
    dsimp [T_read]; rw [dite_eq_left hp]; exact Classical.choose_spec (hEx p hp)
  have hT_raw : (T_read p).lift.rawMetric =
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
        (ft4LiftedDensity (S_prev p).1) := hT_can.2.2.2.2.2.2.1
  have hT_sr := hT_can.2.2.2.2.2.2.2.2.2.1
  have hT_sym : ∀ ε x a₁ b₁, (T_read p).lift.rawMetric ε x a₁ b₁ =
      (T_read p).lift.rawMetric ε x b₁ a₁ := hT_can.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_flat : ∀ x ∈ ball (0 : MPt) r_pt_t, ft4LiftedDensity (S_prev p).1 0 x ^ 2 = 1 →
      (T_read p).lift.rawMetric 0 x = FixedTangent.metric := hT_can.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInv := (hS.2.2.2.2.2.2.2.2.1 p hp).1
  have hSchZero : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1) ε) x a₁ b₁) = 0 := by
    have hfA : ∀ j : Fin 9, AnalyticAt ℂ (fun q : ℂ × MPt =>
        ft4GraphLift (trial p).graph q.1 (false, false) q.2
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, 0) := by
      intro j
      let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
      have hqj : qj ∈ ball (0 : K5Dir) r_dir_t :=
        mem_ball_zero_iff.2 ((p59a_grid_norm_le_one j).trans_lt hr_dir_t)
      have hdiff : DifferentiableOn ℂ (fun q : ℂ × MPt =>
          ∑ l ∈ Finset.range (N + 2),
            jetCoeff (N + 1) ((trial p).graph (false, false) q.2 qj) l * q.1 ^ l)
          (Set.univ ×ˢ ball (0 : MPt) r_pt_t) := by
        refine DifferentiableOn.fun_sum fun l hl => ?_
        have hl1 : l ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hmap : Differentiable ℂ (fun q : ℂ × MPt => (p, (q.2, qj))) :=
          (differentiable_const p).prodMk (differentiable_snd.prodMk (differentiable_const qj))
        have h1 : DifferentiableOn ℂ (fun q : ℂ × MPt =>
            jetCoeff (N + 1) ((trial p).graph (false, false) q.2 qj) l)
            (Set.univ ×ˢ ball (0 : MPt) r_pt_t) := fun q hq =>
          DifferentiableWithinAt.comp
            (g := fun u : GenerationParam k × MPt × K5Dir =>
              jetCoeff (N + 1) ((trial u.1).graph (false, false) u.2.1 u.2.2) l)
            (f := fun u : ℂ × MPt => (p, (u.2, qj)))
            q (hTr.2.2.2.2.2.2 (false, false) l hl1 (p, (q.2, qj)) ⟨hp, hq.2, hqj⟩)
            hmap.differentiableAt.differentiableWithinAt
            (show MapsTo (fun u : ℂ × MPt => (p, (u.2, qj))) (Set.univ ×ˢ ball (0 : MPt) r_pt_t)
              (V ×ˢ (ball (0 : MPt) r_pt_t ×ˢ ball (0 : K5Dir) r_dir_t)) from
              fun u hu => ⟨hp, hu.2, hqj⟩)
        exact fun q hq => (h1 q hq).mul ((differentiable_fst.pow l).differentiableAt.differentiableWithinAt)
      have heq : (fun q : ℂ × MPt => ft4GraphLift (trial p).graph q.1 (false, false) q.2 qj) =
          fun q => ∑ l ∈ Finset.range (N + 2),
            jetCoeff (N + 1) ((trial p).graph (false, false) q.2 qj) l * q.1 ^ l :=
        funext fun q => p59a_jetLift_eq_sum (N + 1) _ _
      rw [heq]
      exact hOsg (ℂ × MPt) _ _ (isOpen_univ.prod isOpen_ball) hdiff (0, 0) ⟨trivial, mem_ball_self hr_pt_t⟩
    have hLiftTrunc : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
        jetTrunc N (fun ε => ft4GraphLift (trial p).graph ε (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
        (S_prev p).1.graph (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pt_t)] with x hx j
      have hqj : (![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈
          ball (0 : K5Dir) r_dir_t :=
        mem_ball_zero_iff.2 ((p59a_grid_norm_le_one j).trans_lt hr_dir_t)
      show jetTrunc N (fun ε => jetLift (N + 1) ((trial p).graph (false, false) x _) ε) = _
      rw [p59a_jetTrunc_lift_succ_eq_restriction]
      exact hRestr p hp x hx (false, false) _ hqj
    exact hSch0 (a.label p) (a.input p) (S_prev p).1 (S_prev p).2
      (fun e => ft4GraphLift (trial p).graph e (false, false))
      hInv.1.1 hInv.2.2.2.2.2.1 hInv.2.2.2.2.2.2.1 hInv.2.2.1
      (hInv.2.2.2.1.mono fun x hx q => hx (false, false) q) hfA hLiftTrunc
  have hSym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1) q.1 q.2 a₁ b₁ =
        ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1) q.1 q.2 b₁ a₁ := by
    rw [← hT_raw]; exact Filter.Eventually.of_forall fun q a₁ b₁ => hT_sym q.1 q.2 a₁ b₁
  have hFlat : ∀ᶠ x in 𝓝 (0 : MPt),
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
        (ft4LiftedDensity (S_prev p).1) 0 x = FixedTangent.metric := by
    rw [← hT_raw]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pt_t)] with x hx
    exact hT_flat x hx (by rw [hd0 p hp x (ball_subset_ball hr_pt_le hx), one_pow])
  have hSch : ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N
        (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1)) m
        (ft3TrialSchoutenOf N
          (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
            (ft4LiftedDensity (S_prev p).1)) m) ∧
      d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N
        (ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false))
          (ft4LiftedDensity (S_prev p).1)) m) : D5Q m) = 0 := by
    have h := hTSch N _ (T_read p) hT_sr (by rw [hT_raw]; exact hSchZero)
      (by rw [hT_raw]; exact hSym) (by rw [hT_raw]; exact hFlat)
    rwa [hT_raw] at h
  exact ⟨hT_can, hSchZero, hSym, hFlat, hSch,
    fun r a₁ j => p59a_trialRecord_read _ (N + 1) r a₁ j⟩

/-! ## Section 3: Uniform-in-parameter trial record factorial bound `(H_rec, D_rec)` -/

private theorem p59a_uniform_record_bound
    [P59A5aCtx]
    {k N : ℕ} {V' V₁ : Set (GenerationParam k)} {η₁ r_pt_1 : ℝ}
    {g_trial : GenerationParam k → ℂ → MetricField}
    (hVc : IsCompact (closure V')) (hV'V₁ : closure V' ⊆ V₁)
    (hη₁ : 0 < η₁) (hr_pt_1 : 0 < r_pt_1)
    (hdet : ∀ p ∈ V₁, ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r_pt_1, (g_trial p ε x).det ≠ 0)
    (hga : ∀ a₁ b₁ : Index,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
        (V₁ ×ˢ (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r_pt_1))) :
    ∃ H_rec D_rec : ℝ, 0 ≤ H_rec ∧ 0 ≤ D_rec ∧
      ∀ p ∈ V', ∀ r i j : ℕ,
        ‖residuePlusComp r (trialCoefficientRecord (g_trial p) (N + 1) r).1 i j‖ ≤
          (r.factorial : ℝ) * H_rec * D_rec ^ r ∧
        ‖residueMinusComp r (trialCoefficientRecord (g_trial p) (N + 1) r).2 i j‖ ≤
          (r.factorial : ℝ) * H_rec * D_rec ^ r := by
  let R₀ : ℝ := min η₁ r_pt_1
  have hR₀ : 0 < R₀ := lt_min hη₁ hr_pt_1
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hRR₀ : R < R₀ := half_lt_self hR₀
  let K : Set ((GenerationParam k × ℂ) × Point) :=
    (closure V' ×ˢ closedBall (0 : ℂ) R) ×ˢ closedBall (0 : Point) R
  have hK_comp : IsCompact K :=
    (hVc.prod (isCompact_closedBall (0 : ℂ) R)).prod (isCompact_closedBall (0 : Point) R)
  let gf : GenerationParam k × ℂ → MetricField := fun u => g_trial u.1 u.2
  have hK_reg : ∀ z ∈ K,
      (∀ a b, AnalyticAt ℂ (fun y : (GenerationParam k × ℂ) × Point => gf y.1 y.2 a b) z) ∧
      (gf z.1 z.2).det ≠ 0 := by
    intro z hz
    have hp : z.1.1 ∈ V₁ := hV'V₁ hz.1.1
    have hε : z.1.2 ∈ ball (0 : ℂ) η₁ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.2).trans_lt (hRR₀.trans_le (min_le_left _ _)))
    have hx : z.2 ∈ ball (0 : MPt) r_pt_1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.2).trans_lt (hRR₀.trans_le (min_le_right _ _)))
    have hswap : AnalyticAt ℂ
        (fun y : (GenerationParam k × ℂ) × Point => (y.1.1, (y.1.2, y.2))) z :=
      (analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    exact ⟨fun a b => (hga a b _ ⟨hp, hε, hx⟩).comp hswap, hdet z.1.1 hp z.1.2 hε z.2 hx⟩
  obtain ⟨M, hM, hMbd⟩ := p59a_compact_finset_norm_bound hK_comp
    (fun (v : Slots 0 → Index) (z : (GenerationParam k × ℂ) × Point) => riemannJet (gf z.1) 0 z.2 v)
    (fun v z hz => (p59a_riemann_joint gf z (hK_reg z hz).1 (hK_reg z hz).2 0 v).continuousAt.continuousWithinAt)
  obtain ⟨G, hG, hGbd⟩ := p59a_compact_finset_norm_bound hK_comp
    (fun (abm : Index × Index × Index) (z : (GenerationParam k × ℂ) × Point) =>
      connection (gf z.1) (ordinaryMetricInverse (gf z.1)) z.2 abm.1 abm.2.1 abm.2.2)
    (fun abm z hz =>
      (GenericAnalyticGeodesic.analyticAt_connection_joint gf (hK_reg z hz).1 (hK_reg z hz).2
        abm.1 abm.2.1 abm.2.2).continuousAt.continuousWithinAt)
  obtain ⟨Ktr, hKtr, hKbd⟩ := p59a_compact_finset_norm_bound hK_comp
    (fun (_ : Unit) (z : (GenerationParam k × ℂ) × Point) => generationEinsteinTrace (gf z.1) z.2)
    (fun _ z hz => (p59a_trace_joint gf z (hK_reg z hz).1 (hK_reg z hz).2).continuousAt.continuousWithinAt)
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  let H₀ : ℝ := M * Real.exp 1 + Ktr
  let D : ℝ := 1 + Real.exp 1 * (R⁻¹ + 16 * G)
  have hH₀ : 0 ≤ H₀ := by positivity
  have hD : 0 ≤ D := by positivity
  refine ⟨H₀ / ρ ^ (N + 1), D, div_nonneg hH₀ (pow_nonneg hρ.le _), hD, fun p hp r i j => ?_⟩
  let Fp : ℂ → ℂ := fun ε =>
    residuePlusComp r (germPlusRecord (generationEinsteinTrace (g_trial p ε) 0) (g_trial p ε) r) i j
  let Fm : ℂ → ℂ := fun ε =>
    residueMinusComp r (germMinusRecord (generationEinsteinTrace (g_trial p ε) 0) (g_trial p ε) r) i j
  have hAna : ∀ e ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ Fp e ∧ AnalyticAt ℂ Fm e := by
    intro e he
    have heK : ((p, e), (0 : Point)) ∈ K :=
      ⟨⟨subset_closure hp, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp he).trans hρR.le)⟩,
       mem_closedBall_self hR.le⟩
    have hslice : AnalyticAt ℂ (fun t : ℂ => (p, t)) e := analyticAt_const.prod analyticAt_id
    have hgr := p59a_germRecord_joint gf (p, e) (hK_reg _ heK).1 (hK_reg _ heK).2 r i j
    exact ⟨hgr.1.comp hslice, hgr.2.comp hslice⟩
  have hCirc : ∀ e : ℂ, ‖e‖ = ρ →
      ‖Fp e‖ ≤ (r.factorial : ℝ) * H₀ * D ^ r ∧ ‖Fm e‖ ≤ (r.factorial : ℝ) * H₀ * D ^ r := by
    intro e he
    have heR : ‖e‖ ≤ R := he.le.trans hρR.le
    have hK_pt : ∀ x ∈ ball (0 : Point) R, ((p, e), x) ∈ K := fun x hx =>
      ⟨⟨subset_closure hp, mem_closedBall_zero_iff.mpr heR⟩,
       mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx).le⟩
    have hK_e0 : ((p, e), (0 : Point)) ∈ K :=
      ⟨⟨subset_closure hp, mem_closedBall_zero_iff.mpr heR⟩, mem_closedBall_self hR.le⟩
    exact hRecBd (g_trial p e) (generationEinsteinTrace (g_trial p e) 0) R M G Ktr
      hR hM hG (hKbd () ((p, e), 0) hK_e0)
      (fun x hx a b => ((hK_reg ((p, e), x) (hK_pt x hx)).1 a b).comp
        (f := fun y : Point => ((p, e), y)) (analyticAt_const.prod analyticAt_id))
      (fun x hx => (hK_reg ((p, e), x) (hK_pt x hx)).2)
      (fun x hx v => hMbd v ((p, e), x) (hK_pt x hx))
      (fun x hx a b m => hGbd (a, b, m) ((p, e), x) (hK_pt x hx))
      r i j
  have hcoeff : ∀ (F : ℂ → ℂ), (∀ e ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ F e) →
      (∀ e : ℂ, ‖e‖ = ρ → ‖F e‖ ≤ (r.factorial : ℝ) * H₀ * D ^ r) →
      ‖ampTaylorCoeff F (N + 1)‖ ≤ (r.factorial : ℝ) * (H₀ / ρ ^ (N + 1)) * D ^ r := by
    intro F hF hFb
    have hb := hTCB ℂ F ρ ((r.factorial : ℝ) * H₀ * D ^ r) hρ
      (fun e he => (hF e (ball_subset_closedBall he)).differentiableAt.differentiableWithinAt)
      (fun e he => (hF e he).continuousAt.continuousWithinAt) hFb (N + 1)
    exact hb.trans_eq (by ring)
  rw [(p59a_trialRecord_read (g_trial p) (N + 1) r i j).1,
      (p59a_trialRecord_read (g_trial p) (N + 1) r i j).2]
  exact ⟨hcoeff Fp (fun e he => (hAna e he).1) (fun e he => (hCirc e he).1),
    hcoeff Fm (fun e he => (hAna e he).2) (fun e he => (hCirc e he).2)⟩

/-! ## Section 4: Linearized Ricci potential on uniform ball and uniform `(L_pot, J_pot)` -/

private def p59aFiniteSpatialTaylor (m : ℕ) {f : Point → ℂ} (hf : AnalyticAt ℂ f 0) (p : D5Poly) : Prop :=
  ∀ d : Index →₀ ℕ, d.degree = m → MvPowerSeries.coeff d (taylor f hf) = p.coeff d

private theorem p59a_hom_coeff (m : ℕ) (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

private theorem p59a_hom_mem (m : ℕ) (F : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous m F ∈ d5Hom m := by
  change MvPolynomial.IsHomogeneous (appendixCSpatialHomogeneous m F) m
  intro d hd
  change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = m
  rw [← Finsupp.degree_eq_weight_one]
  by_contra neq
  exact hd (by rw [p59a_hom_coeff, ite_eq_right neq])

private theorem p59a_hom_taylor (m : ℕ) {f : Point → ℂ} (hf : AnalyticAt ℂ f 0) :
    p59aFiniteSpatialTaylor m hf (appendixCSpatialHomogeneous m (taylor f hf)) :=
  fun d hd => by rw [p59a_hom_coeff, ite_eq_left hd]

private def p59aMarkedD (a : Index) (f : Point → ℂ) : Point → ℂ :=
  fun x => fderiv ℂ f x (Pi.single a 1)

private def p59aMarkedLinRicci (F : Point → Index → Index → ℂ) (x : Point) (b c : Index) : ℂ :=
  ∑ a, ∑ d, metricInverse a d * ((1 / 2 : ℂ) *
    (p59aMarkedD a (p59aMarkedD c (fun y => F y b d)) x + p59aMarkedD b (p59aMarkedD d (fun y => F y a c)) x -
      p59aMarkedD a (p59aMarkedD d (fun y => F y b c)) x - p59aMarkedD b (p59aMarkedD c (fun y => F y a d)) x))

private def p59aSeriesLinRicci (T : Index → Index → MvPowerSeries Index ℂ) (b c : Index) :
    MvPowerSeries Index ℂ :=
  ∑ a, ∑ d, metricInverse a d • ((1 / 2 : ℂ) •
    (MvPowerSeries.pderiv a (MvPowerSeries.pderiv c (T b d)) +
      MvPowerSeries.pderiv b (MvPowerSeries.pderiv d (T a c)) -
      MvPowerSeries.pderiv a (MvPowerSeries.pderiv d (T b c)) -
      MvPowerSeries.pderiv b (MvPowerSeries.pderiv c (T a d))))

private def p59aMarkedTraceFree (F : Point → Index → Index → ℂ) : Point → Index → Index → ℂ :=
  fun x a b => F x a b - (1 / 4 : ℂ) * metric a b * ∑ c, ∑ d, metricInverse c d * F x c d

private def p59aPushTensor (Ψ : Matrix (Fin 4) Index ℂ) (H : C1Field) : Point → Index → Index → ℂ :=
  fun x a b => ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 b) * H (Ψ *ᵥ x) kl.1 kl.2

private def p59aMarkedToDiagonal : Matrix (Fin 4) Index ℂ := fun k a =>
  if k = 0 then (if a = (0, 0) ∨ a = (1, 1) then 1 / 2 else 0)
  else if k = 1 then (if a = (0, 0) then -(Complex.I / 2) else if a = (1, 1) then Complex.I / 2 else 0)
  else if k = 2 then (if a = (0, 1) ∨ a = (1, 0) then -(Complex.I / 2) else 0)
  else (if a = (0, 1) then 1 / 2 else if a = (1, 0) then -(1 / 2) else 0)

private def p59aDiagonalToMarked : Matrix Index (Fin 4) ℂ := fun a k =>
  if a = (0, 0) then ![1, Complex.I, 0, 0] k
  else if a = (0, 1) then ![0, 0, Complex.I, 1] k
  else if a = (1, 0) then ![0, 0, Complex.I, -1] k
  else ![1, -Complex.I, 0, 0] k

private def p59aPullTensor (Φ : Matrix Index (Fin 4) ℂ) (S : Point → Index → Index → ℂ) : C1Field :=
  fun y k l => ∑ ad : Index × Index, (Φ ad.1 k * Φ ad.2 l) * S (Φ *ᵥ y) ad.1 ad.2

private def p59aMarkedDiv (S : Point → Index → Index → ℂ) (x : Point) (b : Index) : ℂ :=
  ∑ a, ∑ c, metricInverse a c * p59aMarkedD c (fun y => S y a b) x

private def p59aMarkedTrace (S : Point → Index → Index → ℂ) (x : Point) : ℂ :=
  ∑ a, ∑ b, metricInverse a b * S x a b

private def p59aRadialPrimitive (ω : Index → Point → ℂ) (x : Point) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∑ b, x b * ω b ((s : ℂ) • x)

private def p59aPotentialSource (A : Point → Index → Index → ℂ) (q : Point → ℂ) :
    Point → Index → Index → ℂ :=
  fun x a b => 4 * A x a b + 4 * (q x * metric a b)

private def p59aTrialSchoutenField (g : ℂ → MetricField) (N : ℕ) : Point → Index → Index → ℂ :=
  fun x a b => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g ε) x a b) (N + 1)

private theorem p59a_zero_on_half_ball [P59A5aCtx]
    {R : ℝ} (hR : 0 < R) (f : Point → ℂ) (hf : AnalyticOnNhd ℂ f (ball (0 : Point) R))
    (h : ∀ n, appendixCSpatialHomogeneous n (taylor f (hf 0 (mem_ball_self hR))) = 0) :
    ∀ x ∈ ball (0 : Point) (R / 2), f x = 0 := by
  intro x hx
  have hx' : ‖x‖ < R / 2 := mem_ball_zero_iff.mp hx
  have dif : DifferentiableOn ℂ (fun t : ℂ => f (t • x)) (ball (0 : ℂ) 2) := by
    intro t ht
    have ht' : ‖t‖ < 2 := mem_ball_zero_iff.mp ht
    have hin : t • x ∈ ball (0 : Point) R := by
      rw [mem_ball_zero_iff, norm_smul]
      calc ‖t‖ * ‖x‖ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
        _ < R := by linarith
    exact (DifferentiableAt.comp (f := fun y : ℂ => y • x) t (hf _ hin).differentiableAt
      (differentiableAt_id.smul_const x)).differentiableWithinAt
  have one : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, norm_one]; norm_num
  have hs := Complex.hasSum_taylorSeries_on_ball dif one
  have hs' : HasSum (fun _ : ℕ => (0 : ℂ)) (f ((1 : ℂ) • x)) := by
    convert hs using 1
    funext n
    have e := hSpRev f (hf 0 (mem_ball_self hR)) n x
    rw [h n, map_zero] at e
    rw [sub_zero, one_pow, one_smul]
    exact e
  have z := hs'.unique hasSum_zero
  rwa [one_smul] at z

private theorem p59a_diagToMarked_norm_le (y : C1Pt) :
    ‖p59aDiagonalToMarked *ᵥ y‖ ≤ 2 * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have hy : ∀ k : Fin 4, ‖y k‖ ≤ ‖y‖ := fun k => norm_le_pi_norm y k
  rcases a with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2
  · change ‖(p59aDiagonalToMarked *ᵥ y) (0, 0)‖ ≤ 2 * ‖y‖
    have h1 : (p59aDiagonalToMarked *ᵥ y) (0, 0) = y 0 + Complex.I * y 1 := by
      simp [Matrix.mulVec, dotProduct, p59aDiagonalToMarked, Fin.sum_univ_four]
    rw [h1]; calc ‖y 0 + Complex.I * y 1‖ ≤ ‖y 0‖ + ‖Complex.I * y 1‖ := norm_add_le _ _
      _ = ‖y 0‖ + ‖y 1‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * ‖y‖ := by linarith [hy 0, hy 1]
  · change ‖(p59aDiagonalToMarked *ᵥ y) (0, 1)‖ ≤ 2 * ‖y‖
    have h1 : (p59aDiagonalToMarked *ᵥ y) (0, 1) = Complex.I * y 2 + y 3 := by
      simp [Matrix.mulVec, dotProduct, p59aDiagonalToMarked, Fin.sum_univ_four]
    rw [h1]; calc ‖Complex.I * y 2 + y 3‖ ≤ ‖Complex.I * y 2‖ + ‖y 3‖ := norm_add_le _ _
      _ = ‖y 2‖ + ‖y 3‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * ‖y‖ := by linarith [hy 2, hy 3]
  · change ‖(p59aDiagonalToMarked *ᵥ y) (1, 0)‖ ≤ 2 * ‖y‖
    have h1 : (p59aDiagonalToMarked *ᵥ y) (1, 0) = Complex.I * y 2 - y 3 := by
      simp [Matrix.mulVec, dotProduct, p59aDiagonalToMarked, Fin.sum_univ_four]; ring
    rw [h1]; calc ‖Complex.I * y 2 - y 3‖ ≤ ‖Complex.I * y 2‖ + ‖y 3‖ := norm_sub_le _ _
      _ = ‖y 2‖ + ‖y 3‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * ‖y‖ := by linarith [hy 2, hy 3]
  · change ‖(p59aDiagonalToMarked *ᵥ y) (1, 1)‖ ≤ 2 * ‖y‖
    have h1 : (p59aDiagonalToMarked *ᵥ y) (1, 1) = y 0 - Complex.I * y 1 := by
      simp [Matrix.mulVec, dotProduct, p59aDiagonalToMarked, Fin.sum_univ_four]; ring
    rw [h1]; calc ‖y 0 - Complex.I * y 1‖ ≤ ‖y 0‖ + ‖Complex.I * y 1‖ := norm_sub_le _ _
      _ = ‖y 0‖ + ‖y 1‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * ‖y‖ := by linarith [hy 0, hy 1]

private theorem p59a_markedToDiag_norm_le (x : Point) :
    ‖p59aMarkedToDiagonal *ᵥ x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => ?_
  have hx : ∀ a : Index, ‖x a‖ ≤ ‖x‖ := fun a => norm_le_pi_norm x a
  fin_cases k
  · change ‖(p59aMarkedToDiagonal *ᵥ x) 0‖ ≤ ‖x‖
    have h1 : (p59aMarkedToDiagonal *ᵥ x) 0 = (1 / 2 : ℂ) * x (0, 0) + (1 / 2 : ℂ) * x (1, 1) := by
      simp [Matrix.mulVec, dotProduct, p59aMarkedToDiagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [h1]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖(1 / 2 : ℂ) * x (0, 0) + (1 / 2 : ℂ) * x (1, 1)‖
        ≤ ‖(1 / 2 : ℂ) * x (0, 0)‖ + ‖(1 / 2 : ℂ) * x (1, 1)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖x (0, 0)‖ + (1 / 2) * ‖x (1, 1)‖ := by rw [norm_mul, norm_mul, hhalf]
      _ ≤ ‖x‖ := by linarith [hx (0, 0), hx (1, 1)]
  · change ‖(p59aMarkedToDiagonal *ᵥ x) 1‖ ≤ ‖x‖
    have h1 : (p59aMarkedToDiagonal *ᵥ x) 1 = -(Complex.I / 2) * x (0, 0) + (Complex.I / 2) * x (1, 1) := by
      simp [Matrix.mulVec, dotProduct, p59aMarkedToDiagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [h1]
    have hI2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
    calc ‖-(Complex.I / 2) * x (0, 0) + (Complex.I / 2) * x (1, 1)‖
        ≤ ‖-(Complex.I / 2) * x (0, 0)‖ + ‖(Complex.I / 2) * x (1, 1)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖x (0, 0)‖ + (1 / 2) * ‖x (1, 1)‖ := by rw [norm_mul, norm_mul, norm_neg, hI2]
      _ ≤ ‖x‖ := by linarith [hx (0, 0), hx (1, 1)]
  · change ‖(p59aMarkedToDiagonal *ᵥ x) 2‖ ≤ ‖x‖
    have h1 : (p59aMarkedToDiagonal *ᵥ x) 2 = -(Complex.I / 2) * x (0, 1) + -(Complex.I / 2) * x (1, 0) := by
      simp [Matrix.mulVec, dotProduct, p59aMarkedToDiagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [h1]
    have hI2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
    calc ‖-(Complex.I / 2) * x (0, 1) + -(Complex.I / 2) * x (1, 0)‖
        ≤ ‖-(Complex.I / 2) * x (0, 1)‖ + ‖-(Complex.I / 2) * x (1, 0)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖x (0, 1)‖ + (1 / 2) * ‖x (1, 0)‖ := by rw [norm_mul, norm_mul, norm_neg, hI2]
      _ ≤ ‖x‖ := by linarith [hx (0, 1), hx (1, 0)]
  · change ‖(p59aMarkedToDiagonal *ᵥ x) 3‖ ≤ ‖x‖
    have h1 : (p59aMarkedToDiagonal *ᵥ x) 3 = (1 / 2 : ℂ) * x (0, 1) + -(1 / 2 : ℂ) * x (1, 0) := by
      simp [Matrix.mulVec, dotProduct, p59aMarkedToDiagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [h1]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖(1 / 2 : ℂ) * x (0, 1) + -(1 / 2 : ℂ) * x (1, 0)‖
        ≤ ‖(1 / 2 : ℂ) * x (0, 1)‖ + ‖-(1 / 2 : ℂ) * x (1, 0)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖x (0, 1)‖ + (1 / 2) * ‖x (1, 0)‖ := by rw [norm_mul, norm_mul, norm_neg, hhalf]
      _ ≤ ‖x‖ := by linarith [hx (0, 1), hx (1, 0)]

private theorem p59a_diagToMarked_entry_norm (a : Index) (k : Fin 4) :
    ‖p59aDiagonalToMarked a k‖ ≤ 1 := by
  rcases a with ⟨a1, a2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases k <;> simp [p59aDiagonalToMarked]

private theorem p59a_markedToDiag_entry_norm (k : Fin 4) (a : Index) :
    ‖p59aMarkedToDiagonal k a‖ ≤ 1 := by
  rcases a with ⟨a1, a2⟩
  fin_cases k <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [p59aMarkedToDiagonal] <;> norm_num

private theorem p59a_eta_entry_norm (a b : Index) : ‖metric a b‖ ≤ 1 ∧ ‖metricInverse a b‖ ≤ 1 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [metric, metricInverse, epsilonLower, epsilonUpper]

private theorem p59a_eta_trace_sum : ∑ a : Index, ∑ b : Index, metricInverse a b * metric a b = 4 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, metric, epsilonUpper, epsilonLower]

private theorem p59a_d5Trace_apply (X : D5Tensor) :
    d5Trace X = ∑ a, ∑ b, metricInverse a b • X a b := by simp [d5Trace, d5Ev2, d5Ev1]

private theorem p59a_d5TF_entry (X : D5Tensor) (a b : Index) :
    d5TF X a b = X a b - (1 / 4 : ℂ) • (metric a b • d5Trace X) := rfl

private theorem p59a_symTF_entry_hom {k : ℕ} {A : D5Tensor} (h : A ∈ d5SymTF k) (a b : Index) :
    A a b ∈ d5Hom k := by
  unfold d5SymTF at h
  have hh := (Submodule.mem_inf.mp (Submodule.mem_inf.mp h).1).1
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hh
  exact hh a b

private theorem p59a_symTF_symm {k : ℕ} {A : D5Tensor} (h : A ∈ d5SymTF k) (a b : Index) :
    A a b = A b a := by
  unfold d5SymTF at h
  have hh := (Submodule.mem_inf.mp (Submodule.mem_inf.mp h).1).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply] at hh
  exact sub_eq_zero.mp (hh a b)

private theorem p59a_symTF_trace {k : ℕ} {A : D5Tensor} (h : A ∈ d5SymTF k) : d5Trace A = 0 := by
  unfold d5SymTF at h
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2

private theorem p59a_hom_of_finiteTaylor {m : ℕ} {f : Point → ℂ} {hf : AnalyticAt ℂ f 0} {p : D5Poly}
    (hp : p ∈ d5Hom m) (h : p59aFiniteSpatialTaylor m hf p) :
    appendixCSpatialHomogeneous m (taylor f hf) = p := by
  ext d; rw [p59a_hom_coeff]
  by_cases hd : d.degree = m
  · rw [ite_eq_left hd]; exact h d hd
  · rw [ite_eq_right hd]; symm; by_contra ne
    have hw := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp) ne
    change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = m at hw
    rw [← Finsupp.degree_eq_weight_one] at hw; exact hd hw

private theorem p59a_hom_pderiv (m : ℕ) (i : Index) (T : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous m (MvPowerSeries.pderiv i T) =
      d5PD i (appendixCSpatialHomogeneous (m + 1) T) := by
  change _ = MvPolynomial.pderiv i _
  ext d
  have hs : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [MvPolynomial.coeff_pderiv, p59a_hom_coeff, p59a_hom_coeff, MvPowerSeries.coeff_pderiv, hs]
  by_cases h : d.degree = m <;> simp [h]

private theorem p59a_taylor_const_mul (c : ℂ) (g : Point → ℂ) (hg : AnalyticAt ℂ g 0)
    (h : AnalyticAt ℂ (fun x => c * g x) 0) :
    taylor (fun x => c * g x) h = c • taylor g hg := by
  rw [taylor_germ_eq (fun x => c * g x) ((fun _ => c) * g) h (analyticAt_const.mul hg)
      (Eventually.of_forall fun _ => rfl),
    taylor_mul _ _ analyticAt_const hg, taylor_constant, MvPowerSeries.smul_eq_C_mul]

private def p59aTaylorRep (f : Point → ℂ) (s : MvPowerSeries Index ℂ) : Prop :=
  ∃ hf : AnalyticAt ℂ f 0, taylor f hf = s

private theorem p59aTaylorRep.of (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) :
    p59aTaylorRep f (taylor f hf) := ⟨hf, rfl⟩

private theorem p59aTaylorRep.unique {f : Point → ℂ} {s t : MvPowerSeries Index ℂ}
    (h : p59aTaylorRep f s) (k : p59aTaylorRep f t) : s = t := by
  obtain ⟨hf, rfl⟩ := h; obtain ⟨hg, rfl⟩ := k; rfl

private theorem p59aTaylorRep.germ {f g : Point → ℂ} {s : MvPowerSeries Index ℂ}
    (h : p59aTaylorRep f s) (e : f =ᶠ[𝓝 0] g) : p59aTaylorRep g s := by
  obtain ⟨hf, rfl⟩ := h; exact ⟨hf.congr e, (taylor_germ_eq f g hf (hf.congr e) e).symm⟩

private theorem p59aTaylorRep.add {f g : Point → ℂ} {s t : MvPowerSeries Index ℂ}
    (h : p59aTaylorRep f s) (k : p59aTaylorRep g t) : p59aTaylorRep (fun x => f x + g x) (s + t) := by
  obtain ⟨hf, rfl⟩ := h; obtain ⟨hg, rfl⟩ := k; exact ⟨hf.add hg, taylor_add f g hf hg⟩

private theorem p59aTaylorRep.sub {f g : Point → ℂ} {s t : MvPowerSeries Index ℂ}
    (h : p59aTaylorRep f s) (k : p59aTaylorRep g t) : p59aTaylorRep (fun x => f x - g x) (s - t) := by
  obtain ⟨hf, rfl⟩ := h; obtain ⟨hg, rfl⟩ := k; exact ⟨hf.sub hg, taylor_sub f g hf hg⟩

private theorem p59aTaylorRep.smul {f : Point → ℂ} {s : MvPowerSeries Index ℂ} (c : ℂ)
    (h : p59aTaylorRep f s) : p59aTaylorRep (fun x => c * f x) (c • s) := by
  obtain ⟨hf, rfl⟩ := h; exact ⟨(analyticAt_const (v := c)).mul hf, p59a_taylor_const_mul c f hf _⟩

private theorem p59aTaylorRep.sum {ι : Type*} (u : Finset ι) {f : ι → Point → ℂ}
    {S : ι → MvPowerSeries Index ℂ} (h : ∀ i, p59aTaylorRep (f i) (S i)) :
    p59aTaylorRep (fun x => ∑ i ∈ u, f i x) (∑ i ∈ u, S i) := by
  choose hf e using h
  exact ⟨u.analyticAt_fun_sum (fun i _ => hf i),
    (taylor_finset_sum u f hf).trans (Finset.sum_congr rfl (fun i _ => e i))⟩

private theorem p59aTaylorRep.deriv {f : Point → ℂ} {s : MvPowerSeries Index ℂ} (a : Index)
    (h : p59aTaylorRep f s) : p59aTaylorRep (p59aMarkedD a f) (MvPowerSeries.pderiv a s) := by
  obtain ⟨hf, rfl⟩ := h; exact ⟨analytic_direction f hf (Pi.single a 1), taylor_direction f hf a⟩

private theorem p59a_analytic_markedD {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x) (a : Index) :
    AnalyticAt ℂ (p59aMarkedD a f) x := by
  obtain ⟨p, r, hp⟩ := hf
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1)).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private theorem p59a_closed_ball_facts [P59A5aCtx]
    {R : ℝ} (hR : 0 < R) (A : Point → Index → Index → ℂ)
    (hA : ∀ a b, AnalyticOnNhd ℂ (fun x => A x a b) (ball (0 : Point) R))
    (Aq : ∀ r, d5SymTF (r + 2 - 2))
    (taylorA : ∀ r a b, p59aFiniteSpatialTaylor r (hA a b 0 (mem_ball_self hR)) ((Aq r : D5Tensor) a b))
    (closed : ∀ r, d5Ext (d5Div (Aq r : D5Tensor)) = 0) :
    ∀ x ∈ ball (0 : Point) (R / 2),
      (∀ a b, A x a b = A x b a) ∧
      (∑ a, ∑ b, metricInverse a b * A x a b = 0) ∧
      ∀ a b, p59aMarkedD a (fun y => p59aMarkedDiv A y b) x =
        p59aMarkedD b (fun y => p59aMarkedDiv A y a) x := by
  let T : Index → Index → MvPowerSeries Index ℂ :=
    fun a b => taylor (fun x => A x a b) (hA a b 0 (mem_ball_self hR))
  have base (a b : Index) : p59aTaylorRep (fun x => A x a b) (T a b) :=
    p59aTaylorRep.of _ (hA a b 0 (mem_ball_self hR))
  have homT (r : ℕ) (a b : Index) : appendixCSpatialHomogeneous r (T a b) = (Aq r : D5Tensor) a b :=
    p59a_hom_of_finiteTaylor (p59a_symTF_entry_hom (Aq r).2 a b) (taylorA r a b)
  have hsym : ∀ a b, ∀ x ∈ ball (0 : Point) (R / 2), A x a b = A x b a := fun a b x hx => by
    have hdiff : AnalyticOnNhd ℂ (fun y => A y a b - A y b a) (ball (0 : Point) R) :=
      fun y hy => (hA a b y hy).sub (hA b a y hy)
    have ht := (base a b).sub (base b a)
    have hz : ∀ n, appendixCSpatialHomogeneous n (taylor _ (hdiff 0 (mem_ball_self hR))) = 0 := fun n => by
      rw [p59aTaylorRep.unique (p59aTaylorRep.of _ _) ht, map_sub, homT, homT,
        p59a_symTF_symm (Aq n).2 a b, sub_self]
    exact sub_eq_zero.mp (p59a_zero_on_half_ball hR _ hdiff hz x hx)
  have htr : ∀ x ∈ ball (0 : Point) (R / 2), ∑ a, ∑ b, metricInverse a b * A x a b = 0 := by
    have hana : AnalyticOnNhd ℂ (fun y => ∑ a, ∑ b, metricInverse a b * A y a b) (ball (0 : Point) R) :=
      fun y hy => Finset.univ.analyticAt_fun_sum fun a _ =>
        Finset.univ.analyticAt_fun_sum fun b _ => analyticAt_const.fun_mul (hA a b y hy)
    have rep : p59aTaylorRep (fun y => ∑ a, ∑ b, metricInverse a b * A y a b)
        (∑ a, ∑ b, metricInverse a b • T a b) :=
      p59aTaylorRep.sum _ fun a => p59aTaylorRep.sum _ fun b => (base a b).smul _
    have hz : ∀ n, appendixCSpatialHomogeneous n (taylor _ (hana 0 (mem_ball_self hR))) = 0 := fun n => by
      rw [p59aTaylorRep.unique (p59aTaylorRep.of _ _) rep]
      simp only [map_sum, map_smul, homT]
      have t := p59a_symTF_trace (Aq n).2
      rw [p59a_d5Trace_apply] at t; exact t
    exact p59a_zero_on_half_ball hR _ hana hz
  have hcl : ∀ a b, ∀ x ∈ ball (0 : Point) (R / 2),
      p59aMarkedD a (fun y => p59aMarkedDiv A y b) x =
        p59aMarkedD b (fun y => p59aMarkedDiv A y a) x := fun a b x hx => by
    have hdiv_ana (c : Index) : AnalyticOnNhd ℂ (fun y => p59aMarkedDiv A y c) (ball (0 : Point) R) :=
      fun y hy => Finset.univ.analyticAt_fun_sum fun i _ =>
        Finset.univ.analyticAt_fun_sum fun j _ =>
          analyticAt_const.fun_mul (p59a_analytic_markedD (hA i c y hy) j)
    have hdiff : AnalyticOnNhd ℂ (fun y =>
        p59aMarkedD a (fun z => p59aMarkedDiv A z b) y -
          p59aMarkedD b (fun z => p59aMarkedDiv A z a) y) (ball (0 : Point) R) :=
      fun y hy => (p59a_analytic_markedD (hdiv_ana b y hy) a).sub
        (p59a_analytic_markedD (hdiv_ana a y hy) b)
    let W : Index → MvPowerSeries Index ℂ :=
      fun c => ∑ i, ∑ j, metricInverse i j • MvPowerSeries.pderiv j (T i c)
    have repω (c : Index) : p59aTaylorRep (fun y => p59aMarkedDiv A y c) (W c) :=
      p59aTaylorRep.sum _ fun i => p59aTaylorRep.sum _ fun j => ((base i c).deriv j).smul _
    have repd := ((repω b).deriv a).sub ((repω a).deriv b)
    have hz : ∀ n, appendixCSpatialHomogeneous n (taylor _ (hdiff 0 (mem_ball_self hR))) = 0 := fun n => by
      rw [p59aTaylorRep.unique (p59aTaylorRep.of _ _) repd]
      have h := congrFun (congrFun (closed (n + 2)) a) b
      simp only [d5Ext, d5Div, d5Ev1, d5Ev2, LinearMap.pi_apply, LinearMap.sub_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Pi.zero_apply, map_sum, map_smul] at h
      simp only [W, map_sub, map_sum, map_smul, p59a_hom_pderiv, homT]
      exact h
    exact sub_eq_zero.mp (p59a_zero_on_half_ball hR _ hdiff hz x hx)
  exact fun x hx => ⟨fun a b => hsym a b x hx, htr x hx, fun a b => hcl a b x hx⟩

private theorem p59a_radial_primitive [P59A5aCtx]
    (ω : Index → Point → ℂ) (R : ℝ)
    (ana : ∀ x ∈ ball (0 : Point) R, ∀ b, AnalyticAt ℂ (ω b) x)
    (closed : ∀ x ∈ ball (0 : Point) R, ∀ a b, p59aMarkedD a (ω b) x = p59aMarkedD b (ω a) x) :
    (∀ x ∈ ball (0 : Point) R, AnalyticAt ℂ (p59aRadialPrimitive ω) x) ∧
    ∀ x ∈ ball (0 : Point) R, ∀ a, p59aMarkedD a (p59aRadialPrimitive ω) x = ω a x := by
  have smul_mem : ∀ {x : Point}, x ∈ ball (0 : Point) R → ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (s : ℂ) • x ∈ ball (0 : Point) R := by
    intro x hx s hs; rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ < R := hx
  have ray : Continuous (fun q : Point × ℝ => ((q.2 : ℂ) • q.1)) :=
    (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
  have contω (b : Index) : ContinuousOn (ω b) (ball (0 : Point) R) :=
    fun y hy => (ana y hy b).continuousAt.continuousWithinAt
  have cont : ContinuousOn (fun q : Point × ℝ => ∑ b, q.1 b * ω b ((q.2 : ℂ) • q.1))
      (ball (0 : Point) R ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ fun b _ =>
      ((continuous_apply b).comp continuous_fst).continuousOn.mul
        ((contω b).comp ray.continuousOn fun q hq => smul_mem hq.1 hq.2)
  have hω (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Point) (hx : x ∈ ball (0 : Point) R) (b : Index) :
      HasFDerivAt (fun y : Point => ω b ((s : ℂ) • y))
        ((fderiv ℂ (ω b) ((s : ℂ) • x)).comp ((s : ℂ) • ContinuousLinearMap.id ℂ Point)) x :=
    HasFDerivAt.comp (g := ω b) (f := fun y : Point => (s : ℂ) • y) x
      (ana _ (smul_mem hx hs) b).differentiableAt.hasFDerivAt
      ((hasFDerivAt_id x).const_smul (s : ℂ))
  have hΦ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Point) (hx : x ∈ ball (0 : Point) R) :
      HasFDerivAt (fun y : Point => ∑ b, y b * ω b ((s : ℂ) • y))
        (∑ b, (x b • (fderiv ℂ (ω b) ((s : ℂ) • x)).comp
            ((s : ℂ) • ContinuousLinearMap.id ℂ Point) +
          ω b ((s : ℂ) • x) • ContinuousLinearMap.proj b)) x :=
    HasFDerivAt.fun_sum fun b _ => (hasFDerivAt_apply b x).mul (hω s hs x hx b)
  have diff : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun x => ∑ b, x b * ω b ((s : ℂ) • x)) (ball (0 : Point) R) :=
    fun s hs x hx => (hΦ s hs x hx).differentiableAt.differentiableWithinAt
  obtain ⟨diffP, fd⟩ := hIntFd Point (ball (0 : Point) R)
    (fun x s => ∑ b, x b * ω b ((s : ℂ) • x)) 0 1 isOpen_ball zero_le_one cont diff
  have anaP : AnalyticOnNhd ℂ (p59aRadialPrimitive ω) (ball (0 : Point) R) :=
    hOsg Point (ball (0 : Point) R) (p59aRadialPrimitive ω) isOpen_ball diffP
  refine ⟨fun x hx => anaP x hx, fun x hx a => ?_⟩
  let I : ℝ → ℂ := fun s => ω a ((s : ℂ) • x) + (s : ℂ) * ∑ b, x b * p59aMarkedD b (ω a) ((s : ℂ) • x)
  have key : EqOn (fun s : ℝ => fderiv ℂ (fun y => ∑ b, y b * ω b ((s : ℂ) • y)) x (Pi.single a 1))
      I (uIcc 0 1) := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs
    have hc : ∀ b, fderiv ℂ (ω b) ((s : ℂ) • x) (Pi.single a 1) = p59aMarkedD b (ω a) ((s : ℂ) • x) :=
      fun b => closed _ (smul_mem hx hs) a b
    simp only [(hΦ s hs x hx).fderiv, _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply,
      map_smul, smul_eq_mul, hc, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, I]
    rw [add_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * ω a ((s : ℂ) • x)) (I s) s := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by simpa using (hasDerivAt_id s).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • x) ((1 : ℂ) • x) s := h1.smul_const x
    have h3 : HasDerivAt (fun s : ℝ => ω a ((s : ℂ) • x))
        ((fderiv ℂ (ω a) ((s : ℂ) • x)).restrictScalars ℝ ((1 : ℂ) • x)) s :=
      HasFDerivAt.comp_hasDerivAt_of_eq s
        ((ana _ (smul_mem hx hs) a).differentiableAt.hasFDerivAt.restrictScalars ℝ) h2 rfl
    refine (h1.mul h3).congr_deriv ?_
    simp only [one_mul, one_smul, ContinuousLinearMap.coe_restrictScalars', I]
    have hbasis : x = ∑ b, x b • (Pi.single b (1 : ℂ) : Point) := by ext c; simp [Pi.single_apply]
    have hlin : fderiv ℂ (ω a) ((s : ℂ) • x) x = ∑ b, x b * p59aMarkedD b (ω a) ((s : ℂ) • x) := by
      conv_lhs => arg 2; rw [hbasis]
      simp only [map_sum, map_smul, smul_eq_mul]; rfl
    rw [hlin]
  have rayx : Continuous (fun s : ℝ => (s : ℂ) • x) := Complex.continuous_ofReal.smul continuous_const
  have maps : MapsTo (fun s : ℝ => (s : ℂ) • x) (uIcc 0 1) (ball (0 : Point) R) := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs; exact smul_mem hx hs
  have cD (b : Index) : ContinuousOn (p59aMarkedD b (ω a)) (ball (0 : Point) R) := fun y hy =>
    ((ana y hy a).fderiv.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hint : IntervalIntegrable I MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((contω a).comp rayx.continuousOn maps).add
      (Complex.continuous_ofReal.continuousOn.mul
        (continuousOn_finsetSum _ fun b _ =>
          continuousOn_const.mul ((cD b).comp rayx.continuousOn maps)))
  calc p59aMarkedD a (p59aRadialPrimitive ω) x
      = ∫ s in (0 : ℝ)..1, fderiv ℂ (fun y => ∑ b, y b * ω b ((s : ℂ) • y)) x (Pi.single a 1) :=
        fd x hx (Pi.single a 1)
    _ = ∫ s in (0 : ℝ)..1, I s := intervalIntegral.integral_congr key
    _ = ((1 : ℝ) : ℂ) * ω a (((1 : ℝ) : ℂ) • x) - ((0 : ℝ) : ℂ) * ω a (((0 : ℝ) : ℂ) • x) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    _ = ω a x := by simp

private theorem p59a_potential_source_conserved (A : Point → Index → Index → ℂ) (q : Point → ℂ) (R : ℝ)
    (pt : ∀ x ∈ ball (0 : Point) R,
      ((∀ a b, AnalyticAt ℂ (fun y => A y a b) x) ∧ (∀ a b, A x a b = A x b a)) ∧
      (∑ a, ∑ b, metricInverse a b * A x a b = 0))
    (anaQ : ∀ x ∈ ball (0 : Point) R, AnalyticAt ℂ q x)
    (dQ : ∀ x ∈ ball (0 : Point) R, ∀ b, p59aMarkedD b q x = p59aMarkedDiv A x b) :
    (∀ x ∈ ball (0 : Point) R, ∀ a b, AnalyticAt ℂ (fun z => p59aPotentialSource A q z a b) x) ∧
    (∀ x ∈ ball (0 : Point) R, ∀ a b, p59aPotentialSource A q x a b = p59aPotentialSource A q x b a) ∧
    ∀ x ∈ ball (0 : Point) R, ∀ b, p59aMarkedDiv (p59aPotentialSource A q) x b =
      (1 / 2 : ℂ) * p59aMarkedD b (p59aMarkedTrace (p59aPotentialSource A q)) x := by
  have hcon : ∀ (D : Index → ℂ) (b : Index),
      ∑ a, ∑ c, D c * (metricInverse a c * metric a b) = D b := fun D b => by
    rw [Finset.sum_comm]
    have heta : ∀ c, ∑ a, metricInverse a c * metric a b = if c = b then 1 else 0 := fun c => by
      have h := congrFun (congrFun metric_mul_self c) b
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h, metricInverse_eq_metric]
      exact Finset.sum_congr rfl fun a _ => by rw [metric_symmetric a c]
    simp only [← Finset.mul_sum, heta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  refine ⟨fun x hx a b => (analyticAt_const.fun_mul ((pt x hx).1.1 a b)).fun_add
      (analyticAt_const.fun_mul ((anaQ x hx).fun_mul analyticAt_const)),
    fun x hx a b => by simp only [p59aPotentialSource, (pt x hx).1.2 a b, metric_symmetric a b],
    fun x hx b => ?_⟩
  have dq : DifferentiableAt ℂ q x := (anaQ x hx).differentiableAt
  have dS (a c : Index) : metricInverse a c *
      p59aMarkedD c (fun z => 4 * A z a b + 4 * (q z * metric a b)) x =
      4 * (metricInverse a c * p59aMarkedD c (fun y => A y a b) x) +
        4 * (p59aMarkedD c q x * (metricInverse a c * metric a b)) := by
    have hd : p59aMarkedD c (fun z => 4 * A z a b + 4 * (q z * metric a b)) x =
        4 * p59aMarkedD c (fun y => A y a b) x + 4 * (p59aMarkedD c q x * metric a b) := by
      unfold p59aMarkedD
      rw [((((pt x hx).1.1 a b).differentiableAt.hasFDerivAt.const_mul (4 : ℂ)).fun_add
        ((dq.hasFDerivAt.mul_const (metric a b)).const_mul (4 : ℂ))).fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring
    rw [hd]; ring
  have divS : p59aMarkedDiv (p59aPotentialSource A q) x b = 8 * p59aMarkedD b q x := by
    calc p59aMarkedDiv (p59aPotentialSource A q) x b
        = ∑ a, ∑ c, (4 * (metricInverse a c * p59aMarkedD c (fun y => A y a b) x) +
            4 * (p59aMarkedD c q x * (metricInverse a c * metric a b))) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => dS a c
      _ = 4 * p59aMarkedDiv A x b +
            4 * ∑ a, ∑ c, p59aMarkedD c q x * (metricInverse a c * metric a b) := by
          simp only [p59aMarkedDiv, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 8 * p59aMarkedD b q x := by rw [hcon, dQ x hx b]; ring
  have trS (z : Point) (hz : z ∈ ball (0 : Point) R) :
      p59aMarkedTrace (p59aPotentialSource A q) z = 16 * q z := by
    have e2 (a b : Index) : metricInverse a b * (4 * A z a b + 4 * (q z * metric a b)) =
        4 * (metricInverse a b * A z a b) + (4 * q z) * (metricInverse a b * metric a b) := by ring
    show ∑ a, ∑ b, metricInverse a b * (4 * A z a b + 4 * (q z * metric a b)) = 16 * q z
    simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, (pt z hz).2, p59a_eta_trace_sum]; ring
  have dtr : p59aMarkedD b (p59aMarkedTrace (p59aPotentialSource A q)) x = 16 * p59aMarkedD b q x := by
    have ev : p59aMarkedTrace (p59aPotentialSource A q) =ᶠ[𝓝 x] fun z => 16 * q z :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz => trS z hz
    show fderiv ℂ (p59aMarkedTrace (p59aPotentialSource A q)) x (Pi.single b 1) =
      16 * fderiv ℂ q x (Pi.single b 1)
    rw [ev.fderiv_eq, (dq.hasFDerivAt.const_mul 16).fderiv]; simp only [_root_.smul_apply, smul_eq_mul]
  rw [divS, dtr]; ring

private theorem p59a_c1EtaInv_one (a : Fin 4) : c1EtaInv 1 a = 1 := by fin_cases a <;> simp [c1EtaInv]

private theorem p59a_diag_marked_mul : p59aDiagonalToMarked * p59aMarkedToDiagonal = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, p59aDiagonalToMarked, p59aMarkedToDiagonal,
      Matrix.one_apply, Complex.ext_iff]

private theorem p59a_markedToDiag_contract (p l : Fin 4) :
    ∑ a, ∑ d, metricInverse a d * (p59aMarkedToDiagonal p a * p59aMarkedToDiagonal l d) =
      if p = l then (1 / 2 : ℂ) else 0 := by
  fin_cases p <;> fin_cases l <;>
    norm_num [p59aMarkedToDiagonal, Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse,
      epsilonUpper, epsilonLower, Complex.ext_iff]

private theorem p59a_diag_gram (e c : Index) :
    ∑ a, p59aDiagonalToMarked e a * p59aDiagonalToMarked c a = 2 * metricInverse e c := by
  rcases e with ⟨e1, e2⟩; rcases c with ⟨c1, c2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases c1 <;> fin_cases c2 <;>
    norm_num [Fin.sum_univ_four, p59aDiagonalToMarked, metricInverse, epsilonUpper, epsilonLower,
      Complex.ext_iff]

private theorem p59a_fderiv_lincomb {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : Finset ι) (c : ι → ℂ) (g : ι → E → ℂ) (x : E)
    (hg : ∀ i ∈ u, DifferentiableAt ℂ (g i) x) (v : E) :
    fderiv ℂ (fun y => ∑ i ∈ u, c i * g i y) x v = ∑ i ∈ u, c i * fderiv ℂ (g i) x v := by
  rw [(HasFDerivAt.fun_sum fun i hi => (hg i hi).hasFDerivAt.const_mul (c i)).fderiv]; simp

private theorem p59a_markedD_comp (Ψ : Matrix (Fin 4) Index ℂ) (g : C1Pt → ℂ) (x : Point)
    (hg : DifferentiableAt ℂ g (Ψ *ᵥ x)) (a : Index) :
    p59aMarkedD a (fun y => g (Ψ *ᵥ y)) x = ∑ k, Ψ k a * c1D k g (Ψ *ᵥ x) := by
  let L : Point →L[ℂ] C1Pt := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Ψ)
  have hd : HasFDerivAt (fun y => g (Ψ *ᵥ y)) ((fderiv ℂ g (Ψ *ᵥ x)).comp L) x :=
    hg.hasFDerivAt.comp x L.hasFDerivAt
  unfold p59aMarkedD; rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have hcol : L (Pi.single a 1) = ∑ k, Ψ k a • (Pi.single k (1 : ℂ) : C1Pt) := by
    ext k; simp [L, Pi.single_apply]
  rw [hcol, map_sum]; simp only [map_smul, smul_eq_mul, c1D]

private theorem p59a_c1D_comp (Φ : Matrix Index (Fin 4) ℂ) (g : Point → ℂ) (y : C1Pt)
    (hg : DifferentiableAt ℂ g (Φ *ᵥ y)) (k : Fin 4) :
    c1D k (fun z => g (Φ *ᵥ z)) y = ∑ e, Φ e k * p59aMarkedD e g (Φ *ᵥ y) := by
  let L : C1Pt →L[ℂ] Point := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Φ)
  have hd : HasFDerivAt (fun z => g (Φ *ᵥ z)) ((fderiv ℂ g (Φ *ᵥ y)).comp L) y :=
    hg.hasFDerivAt.comp y L.hasFDerivAt
  unfold c1D; rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have hcol : L (Pi.single k 1) = ∑ e, Φ e k • (Pi.single e (1 : ℂ) : Point) := by
    ext e; simp [L, Pi.single_apply]
  rw [hcol, map_sum]; simp only [map_smul, smul_eq_mul, p59aMarkedD]

private theorem p59a_pull_conserved (S : Point → Index → Index → ℂ) (y : C1Pt)
    (hS : ∀ a b, AnalyticAt ℂ (fun z => S z a b) (p59aDiagonalToMarked *ᵥ y))
    (cons : ∀ b, p59aMarkedDiv S (p59aDiagonalToMarked *ᵥ y) b =
      (1 / 2 : ℂ) * p59aMarkedD b (p59aMarkedTrace S) (p59aDiagonalToMarked *ᵥ y)) (b : Fin 4) :
    c1Div 1 (p59aPullTensor p59aDiagonalToMarked S) b y =
      (1 / 2 : ℂ) * c1D b (fun z => c1Trace 1 (p59aPullTensor p59aDiagonalToMarked S z)) y := by
  have hd (c d : Index) : DifferentiableAt ℂ (fun z => S z c d) (p59aDiagonalToMarked *ᵥ y) :=
    (hS c d).differentiableAt
  have hsum (coef : Index × Index → ℂ) : DifferentiableAt ℂ
      (fun x => ∑ cd : Index × Index, coef cd * S x cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) :=
    (HasFDerivAt.fun_sum fun cd _ => (hd cd.1 cd.2).hasFDerivAt.const_mul (coef cd)).differentiableAt
  have L1 (a : Fin 4) : c1D a (c1Comp (p59aPullTensor p59aDiagonalToMarked S) a b) y =
      ∑ e, p59aDiagonalToMarked e a * ∑ cd : Index × Index,
        (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 b) *
          p59aMarkedD e (fun z => S z cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) := by
    change c1D a (fun z => (fun x => ∑ cd : Index × Index,
      (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 b) * S x cd.1 cd.2)
      (p59aDiagonalToMarked *ᵥ z)) y = _
    rw [p59a_c1D_comp p59aDiagonalToMarked _ y (hsum _) a]
    refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
    exact p59a_fderiv_lincomb (ι := Index × Index) Finset.univ _ (fun cd x => S x cd.1 cd.2) _
      (fun cd _ => hd cd.1 cd.2) _
  have L2 : c1D b (fun z => c1Trace 1 (p59aPullTensor p59aDiagonalToMarked S z)) y =
      ∑ e, p59aDiagonalToMarked e b * ∑ a, ∑ cd : Index × Index,
        (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 a) *
          p59aMarkedD e (fun z => S z cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) := by
    simp only [c1Trace, p59a_c1EtaInv_one, one_mul]
    change c1D b (fun z => (fun x => ∑ a, ∑ cd : Index × Index,
      (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 a) * S x cd.1 cd.2)
      (p59aDiagonalToMarked *ᵥ z)) y = _
    rw [p59a_c1D_comp p59aDiagonalToMarked _ y
      ((HasFDerivAt.fun_sum fun a _ => (hsum fun cd => p59aDiagonalToMarked cd.1 a *
        p59aDiagonalToMarked cd.2 a).hasFDerivAt).differentiableAt) b]
    refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
    change fderiv ℂ (fun x => ∑ a : Fin 4, ∑ cd : Index × Index,
        (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 a) * S x cd.1 cd.2)
        (p59aDiagonalToMarked *ᵥ y) (Pi.single e 1) = _
    rw [(HasFDerivAt.fun_sum fun a _ => (hsum fun cd => p59aDiagonalToMarked cd.1 a *
      p59aDiagonalToMarked cd.2 a).hasFDerivAt).fderiv, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ =>
      p59a_fderiv_lincomb (ι := Index × Index) Finset.univ _ (fun cd x => S x cd.1 cd.2) _
        (fun cd _ => hd cd.1 cd.2) _
  have L4 (d : Index) : p59aMarkedD d (p59aMarkedTrace S) (p59aDiagonalToMarked *ᵥ y) =
      ∑ a, ∑ b, metricInverse a b * p59aMarkedD d (fun z => S z a b) (p59aDiagonalToMarked *ᵥ y) := by
    change fderiv ℂ (fun x => ∑ a : Index, ∑ b : Index, metricInverse a b * S x a b)
      (p59aDiagonalToMarked *ᵥ y) (Pi.single d 1) = _
    have hfd : HasFDerivAt (fun x => ∑ a : Index, ∑ b : Index, metricInverse a b * S x a b)
        (∑ a : Index, ∑ b : Index, metricInverse a b • fderiv ℂ (fun z => S z a b) (p59aDiagonalToMarked *ᵥ y))
        (p59aDiagonalToMarked *ᵥ y) :=
      HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        (hd a b).hasFDerivAt.const_mul (metricInverse a b)
    rw [hfd.fderiv]; simp [p59aMarkedD]
  have cons' (d : Index) : ∑ a, ∑ c, metricInverse a c *
      p59aMarkedD c (fun z => S z a d) (p59aDiagonalToMarked *ᵥ y) =
      (1 / 2 : ℂ) * ∑ a, ∑ b, metricInverse a b *
        p59aMarkedD d (fun z => S z a b) (p59aDiagonalToMarked *ᵥ y) := by
    rw [← L4 d]; exact cons d
  rw [L2]; simp only [c1Div, p59a_c1EtaInv_one, one_mul, L1]
  have key1 : ∑ a, ∑ e, p59aDiagonalToMarked e a * ∑ cd : Index × Index,
        (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 b) *
          p59aMarkedD e (fun z => S z cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) =
      ∑ cd : Index × Index, p59aDiagonalToMarked cd.2 b * ∑ e,
        (∑ a, p59aDiagonalToMarked e a * p59aDiagonalToMarked cd.1 a) *
          p59aMarkedD e (fun z => S z cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]; ring
  have key2 : ∑ e, p59aDiagonalToMarked e b * ∑ a, ∑ cd : Index × Index,
        (p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 a) *
          p59aMarkedD e (fun z => S z cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) =
      ∑ e, p59aDiagonalToMarked e b * ∑ cd : Index × Index,
        (∑ a, p59aDiagonalToMarked cd.1 a * p59aDiagonalToMarked cd.2 a) *
          p59aMarkedD e (fun z => S z cd.1 cd.2) (p59aDiagonalToMarked *ᵥ y) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]; ring
  rw [key1, key2]; simp only [p59a_diag_gram]
  have c0 := cons' (0, 0); have c1 := cons' (0, 1); have c2 := cons' (1, 0); have c3 := cons' (1, 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower]
    at c0 c1 c2 c3 ⊢
  norm_num at c0 c1 c2 c3 ⊢
  linear_combination (2 * p59aDiagonalToMarked (0, 0) b) * c0 +
    (2 * p59aDiagonalToMarked (0, 1) b) * c1 +
    (2 * p59aDiagonalToMarked (1, 0) b) * c2 +
    (2 * p59aDiagonalToMarked (1, 1) b) * c3

private theorem p59a_markedLinRicci_pushpull (H : C1Field) (S : Point → Index → Index → ℂ) (x : Point)
    (hH : ∀ k l, AnalyticAt ℂ (c1Comp H k l) (p59aMarkedToDiagonal *ᵥ x))
    (hric : ∀ k q, c1LinRicci 1 H (p59aMarkedToDiagonal *ᵥ x) k q =
      p59aPullTensor p59aDiagonalToMarked S (p59aMarkedToDiagonal *ᵥ x) k q) (b c : Index) :
    p59aMarkedLinRicci (p59aPushTensor p59aMarkedToDiagonal H) x b c = (1 / 2 : ℂ) * S x b c := by
  let Ψ := p59aMarkedToDiagonal
  let D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun p q k l =>
    c1D p (c1D q (c1Comp H k l)) (Ψ *ᵥ x)
  have hpush2 : ∀ a c' b' d',
      p59aMarkedD a (p59aMarkedD c' (fun y => p59aPushTensor Ψ H y b' d')) x =
        ∑ p, Ψ p a * ∑ q, Ψ q c' * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b' * Ψ kl.2 d') * D p q kl.1 kl.2 := by
    intro a c' b' d'
    let coef : Fin 4 × Fin 4 → ℂ := fun kl => Ψ kl.1 b' * Ψ kl.2 d'
    let G : C1Pt → ℂ := fun z => ∑ kl : Fin 4 × Fin 4, coef kl * c1Comp H kl.1 kl.2 z
    let g : Fin 4 → C1Pt → ℂ := fun q z => ∑ kl : Fin 4 × Fin 4, coef kl * c1D q (c1Comp H kl.1 kl.2) z
    let Φ : C1Pt → ℂ := fun z => ∑ q, Ψ q c' * g q z
    have near : ∀ᶠ z in 𝓝 (Ψ *ᵥ x), ∀ kl : Fin 4 × Fin 4, AnalyticAt ℂ (c1Comp H kl.1 kl.2) z :=
      eventually_all.mpr fun kl => (hH kl.1 kl.2).eventually_analyticAt
    have cont : Tendsto (fun y : Point => Ψ *ᵥ y) (𝓝 x) (𝓝 (Ψ *ᵥ x)) :=
      ((Matrix.mulVecLin Ψ).continuous_of_finiteDimensional).tendsto x
    have first : p59aMarkedD c' (fun y => p59aPushTensor Ψ H y b' d') =ᶠ[𝓝 x] fun y => Φ (Ψ *ᵥ y) := by
      filter_upwards [cont.eventually near] with y hy
      have hGd : DifferentiableAt ℂ G (Ψ *ᵥ y) :=
        (HasFDerivAt.fun_sum fun kl _ => (hy kl).differentiableAt.hasFDerivAt.const_mul (coef kl)).differentiableAt
      change p59aMarkedD c' (fun y => G (Ψ *ᵥ y)) y = _
      rw [p59a_markedD_comp Ψ G y hGd c']
      exact Finset.sum_congr rfl fun q _ => congrArg _
        (p59a_fderiv_lincomb Finset.univ coef (fun kl => c1Comp H kl.1 kl.2) _
          (fun kl _ => (hy kl).differentiableAt) _)
    have hg (q : Fin 4) : DifferentiableAt ℂ (g q) (Ψ *ᵥ x) :=
      (HasFDerivAt.fun_sum fun kl _ =>
        ((hH kl.1 kl.2).fderiv.differentiableAt.clm_apply
          (differentiableAt_const _)).hasFDerivAt.const_mul (coef kl)).differentiableAt
    have hΦ : DifferentiableAt ℂ Φ (Ψ *ᵥ x) :=
      (HasFDerivAt.fun_sum fun q _ => (hg q).hasFDerivAt.const_mul (Ψ q c')).differentiableAt
    have step : p59aMarkedD a (p59aMarkedD c' (fun y => p59aPushTensor Ψ H y b' d')) x =
        p59aMarkedD a (fun y => Φ (Ψ *ᵥ y)) x :=
      congrArg (fun F : Point →L[ℂ] ℂ => F (Pi.single a 1)) first.fderiv_eq
    rw [step, p59a_markedD_comp Ψ Φ x hΦ a]
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    change fderiv ℂ Φ (Ψ *ᵥ x) (Pi.single p 1) = _
    rw [p59a_fderiv_lincomb Finset.univ (fun q => Ψ q c') g _ (fun q _ => hg q)]
    exact Finset.sum_congr rfl fun q _ => congrArg _
      (p59a_fderiv_lincomb Finset.univ coef (fun kl => c1D q (c1Comp H kl.1 kl.2)) _
        (fun kl _ => (hH kl.1 kl.2).fderiv.differentiableAt.clm_apply (differentiableAt_const _)) _)
  have hcontract : ∀ (f : Fin 4 → Fin 4 → ℂ),
      ∑ a, ∑ d, metricInverse a d * ∑ p, ∑ l, Ψ p a * Ψ l d * f p l = (1 / 2 : ℂ) * ∑ p, f p p := by
    intro f
    have hswap : ∑ a, ∑ d, metricInverse a d * ∑ p, ∑ l, Ψ p a * Ψ l d * f p l =
        ∑ p, ∑ l, f p l * ∑ a, ∑ d, metricInverse a d * (Ψ p a * Ψ l d) := by
      calc ∑ a, ∑ d, metricInverse a d * ∑ p, ∑ l, Ψ p a * Ψ l d * f p l
          = ∑ a, ∑ d, ∑ p, ∑ l, f p l * (metricInverse a d * (Ψ p a * Ψ l d)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ a, ∑ p, ∑ l, ∑ d, f p l * (metricInverse a d * (Ψ p a * Ψ l d)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p, ∑ l, ∑ a, ∑ d, f p l * (metricInverse a d * (Ψ p a * Ψ l d)) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p, ∑ l, f p l * ∑ a, ∑ d, metricInverse a d * (Ψ p a * Ψ l d) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => by
                simp_rw [Finset.mul_sum]
    rw [hswap]
    dsimp only [Ψ]
    simp only [p59a_markedToDiag_contract, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hric_eq : p59aMarkedLinRicci (p59aPushTensor Ψ H) x b c =
      (1 / 2 : ℂ) * ∑ k, ∑ q, Ψ k b * Ψ q c * c1LinRicci 1 H (Ψ *ᵥ x) k q := by
    unfold p59aMarkedLinRicci
    simp only [hpush2, c1LinRicci, c1LinRiemann, p59a_c1EtaInv_one, one_mul]
    have t1 : ∑ a, ∑ d, metricInverse a d *
          (∑ p, Ψ p a * ∑ q, Ψ q c * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b * Ψ kl.2 d) * D p q kl.1 kl.2) =
        (1 / 2 : ℂ) * ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D p q k p := by
      have hrw : (∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D p q k p) =
          ∑ p, (∑ q, ∑ k, Ψ q c * Ψ k b * D p q k p) := by
        calc ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D p q k p
            = ∑ k, ∑ p, ∑ q, Ψ q c * Ψ k b * D p q k p :=
                Finset.sum_congr rfl fun k _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ p, ∑ k, ∑ q, Ψ q c * Ψ k b * D p q k p := Finset.sum_comm
          _ = ∑ p, ∑ q, ∑ k, Ψ q c * Ψ k b * D p q k p := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [hrw, ← hcontract (fun p l => ∑ q, ∑ k, Ψ q c * Ψ k b * D p q k l)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      calc ∑ q, ∑ k, ∑ l, Ψ p a * (Ψ q c * (Ψ k b * Ψ l d * D p q k l))
          = ∑ q, ∑ l, ∑ k, Ψ p a * Ψ l d * (Ψ q c * Ψ k b * D p q k l) :=
              Finset.sum_congr rfl fun q _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ l, ∑ q, ∑ k, Ψ p a * Ψ l d * (Ψ q c * Ψ k b * D p q k l) := Finset.sum_comm
    have t2 : ∑ a, ∑ d, metricInverse a d *
          (∑ p, Ψ p b * ∑ q, Ψ q d * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 c) * D p q kl.1 kl.2) =
        (1 / 2 : ℂ) * ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D k p p q := by
      have hrw : (∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D k p p q) =
          ∑ p, (∑ k, ∑ q, Ψ k b * Ψ q c * D k p p q) := by
        calc ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D k p p q
            = ∑ k, ∑ p, ∑ q, Ψ k b * Ψ q c * D k p p q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ k, ∑ q, Ψ k b * Ψ q c * D k p p q := Finset.sum_comm
      rw [hrw, ← hcontract (fun a1 a2 => ∑ k, ∑ q, Ψ k b * Ψ q c * D k a2 a1 q)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      calc ∑ k, ∑ a2, ∑ a1, ∑ q, Ψ k b * (Ψ a2 d * (Ψ a1 a * Ψ q c * D k a2 a1 q))
          = ∑ k, ∑ a1, ∑ a2, ∑ q, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k a2 a1 q) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
                  Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ a1, ∑ k, ∑ a2, ∑ q, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k a2 a1 q) := Finset.sum_comm
        _ = ∑ a1, ∑ a2, ∑ k, ∑ q, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k a2 a1 q) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have t3 : ∑ a, ∑ d, metricInverse a d *
          (∑ p, Ψ p a * ∑ q, Ψ q d * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b * Ψ kl.2 c) * D p q kl.1 kl.2) =
        (1 / 2 : ℂ) * ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D p p k q := by
      have hrw : (∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D p p k q) =
          ∑ p, (∑ k, ∑ q, Ψ k b * Ψ q c * D p p k q) := by
        calc ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D p p k q
            = ∑ k, ∑ p, ∑ q, Ψ k b * Ψ q c * D p p k q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ k, ∑ q, Ψ k b * Ψ q c * D p p k q := Finset.sum_comm
      rw [hrw, ← hcontract (fun a1 a2 => ∑ k, ∑ q, Ψ k b * Ψ q c * D a1 a2 k q)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by ring
    have t4 : ∑ a, ∑ d, metricInverse a d *
          (∑ p, Ψ p b * ∑ q, Ψ q c * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 d) * D p q kl.1 kl.2) =
        (1 / 2 : ℂ) * ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D k q p p := by
      have hrw : (∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D k q p p) =
          ∑ p, (∑ k, ∑ q, Ψ k b * Ψ q c * D k q p p) := by
        calc ∑ k, ∑ q, ∑ p, Ψ k b * Ψ q c * D k q p p
            = ∑ k, ∑ p, ∑ q, Ψ k b * Ψ q c * D k q p p := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ k, ∑ q, Ψ k b * Ψ q c * D k q p p := Finset.sum_comm
      rw [hrw, ← hcontract (fun a1 a2 => ∑ k, ∑ q, Ψ k b * Ψ q c * D k q a1 a2)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      calc ∑ k, ∑ q, ∑ a1, ∑ a2, Ψ k b * (Ψ q c * (Ψ a1 a * Ψ a2 d * D k q a1 a2))
          = ∑ k, ∑ a1, ∑ q, ∑ a2, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k q a1 a2) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun q _ =>
                  Finset.sum_congr rfl fun a2 _ => by ring
        _ = ∑ a1, ∑ k, ∑ q, ∑ a2, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k q a1 a2) := Finset.sum_comm
        _ = ∑ a1, ∑ k, ∑ a2, ∑ q, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k q a1 a2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1, ∑ a2, ∑ k, ∑ q, Ψ a1 a * Ψ a2 d * (Ψ k b * Ψ q c * D k q a1 a2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have esplit : ∀ a d, metricInverse a d * ((1 / 2 : ℂ) *
        ((∑ p, Ψ p a * ∑ q, Ψ q c * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b * Ψ kl.2 d) * D p q kl.1 kl.2) +
         (∑ p, Ψ p b * ∑ q, Ψ q d * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 c) * D p q kl.1 kl.2) -
         (∑ p, Ψ p a * ∑ q, Ψ q d * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b * Ψ kl.2 c) * D p q kl.1 kl.2) -
         (∑ p, Ψ p b * ∑ q, Ψ q c * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 d) * D p q kl.1 kl.2))) =
        (1 / 2 : ℂ) * (metricInverse a d * (∑ p, Ψ p a * ∑ q, Ψ q c * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b * Ψ kl.2 d) * D p q kl.1 kl.2)) +
        (1 / 2 : ℂ) * (metricInverse a d * (∑ p, Ψ p b * ∑ q, Ψ q d * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 c) * D p q kl.1 kl.2)) -
        (1 / 2 : ℂ) * (metricInverse a d * (∑ p, Ψ p a * ∑ q, Ψ q d * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 b * Ψ kl.2 c) * D p q kl.1 kl.2)) -
        (1 / 2 : ℂ) * (metricInverse a d * (∑ p, Ψ p b * ∑ q, Ψ q c * ∑ kl : Fin 4 × Fin 4, (Ψ kl.1 a * Ψ kl.2 d) * D p q kl.1 kl.2)) :=
      fun a d => by ring
    simp only [esplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, t1, t2, t3, t4]
    dsimp only [D]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hric_eq]
  have hround : p59aDiagonalToMarked *ᵥ (p59aMarkedToDiagonal *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, p59a_diag_marked_mul, Matrix.one_mulVec]
  dsimp only [Ψ]
  simp only [hric, p59aPullTensor, hround]
  congr 1
  have h1 (a b' : Index) : ∑ k, p59aDiagonalToMarked a k * p59aMarkedToDiagonal k b' = if a = b' then 1 else 0 := by
    rw [← Matrix.mul_apply, p59a_diag_marked_mul, Matrix.one_apply]
  calc ∑ k, ∑ q, p59aMarkedToDiagonal k b * p59aMarkedToDiagonal q c *
          ∑ ad : Index × Index, (p59aDiagonalToMarked ad.1 k * p59aDiagonalToMarked ad.2 q) * S x ad.1 ad.2
      = ∑ ad : Index × Index, (∑ k, p59aDiagonalToMarked ad.1 k * p59aMarkedToDiagonal k b) *
          (∑ q, p59aDiagonalToMarked ad.2 q * p59aMarkedToDiagonal q c) * S x ad.1 ad.2 := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]; ring
    _ = S x b c := by
        simp only [h1]
        rw [Finset.sum_eq_single (b, c)]
        · simp
        · intro ad _ hne; rcases ad with ⟨a, d⟩
          by_cases ha : a = b
          · by_cases hd : d = c
            · exact absurd (by rw [ha, hd]) hne
            · simp [hd]
          · simp [ha]
        · intro hn; exact absurd (Finset.mem_univ _) hn

private theorem p59a_optical_potential_taylor_parts
    (F : Point → Index → Index → ℂ) (hF : ∀ a b, AnalyticAt ℂ (fun x => F x a b) 0)
    (sym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, F x a b = F x b a)
    (A : Point → Index → Index → ℂ) (hA : ∀ a b, AnalyticAt ℂ (fun x => A x a b) 0)
    (σ : Point → ℂ) (hσ : AnalyticAt ℂ σ 0)
    (ric : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      p59aMarkedLinRicci F x b c = 2 * A x b c + metric b c * σ x) :
    let T : Index → Index → MvPowerSeries Index ℂ := fun a b => taylor (fun x => F x a b) (hF a b)
    (∀ b c, p59aSeriesLinRicci T b c =
      (2 : ℂ) • taylor (fun x => A x b c) (hA b c) + metric b c • taylor σ hσ) ∧
    (∀ a b, T a b = T b a) ∧
    (∃ hf : ∀ i j, AnalyticAt ℂ (fun x => p59aMarkedTraceFree F x i j) 0,
      ∀ i j, taylor (fun x => p59aMarkedTraceFree F x i j) (hf i j) =
        T i j - ((1 / 4 : ℂ) * metric i j) • ∑ c, ∑ d, metricInverse c d • T c d) := by
  let T : Index → Index → MvPowerSeries Index ℂ := fun a b => taylor (fun x => F x a b) (hF a b)
  have base (a b : Index) : p59aTaylorRep (fun x => F x a b) (T a b) := p59aTaylorRep.of _ (hF a b)
  have left (b c : Index) : p59aTaylorRep (fun x => p59aMarkedLinRicci F x b c) (p59aSeriesLinRicci T b c) := by
    unfold p59aMarkedLinRicci p59aSeriesLinRicci
    refine p59aTaylorRep.sum _ fun a => p59aTaylorRep.sum _ fun d => p59aTaylorRep.smul _ (p59aTaylorRep.smul _ ?_)
    exact (((((base b d).deriv c).deriv a).add (((base a c).deriv d).deriv b)).sub
      (((base b c).deriv d).deriv a)).sub (((base a d).deriv c).deriv b)
  have right (b c : Index) : p59aTaylorRep (fun x => 2 * A x b c + metric b c * σ x)
      ((2 : ℂ) • taylor (fun x => A x b c) (hA b c) + metric b c • taylor σ hσ) :=
    ((p59aTaylorRep.of _ (hA b c)).smul 2).add ((p59aTaylorRep.of _ hσ).smul (metric b c))
  have series (b c : Index) : p59aSeriesLinRicci T b c =
      (2 : ℂ) • taylor (fun x => A x b c) (hA b c) + metric b c • taylor σ hσ :=
    ((left b c).germ (ric.mono fun x hx => hx b c)).unique (right b c)
  have htrc (c d : Index) : AnalyticAt ℂ (fun x => metricInverse c d * F x c d) 0 :=
    analyticAt_const.mul (hF c d)
  have htrIn (c : Index) : AnalyticAt ℂ (fun x => ∑ d, metricInverse c d * F x c d) 0 :=
    Finset.univ.analyticAt_fun_sum fun d _ => htrc c d
  have htr : AnalyticAt ℂ (fun x => ∑ c, ∑ d, metricInverse c d * F x c d) 0 :=
    Finset.univ.analyticAt_fun_sum fun c _ => htrIn c
  have hf (i j : Index) : AnalyticAt ℂ (fun x => p59aMarkedTraceFree F x i j) 0 :=
    (hF i j).sub (analyticAt_const.mul htr)
  have Tsym (a b : Index) : T a b = T b a :=
    taylor_germ_eq _ _ _ _ (sym.mono fun x hx => hx a b)
  have Ttr : taylor (fun x => ∑ c, ∑ d, metricInverse c d * F x c d) htr =
      ∑ c, ∑ d, metricInverse c d • T c d := by
    rw [taylor_finset_sum Finset.univ _ htrIn]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [taylor_finset_sum Finset.univ _ (htrc c)]
    exact Finset.sum_congr rfl fun d _ => p59a_taylor_const_mul _ _ (hF c d) _
  have Tf (i j : Index) : taylor (fun x => p59aMarkedTraceFree F x i j) (hf i j) =
      T i j - ((1 / 4 : ℂ) * metric i j) • ∑ c, ∑ d, metricInverse c d • T c d := by
    rw [taylor_germ_eq (fun x => p59aMarkedTraceFree F x i j)
        ((fun x => F x i j) - ((fun _ => (1 / 4 : ℂ) * metric i j) *
          fun x => ∑ c, ∑ d, metricInverse c d * F x c d))
        (hf i j) ((hF i j).sub (analyticAt_const.mul htr)) (Eventually.of_forall fun _ => rfl),
      taylor_sub _ _ (hF i j) (analyticAt_const.mul htr),
      taylor_mul _ _ analyticAt_const htr, taylor_constant, Ttr, ← MvPowerSeries.smul_eq_C_mul]
  exact ⟨series, Tsym, hf, Tf⟩

private theorem p59a_hom_linRicci [P59A5aCtx]
    (T : Index → Index → MvPowerSeries Index ℂ) (r : ℕ) (b c : Index) :
    appendixCSpatialHomogeneous r (p59aSeriesLinRicci T b c) =
      d5LinRicci (fun a₁ b₁ => appendixCSpatialHomogeneous (r + 2) (T a₁ b₁)) b c := by
  simp only [d5LinRicci, d5LinRiemann, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, d5Ev4, d5Ev2, d5Ev1,
    LinearMap.proj_apply, p59aSeriesLinRicci, map_sum, map_smul, map_add, map_sub, p59a_hom_pderiv]

private theorem p59a_trace_mem_hom {k : ℕ} (H : D5Tensor) (hom : ∀ a b, H a b ∈ d5Hom k) :
    d5Trace H ∈ d5Hom k := by
  rw [p59a_d5Trace_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hom a b)

private theorem p59a_trace_etaMul (g : D5Poly) : d5Trace (d5EtaMul g) = (4 : ℂ) • g := by
  rw [p59a_d5Trace_apply]
  simp only [d5EtaMul, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
    ← Finset.sum_smul, p59a_eta_trace_sum]

private theorem p59a_tf_etaMul (g : D5Poly) : d5TF (d5EtaMul g) = 0 := by
  change d5EtaMul g - (1 / 4 : ℂ) • d5EtaMul (d5Trace (d5EtaMul g)) = 0
  rw [p59a_trace_etaMul, map_smul, smul_smul]; norm_num

private theorem p59a_tf_mem_symTF {k : ℕ} (H : D5Tensor) (hom : ∀ a b, H a b ∈ d5Hom k)
    (sym : ∀ a b, H a b = H b a) : d5TF H ∈ d5SymTF k := by
  unfold d5SymTF
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Submodule.mem_iInf, Submodule.mem_comap]
    intro a b
    exact Submodule.sub_mem _ (hom a b)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (p59a_trace_mem_hom H hom)))
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply]
    intro a b; show d5TF H a b - d5TF H b a = 0
    rw [p59a_d5TF_entry, p59a_d5TF_entry, sym a b, metric_symmetric a b, sub_self]
  · rw [LinearMap.mem_ker]; change d5Trace (H - (1 / 4 : ℂ) • d5EtaMul (d5Trace H)) = 0
    rw [map_sub, map_smul, p59a_trace_etaMul, smul_smul]; norm_num

private theorem p59a_schoutenTF_tf_of_ricci [P59A5aCtx] (H A : D5Tensor) (sPoly : D5Poly)
    (hAtr : d5Trace A = 0) (Hric : d5LinRicci H = (2 : ℂ) • A + d5EtaMul sPoly) :
    d5SchoutenTF (d5TF H) - A = (1 / 8 : ℂ) • d5Hess0 (d5Trace H) := by
  have hs1 : d5SchoutenTF H = A := by
    change d5TF ((1 / 2 : ℂ) • (d5LinRicci H - (1 / 6 : ℂ) • d5EtaMul (d5Trace (d5LinRicci H)))) = _
    rw [map_smul, map_sub, map_smul, p59a_tf_etaMul, smul_zero, sub_zero, Hric, map_add, map_smul,
      p59a_tf_etaMul, add_zero, smul_smul]
    have htfA : d5TF A = A := by
      change A - (1 / 4 : ℂ) • d5EtaMul (d5Trace A) = _
      rw [hAtr, map_zero, smul_zero, sub_zero]
    rw [htfA]; norm_num
  have htfH : d5TF H = H - (1 / 4 : ℂ) • d5EtaMul (d5Trace H) := rfl
  rw [htfH, map_sub, map_smul, hs1, hPEta (d5Trace H), smul_smul, sub_right_comm, sub_self,
    zero_sub, ← neg_smul]
  congr 1; norm_num

private theorem p59a_obstruction_mk_of_hess [P59A5aCtx] {m : ℕ} (hm : 2 ≤ m)
    (x : D5Tensor) (hx : x ∈ d5SymTF m) (Aq : d5SymTF (m - 2))
    (diff : d5SchoutenTF x - (Aq : D5Tensor) ∈ d5HessImage m) :
    d5Obstruction m (Submodule.Quotient.mk ⟨x, hx⟩) = (Submodule.Quotient.mk Aq : D5Q m) := by
  obtain ⟨_, eq⟩ := (hSymEx m hm).1 ⟨x, hx⟩
  rw [eq, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  dsimp only
  exact diff

private theorem p59a_d5TF_symTF_and_diff [P59A5aCtx]
    {r : ℕ} {H : D5Tensor} (Hhom : ∀ a b, H a b ∈ d5Hom (r + 2)) (Hsym : ∀ a b, H a b = H b a)
    {Aq : d5SymTF (r + 2 - 2)} {sPoly : D5Poly}
    (Hric : d5LinRicci H = (2 : ℂ) • (Aq : D5Tensor) + d5EtaMul sPoly) :
    ∃ hmem : d5TF H ∈ d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk ⟨d5TF H, hmem⟩) =
        (Submodule.Quotient.mk Aq : D5Q (r + 2)) := by
  have hmem : d5TF H ∈ d5SymTF (r + 2) := p59a_tf_mem_symTF H Hhom Hsym
  have hdiff : d5SchoutenTF (d5TF H) - (Aq : D5Tensor) ∈ d5HessImage (r + 2) := by
    rw [p59a_schoutenTF_tf_of_ricci H (Aq : D5Tensor) sPoly (p59a_symTF_trace Aq.2) Hric]
    exact Submodule.mem_map.mpr ⟨(1 / 8 : ℂ) • d5Trace H,
      Submodule.smul_mem _ _ (p59a_trace_mem_hom H Hhom), map_smul d5Hess0 _ _⟩
  exact ⟨hmem, p59a_obstruction_mk_of_hess (m := r + 2) (by omega) (d5TF H) hmem Aq hdiff⟩

private theorem p59a_optical_potential_of_ricci_field
    [P59A5aCtx]
    (F : Point → Index → Index → ℂ) (hF : ∀ a b, AnalyticAt ℂ (fun x => F x a b) 0)
    (sym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, F x a b = F x b a)
    (A : Point → Index → Index → ℂ) (hA : ∀ a b, AnalyticAt ℂ (fun x => A x a b) 0)
    (σ : Point → ℂ) (hσ : AnalyticAt ℂ σ 0)
    (ric : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      p59aMarkedLinRicci F x b c = 2 * A x b c + metric b c * σ x)
    (Aq : ∀ r, d5SymTF (r + 2 - 2))
    (taylorA : ∀ r b c, p59aFiniteSpatialTaylor r (hA b c) ((Aq r : D5Tensor) b c)) :
    ∀ r, ∃ h : d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk h) = (Submodule.Quotient.mk (Aq r) : D5Q (r + 2)) ∧
      ∀ x : Index → ℂ, ∀ i j,
        MvPolynomial.eval x (h.1 i j) =
          ampTaylorCoeff (fun t : ℂ => p59aMarkedTraceFree F (t • x) i j) (r + 2) := by
  let T : Index → Index → MvPowerSeries Index ℂ := fun a b => taylor (fun x => F x a b) (hF a b)
  obtain ⟨series, Tsym, hf, Tf⟩ := p59a_optical_potential_taylor_parts F hF sym A hA σ hσ ric
  intro r
  let H : D5Tensor := fun a b => appendixCSpatialHomogeneous (r + 2) (T a b)
  have Hhom (a b : Index) : H a b ∈ d5Hom (r + 2) := p59a_hom_mem _ _
  have Hsym (a b : Index) : H a b = H b a :=
    congrArg (appendixCSpatialHomogeneous (r + 2)) (Tsym a b)
  have Hric : d5LinRicci H = (2 : ℂ) • (Aq r : D5Tensor) +
      d5EtaMul (appendixCSpatialHomogeneous r (taylor σ hσ)) := by
    funext b c
    have hAq : appendixCSpatialHomogeneous r (taylor (fun x => A x b c) (hA b c)) = (Aq r : D5Tensor) b c :=
      p59a_hom_of_finiteTaylor (p59a_symTF_entry_hom (Aq r).2 b c) (taylorA r b c)
    rw [← p59a_hom_linRicci T r b c, series b c, map_add, map_smul, map_smul, hAq]
    rfl
  obtain ⟨hmem, hob⟩ := p59a_d5TF_symTF_and_diff Hhom Hsym Hric
  refine ⟨⟨d5TF H, hmem⟩, hob, fun x i j => ?_⟩
  rw [show ampTaylorCoeff (fun t : ℂ => p59aMarkedTraceFree F (t • x) i j) (r + 2) = _ from
    (hSpRev (fun y => p59aMarkedTraceFree F y i j) (hf i j) (r + 2) x).symm, Tf i j]
  refine congrArg (MvPolynomial.eval x) ?_
  dsimp only; rw [p59a_d5TF_entry, p59a_d5Trace_apply]
  simp only [map_sub, map_smul, map_sum, smul_smul]; rfl

private theorem p59a_uniform_schouten_field
    [P59A5aCtx]
    {k N : ℕ} {V₁ : Set (GenerationParam k)} {η₁ r_pt_1 : ℝ}
    {g_trial : GenerationParam k → ℂ → MetricField}
    (hV₁ : IsOpen V₁) (hη₁ : 0 < η₁) (hr_pt_1 : 0 < r_pt_1)
    (hdet : ∀ p ∈ V₁, ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r_pt_1, (g_trial p ε x).det ≠ 0)
    (hga : ∀ a₁ b₁ : Index,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
        (V₁ ×ˢ (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r_pt_1))) :
    (∀ a₁ b₁ : Index,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × Point =>
          p59aTrialSchoutenField (g_trial v.1) N v.2 a₁ b₁)
        (V₁ ×ˢ ball (0 : Point) r_pt_1)) ∧
    ∀ p ∈ V₁, ∀ (d : ℕ) (a₁ b₁ : Index) (v : Point)
      (hA : AnalyticAt ℂ (fun x => p59aTrialSchoutenField (g_trial p) N x a₁ b₁) 0),
      MvPolynomial.eval v (appendixCSpatialHomogeneous d (taylor _ hA)) =
        ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t : ℂ =>
          generationTraceFreeSchouten (g_trial p ε) (t • v) a₁ b₁) d) (N + 1) := by
  let gf : GenerationParam k × ℂ → MetricField := fun u => g_trial u.1 u.2
  have hS_ana : ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ
      (fun u : ℂ × (GenerationParam k × Point) =>
        generationTraceFreeSchouten (g_trial u.2.1 u.1) u.2.2 a₁ b₁)
      (ball (0 : ℂ) η₁ ×ˢ (V₁ ×ˢ ball (0 : Point) r_pt_1)) := by
    intro a₁ b₁ u hu
    have hreg : ∀ i j, AnalyticAt ℂ (fun y : (GenerationParam k × ℂ) × Point => gf y.1 y.2 i j)
        ((u.2.1, u.1), u.2.2) := fun i j =>
      AnalyticAt.comp
        (g := fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 i j)
        (f := fun y : (GenerationParam k × ℂ) × Point => (y.1.1, (y.1.2, y.2)))
        (hga i j (u.2.1, (u.1, u.2.2)) ⟨hu.2.1, hu.1, hu.2.2⟩)
        ((analyticAt_fst.comp analyticAt_fst).prod
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
    have hsw : AnalyticAt ℂ (fun w : ℂ × (GenerationParam k × Point) => ((w.2.1, w.1), w.2.2)) u :=
      ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst).prod
        (analyticAt_snd.comp analyticAt_snd)
    exact AnalyticAt.comp
      (g := fun y : (GenerationParam k × ℂ) × Point => generationTraceFreeSchouten (gf y.1) y.2 a₁ b₁)
      (f := fun w : ℂ × (GenerationParam k × Point) => ((w.2.1, w.1), w.2.2))
      (p59a_schouten_joint gf ((u.2.1, u.1), u.2.2) hreg (hdet u.2.1 hu.2.1 u.1 hu.1 u.2.2 hu.2.2) a₁ b₁) hsw
  have hA_joint : ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × Point => p59aTrialSchoutenField (g_trial v.1) N v.2 a₁ b₁)
      (V₁ ×ˢ ball (0 : Point) r_pt_1) := fun a₁ b₁ =>
    (hAmp (GenerationParam k × Point) (V₁ ×ˢ ball (0 : Point) r_pt_1) η₁ _
      (hV₁.prod isOpen_ball) hη₁ (hS_ana a₁ b₁)).1 (N + 1)
  refine ⟨hA_joint, fun p hp d a₁ b₁ v hA => ?_⟩
  let G : ℂ × ℂ → ℂ := fun w => generationTraceFreeSchouten (g_trial p w.1) (w.2 • v) a₁ b₁
  let U : Set ℂ := (fun t : ℂ => t • v) ⁻¹' ball (0 : Point) r_pt_1
  have hU : IsOpen U := isOpen_ball.preimage (continuous_id.smul continuous_const)
  have h0 : (0 : ℂ) ∈ U := by
    show (0 : ℂ) • v ∈ ball (0 : Point) r_pt_1; rw [zero_smul]; exact mem_ball_self hr_pt_1
  have hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) η₁ ×ˢ U) := fun w hw =>
    AnalyticAt.comp
      (g := fun u : ℂ × (GenerationParam k × Point) =>
        generationTraceFreeSchouten (g_trial u.2.1 u.1) u.2.2 a₁ b₁)
      (f := fun z : ℂ × ℂ => (z.1, (p, z.2 • v)))
      (hS_ana a₁ b₁ (w.1, (p, w.2 • v)) ⟨hw.1, hp, hw.2⟩)
      (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.fun_smul analyticAt_const)))
  rw [hSpRev _ hA d v]
  have key := (hAmp ℂ U η₁ G hU hη₁ hG).2 (N + 1) d 0 h0 (fun _ => 1)
  have e1 : ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => G (ε, t)) (N + 1)) d =
      ((d.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ d (fun y => ampTaylorCoeff (fun ε => G (ε, y)) (N + 1)) 0 (fun _ => 1) := rfl
  have e2 : (fun ε => ampTaylorCoeff (fun t => G (ε, t)) d) =
      fun ε => ((d.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ d (fun y => G (ε, y)) 0 (fun _ => 1) := rfl
  have hcmul : ampTaylorCoeff (fun ε => ((d.factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ d (fun y => G (ε, y)) 0 (fun _ => 1)) (N + 1) =
      ((d.factorial : ℂ))⁻¹ * ampTaylorCoeff (fun ε =>
        iteratedFDeriv ℂ d (fun y => G (ε, y)) 0 (fun _ => 1)) (N + 1) := by
    unfold ampTaylorCoeff; rw [iteratedDeriv_const_mul_field]; simp only [smul_eq_mul]; ring
  exact e1.trans (by rw [key, e2, hcmul])

private theorem p59a_uniform_potential_bound
    [P59A5aCtx]
    {k N : ℕ} {V' V₁ : Set (GenerationParam k)} {η₁ r_pt_1 : ℝ}
    {g_trial : GenerationParam k → ℂ → MetricField}
    {schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2)}
    (hV₁ : IsOpen V₁) (hVc : IsCompact (closure V')) (hV'V₁ : closure V' ⊆ V₁)
    (hη₁ : 0 < η₁) (hr_pt_1 : 0 < r_pt_1)
    (hdet : ∀ p ∈ V₁, ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r_pt_1, (g_trial p ε x).det ≠ 0)
    (hga : ∀ a₁ b₁ : Index,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
        (V₁ ×ˢ (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r_pt_1)))
    (hSch : ∀ p ∈ V', ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N (g_trial p) m (schouten p m) ∧
      d5SymbolD m (Submodule.Quotient.mk (schouten p m) : D5Q m) = 0) :
    ∃ L_pot J_pot : ℝ, 0 ≤ L_pot ∧ 0 ≤ J_pot ∧
      ∀ p ∈ V', ∀ m : ℕ, ∃ h : d5SymTF (m + 2),
        d5Obstruction (m + 2) (Submodule.Quotient.mk h) =
          (Submodule.Quotient.mk (schouten p (m + 2)) : D5Q (m + 2)) ∧
        ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
          ‖MvPolynomial.eval x (h.1 i j)‖ ≤ L_pot * J_pot ^ m := by
  obtain ⟨hA_joint, hA_radial⟩ := p59a_uniform_schouten_field hV₁ hη₁ hr_pt_1 hdet hga
  let A_unif : GenerationParam k → Point → Index → Index → ℂ :=
    fun p => p59aTrialSchoutenField (g_trial p) N
  let R_A : ℝ := r_pt_1 / 2
  have hRA : 0 < R_A := half_pos hr_pt_1
  let R_B : ℝ := R_A / 2
  have hRB : 0 < R_B := half_pos hRA
  have hRB_lt_1 : R_B < r_pt_1 := by dsimp [R_B, R_A]; linarith
  have hDA_diff : ∀ a b c : Index, DifferentiableOn ℂ
      (fun v : GenerationParam k × Point => p59aMarkedD c (fun y => A_unif v.1 y a b) v.2)
      (V₁ ×ˢ ball (0 : Point) r_pt_1) := fun a b c =>
    hHolo.2.2.1 hV₁ isOpen_ball (hA_joint a b).differentiableOn (Pi.single c 1)
  let K_px : Set (GenerationParam k × Point) := closure V' ×ˢ closedBall (0 : Point) R_B
  have hK_comp : IsCompact K_px := hVc.prod (isCompact_closedBall (0 : Point) R_B)
  have hK_sub : K_px ⊆ V₁ ×ˢ ball (0 : Point) r_pt_1 :=
    Set.prod_mono hV'V₁ (closedBall_subset_ball hRB_lt_1)
  obtain ⟨M_A, hMA0, hMA_bd⟩ := p59a_compact_finset_norm_bound hK_comp
    (fun (ab : Index × Index) (v : GenerationParam k × Point) => A_unif v.1 v.2 ab.1 ab.2)
    (fun ab => (hA_joint ab.1 ab.2).continuousOn.mono hK_sub)
  obtain ⟨M_DA, hMDA0, hMDA_bd⟩ := p59a_compact_finset_norm_bound hK_comp
    (fun (abc : Index × Index × Index) (v : GenerationParam k × Point) =>
      p59aMarkedD abc.2.2 (fun y => A_unif v.1 y abc.1 abc.2.1) v.2)
    (fun abc => (hDA_diff abc.1 abc.2.1 abc.2.2).continuousOn.mono hK_sub)
  let M_q : ℝ := 4 * R_B * (16 * M_DA)
  let M_S : ℝ := 4 * M_A + 4 * M_q
  let M_SC : ℝ := 16 * M_S
  have hMq0 : 0 ≤ M_q := by positivity
  have hMS0 : 0 ≤ M_S := by positivity
  have hMSC0 : 0 ≤ M_SC := by positivity
  let R_c1 : ℝ := R_B / 2
  have hRc1 : 0 < R_c1 := half_pos hRB
  obtain ⟨c_p, C_p, hc_p, hC_p, hPot⟩ := hPotEx 1 (Or.inl rfl)
  let R_out : ℝ := c_p * R_c1
  have hRout : 0 < R_out := mul_pos hc_p hRc1
  let ρ_pot : ℝ := R_out / 2
  have hρ_pot : 0 < ρ_pot := half_pos hRout
  let M_H : ℝ := C_p * R_c1 ^ 2 * M_SC
  let M_F : ℝ := 16 * M_H
  let M_f : ℝ := M_F + 4 * M_F
  have hMH0 : 0 ≤ M_H := by positivity
  have hMF0 : 0 ≤ M_F := by positivity
  have hMf0 : 0 ≤ M_f := by positivity
  refine ⟨M_f / ρ_pot ^ 2, ρ_pot⁻¹, div_nonneg hMf0 (pow_nonneg hρ_pot.le 2), inv_nonneg.mpr hρ_pot.le,
    fun p hp => ?_⟩
  have hp₁ : p ∈ V₁ := hV'V₁ (subset_closure hp)
  have hA_p : ∀ a b, AnalyticOnNhd ℂ (fun x => A_unif p x a b) (ball (0 : Point) r_pt_1) :=
    fun a b x hx => (hA_joint a b (p, x) ⟨hp₁, hx⟩).comp (analyticAt_const.prod analyticAt_id)
  have hA_0 : ∀ a b, AnalyticAt ℂ (fun x => A_unif p x a b) 0 :=
    fun a b => hA_p a b 0 (mem_ball_self hr_pt_1)
  have htaylorA : ∀ r a b, p59aFiniteSpatialTaylor r (hA_0 a b) ((schouten p (r + 2) : D5Tensor) a b) := by
    intro r a b
    have hom : appendixCSpatialHomogeneous r (taylor _ (hA_0 a b)) =
        ((schouten p (r + 2) : D5Tensor) a b) := by
      apply MvPolynomial.funext; intro v
      rw [hA_radial p hp₁ r a b v (hA_0 a b)]
      exact ((hSch p hp (r + 2) (by omega)).1 a b v).symm
    rw [← hom]; exact p59a_hom_taylor r (hA_0 a b)
  have hclosed : ∀ r, d5Ext (d5Div (schouten p (r + 2)).1) = 0 := fun r => by
    have key := (hSymEx (r + 2) (by omega)).2.1 (schouten p (r + 2))
    rw [(hSch p hp (r + 2) (by omega)).2] at key; rw [← key]; rfl
  have hballA := p59a_closed_ball_facts hr_pt_1 (A_unif p) hA_p (fun r => schouten p (r + 2))
    htaylorA hclosed
  have hanaω : ∀ x ∈ ball (0 : Point) R_A, ∀ b, AnalyticAt ℂ (fun y => p59aMarkedDiv (A_unif p) y b) x :=
    fun x hx b => Finset.univ.analyticAt_fun_sum fun i _ =>
      Finset.univ.analyticAt_fun_sum fun j _ =>
        analyticAt_const.fun_mul (p59a_analytic_markedD (hA_p i b x (ball_subset_ball (half_lt_self hr_pt_1).le hx)) j)
  obtain ⟨hanaQ, hdQ⟩ := p59a_radial_primitive (fun b y => p59aMarkedDiv (A_unif p) y b) R_A
    hanaω (fun x hx => (hballA x hx).2.2)
  let q_p : Point → ℂ := p59aRadialPrimitive (fun b y => p59aMarkedDiv (A_unif p) y b)
  let S_p : Point → Index → Index → ℂ := p59aPotentialSource (A_unif p) q_p
  obtain ⟨hanaS, hsymS, hconsS⟩ := p59a_potential_source_conserved (A_unif p) q_p R_A
    (fun x hx => ⟨⟨fun a b => hA_p a b x (ball_subset_ball (half_lt_self hr_pt_1).le hx),
      (hballA x hx).1⟩, (hballA x hx).2.1⟩) hanaQ hdQ
  have hq_bd : ∀ x ∈ ball (0 : Point) R_B, ‖q_p x‖ ≤ M_q := by
    intro x hx
    have hx_norm : ‖x‖ ≤ R_B := (mem_ball_zero_iff.mp hx).le
    have hint_bd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖∑ b : Index, x b * p59aMarkedDiv (A_unif p) ((s : ℂ) • x) b‖ ≤ M_q := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hsx : ((s : ℂ) • x) ∈ closedBall (0 : Point) R_B := by
        rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans hx_norm
      have hdiv_bd : ∀ b : Index, ‖p59aMarkedDiv (A_unif p) ((s : ℂ) • x) b‖ ≤ 16 * M_DA := fun b => by
        calc ‖∑ a : Index, ∑ c : Index, metricInverse a c * p59aMarkedD c (fun y => A_unif p y a b) ((s : ℂ) • x)‖
            ≤ ∑ a : Index, ∑ c : Index, ‖metricInverse a c * p59aMarkedD c (fun y => A_unif p y a b) ((s : ℂ) • x)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
          _ ≤ ∑ _a : Index, ∑ _c : Index, M_DA := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => by
              rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) (p59a_eta_entry_norm a c).2).trans
                (hMDA_bd (a, b, c) (p, (s : ℂ) • x) ⟨subset_closure hp, hsx⟩)
          _ = 16 * M_DA := by simp [Fintype.card_prod]; ring
      calc ‖∑ b : Index, x b * p59aMarkedDiv (A_unif p) ((s : ℂ) • x) b‖
          ≤ ∑ b : Index, ‖x b * p59aMarkedDiv (A_unif p) ((s : ℂ) • x) b‖ := norm_sum_le _ _
        _ ≤ ∑ _b : Index, R_B * (16 * M_DA) := Finset.sum_le_sum fun b _ => by
            rw [norm_mul]
            exact mul_le_mul ((norm_le_pi_norm x b).trans hx_norm) (hdiv_bd b) (norm_nonneg _) hRB.le
        _ = M_q := by simp [M_q, Fintype.card_prod]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hint_bd
    simpa [q_p, p59aRadialPrimitive] using hnorm
  have hS_bd : ∀ x ∈ ball (0 : Point) R_B, ∀ a b, ‖S_p x a b‖ ≤ M_S := fun x hx a b => by
    have hx_cl : x ∈ closedBall (0 : Point) R_B := ball_subset_closedBall hx
    calc ‖4 * A_unif p x a b + 4 * (q_p x * metric a b)‖
        ≤ ‖(4 : ℂ) * A_unif p x a b‖ + ‖(4 : ℂ) * (q_p x * metric a b)‖ := norm_add_le _ _
      _ = 4 * ‖A_unif p x a b‖ + 4 * (‖q_p x‖ * ‖metric a b‖) := by
          simp
      _ ≤ 4 * M_A + 4 * (M_q * 1) := add_le_add
          (mul_le_mul_of_nonneg_left (hMA_bd (a, b) (p, x) ⟨subset_closure hp, hx_cl⟩) (by norm_num))
          (mul_le_mul_of_nonneg_left (mul_le_mul (hq_bd x hx) (p59a_eta_entry_norm a b).1
            (norm_nonneg _) hMq0) (by norm_num))
      _ = M_S := by ring
  let SC_p : C1Field := p59aPullTensor p59aDiagonalToMarked S_p
  have hmap_c1 : ∀ y ∈ c1Polydisc R_c1, p59aDiagonalToMarked *ᵥ y ∈ ball (0 : Point) R_B := fun y hy => by
    rw [mem_ball_zero_iff]
    calc ‖p59aDiagonalToMarked *ᵥ y‖ ≤ 2 * ‖y‖ := p59a_diagToMarked_norm_le y
      _ < 2 * R_c1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) two_pos
      _ = R_B := by dsimp [R_c1]; ring
  have hmap_RA : ∀ y ∈ c1Polydisc R_c1, p59aDiagonalToMarked *ᵥ y ∈ ball (0 : Point) R_A :=
    fun y hy => ball_subset_ball (half_lt_self hRA).le (hmap_c1 y hy)
  have hSC_src : IsC1Source 1 R_c1 SC_p := by
    refine ⟨fun y hy => ?_, fun y hy k l => ?_, fun y hy b => ?_⟩
    · have hana_kl : ∀ k l, AnalyticAt ℂ (fun z => SC_p z k l) y := fun k l => by
        have hL : AnalyticAt ℂ (fun z : C1Pt => p59aDiagonalToMarked *ᵥ z) y :=
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin p59aDiagonalToMarked)).analyticAt y
        exact Finset.univ.analyticAt_fun_sum fun ad _ => analyticAt_const.mul
          (AnalyticAt.comp (g := fun z => S_p z ad.1 ad.2) (f := fun z : C1Pt => p59aDiagonalToMarked *ᵥ z)
            (hanaS _ (hmap_RA y hy) ad.1 ad.2) hL)
      exact (differentiableAt_pi.mpr fun k => differentiableAt_pi.mpr fun l =>
        (hana_kl k l).differentiableAt).differentiableWithinAt
    · unfold SC_p p59aPullTensor
      refine Fintype.sum_equiv (Equiv.prodComm Index Index) _ _ fun ad => ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      dsimp only [S_p]
      rw [hsymS _ (hmap_RA y hy)]; ring
    · exact p59a_pull_conserved S_p y (hanaS _ (hmap_RA y hy)) (hconsS _ (hmap_RA y hy)) b
  have hSC_bd : ∀ y ∈ c1Polydisc R_c1, ‖SC_p y‖ ≤ M_SC := fun y hy => by
    refine (pi_norm_le_iff_of_nonneg hMSC0).2 fun k => (pi_norm_le_iff_of_nonneg hMSC0).2 fun l => ?_
    calc ‖∑ ad : Index × Index, (p59aDiagonalToMarked ad.1 k * p59aDiagonalToMarked ad.2 l) *
            S_p (p59aDiagonalToMarked *ᵥ y) ad.1 ad.2‖
        ≤ ∑ ad : Index × Index, ‖(p59aDiagonalToMarked ad.1 k * p59aDiagonalToMarked ad.2 l) *
            S_p (p59aDiagonalToMarked *ᵥ y) ad.1 ad.2‖ := norm_sum_le _ _
      _ ≤ ∑ _ad : Index × Index, M_S := Finset.sum_le_sum fun ad _ => by
          rw [norm_mul, norm_mul]
          have h1 : ‖p59aDiagonalToMarked ad.1 k‖ * ‖p59aDiagonalToMarked ad.2 l‖ ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul (p59a_diagToMarked_entry_norm ad.1 k)
                  (p59a_diagToMarked_entry_norm ad.2 l) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hS_bd _ (hmap_c1 y hy) ad.1 ad.2)
      _ = M_SC := by simp [M_SC, Fintype.card_prod]
  obtain ⟨hH_diff, hH_sym, hH_ric, hH_bd⟩ := hPot.1 R_c1 M_SC SC_p hRc1 hSC_src hSC_bd
  let H_p : C1Field := c1Potential 1 SC_p
  have hH_ana : ∀ z ∈ c1Polydisc R_out, ∀ k l, AnalyticAt ℂ (c1Comp H_p k l) z := fun z hz k l =>
    hOsg C1Pt (c1Polydisc R_out) (c1Comp H_p k l) isOpen_ball
      (differentiableOn_pi.mp (differentiableOn_pi.mp hH_diff k) l) z hz
  let F_p : Point → Index → Index → ℂ := p59aPushTensor p59aMarkedToDiagonal H_p
  have hmap_out : ∀ x ∈ ball (0 : Point) R_out, p59aMarkedToDiagonal *ᵥ x ∈ c1Polydisc R_out :=
    fun x hx => mem_ball_zero_iff.mpr ((p59a_markedToDiag_norm_le x).trans_lt (mem_ball_zero_iff.mp hx))
  have hF_ana : ∀ x ∈ ball (0 : Point) R_out, ∀ a b, AnalyticAt ℂ (fun y => F_p y a b) x :=
    fun x hx a b => by
      have hL : AnalyticAt ℂ (fun y : Point => p59aMarkedToDiagonal *ᵥ y) x :=
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin p59aMarkedToDiagonal)).analyticAt x
      exact Finset.univ.analyticAt_fun_sum fun kl _ => analyticAt_const.mul
        (AnalyticAt.comp (g := c1Comp H_p kl.1 kl.2) (f := fun y : Point => p59aMarkedToDiagonal *ᵥ y)
          (hH_ana _ (hmap_out x hx) kl.1 kl.2) hL)
  have hF_sym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, F_p x a b = F_p x b a := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hRout)] with x hx a b
    unfold F_p p59aPushTensor
    refine Fintype.sum_equiv (Equiv.prodComm (Fin 4) (Fin 4)) _ _ fun kl => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    dsimp only [H_p]
    rw [hH_sym _ (hmap_out x hx)]; ring
  have hF_ric : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      p59aMarkedLinRicci F_p x b c = 2 * A_unif p x b c + metric b c * (2 * q_p x) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hRout)] with x hx b c
    rw [p59a_markedLinRicci_pushpull H_p S_p x (hH_ana _ (hmap_out x hx))
      (fun k q => congrFun (congrFun (hH_ric _ (hmap_out x hx)) k) q) b c]
    show (1 / 2 : ℂ) * (4 * A_unif p x b c + 4 * (q_p x * metric b c)) = _
    ring
  have hcl := p59a_optical_potential_of_ricci_field F_p (hF_ana 0 (mem_ball_self hRout)) hF_sym
    (A_unif p) hA_0 (fun x => 2 * q_p x) (analyticAt_const.fun_mul (hanaQ 0 (mem_ball_self hRA)))
    hF_ric (fun r => schouten p (r + 2)) htaylorA
  have hf_ana : ∀ x ∈ ball (0 : Point) R_out, ∀ i j,
      AnalyticAt ℂ (fun y => p59aMarkedTraceFree F_p y i j) x := fun x hx i j =>
    (hF_ana x hx i j).sub (analyticAt_const.mul (Finset.univ.analyticAt_fun_sum fun c _ =>
      Finset.univ.analyticAt_fun_sum fun d _ => analyticAt_const.mul (hF_ana x hx c d)))
  have hf_bd : ∀ x ∈ ball (0 : Point) R_out, ∀ i j, ‖p59aMarkedTraceFree F_p x i j‖ ≤ M_f := by
    intro x hx i j
    have hF_pt : ∀ a b, ‖F_p x a b‖ ≤ M_F := fun a b => by
      calc ‖∑ kl : Fin 4 × Fin 4, (p59aMarkedToDiagonal kl.1 a * p59aMarkedToDiagonal kl.2 b) *
              H_p (p59aMarkedToDiagonal *ᵥ x) kl.1 kl.2‖
          ≤ ∑ kl : Fin 4 × Fin 4, ‖(p59aMarkedToDiagonal kl.1 a * p59aMarkedToDiagonal kl.2 b) *
              H_p (p59aMarkedToDiagonal *ᵥ x) kl.1 kl.2‖ := norm_sum_le _ _
        _ ≤ ∑ _kl : Fin 4 × Fin 4, M_H := Finset.sum_le_sum fun kl _ => by
            rw [norm_mul, norm_mul]
            have h1 : ‖p59aMarkedToDiagonal kl.1 a‖ * ‖p59aMarkedToDiagonal kl.2 b‖ ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul (p59a_markedToDiag_entry_norm kl.1 a)
                    (p59a_markedToDiag_entry_norm kl.2 b) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have hH_kl : ‖H_p (p59aMarkedToDiagonal *ᵥ x) kl.1 kl.2‖ ≤ M_H :=
              ((norm_le_pi_norm _ kl.2).trans (norm_le_pi_norm _ kl.1)).trans
                (hH_bd _ (hmap_out x hx))
            exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hH_kl
        _ = M_F := by simp [M_F, Fintype.card_prod]
    have htr_bd : ‖∑ c : Index, ∑ d : Index, metricInverse c d * F_p x c d‖ ≤ 16 * M_F := by
      calc _ ≤ ∑ c : Index, ∑ d : Index, ‖metricInverse c d * F_p x c d‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => norm_sum_le _ _)
        _ ≤ ∑ _c : Index, ∑ _d : Index, M_F := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (p59a_eta_entry_norm c d).2).trans (hF_pt c d)
        _ = 16 * M_F := by simp [Fintype.card_prod]; ring
    calc ‖F_p x i j - (1 / 4 : ℂ) * metric i j * ∑ c, ∑ d, metricInverse c d * F_p x c d‖
        ≤ ‖F_p x i j‖ + ‖(1 / 4 : ℂ) * metric i j * ∑ c, ∑ d, metricInverse c d * F_p x c d‖ :=
          norm_sub_le _ _
      _ ≤ M_F + (1 / 4) * 1 * (16 * M_F) := add_le_add (hF_pt i j) (by
          rw [norm_mul, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (p59a_eta_entry_norm i j).1 (by norm_num))
            htr_bd (norm_nonneg _) (by norm_num))
      _ = M_f := by dsimp [M_f]; ring
  intro m
  obtain ⟨h, hob, hev⟩ := hcl m
  refine ⟨h, hob, fun x hx i j => ?_⟩
  rw [hev x i j]
  have hx_norm : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun d => (hx d).le
  have htx : ∀ t ∈ closedBall (0 : ℂ) ρ_pot, t • x ∈ ball (0 : Point) R_out := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul]
    calc ‖t‖ * ‖x‖ ≤ ρ_pot * 1 := mul_le_mul (mem_closedBall_zero_iff.mp ht) hx_norm (norm_nonneg x) hρ_pot.le
      _ < R_out := by rw [mul_one]; exact half_lt_self hRout
  have hana_t : ∀ t ∈ closedBall (0 : ℂ) ρ_pot,
      AnalyticAt ℂ (fun s : ℂ => p59aMarkedTraceFree F_p (s • x) i j) t := fun t ht =>
    AnalyticAt.comp (g := fun y => p59aMarkedTraceFree F_p y i j) (f := fun s : ℂ => s • x) (hf_ana (t • x) (htx t ht) i j) (analyticAt_id.fun_smul analyticAt_const)
  have hb := hTCB ℂ (fun s : ℂ => p59aMarkedTraceFree F_p (s • x) i j) ρ_pot M_f hρ_pot
    (fun t ht => (hana_t t (ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hana_t t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf_bd (t • x) (htx t (mem_closedBall_zero_iff.mpr ht.le)) i j) (m + 2)
  refine hb.trans_eq ?_
  rw [pow_add, inv_pow]; field_simp [hρ_pot.ne']

/-! ## Section 5: Joint `(p, w)`-holomorphicity of `fixedOpticalWeight` -/

private theorem p59a_liftCorrection_finite_sum_diff
    [P59A5aCtx]
    {k : ℕ} {ι : Type*} [Fintype ι] {P : GenerationPresentation}
    {V' : Set (GenerationParam k)} {δ_t r_t : ℝ}
    (hP : IsP59RepairPresentation P) (hr_t3 : r_t < (3 : ℝ))
    (m : ℕ) (Φ : (ι → ℂ) →ₗ[ℂ] D5C (m + 2))
    (coeff : GenerationParam k → ι → ℂ)
    (hcoeff : ∀ e : ι, DifferentiableOn ℂ (fun p => coeff p e) V')
    (i j : K5Chart) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => P.liftCorrection (m + 2) (Φ (coeff v.1)) i j v.2)
      (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
  classical
  have hQeq := hP.2.2.2.1 hPDeriv
  have hQ0 := (hFixL hPDeriv).2.2.1 P 3 (m + 2)
  have hQlin := (hFixL hPDeriv).2.2.2.1 P 3 (m + 2)
  have hQana := (hFixL hPDeriv).2.2.2.2.1 P 3 (by norm_num : (0 : ℝ≥0) < 3) (m + 2)
  let L_eval : D5C (m + 2) →ₗ[ℂ] (P9Pt → ℂ) :=
    { toFun := fun c => P.liftCorrection (m + 2) c i j
      map_add' := fun f g => by
        rw [hQeq]
        have h := hQlin f g 1; dsimp only at h; simp only [one_smul] at h
        exact congrFun (congrFun h i) j
      map_smul' := fun α g => by
        rw [hQeq]
        have h := hQlin 0 g α; dsimp only at h; rw [zero_add, hQ0, zero_add] at h
        exact congrFun (congrFun h i) j }
  have hexpand : ∀ p w, P.liftCorrection (m + 2) (Φ (coeff p)) i j w =
      ∑ e : ι, coeff p e * P.liftCorrection (m + 2) (Φ (Pi.single e 1)) i j w := fun p w => by
    have hc : coeff p = ∑ e : ι, coeff p e • Pi.single e (1 : ℂ) := by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : L_eval (Φ (coeff p)) = ∑ e : ι, coeff p e • L_eval (Φ (Pi.single e 1)) := by
      conv_lhs => rw [hc]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [map_smul, map_smul]
    simpa [L_eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h1 w
  have hov_sub : supplementTubeOverlap δ_t r_t j i ⊆ appendixCAngularLiftOverlap 3 i j := fun w hw => by
    have h3 : r_t ≤ ((3 : ℝ≥0) : ℝ) := by norm_num; exact hr_t3.le
    refine ⟨hw.2.1, ⟨⟨hw.1.2.2.2.1.trans_le h3, False.elim⟩, ⟨hw.1.2.2.2.2.trans_le h3, False.elim⟩⟩,
      ⟨⟨hw.2.2.2.2.2.1.trans_le h3, False.elim⟩, ⟨hw.2.2.2.2.2.2.trans_le h3, False.elim⟩⟩⟩
  have hsum_diff : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        ∑ e : ι, coeff v.1 e * P.liftCorrection (m + 2) (Φ (Pi.single e 1)) i j v.2)
      (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
    refine DifferentiableOn.fun_sum fun e _ => ?_
    have h1 : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => coeff v.1 e)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i) :=
      (hcoeff e).comp differentiableOn_fst fun _ hv => hv.1
    have h2 : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => P.liftCorrection (m + 2) (Φ (Pi.single e 1)) i j v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
      rw [hQeq]
      exact ((hQana (Φ (Pi.single e 1)) i j).differentiableOn.mono hov_sub).comp
        differentiableOn_snd fun _ hv => hv.2
    exact fun v hv => (h1 v hv).mul (h2 v hv)
  exact hsum_diff.congr fun v _ => hexpand v.1 v.2

private theorem p59a_taylor_coeff_diff_of_joint
    [P59A5aCtx]
    {k : ℕ} {V₁ : Set (GenerationParam k)} {r : ℝ} (hV₁ : IsOpen V₁) (hr : 0 < r)
    (d : Index →₀ ℕ) :
    ∀ (f : GenerationParam k → Point → ℂ),
      DifferentiableOn ℂ (fun v : GenerationParam k × Point => f v.1 v.2) (V₁ ×ˢ ball (0 : Point) r) →
      ∀ (hf0 : ∀ p ∈ V₁, AnalyticAt ℂ (f p) 0),
        DifferentiableOn ℂ
          (fun p => @dite _ (p ∈ V₁) (Classical.propDecidable _)
            (fun hp => MvPowerSeries.coeff d (taylor (f p) (hf0 p hp))) (fun _ => 0)) V₁ := by
  induction hn : d.degree generalizing d with
  | zero =>
    intro f hf hf0
    have hd0 : d = 0 := by
      ext a
      have hsum : ∑ b : Index, d b = 0 := by
        have hs : d.degree = ∑ b : Index, d b := Finsupp.sum_fintype d (fun _ n => n) (fun _ => rfl)
        omega
      exact (Finset.sum_eq_zero_iff.mp hsum) a (Finset.mem_univ a)
    subst hd0
    have h0 : DifferentiableOn ℂ (fun p => f p 0) V₁ := fun p hp =>
      DifferentiableWithinAt.comp (g := fun u : GenerationParam k × Point => f u.1 u.2)
        (f := fun q : GenerationParam k => (q, (0 : Point)))
        p (hf (p, 0) ⟨hp, mem_ball_self hr⟩)
        (differentiableAt_id.prodMk (differentiableAt_const (0 : Point))).differentiableWithinAt
        (show MapsTo (fun q : GenerationParam k => (q, (0 : Point))) V₁ (V₁ ×ˢ ball (0 : Point) r) from
          fun q hq => ⟨hq, mem_ball_self hr⟩)
    refine h0.congr fun p hp => ?_
    rw [dite_eq_left hp]
    show MvPowerSeries.constantCoeff (taylor (f p) (hf0 p hp)) = f p 0
    exact taylor_value (f p) (hf0 p hp)
  | succ n ih =>
    intro f hf hf0
    have hne : d ≠ 0 := fun h => by rw [h, map_zero] at hn; exact Nat.succ_ne_zero n hn.symm
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hpos : 0 < d a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    let d' : Index →₀ ℕ := d - Finsupp.single a 1
    have hd_eq : d' + Finsupp.single a 1 = d := by
      ext b; by_cases hb : b = a
      · subst hb; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [d', Ne.symm hb]
    have hd'_deg : d'.degree = n := by
      have h := congrArg Finsupp.degree hd_eq
      rw [map_add, Finsupp.degree_single, hn] at h; omega
    let g : GenerationParam k → Point → ℂ := fun p x => p59aMarkedD a (f p) x
    have hg_diff : DifferentiableOn ℂ (fun v : GenerationParam k × Point => g v.1 v.2)
        (V₁ ×ˢ ball (0 : Point) r) := hHolo.2.2.1 hV₁ isOpen_ball hf (Pi.single a 1)
    have hg0 : ∀ p ∈ V₁, AnalyticAt ℂ (g p) 0 := fun p hp => analytic_direction (f p) (hf0 p hp) (Pi.single a 1)
    have hrec := ih d' hd'_deg g hg_diff hg0
    have hc_ne : ((d' a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d' a)
    refine (hrec.const_mul (((d' a + 1 : ℕ) : ℂ)⁻¹)).congr fun p hp => ?_
    rw [dite_eq_left hp, dite_eq_left hp]
    have htd : taylor (g p) (hg0 p hp) = MvPowerSeries.pderiv a (taylor (f p) (hf0 p hp)) :=
      taylor_direction (f p) (hf0 p hp) a
    have hcp : MvPowerSeries.coeff d' (taylor (g p) (hg0 p hp)) =
        ((d' a + 1 : ℕ) : ℂ) * MvPowerSeries.coeff d (taylor (f p) (hf0 p hp)) := by
      rw [htd, MvPowerSeries.coeff_pderiv, hd_eq]; push_cast; ring
    rw [hcp, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

private theorem p59a_fixedOpticalWeight_joint_diff
    [P59A5aCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V' V₁ : Set (GenerationParam k)} {δ_t r_t η₁ r_pt_1 : ℝ}
    {trial_d : GenerationParam k → GenerationStage (N + 1)}
    {g_trial : GenerationParam k → ℂ → MetricField}
    {schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2)}
    {record : GenerationParam k → (m : ℕ) → D5W m}
    (hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a)
    (hV₁ : IsOpen V₁) (hV'V₁ : closure V' ⊆ V₁) (hV'base : V' ⊆ a.base)
    (hr_t3 : r_t < (3 : ℝ)) (hη₁ : 0 < η₁) (hr_pt_1 : 0 < r_pt_1)
    (hdet : ∀ p ∈ V₁, ∀ ε ∈ ball (0 : ℂ) η₁, ∀ x ∈ ball (0 : MPt) r_pt_1, (g_trial p ε x).det ≠ 0)
    (hga : ∀ a₁ b₁ : Index,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
        (V₁ ×ˢ (ball (0 : ℂ) η₁ ×ˢ ball (0 : MPt) r_pt_1)))
    (hSch : ∀ p ∈ V', ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N (g_trial p) m (schouten p m) ∧
      d5SymbolD m (Submodule.Quotient.mk (schouten p m) : D5Q m) = 0)
    (hRecEq : ∀ p m, record p m = trialCoefficientRecord (g_trial p) (N + 1) (m - 2)) :
    let trial_filled : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial_d p with
        trialSchouten := schouten p
        opticalClass := fun m => Submodule.Quotient.mk (schouten p m)
        trialRecord := record p }
    ∀ (m : ℕ) (i j : K5Chart),
      DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          fixedOpticalWeight N a v.1 (trial_filled v.1) P 3 m i j v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
  dsimp only
  intro m i j
  have hV'sub : V' ⊆ V₁ := subset_closure.trans hV'V₁
  obtain ⟨hA_joint, hA_radial⟩ := p59a_uniform_schouten_field hV₁ hη₁ hr_pt_1 hdet hga
  -- Piece 1: Schouten part `-d5L (m + 2) (Quotient.mk (schouten p (m + 2)))`
  have hEx := hSymEx (m + 2) (by omega)
  have hL_spec : ∀ y : D5Q (m + 2), d5SymbolD (m + 2) y = 0 →
      d5Record (m + 2) (d5L (m + 2) y) = 0 ∧ d5Obstruction (m + 2) (d5L (m + 2) y) = y := by
    intro y hy
    have hmem_rg : y ∈ LinearMap.range (d5Obstruction (m + 2)) := by
      rw [hEx.2.2.2.2.2.2.1]; exact hy
    obtain ⟨x₀, hx₀⟩ := hmem_rg
    have hex : ∃ x : D5C (m + 2), d5Record (m + 2) x = 0 ∧ d5Obstruction (m + 2) x = y := by
      refine ⟨x₀ - d5Iota (m + 2) (d5Record (m + 2) x₀), ?_, ?_⟩
      · rw [map_sub, hEx.2.2.2.2.2.2.2.2.1]; exact sub_self (d5Record (m + 2) x₀)
      · have hker : d5Iota (m + 2) (d5Record (m + 2) x₀) ∈ LinearMap.ker (d5Obstruction (m + 2)) := by
          rw [← hEx.2.2.2.2.2.1]; exact LinearMap.mem_range_self _ _
        rw [map_sub, LinearMap.mem_ker.mp hker, sub_zero, hx₀]
    exact Classical.epsilon_spec hex
  have hL_uniq : ∀ y : D5Q (m + 2), ∀ x : D5C (m + 2),
      d5SymbolD (m + 2) y = 0 → d5Record (m + 2) x = 0 → d5Obstruction (m + 2) x = y →
      x = d5L (m + 2) y := by
    intro y x hy hx1 hx2
    obtain ⟨hl1, hl2⟩ := hL_spec y hy
    have hker : x - d5L (m + 2) y ∈ LinearMap.ker (d5Obstruction (m + 2)) := by
      rw [LinearMap.mem_ker, map_sub, hx2, hl2, sub_self]
    rw [← hEx.2.2.2.2.2.1] at hker
    obtain ⟨U, hU⟩ := hker
    have hU0 : U = 0 := by
      have := congrArg (d5Record (m + 2)) hU
      rw [hEx.2.2.2.2.2.2.2.2.1, map_sub, hx1, hl1] at this
      exact this.trans (sub_self (0 : D5W (m + 2)))
    rw [hU0, map_zero] at hU
    exact sub_eq_zero.mp hU.symm
  let K_m : Submodule ℂ (D5Q (m + 2)) := LinearMap.ker (d5SymbolD (m + 2))
  let L_lin : K_m →ₗ[ℂ] D5C (m + 2) :=
    { toFun := fun y => d5L (m + 2) y.1
      map_add' := fun y₁ y₂ => by
        obtain ⟨h1r, h1o⟩ := hL_spec y₁.1 y₁.2
        obtain ⟨h2r, h2o⟩ := hL_spec y₂.1 y₂.2
        exact (hL_uniq (y₁.1 + y₂.1) (d5L (m + 2) y₁.1 + d5L (m + 2) y₂.1)
          (K_m.add_mem y₁.2 y₂.2) (by rw [map_add, h1r, h2r, add_zero])
          (by rw [map_add, h1o, h2o])).symm
      map_smul' := fun c y => by
        obtain ⟨hr, ho⟩ := hL_spec y.1 y.2
        exact (hL_uniq (c • y.1) (c • d5L (m + 2) y.1)
          (K_m.smul_mem c y.2) (by rw [map_smul, hr, smul_zero])
          (by rw [map_smul, ho])).symm }
  let emb : d5SymTF m →ₗ[ℂ] (AppendixCFischerIndex m → ℂ) :=
    (WithLp.linearEquiv 2 ℂ _).toLinearMap.comp (appendixCFischerCoordinates m)
  have hemb_inj : Function.Injective emb :=
    (WithLp.linearEquiv 2 ℂ _).injective.comp (appendixCFischerCoordinatesInjective m)
  let q_raw : d5SymTF m →ₗ[ℂ] D5Q (m + 2) := Submodule.mkQ _
  let S_m : Submodule ℂ (d5SymTF m) := LinearMap.ker ((d5SymbolD (m + 2)).comp q_raw)
  let emb_S : S_m →ₗ[ℂ] (AppendixCFischerIndex m → ℂ) := emb.comp S_m.subtype
  have hemb_S_inj : Function.Injective emb_S := hemb_inj.comp Subtype.val_injective
  let R_S : Submodule ℂ (AppendixCFischerIndex m → ℂ) := LinearMap.range emb_S
  obtain ⟨C_S, hC_S⟩ := R_S.exists_isCompl
  let qR : R_S →ₗ[ℂ] ((AppendixCFischerIndex m → ℂ) ⧸ C_S) := (Submodule.mkQ C_S).comp R_S.subtype
  have hqR_bij : Function.Bijective qR := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ C_S := (Submodule.Quotient.eq (p := C_S)).mp (by simpa [qR] using hxy)
      have hmem : x.1 - y.1 ∈ R_S ⊓ C_S := ⟨R_S.sub_mem x.2 y.2, hsub⟩
      rw [hC_S.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · intro q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective C_S q
      have hv : v ∈ R_S ⊔ C_S := by rw [hC_S.sup_eq_top]; trivial
      obtain ⟨r, hr, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
      refine ⟨⟨r, hr⟩, ?_⟩
      change Submodule.Quotient.mk r = Submodule.Quotient.mk (r + c)
      rw [Submodule.Quotient.eq]
      have : r - (r + c) = -c := by abel
      rw [this]
      exact C_S.neg_mem hc
  let proj_S : (AppendixCFischerIndex m → ℂ) →ₗ[ℂ] R_S :=
    (LinearEquiv.ofBijective qR hqR_bij).symm.toLinearMap.comp (Submodule.mkQ C_S)
  let equiv_S : S_m ≃ₗ[ℂ] R_S := LinearEquiv.ofInjective emb_S hemb_S_inj
  let ret_S : (AppendixCFischerIndex m → ℂ) →ₗ[ℂ] S_m := equiv_S.symm.toLinearMap.comp proj_S
  have hret_S : ret_S.comp emb_S = LinearMap.id := by
    apply LinearMap.ext; intro s
    change equiv_S.symm ((LinearEquiv.ofBijective qR hqR_bij).symm ((LinearEquiv.ofBijective qR hqR_bij) ⟨emb_S s, LinearMap.mem_range_self emb_S s⟩)) = s
    rw [(LinearEquiv.ofBijective qR hqR_bij).symm_apply_apply]
    exact equiv_S.symm_apply_apply s
  let q_S : S_m →ₗ[ℂ] K_m := (q_raw.comp S_m.subtype).codRestrict K_m fun s => s.2
  let Φ_A : (AppendixCFischerIndex m → ℂ) →ₗ[ℂ] D5C (m + 2) := (-L_lin).comp (q_S.comp ret_S)
  have hA_coeff_diff : ∀ e : AppendixCFischerIndex m,
      DifferentiableOn ℂ (fun p => emb (schouten p (m + 2)) e) V' := by
    intro e
    have hA0 : ∀ p ∈ V₁, AnalyticAt ℂ (fun x => p59aTrialSchoutenField (g_trial p) N x e.1.1 e.1.2) 0 :=
      fun p hp => (hA_joint e.1.1 e.1.2 (p, 0) ⟨hp, mem_ball_self hr_pt_1⟩).comp
        (analyticAt_const.prod analyticAt_id)
    have htd := (p59a_taylor_coeff_diff_of_joint hV₁ hr_pt_1 e.2.1
      (fun p x => p59aTrialSchoutenField (g_trial p) N x e.1.1 e.1.2)
      (hA_joint e.1.1 e.1.2).differentiableOn hA0).mono hV'sub
    refine (htd.const_mul (appendixCFischerWeight e.2.1)).congr fun p hp => ?_
    have hp₁ : p ∈ V₁ := hV'sub hp
    rw [dite_eq_left hp₁]
    have hom : appendixCSpatialHomogeneous m (taylor _ (hA0 p hp₁)) = (schouten p (m + 2)).1 e.1.1 e.1.2 := by
      apply MvPolynomial.funext; intro v
      rw [hA_radial p hp₁ m e.1.1 e.1.2 v (hA0 p hp₁)]
      exact ((hSch p hp (m + 2) (by omega)).1 e.1.1 e.1.2 v).symm
    have hce : ((schouten p (m + 2)).1 e.1.1 e.1.2).coeff e.2.1 =
        MvPowerSeries.coeff e.2.1 (taylor _ (hA0 p hp₁)) := by
      rw [← hom, p59a_hom_coeff, ite_eq_left e.2.2]
    change appendixCFischerWeight e.2.1 * ((schouten p (m + 2)).1 e.1.1 e.1.2).coeff e.2.1 = _
    rw [hce]
  have hdiff_A : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        P.liftCorrection (m + 2) (-d5L (m + 2) (Submodule.Quotient.mk (schouten v.1 (m + 2)) : D5Q (m + 2))) i j v.2)
      (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
    have h1 := p59a_liftCorrection_finite_sum_diff (δ_t := δ_t) hP hr_t3 m Φ_A (fun p => emb (schouten p (m + 2)))
      hA_coeff_diff i j
    refine h1.congr fun v hv => ?_
    let sv : S_m := ⟨schouten v.1 (m + 2), (hSch v.1 hv.1 (m + 2) (by omega)).2⟩
    have hret_v : ret_S (emb (schouten v.1 (m + 2))) = sv :=
      congrArg (fun f : S_m →ₗ[ℂ] S_m => f sv) hret_S
    dsimp only [Φ_A, LinearMap.comp_apply, LinearMap.neg_apply]
    rw [hret_v]
    rfl
  -- Piece 2: Free-record part `d5Iota (m + 2) (Z p m)`
  let ιW := (Fin (m + 5) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 5))
  let projL : (ιW → ℂ) →ₗ[ℂ] (Fin (m + 5) × Fin (m + 1) → ℂ) :=
    { toFun := fun f x => f (Sum.inl x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let projR : (ιW → ℂ) →ₗ[ℂ] (Fin (m + 1) × Fin (m + 5) → ℂ) :=
    { toFun := fun f x => f (Sum.inr x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let toW : (ιW → ℂ) →ₗ[ℂ] D5W (m + 2) :=
    ((Spinor.mixedRecordLinearEquiv ℂ (m + 4) m).symm.toLinearMap.comp projL).prod
    ((Spinor.mixedRecordLinearEquiv ℂ m (m + 4)).symm.toLinearMap.comp projR)
  let Φ_B : (ιW → ℂ) →ₗ[ℂ] D5C (m + 2) := (d5Iota (m + 2)).comp toW
  let Z : GenerationParam k → D5W (m + 2) := fun p =>
    ((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) -
      record p (m + 2)
  let cZ : GenerationParam k → ιW → ℂ := fun p e =>
    match e with
    | Sum.inl ab => Spinor.mixedComponent ℂ (m + 4) m ab.1 ab.2 (Z p).1
    | Sum.inr ab => Spinor.mixedComponent ℂ m (m + 4) ab.1 ab.2 (Z p).2
  have htoW_Z : ∀ p, toW (cZ p) = Z p := fun p => by
    apply Prod.ext
    · change (Spinor.mixedRecordLinearEquiv ℂ (m + 4) m).symm
          (fun ab => Spinor.mixedComponent ℂ (m + 4) m ab.1 ab.2 (Z p).1) = (Z p).1
      have heq : (fun ab : Fin (m + 5) × Fin (m + 1) => Spinor.mixedComponent ℂ (m + 4) m ab.1 ab.2 (Z p).1) =
          Spinor.mixedRecordLinearEquiv ℂ (m + 4) m (Z p).1 :=
        funext fun ab => (Spinor.mixedRecordLinearEquiv_apply ℂ (m + 4) m (Z p).1 ab.1 ab.2).symm
      rw [heq]; exact (Spinor.mixedRecordLinearEquiv ℂ (m + 4) m).symm_apply_apply (Z p).1
    · change (Spinor.mixedRecordLinearEquiv ℂ m (m + 4)).symm
          (fun ab => Spinor.mixedComponent ℂ m (m + 4) ab.1 ab.2 (Z p).2) = (Z p).2
      have heq : (fun ab : Fin (m + 1) × Fin (m + 5) => Spinor.mixedComponent ℂ m (m + 4) ab.1 ab.2 (Z p).2) =
          Spinor.mixedRecordLinearEquiv ℂ m (m + 4) (Z p).2 :=
        funext fun ab => (Spinor.mixedRecordLinearEquiv_apply ℂ m (m + 4) (Z p).2 ab.1 ab.2).symm
      rw [heq]; exact (Spinor.mixedRecordLinearEquiv ℂ m (m + 4)).symm_apply_apply (Z p).2
  have hrec_diff : ∀ (ab1 : Fin (m + 5) × Fin (m + 1)),
      DifferentiableOn ℂ (fun p => residuePlusComp m (record p (m + 2)).1 ab1.1 ab1.2) V' := by
    intro ab1
    let gf : GenerationParam k × ℂ → MetricField := fun u => g_trial u.1 u.2
    have hgr : AnalyticOnNhd ℂ (fun u : ℂ × GenerationParam k =>
        residuePlusComp m (germPlusRecord (generationEinsteinTrace (g_trial u.2 u.1) 0) (g_trial u.2 u.1) m)
          ab1.1 ab1.2) (ball (0 : ℂ) η₁ ×ˢ V₁) := fun u hu => by
      have hreg : ∀ a₁ b₁, AnalyticAt ℂ (fun y : (GenerationParam k × ℂ) × Point => gf y.1 y.2 a₁ b₁)
          ((u.2, u.1), 0) := fun a₁ b₁ =>
        AnalyticAt.comp
          (g := fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
          (f := fun y : (GenerationParam k × ℂ) × Point => (y.1.1, (y.1.2, y.2)))
          (hga a₁ b₁ (u.2, (u.1, 0)) ⟨hu.2, hu.1, mem_ball_self hr_pt_1⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod
            ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
      have hsw : AnalyticAt ℂ (fun w : ℂ × GenerationParam k => (w.2, w.1)) u :=
        analyticAt_snd.prod analyticAt_fst
      exact AnalyticAt.comp
        (g := fun t : GenerationParam k × ℂ =>
          residuePlusComp m (germPlusRecord (generationEinsteinTrace (gf t) 0) (gf t) m) ab1.1 ab1.2)
        (f := fun w : ℂ × GenerationParam k => (w.2, w.1))
        (p59a_germRecord_joint gf (u.2, u.1) hreg
          (hdet u.2 hu.2 u.1 hu.1 0 (mem_ball_self hr_pt_1)) m ab1.1 ab1.2).1 hsw
    have hamp := ((hAmp (GenerationParam k) V₁ η₁ _ hV₁ hη₁ hgr).1 (N + 1)).differentiableOn.mono hV'sub
    exact hamp.congr fun p _ => by rw [hRecEq p (m + 2)]; exact (p59a_trialRecord_read (g_trial p) (N + 1) m ab1.1 ab1.2).1
  have hrec_diff_m : ∀ (ab2 : Fin (m + 1) × Fin (m + 5)),
      DifferentiableOn ℂ (fun p => residueMinusComp m (record p (m + 2)).2 ab2.1 ab2.2) V' := by
    intro ab2
    let gf : GenerationParam k × ℂ → MetricField := fun u => g_trial u.1 u.2
    have hgr : AnalyticOnNhd ℂ (fun u : ℂ × GenerationParam k =>
        residueMinusComp m (germMinusRecord (generationEinsteinTrace (g_trial u.2 u.1) 0) (g_trial u.2 u.1) m)
          ab2.1 ab2.2) (ball (0 : ℂ) η₁ ×ˢ V₁) := fun u hu => by
      have hreg : ∀ a₁ b₁, AnalyticAt ℂ (fun y : (GenerationParam k × ℂ) × Point => gf y.1 y.2 a₁ b₁)
          ((u.2, u.1), 0) := fun a₁ b₁ =>
        AnalyticAt.comp
          (g := fun v : GenerationParam k × ℂ × MPt => g_trial v.1 v.2.1 v.2.2 a₁ b₁)
          (f := fun y : (GenerationParam k × ℂ) × Point => (y.1.1, (y.1.2, y.2)))
          (hga a₁ b₁ (u.2, (u.1, 0)) ⟨hu.2, hu.1, mem_ball_self hr_pt_1⟩)
          ((analyticAt_fst.comp analyticAt_fst).prod
            ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
      have hsw : AnalyticAt ℂ (fun w : ℂ × GenerationParam k => (w.2, w.1)) u :=
        analyticAt_snd.prod analyticAt_fst
      exact AnalyticAt.comp
        (g := fun t : GenerationParam k × ℂ =>
          residueMinusComp m (germMinusRecord (generationEinsteinTrace (gf t) 0) (gf t) m) ab2.1 ab2.2)
        (f := fun w : ℂ × GenerationParam k => (w.2, w.1))
        (p59a_germRecord_joint gf (u.2, u.1) hreg
          (hdet u.2 hu.2 u.1 hu.1 0 (mem_ball_self hr_pt_1)) m ab2.1 ab2.2).2 hsw
    have hamp := ((hAmp (GenerationParam k) V₁ η₁ _ hV₁ hη₁ hgr).1 (N + 1)).differentiableOn.mono hV'sub
    exact hamp.congr fun p _ => by rw [hRecEq p (m + 2)]; exact (p59a_trialRecord_read (g_trial p) (N + 1) m ab2.1 ab2.2).2
  have hgen_diff : (∀ ab1 : Fin (m + 5) × Fin (m + 1),
      DifferentiableOn ℂ (fun p => residuePlusComp m (generationPlus (a.input p) m) ab1.1 ab1.2) V') ∧
    ∀ ab2 : Fin (m + 1) × Fin (m + 5),
      DifferentiableOn ℂ (fun p => residueMinusComp m (generationMinus (a.input p) m) ab2.1 ab2.2) V' := by
    rcases hIn.2.2.2.2.2 with rfl | hBnd
    · refine ⟨fun ab1 => ?_, fun ab2 => ?_⟩
      · have heq : (fun p : GenerationParam 0 => residuePlusComp m (generationPlus (a.input p) m) ab1.1 ab1.2) =
            fun _ => residuePlusComp m (generationPlus (a.input 0) m) ab1.1 ab1.2 :=
          funext fun p => by rw [Subsingleton.elim p 0]
        rw [heq]; exact differentiableOn_const _
      · have heq : (fun p : GenerationParam 0 => residueMinusComp m (generationMinus (a.input p) m) ab2.1 ab2.2) =
            fun _ => residueMinusComp m (generationMinus (a.input 0) m) ab2.1 ab2.2 :=
          funext fun p => by rw [Subsingleton.elim p 0]
        rw [heq]; exact differentiableOn_const _
    · obtain ⟨δ_in, ρ_in, _, _, hFamP, hFamM, _, _, _⟩ := hBnd
      obtain ⟨U, hU_fam, hU_rec⟩ := (hCRad.1 k a.base δ_in ρ_in _ hFamP).1
      obtain ⟨W_fam, hW_fam, hW_rec⟩ := (hCRad.1 k a.base δ_in ρ_in _ hFamM).2
      refine ⟨fun ab1 => (hU_fam.2.2 m ab1.1 ab1.2).mono hV'base |>.congr fun p hp => ?_,
              fun ab2 => (hW_fam.2.2 m ab2.1 ab2.2).mono hV'base |>.congr fun p hp => ?_⟩
      · unfold generationPlus; rw [(hU_rec p (hV'base hp)).2 m]
      · unfold generationMinus; rw [(hW_rec p (hV'base hp)).2 m]
  have hcZ_diff : ∀ e : ιW, DifferentiableOn ℂ (fun p => cZ p e) V' := by
    intro e; cases e with
    | inl ab1 =>
      have h1 : DifferentiableOn ℂ (fun p =>
          (if N = 0 then residuePlusComp m (generationPlus (a.input p) m) ab1.1 ab1.2 else 0) -
            residuePlusComp m (record p (m + 2)).1 ab1.1 ab1.2) V' := by
        refine (?_ : DifferentiableOn ℂ _ V').sub (hrec_diff ab1)
        split_ifs
        · exact hgen_diff.1 ab1
        · exact differentiableOn_const 0
      refine h1.congr fun p _ => ?_
      have hle : (ab1.1 : ℕ) ≤ m + 4 ∧ (ab1.2 : ℕ) ≤ m :=
        ⟨Nat.lt_succ_iff.mp ab1.1.2, Nat.lt_succ_iff.mp ab1.2.2⟩
      simp only [cZ, Z, Prod.fst_sub, map_sub, residuePlusComp, hle, and_self, ↓reduceDIte]
      split_ifs
      · rfl
      · simp
    | inr ab2 =>
      have h1 : DifferentiableOn ℂ (fun p =>
          (if N = 0 then residueMinusComp m (generationMinus (a.input p) m) ab2.1 ab2.2 else 0) -
            residueMinusComp m (record p (m + 2)).2 ab2.1 ab2.2) V' := by
        refine (?_ : DifferentiableOn ℂ _ V').sub (hrec_diff_m ab2)
        split_ifs
        · exact hgen_diff.2 ab2
        · exact differentiableOn_const 0
      refine h1.congr fun p _ => ?_
      have hle : (ab2.1 : ℕ) ≤ m ∧ (ab2.2 : ℕ) ≤ m + 4 :=
        ⟨Nat.lt_succ_iff.mp ab2.1.2, Nat.lt_succ_iff.mp ab2.2.2⟩
      simp only [cZ, Z, Prod.snd_sub, map_sub, residueMinusComp, hle, and_self, ↓reduceDIte]
      split_ifs
      · rfl
      · simp
  have hdiff_B : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => P.liftCorrection (m + 2) (d5Iota (m + 2) (Z v.1)) i j v.2)
      (V' ×ˢ supplementTubeOverlap δ_t r_t j i) :=
    (p59a_liftCorrection_finite_sum_diff (δ_t := δ_t) hP hr_t3 m Φ_B cZ hcZ_diff i j).congr fun v _ => by
      dsimp only [Φ_B, LinearMap.comp_apply]; rw [htoW_Z v.1]
  have hsum_AB : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        P.liftCorrection (m + 2) (-d5L (m + 2) (Submodule.Quotient.mk (schouten v.1 (m + 2)) : D5Q (m + 2))) i j v.2 +
        P.liftCorrection (m + 2) (d5Iota (m + 2) (Z v.1)) i j v.2)
      (V' ×ˢ supplementTubeOverlap δ_t r_t j i) :=
    fun v hv => (hdiff_A v hv).add (hdiff_B v hv)
  refine hsum_AB.congr fun v hv => ?_
  have hr3 : r_t ≤ ((3 : ℝ≥0) : ℝ) := by norm_num; exact hr_t3.le
  rw [hCAC.1 N a v.1 _ P 3 hPDeriv (hP.2.2.2.1 hPDeriv) δ_t r_t hr3 m i j hv.2]
  have hlin := (hFixL hPDeriv).2.2.2.1 P 3 (m + 2)
    (-d5L (m + 2) (Submodule.Quotient.mk (schouten v.1 (m + 2)) : D5Q (m + 2)))
    (d5Iota (m + 2) (Z v.1)) 1
  simp only [one_smul] at hlin
  rw [hP.2.2.2.1 hPDeriv]
  exact congrFun (congrFun (congrFun hlin i) j) v.2

@[expose] public section

theorem S_5_9_family_s4_uniform_sources_v1_v1
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_crad : T_3_1_residue_contour_family_radius)
    (h_cac : T_5_ft13_corrected_atlas_core_v1)
    (h_glue : T_5_ft13_repair_gluing_v1)
    (h_read : T_5_ft14_light_stage_readout_v1)
    (h_sch0 : T_5_ft14_trial_schouten_zero_v1)
    (h_tsch : T_5_ft3_trial_schouten_v1)
    (h_jbasic : T_5_jet_coeff_basic)
    (h_jtr : T_5_jet_coeff_truncate)
    (h_jlift : T_5_jet_lift)
    (h_pderiv : T_5_poly_pderiv_hom)
    (h_peta : T_5_poly_schouten_eta)
    (h_symex : T_5_symbol_exact_sequence)
    (h_tcb : T_6_3_taylor_coeff_bound)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_jtrunc : T_6_jet_coeff_trunc_formula)
    (h_trlift : T_6_jet_trunc_lift)
    (h_fixl : T_c_1_fixed_lift)
    (h_potex : T_c_1_potential_explicit)
    (h_sprev : T_c_1_spatial_radial_eval)
    (h_recbd : T_c_5_trial_raw_record_bound)
    (h_intfd : T_holo_interval_integral_fderiv)
    (h_osg : T_holo_osgood) :
    T_5_9_family_s4_uniform_sources_v1 := by
  have : P59A5aCtx := ⟨h_holo, h_crad, h_cac, h_glue, h_read, h_sch0, h_tsch, h_jbasic, h_jtr, h_jlift, h_pderiv, h_peta, h_symex, h_tcb, h_amp, h_jtrunc, h_trlift, h_fixl, h_potex, h_sprev, h_recbd, h_intfd, h_osg⟩
  intro k N P a V V' δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t S_prev trial
    hP hIn hV' hVc hV'sub hS hTr hr_t3 hr_pt_le hRestr
  dsimp only
  have hV'V : V' ⊆ V := subset_closure.trans hV'sub
  have hV'base : V' ⊆ a.base := hV'V.trans hS.2.1
  obtain ⟨V₁, η₁, hV₁, hV'V₁, _, _, hη₁, _, hdet, hga⟩ :=
    p59a_gTrial_joint_analytic hV' hVc hV'sub hS hTr hr_pt_le
  obtain ⟨T_read, hFib⟩ := p59a_fiberwise_sources hP hS hTr hr_pt_le hRestr
  obtain ⟨H_rec, D_rec, hH_rec, hD_rec, hRecBd⟩ :=
    p59a_uniform_record_bound (N := N) hVc hV'V₁ hη₁ (half_pos hTr.2.1) hdet hga
  obtain ⟨L_pot, J_pot, hL_pot, hJ_pot, hPotBd⟩ :=
    p59a_uniform_potential_bound hV₁ hVc hV'V₁ hη₁ (half_pos hTr.2.1) hdet hga
      (fun p hp => (hFib p (hV'V hp)).2.2.2.2.1)
  have hW_diff := p59a_fixedOpticalWeight_joint_diff (δ_t := δ_t) (trial_d := fun p =>
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) })
    hP hIn hV₁ hV'V₁ hV'base hr_t3 hη₁ (half_pos hTr.2.1) hdet hga
    (fun p hp => (hFib p (hV'V hp)).2.2.2.2.1) (fun _ _ => rfl)
  exact ⟨T_read, L_pot, J_pot, H_rec, D_rec, hL_pot, hJ_pot, hH_rec, hD_rec,
    fun p hp => hFib p (hV'V hp), hPotBd, hRecBd, hW_diff⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
