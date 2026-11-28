module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_raw_record_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_ordered_riemann_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_symmetrized_jet_record_components
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualMetricCovariantSlotCommutator ActualFullRiemannJets Metric

theorem S_c_5_trial_raw_record_bound_v1.avg_perm_le {r : ℕ} (X : Equiv.Perm (Fin r) → ℂ)
    (M : ℝ) (h : ∀ κ, ‖X κ‖ ≤ M) :
    ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ, X κ‖ ≤ M := by
  have hf : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((Nat.factorial r : ℝ))⁻¹ * ‖∑ κ, X κ‖ ≤
        ((Nat.factorial r : ℝ))⁻¹ * ∑ _κ : Equiv.Perm (Fin r), M := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => h κ)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]

theorem S_c_5_trial_raw_record_bound_v1.nmul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a‖ * ‖b‖ ≤ 1 :=
  (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

theorem S_c_5_trial_raw_record_bound_v1.eps_le (a b : SpinIndex) : ‖epsilonLower a b‖ ≤ 1 := by
  fin_cases a <;> fin_cases b <;> simp [epsilonLower]

theorem S_c_5_trial_raw_record_bound_v1.scalar_le (Λ : ℂ) (r : ℕ) (v : Fin r → Index)
    (x y z t : Index) : ‖FiniteCurvature.scalarJet r Λ v x y z t‖ ≤ ‖Λ‖ := by
  cases r with
  | zero =>
    show ‖OrderZeroCurvature.scalarPart Λ x y z t‖ ≤ ‖Λ‖
    have hm : ∀ p q : Index, ‖FixedTangent.metric p q‖ ≤ 1 := fun p q => by
      simp only [FixedTangent.metric]
      rw [norm_mul]
      exact nmul_le_one (eps_le _ _) (eps_le _ _)
    have h1 : ‖FixedTangent.metric x t * FixedTangent.metric y z -
        FixedTangent.metric y t * FixedTangent.metric x z‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have e1 := nmul_le_one (hm x t) (hm y z)
      have e2 := nmul_le_one (hm y t) (hm x z)
      linarith
    simp only [OrderZeroCurvature.scalarPart]
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    calc ‖Λ‖ / 3 * ‖FixedTangent.metric x t * FixedTangent.metric y z -
          FixedTangent.metric y t * FixedTangent.metric x z‖ ≤ ‖Λ‖ / 3 * 2 := by
          gcongr
      _ ≤ ‖Λ‖ := by linarith [norm_nonneg Λ]
  | succ n => simp [FiniteCurvature.scalarJet]

theorem S_c_5_trial_raw_record_bound_v1.jet_eq (Λ : ℂ) (g : MetricField) (r : ℕ)
    (w : Fin r → Index) (x y z t : Index) :
    (FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
        (LinearEquiv.refl ℂ Point) (ActualFullRiemannJets.riemannJet g) 0) -
      FiniteCurvature.scalarJet r Λ) w x y z t =
      ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![x, y, z, t]) -
        FiniteCurvature.scalarJet r Λ w x y z t := by
  simp only [Pi.sub_apply, FiniteCurvature.atOrderJet,
    ActualPointMarkedScalarProjection.framedFamily, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor, LinearEquiv.refl_apply,
    FrameContraction.transform_identity]

theorem S_c_5_trial_raw_record_bound_v1.main (trial_ordered_riemann_bound : T_c_5_trial_ordered_riemann_bound) (jet_record_components : T_4_1_symmetrized_jet_record_components) (g : MetricField) (label : ℂ) (R M G K : ℝ) (hr : 0 < R)
    (hm : 0 ≤ M) (hg : 0 ≤ G) (hk : ‖label‖ ≤ K)
    (hol : ∀ x ∈ ball (0 : Point) R, ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (det : ∀ x ∈ ball (0 : Point) R, (g x).det ≠ 0)
    (base : ∀ x ∈ ball (0 : Point) R, ∀ v, ‖riemannJet g 0 x v‖ ≤ M)
    (conn : ∀ x ∈ ball (0 : Point) R, ∀ a b c, ‖connection g (ordinaryMetricInverse g) x a b c‖ ≤ G)
    (r i j : ℕ) :
    let B := 1+Real.exp 1*(R⁻¹+16*G)
    let Q := (r.factorial:ℝ)*(M*Real.exp 1+K)*B^r
    ‖residuePlusComp r (germPlusRecord label g r) i j‖ ≤ Q ∧
      ‖residueMinusComp r (germMinusRecord label g r) i j‖ ≤ Q := by
  intro B Q
  let E := Real.exp 1*(R⁻¹+16*G)
  have e0 : 0 ≤ E := by dsimp [E]; positivity
  have hk0 := (norm_nonneg _).trans hk
  have factor : 1 ≤ (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hb : 1 ≤ B := by change 1 ≤ 1+E; linarith
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  have q0 : 0 ≤ Q := by dsimp only [Q]; positivity
  let J := FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
    (LinearEquiv.refl ℂ Point) (riemannJet g) 0) - FiniteCurvature.scalarJet r label
  have bnd (w : Fin r → Index) (a b c d : Index) : ‖J w a b c d‖ ≤ Q := by
    change ‖(FiniteCurvature.atOrderJet r _ - FiniteCurvature.scalarJet r label) w a b c d‖ ≤ Q
    rw [S_c_5_trial_raw_record_bound_v1.jet_eq]
    apply (norm_sub_le _ _).trans
    have ray := trial_ordered_riemann_bound g R M G hr hm hg hol det base conn r (Sum.elim w ![a,b,c,d])
    have leB : E^r ≤ B^r := pow_le_pow_left₀ e0 (by change E ≤ 1+E; linarith) _
    have scalar := (S_c_5_trial_raw_record_bound_v1.scalar_le label r w a b c d).trans hk
    have k : K ≤ (r.factorial:ℝ)*K*B^r := by
      calc K = 1*K*1 := by ring
           _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right factor hk0) (one_le_pow₀ hb) zero_le_one (by positivity)
    apply (add_le_add (ray.trans (mul_le_mul_of_nonneg_left leB (by positivity))) (scalar.trans k)).trans_eq
    dsimp only [Q]; ring
  have avg (w : Fin r → Index) (a b c d : Index) :
      ‖(r.factorial:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin r), J (w ∘ ⇑σ) a b c d‖ ≤ Q :=
    S_c_5_trial_raw_record_bound_v1.avg_perm_le _ _ (fun σ => bnd (w ∘ ⇑σ) a b c d)
  exact ⟨(jet_record_components J Q q0 avg).1 i j,
    (jet_record_components J Q q0 avg).2 i j⟩

theorem S_c_5_trial_raw_record_bound_v1 (h1 : T_c_5_trial_ordered_riemann_bound) (h2 : T_4_1_symmetrized_jet_record_components) : T_c_5_trial_raw_record_bound :=
  @S_c_5_trial_raw_record_bound_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
