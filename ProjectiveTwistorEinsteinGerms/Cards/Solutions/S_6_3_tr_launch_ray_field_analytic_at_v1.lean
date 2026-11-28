module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_launch_ray_field_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_analytic_at_partial_fderiv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields

open scoped Topology

private theorem tr_analyticAt_det {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ
    (fun i _ => h (σ i) i))

private theorem tr_analyticAt_adjugate {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (i j : n) :
    AnalyticAt ℂ (fun y => (M y).adjugate i j) x := by
  simp_rw [Matrix.adjugate_apply]
  apply tr_analyticAt_det
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha, ite_true]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_apply, ha, ite_false] using h a b

private theorem tr_analyticAt_inv_entry {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hx : (M x).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((tr_analyticAt_det M h).fun_inv hx).fun_mul (tr_analyticAt_adjugate M h i j)

private theorem tr_analyticAt_inv_transpose_mulVec {E n : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ} {v : E → n → ℂ}
    {x : E} (hA : ∀ a b, AnalyticAt ℂ (fun y => A y a b) x) (hdet : (A x).det ≠ 0)
    (hv : ∀ k, AnalyticAt ℂ (fun y => v y k) x) (k : n) :
    AnalyticAt ℂ (fun y => ((Matrix.transpose (A y))⁻¹.mulVec (v y)) k) x := by
  have hAT : ∀ a b, AnalyticAt ℂ (fun y => Matrix.transpose (A y) a b) x := fun a b => hA b a
  have hdetT : (Matrix.transpose (A x)).det ≠ 0 := by
    rwa [Matrix.det_transpose]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (tr_analyticAt_inv_entry (fun y => Matrix.transpose (A y)) hAT hdetT k j).fun_mul (hv j)

/-- The stored ray field is jointly analytic in `((ε, q), x)`. -/
private theorem tr_launchRayField_analyticAt (tr_analyticAt_partial_fderiv : T_6_3_tr_analytic_at_partial_fderiv) {Y : ℂ → StoredRayTuple ℂ} {g : ℂ → MetricField}
    {i : K5Chart} {p₀ : (ℂ × K5Dir) × MPt}
    (hA : ∀ a b, AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => generationAuxMetric (Y p.1.1) (g p.1.1) p.2 a b) p₀)
    (hdet : (generationAuxMetric (Y p₀.1.1) (g p₀.1.1) p₀.2).det ≠ 0)
    (hf : AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => Y p.1.1 (.graph i) (p.2, p.1.2)) p₀) :
    AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2) p₀ := by
  have hk : ∀ k : Index, AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2 k) p₀ :=
    fun k => tr_analyticAt_inv_transpose_mulVec
      (A := fun p : (ℂ × K5Dir) × MPt => generationAuxMetric (Y p.1.1) (g p.1.1) p.2)
      (v := fun p k => fderiv ℂ (fun y : MPt => Y p.1.1 (.graph i) (y, p.1.2)) p.2
        (Pi.single k 1))
      hA hdet (fun k => tr_analyticAt_partial_fderiv hf (Pi.single k 1)) k
  exact AnalyticAt.pi hk

/-- The card `T_6_3_tr_launch_ray_field_analytic_at`. -/
theorem S_6_3_tr_launch_ray_field_analytic_at_v1
    (h1 : T_6_3_tr_analytic_at_partial_fderiv) :
    T_6_3_tr_launch_ray_field_analytic_at := by
  unfold T_6_3_tr_launch_ray_field_analytic_at
  intro Y g i p₀ hA hdet hf
  exact @tr_launchRayField_analyticAt h1 Y g i p₀ hA hdet hf

end ProjectiveTwistorEinsteinGerms.Cards
