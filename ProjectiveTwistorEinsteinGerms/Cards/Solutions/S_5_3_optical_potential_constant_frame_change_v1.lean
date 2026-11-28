module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_potential_constant_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_schwarzian_constant_frame_conjugacy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiLinearity
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiSpatial
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiPolynomial
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.Jacobi
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import ProjectiveTwistorEinsteinGerms.Amplitude.SmallExtension
public import ProjectiveTwistorEinsteinGerms.Amplitude.Truncation
public import ProjectiveTwistorEinsteinGerms.Amplitude.Algebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

abbrev S_5_3_optical_potential_constant_frame_change_v1.Arr := Fin 2 → Fin 2 → ℂ

abbrev S_5_3_optical_potential_constant_frame_change_v1.Mat := OpticalFrameMatrix

abbrev S_5_3_optical_potential_constant_frame_change_v1.entries (M : Mat) : Arr := fun i j => M i j

def S_5_3_optical_potential_constant_frame_change_v1.readEntry (i j : Fin 2) : Arr →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i)

theorem S_5_3_optical_potential_constant_frame_change_v1.derivativeOfEntries {F : ℂ → Mat} {A : Mat} {x : ℂ}
    (derivatives : ∀ i j, HasDerivAt (fun t => F t i j) (A i j) x) :
    HasDerivAt (fun t => entries (F t)) (entries A) x := by
  let L : ℂ →L[ℂ] Arr := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.id ℂ ℂ).smulRight (A i j)
  have d : HasFDerivAt (fun t => entries (F t)) L x :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => (derivatives i j).hasFDerivAt
  simpa [L] using d.hasDerivAt

theorem S_5_3_optical_potential_constant_frame_change_v1.graphProductDeriv {F G : ℂ → Mat} {P Q : Mat} {x : ℂ}
    (hF : HasDerivAt (fun t => entries (F t)) (entries P) x)
    (hG : HasDerivAt (fun t => entries (G t)) (entries Q) x) :
    HasDerivAt (fun t => entries (F t * G t)) (entries (P * G x + F x * Q)) x := by
  apply derivativeOfEntries
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    ((readEntry i k).hasFDerivAt.comp_hasDerivAt x hF).mul
      ((readEntry k j).hasFDerivAt.comp_hasDerivAt x hG)

theorem S_5_3_optical_potential_constant_frame_change_v1.sumGraphDerivative {F G : ℂ → Mat} {P Q : Mat} {x : ℂ}
    (hF : HasDerivAt (fun t => entries (F t)) (entries P) x)
    (hG : HasDerivAt (fun t => entries (G t)) (entries Q) x) :
    HasDerivAt (fun t => entries (F t + G t)) (entries (P + Q)) x := by
  apply derivativeOfEntries
  intro i j
  exact ((readEntry i j).hasFDerivAt.comp_hasDerivAt x hF).add
    ((readEntry i j).hasFDerivAt.comp_hasDerivAt x hG)

theorem S_5_3_optical_potential_constant_frame_change_v1.graphDerivative {S : ℂ → Arr} {u : ℂ} (h : AnalyticAt ℂ S u) (n : ℕ) :
    HasDerivAt (fun t => entries (matDeriv n S t)) (entries (matDeriv (n+1) S u)) u := by
  have reg : ∀ k, AnalyticAt ℂ (iteratedDeriv k S) u := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using h
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  apply derivativeOfEntries
  intro i j
  have d := (readEntry i j).hasFDerivAt.comp_hasDerivAt u (reg n).differentiableAt.hasDerivAt
  simpa only [readEntry,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    Function.comp_def,matDeriv,Matrix.of_apply,iteratedDeriv_succ] using d

theorem S_5_3_optical_potential_constant_frame_change_v1.leftGraphDerivative (B : Mat) {G : ℂ → Mat} {Q : Mat} {u : ℂ}
    (h : HasDerivAt (fun t => entries (G t)) (entries Q) u) :
    HasDerivAt (fun t => entries (B * G t)) (entries (B * Q)) u := by
  simpa only [Matrix.zero_mul,zero_add] using
    graphProductDeriv (F := fun _ => B) (P := 0) (by exact hasDerivAt_const u (entries B)) h

theorem S_5_3_optical_potential_constant_frame_change_v1.main (matrixSchwarzian_conjugacy_of_constantFrame_derivatives : T_5_3_schwarzian_constant_frame_conjugacy)
    (S T : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) (A B C D : OpticalFrameMatrix)
    (s : AnalyticAt ℂ S u) (t : AnalyticAt ℂ T u)
    (unitS : IsUnit (matDeriv 1 S u).det) (unitT : IsUnit (matDeriv 1 T u).det)
    (unit : IsUnit (A+B*Matrix.of (S u)).det)
    (same : ∀ᶠ v in 𝓝 u, Matrix.of (T v) * (A+B*Matrix.of (S v)) = C+D*Matrix.of (S v)) :
    matrixSchwarzian T u = (A+B*Matrix.of (S u)) * matrixSchwarzian S u * (A+B*Matrix.of (S u))⁻¹ ∧
    opticalPotential T u = opticalPotential S u := by
  let X := fun n v => matDeriv n S v
  let Y := fun n v => matDeriv n T v
  let M := fun v => A+B*X 0 v
  have d₀ : (fun v => Y 0 v*M v) =ᶠ[𝓝 u] fun v => C+D*X 0 v := same
  have dX {v} (hv : AnalyticAt ℂ S v) (n : ℕ) :
      HasDerivAt (fun p => entries (X n p)) (entries (X (n+1) v)) v :=
    graphDerivative hv n
  have dY {v} (hv : AnalyticAt ℂ T v) (n : ℕ) :
      HasDerivAt (fun p => entries (Y n p)) (entries (Y (n+1) v)) v :=
    graphDerivative hv n
  have dM {v} (hv : AnalyticAt ℂ S v) :
      HasDerivAt (fun p => entries (M p)) (entries (B * X 1 v)) v := by
    simpa only [M,zero_add] using sumGraphDerivative (F := fun _ => A) (P := 0)
      (hasDerivAt_const v (entries A)) (leftGraphDerivative B (dX hv 0))
  have differentiating {F G : ℂ → Mat} {P Q : Mat} {v : ℂ}
      (h : F =ᶠ[𝓝 v] G)
      (a : HasDerivAt (fun w => entries (F w)) (entries P) v)
      (b : HasDerivAt (fun w => entries (G w)) (entries Q) v) : P = Q := by
    exact a.unique (b.congr_of_eventuallyEq h)
  have first : (fun v => Y 1 v * M v + Y 0 v * (B * X 1 v)) =ᶠ[𝓝 u]
      fun v => D * X 1 v := by
    filter_upwards [s.eventually_analyticAt,t.eventually_analyticAt,eventually_eventually_nhds.mpr d₀]
      with v hs ht eq
    have dh := sumGraphDerivative (F := fun _ => C) (P := 0)
      (hasDerivAt_const v (entries C)) (leftGraphDerivative D (dX hs 0))
    apply differentiating eq (graphProductDeriv (dY ht 0) (dM hs))
    simpa only [zero_add] using dh
  have second : (fun v => (Y 2 v * M v + Y 1 v * (B * X 1 v)) +
      (Y 1 v * (B * X 1 v)+Y 0 v * (B * X 2 v))) =ᶠ[𝓝 u] fun v => D * X 2 v := by
    filter_upwards [s.eventually_analyticAt,t.eventually_analyticAt,eventually_eventually_nhds.mpr first]
      with v hs ht eq
    have left := sumGraphDerivative (graphProductDeriv (dY ht 1) (dM hs))
      (graphProductDeriv (dY ht 0) (leftGraphDerivative B (dX hs 1)))
    exact differentiating eq left (leftGraphDerivative D (dX hs 1))
  have third : (Y 3 u * M u + Y 2 u * (B * X 1 u)) +
      (Y 2 u * (B * X 1 u)+Y 1 u * (B * X 2 u)) +
      ((Y 2 u * (B * X 1 u)+Y 1 u * (B * X 2 u)) +
        (Y 1 u * (B * X 2 u)+Y 0 u * (B * X 3 u))) = D * X 3 u := by
    have part (n m : ℕ) := graphProductDeriv (dY t n) (leftGraphDerivative B (dX s m))
    have left := sumGraphDerivative (sumGraphDerivative (graphProductDeriv (dY t 2) (dM s)) (part 1 1))
      (sumGraphDerivative (part 1 1) (part 0 2))
    exact differentiating second left (leftGraphDerivative D (dX s 2))
  let L := D-Y 0 u*B
  have f : Y 1 u*M u = L*X 1 u := by
    simpa only [L,sub_mul,mul_assoc] using eq_sub_of_add_eq first.self_of_nhds
  have g : Y 2 u*M u+((Y 1 u*(B*X 1 u))+(Y 1 u*(B*X 1 u))) = L*X 2 u := by
    change _ = (D-Y 0 u*B)*X 2 u
    rw [sub_mul,mul_assoc,eq_sub_iff_add_eq]
    convert second.self_of_nhds using 1
    abel
  have h : Y 3 u*M u+((Y 2 u*(B*X 1 u)+Y 2 u*(B*X 1 u)+Y 2 u*(B*X 1 u))+
      (Y 1 u*(B*X 2 u)+Y 1 u*(B*X 2 u)+Y 1 u*(B*X 2 u))) = L*X 3 u := by
    change _ = (D-Y 0 u*B)*X 3 u
    rw [sub_mul,mul_assoc,eq_sub_iff_add_eq]
    convert third using 1
    abel
  have conjugacy := matrixSchwarzian_conjugacy_of_constantFrame_derivatives
    (X 1 u) (X 2 u) (X 3 u) (Y 1 u) (Y 2 u) (Y 3 u) (M u) L B unitS unitT unit f g h
  refine ⟨conjugacy,?_⟩
  unfold opticalPotential
  have unitM : IsUnit (M u).det := unit
  rw [show matrixSchwarzian T u = M u * matrixSchwarzian S u * (M u)⁻¹ from conjugacy,
    Matrix.trace_mul_comm (M u * matrixSchwarzian S u) (M u)⁻¹,
    Matrix.nonsing_inv_mul_cancel_left _ _ unitM]

theorem S_5_3_optical_potential_constant_frame_change_v1 (h1 : T_5_3_schwarzian_constant_frame_conjugacy) : T_5_3_optical_potential_constant_frame_change :=
  @S_5_3_optical_potential_constant_frame_change_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
