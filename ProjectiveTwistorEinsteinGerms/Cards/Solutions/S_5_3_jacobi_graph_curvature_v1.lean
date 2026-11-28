module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_schwarzian_conjugacy
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Arr := Fin 2 → Fin 2 → ℂ

private abbrev entries (M : Mat) : Arr := fun i j => M i j

private theorem productDeriv {F G : ℂ → Arr} {P Q : Mat} {x : ℂ}
    (hF : HasDerivAt F (entries P) x) (hG : HasDerivAt G (entries Q) x) :
    HasDerivAt (fun t => entries (Matrix.of (F t) * Matrix.of (G t)))
      (entries (P * Matrix.of (G x) + Matrix.of (F x) * Q)) x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simp only [entries, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) k).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hG k) j)

private theorem analyticEntry {F : ℂ → Arr} {u : ℂ} (hF : AnalyticAt ℂ F u) (i j : Fin 2) :
    AnalyticAt ℂ (fun t => F t i j) u :=
  analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j

private theorem analyticDet {F : ℂ → Arr} {u : ℂ} (hF : AnalyticAt ℂ F u) :
    AnalyticAt ℂ (fun t => (Matrix.of (F t)).det) u := by
  simp only [Matrix.det_fin_two, Matrix.of_apply]
  exact ((analyticEntry hF 0 0).mul (analyticEntry hF 1 1)).sub
    ((analyticEntry hF 0 1).mul (analyticEntry hF 1 0))

private theorem analyticGraph {Y Z : ℂ → Arr} {u : ℂ}
    (hY : AnalyticAt ℂ Y u) (hZ : AnalyticAt ℂ Z u) (h : (Matrix.of (Y u)).det ≠ 0) :
    AnalyticAt ℂ (fun t => entries ((Matrix.of (Y t))⁻¹ * Matrix.of (Z t))) u := by
  have he (i j : Fin 2) :
      AnalyticAt ℂ (fun t => ((Matrix.of (Y t)).adjugate) i j) u := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two] <;>
      first | exact (analyticEntry hY _ _).neg | exact analyticEntry hY _ _
  have hi (i j : Fin 2) : AnalyticAt ℂ (fun t => (Matrix.of (Y t))⁻¹ i j) u := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact ((analyticDet hY).inv h).mul (he i j)
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  simp only [entries, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  exact ((hi i 0).mul (analyticEntry hZ 0 j)).add ((hi i 1).mul (analyticEntry hZ 1 j))

private theorem graphSymm (U V J K G : Mat) (hg : U*G = J)
    (hc : U.transpose*K - V.transpose*J = 1)
    (hy : U.transpose*V = V.transpose*U) (hz : J.transpose*K = K.transpose*J) :
    G.transpose = G := by
  subst J
  have h := eq_add_of_sub_eq hc
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_one] at ht
  rw [Matrix.transpose_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc K.transpose U G, ht] at hz
  simp only [mul_add, add_mul, mul_one, one_mul, Matrix.mul_assoc] at hz
  have e : G.transpose*(V.transpose*(U*G)) = G.transpose*(U.transpose*(V*G)) := by
    rw [← Matrix.mul_assoc V.transpose, ← hy, Matrix.mul_assoc]
  rw [e] at hz
  exact add_right_cancel hz

private theorem transDeriv {F : ℂ → Arr} {P : Mat} {t : ℂ} (h : HasDerivAt F (entries P) t) :
    HasDerivAt (fun z => entries (Matrix.of (F z)).transpose) (entries P.transpose) t := by
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp h j) i

private theorem normalized (U V A B : Mat) (hu : IsUnit U.det) (ha : IsUnit A.det)
    (hy : U.transpose*V = V.transpose*U)
    (hd : V.transpose*(U*A) + U.transpose*(V*A + U*B) = 0) :
    V = (-(1/2) : ℂ) • ((U*B)*A⁻¹) := by
  have ht : IsUnit U.transpose.det := by simpa using hu
  rw [← Matrix.mul_assoc V.transpose, ← hy, Matrix.mul_assoc,
    ← mul_add] at hd
  have d := congrArg (U.transpose⁻¹ * ·) hd
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ ht, mul_zero] at d
  have g : V*A = (-(1/2) : ℂ) • (U*B) := by
    ext i j
    have e := congrArg (fun M : Mat => M i j) d
    simp only [Matrix.add_apply, Matrix.zero_apply] at e
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination (1/2 : ℂ) * e
  have e := congrArg (· * A⁻¹) g
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ ha, Matrix.smul_mul] using e

theorem S_5_3_jacobi_graph_curvature_v1
    (firstJet : T_5_3_jacobi_graph_derivative) (conjugacy : T_5_3_schwarzian_conjugacy) :
    T_5_3_jacobi_graph_curvature := by
  intro Y Z R u hY hZ hu hwr hode U S
  have hS : AnalyticAt ℂ S u := analyticGraph hY hZ hu
  have unitNear : ∀ᶠ t in 𝓝 u, (Matrix.of (Y t)).det ≠ 0 :=
    (analyticDet hY).continuousAt.eventually_ne hu
  have graphNear : ∀ᶠ t in 𝓝 u, Matrix.of (Y t) * Matrix.of (S t) = Matrix.of (Z t) := by
    filter_upwards [unitNear] with t ht
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)
  have jetNear : ∀ᶠ t in 𝓝 u, ((Matrix.of (Y t)).transpose * Matrix.of (Y t)) *
      matDeriv 1 S t = 1 := by
    filter_upwards [hY.eventually_analyticAt,hZ.eventually_analyticAt,hS.eventually_analyticAt,
      eventually_eventually_nhds.mpr graphNear,hwr] with t hyt hzt hst hg hw
    exact firstJet Y Z S t hyt hzt hst hg hw.2.1 hw.1
  have dataNear : ∀ᶠ t in 𝓝 u, (Matrix.of (S t)).transpose = Matrix.of (S t) ∧
      (matDeriv 1 S t).det ≠ 0 ∧
      matDeriv 1 Y t = (-(1/2) : ℂ) •
        ((Matrix.of (Y t) * matDeriv 2 S t) * (matDeriv 1 S t)⁻¹) := by
    filter_upwards [hY.eventually_analyticAt,hS.eventually_analyticAt,unitNear,graphNear,hwr,
      eventually_eventually_nhds.mpr jetNear] with t hyt hst ht hg hw hj
    refine ⟨graphSymm _ _ _ _ _ hg hw.1 hw.2.1 hw.2.2, ?_⟩
    have hd := congrArg Matrix.det hj.self_of_nhds
    simp only [Matrix.det_mul, Matrix.det_one] at hd
    have ha : (matDeriv 1 S t).det ≠ 0 := by
      intro he
      rw [he,mul_zero] at hd
      exact zero_ne_one hd
    refine ⟨ha,normalized _ _ _ _ (isUnit_iff_ne_zero.mpr ht) (isUnit_iff_ne_zero.mpr ha)
      hw.2.1 ?_⟩
    let M : Mat := Matrix.of (Y t)
    let V : Mat := matDeriv 1 Y t
    let A : Mat := Matrix.of (deriv S t)
    let B : Mat := matDeriv 2 S t
    have dy : HasDerivAt Y (entries V) t := by
      refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
      simpa only [V, matDeriv, iteratedDeriv_one, Matrix.of_apply, entries] using
        hasDerivAt_pi.mp (hasDerivAt_pi.mp hyt.differentiableAt.hasDerivAt i) j
    have ds : HasDerivAt (deriv S) (entries B) t := by
      refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
      simpa only [B, matDeriv, iteratedDeriv_succ, iteratedDeriv_zero, Matrix.of_apply, entries] using
        hasDerivAt_pi.mp (hasDerivAt_pi.mp hst.deriv.differentiableAt.hasDerivAt i) j
    have dp1 := productDeriv (F := Y) (G := deriv S) (P := V) (Q := B) dy ds
    have dp := productDeriv (P := V.transpose) (Q := V*A + M*B)
      (transDeriv (P := V) dy) dp1
    have he : (fun z => entries ((Matrix.of (Y z)).transpose *
        (Matrix.of (Y z) * Matrix.of (deriv S z)))) =ᶠ[𝓝 t] fun _ => entries (1 : Mat) := by
      filter_upwards [hj] with z hz
      simpa only [matDeriv, iteratedDeriv_one, Matrix.mul_assoc] using
        congrArg entries hz
    have eq := dp.unique ((hasDerivAt_const t (entries (1 : Mat))).congr_of_eventuallyEq he)
    ext i j
    simpa only [M, V, A, B, matDeriv, iteratedDeriv_one, entries, Matrix.of_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Pi.zero_apply] using congrArg (fun E : Arr => E i j) eq
  have hc := conjugacy S Y u hS hY hu dataNear
  have hR : -(matDeriv 2 Y u) * U⁻¹ = R := by
    have he : -(matDeriv 2 Y u) = R * U := by
      change matDeriv 2 Y u + R * U = 0 at hode
      exact (neg_eq_iff_add_eq_zero.mpr hode)
    rw [he, Matrix.mul_nonsing_inv_cancel_right U R (isUnit_iff_ne_zero.mpr hu)]
  change matrixSchwarzian S u = (U⁻¹ * (-(matDeriv 2 Y u) * U⁻¹) * U).transpose ∧
    opticalPotential S u = (1/2 : ℂ) * (-(matDeriv 2 Y u) * U⁻¹).trace at hc
  rw [hR] at hc
  exact ⟨dataNear.self_of_nhds.1,dataNear.self_of_nhds.2.1,hc⟩

end ProjectiveTwistorEinsteinGerms.Cards
