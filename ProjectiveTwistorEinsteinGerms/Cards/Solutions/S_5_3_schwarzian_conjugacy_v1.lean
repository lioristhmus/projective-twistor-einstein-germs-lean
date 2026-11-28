module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_schwarzian_conjugacy
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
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

private theorem symDeriv {F : ℂ → Arr} {x : ℂ} (hF : AnalyticAt ℂ F x)
    (hs : ∀ᶠ t in 𝓝 x, (Matrix.of (F t)).transpose = Matrix.of (F t)) :
    (Matrix.of (deriv F x)).transpose = Matrix.of (deriv F x) := by
  ext i j
  have H := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF.differentiableAt.hasDerivAt j) i
  have G := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF.differentiableAt.hasDerivAt i) j
  apply H.unique
  apply G.congr_of_eventuallyEq
  filter_upwards [hs] with t ht
  exact congrArg (fun A : Mat => A i j) ht

private theorem symDerivNear {F : ℂ → Arr} {x : ℂ} (hF : AnalyticAt ℂ F x)
    (hs : ∀ᶠ t in 𝓝 x, (Matrix.of (F t)).transpose = Matrix.of (F t)) :
    ∀ᶠ t in 𝓝 x, (Matrix.of (deriv F t)).transpose = Matrix.of (deriv F t) := by
  filter_upwards [hF.eventually_analyticAt, eventually_eventually_nhds.mpr hs] with t ht hst
  exact symDeriv ht hst

private theorem normalized (A B C U V W : Mat) (ha : IsUnit A.det) (hu : IsUnit U.det)
    (hV : V = (-(1/2) : ℂ) • ((U*B)*A⁻¹))
    (hW : W*A + V*B = (-(1/2) : ℂ) • (V*B + U*C)) :
    U⁻¹*W = (-(1/2) : ℂ) • (C*A⁻¹) +
      (3/4 : ℂ) • ((B*A⁻¹)*(B*A⁻¹)) := by
  calc
    U⁻¹*W = U⁻¹ * ((W*A)*A⁻¹) := by rw [Matrix.mul_nonsing_inv_cancel_right A W ha]
    _ = _ := by
      rw [eq_sub_of_add_eq hW, hV]
      simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, sub_mul, mul_add, mul_sub,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left U _ hu]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring

theorem S_5_3_schwarzian_conjugacy_v1 : T_5_3_schwarzian_conjugacy := by
  intro S Y u hS hY hU h
  let A : Mat := matDeriv 1 S u
  let B : Mat := matDeriv 2 S u
  let C : Mat := matDeriv 3 S u
  let U : Mat := Matrix.of (Y u)
  let V : Mat := matDeriv 1 Y u
  let W : Mat := matDeriv 2 Y u
  have hYU : HasDerivAt Y (entries V) u := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [V, entries, matDeriv, Matrix.of_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hY.differentiableAt.hasDerivAt i) j
  have hYV : HasDerivAt (deriv Y) (entries W) u := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [W, entries, matDeriv, Matrix.of_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hY.deriv.differentiableAt.hasDerivAt i) j
  have hSB : HasDerivAt (deriv S) (entries B) u := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [B, entries, matDeriv, Matrix.of_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hS.deriv.differentiableAt.hasDerivAt i) j
  have hSC : HasDerivAt (deriv (deriv S)) (entries C) u := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [C, entries, matDeriv, Matrix.of_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hS.deriv.deriv.differentiableAt.hasDerivAt i) j
  have hlocal : (fun t => entries (Matrix.of (deriv Y t) * Matrix.of (deriv S t))) =ᶠ[𝓝 u]
      fun t => (-(1/2) : ℂ) • entries (Matrix.of (Y t) * Matrix.of (deriv (deriv S) t)) := by
    filter_upwards [h] with t ht
    change Matrix.of (deriv Y t) * Matrix.of (deriv S t) = (-(1/2) : ℂ) • (Matrix.of (Y t) * Matrix.of (deriv (deriv S) t))
    have eq := ht.2.2
    simp only [matDeriv, iteratedDeriv_succ, iteratedDeriv_zero] at eq
    have hd : IsUnit (Matrix.of (deriv S t)).det := by
      simpa only [matDeriv, iteratedDeriv_one] using (isUnit_iff_ne_zero.mpr ht.2.1)
    rw [eq, Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  have hL := productDeriv hYV hSB
  have hR := (productDeriv hYU hSC).const_smul (-(1/2) : ℂ)
  have hW : W*A + V*B = (-(1/2) : ℂ) • (V*B + U*C) := by
    have HD := hL.unique (hR.congr_of_eventuallyEq hlocal)
    ext i j
    simpa only [entries, A, B, V, U, matDeriv, iteratedDeriv_succ, iteratedDeriv_zero, Pi.smul_apply, Matrix.smul_apply] using
      congrArg (fun E : Arr => E i j) HD
  have hu' : IsUnit U.det := isUnit_iff_ne_zero.mpr hU
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr h.self_of_nhds.2.1
  have hn := normalized A B C U V W huA hu' h.self_of_nhds.2.2 hW
  have hs0 := h.mono fun _ ht => ht.1
  have hs1 := symDerivNear hS hs0
  have hs2 := symDerivNear hS.deriv hs1
  have hsA : A.transpose = A := by simpa [A, matDeriv, iteratedDeriv_one] using hs1.self_of_nhds
  have hsB : B.transpose = B := by
    simpa only [B, matDeriv, Matrix.of_apply, entries, iteratedDeriv_succ, iteratedDeriv_zero] using hs2.self_of_nhds
  have hsC : C.transpose = C := by
    simpa only [C, matDeriv, Matrix.of_apply, entries, iteratedDeriv_succ, iteratedDeriv_zero] using symDeriv hS.deriv.deriv hs2
  let R : Mat := -W * U⁻¹
  have hconj : matrixSchwarzian S u = (U⁻¹ * R * U).transpose := by
    change (1/2 : ℂ) • (A⁻¹*C) - (3/4 : ℂ) • ((A⁻¹*B)*(A⁻¹*B)) = _
    have he : U⁻¹ * R * U = -(U⁻¹ * W) := by
      dsimp only [R]
      simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul U hu']
    rw [he, hn]
    simp only [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hsA, hsB, hsC]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  refine ⟨hconj, ?_⟩
  change (1/2 : ℂ) * (matrixSchwarzian S u).trace = (1/2 : ℂ) * R.trace
  rw [hconj, Matrix.trace_transpose, Matrix.trace_mul_comm (U⁻¹*R) U,
    Matrix.mul_nonsing_inv_cancel_left U R hu']

end ProjectiveTwistorEinsteinGerms.Cards
