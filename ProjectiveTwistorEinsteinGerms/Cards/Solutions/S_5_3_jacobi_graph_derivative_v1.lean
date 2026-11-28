module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_derivative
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

theorem S_5_3_jacobi_graph_derivative_v1 : T_5_3_jacobi_graph_derivative := by
  intro Y Z S u hY hZ hS hgraph U V hlag hwr
  have dY : HasDerivAt Y (entries (matDeriv 1 Y u)) u := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [matDeriv, iteratedDeriv_one, entries, Matrix.of_apply] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hY.differentiableAt.hasDerivAt i) j
  have dS : HasDerivAt S (entries (matDeriv 1 S u)) u := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [matDeriv, iteratedDeriv_one, entries, Matrix.of_apply] using
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hS.differentiableAt.hasDerivAt i) j
  have hprod := productDeriv (P := matDeriv 1 Y u) (Q := matDeriv 1 S u) dY dS
  have hder : matDeriv 1 Y u * Matrix.of (S u) + U * matDeriv 1 S u = matDeriv 1 Z u := by
    have h := hprod.unique (hZ.differentiableAt.hasDerivAt.congr_of_eventuallyEq hgraph)
    ext i j
    simpa only [matDeriv, iteratedDeriv_one, entries, U, Matrix.of_apply, Matrix.add_apply,
      Matrix.mul_apply] using congrArg (fun M : Arr => M i j) h
  have hid := hgraph.self_of_nhds
  change U * Matrix.of (S u) = Matrix.of (Z u) at hid
  rw [← hder, ← hid, mul_add, ← Matrix.mul_assoc, hlag, Matrix.mul_assoc] at hwr
  simpa only [add_sub_cancel_left, ← Matrix.mul_assoc] using hwr

end ProjectiveTwistorEinsteinGerms.Cards
