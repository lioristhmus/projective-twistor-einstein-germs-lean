module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_actual_fixed_lift_scalar_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_guarded_read_at_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_scalar_lift_cocycle_of_cut_read
public import Mathlib.Topology.Constructions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

universe u

theorem S_c_1_actual_fixed_lift_scalar_cocycle_v1.c1CechUnitPivot (P : GenerationPresentation)
    (s : P1P1Chart) (q : ℂ × ℂ) :
    appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 := by
  simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]

theorem S_c_1_actual_fixed_lift_scalar_cocycle_v1.c1CechUnitRayContinuous (P : GenerationPresentation)
    (s : P1P1Chart) (i : Index) :
    Continuous (fun q => appendixCUnitChartRay P s q i) := by
  have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
      Continuous (fun q => p1Spinor b (f q) j) := by
    unfold p1Spinor
    split <;> first | exact continuous_const | exact hf
  exact (spin _ _ _ continuous_fst.neg).mul (spin _ _ _ continuous_snd.neg)

theorem S_c_1_actual_fixed_lift_scalar_cocycle_v1.c1CechClassInputContinuous (P : GenerationPresentation)
    (m : ℕ) (c : D5C m) (s : P1P1Chart) (e : Index →₀ ℕ) :
    Continuous (fun q => (appendixCClassRayInput P m c s q).1.coeff e) := by
  let read : D5Poly →ₗ[ℂ] ℂ :=
    (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  change Continuous (fun q => read (appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q))
  simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_)
  exact ((c1CechUnitRayContinuous P s i).mul (c1CechUnitRayContinuous P s j)).mul continuous_const

theorem S_c_1_actual_fixed_lift_scalar_cocycle_v1.appendixCCechComputedPrimitiveRay
    (moorePenrose : T_c_1_ray_moore_penrose.{u})
    (localPrimitive : T_c_1_local_primitive) (P : GenerationPresentation)
    (lower : C1HomogeneousPartial) (R : ℝ≥0) (hR : 0 < R) (δ : ℝ) (m : ℕ) (c : D5C m) :
    let a := appendixCComputedClassPrimitives P lower R m c
    ∀ i, ∀ z ∈ k5Tube δ R,
      let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2, z 4)) =
        (1 / 2 : ℂ) • wTensorValue (appendixCFischerClassSection m c).1 k := by
  intro a
  have continuity (s : P1P1Chart) (e : Index →₀ ℕ) :
      Continuous (fun q => (appendixCClassMoorePenrose P lower m c s q).coeff e) := by
    have down : Continuous (ULift.down : ULift.{u} (ℂ × ℂ) → ℂ × ℂ) := continuous_uliftDown
    have up : Continuous (ULift.up : ℂ × ℂ → ULift.{u} (ℂ × ℂ)) := continuous_uliftUp
    have lifted := (moorePenrose lower).2.1 m
      (fun q : ULift.{u} (ℂ × ℂ) => appendixCUnitChartRay P s q.down) (appendixCUnitChartPivot P s)
      (fun q => c1CechUnitPivot P s q.down) (fun i => (c1CechUnitRayContinuous P s i).comp down)
      (fun q => appendixCClassRayInput P m c s q.down)
      (fun j => (c1CechClassInputContinuous P m c s j).comp down) e
    exact lifted.comp up
  have right (s : P1P1Chart) (q : ℂ × ℂ) :
      wRayD (appendixCUnitChartRay P s q) (appendixCClassMoorePenrose P lower m c s q) =
        ((m : ℂ) + 1) • appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q :=
    (moorePenrose lower).1 m (appendixCUnitChartRay P s q) (appendixCUnitChartPivot P s)
      (c1CechUnitPivot P s q) (appendixCClassRayInput P m c s q)
  exact (localPrimitive.1 P R hR δ m (appendixCFischerClassSection m c)
    (appendixCClassMoorePenrose P lower m c)
    (fun s e => (continuity s e).continuousOn) (fun s q _ => right s q)).2

/-- Both reads use the same computed local primitives and fixed radius. On
retained overlap points the guard is active on every edge. -/
theorem S_c_1_actual_fixed_lift_scalar_cocycle_v1
    (moorePenrose : T_c_1_ray_moore_penrose.{u}) (localPrimitive : T_c_1_local_primitive)
    (readAt : T_c_1_cech_read_at_overlap) (guardedRead : T_c_1_cech_guarded_read_at_overlap)
    (ofCutRead : T_c_1_scalar_lift_cocycle_of_cut_read) :
    T_c_1_actual_fixed_lift_scalar_cocycle := by
  intro P pres lower R hR δ r nested m c
  let a := appendixCComputedClassPrimitives P lower R m c
  let H := (appendixCFischerClassSection m c).1
  have nestedTube (z : P9Pt) (hz : z ∈ k5Tube δ r) : z ∈ k5Tube δ R :=
    ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1.trans_le nested, hz.2.2.2.2.trans_le nested⟩
  have readRay (i : K5Chart) (z : P9Pt) (hz : z ∈ k5Tube δ r) :
      let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2, z 4)) = (1 / 2 : ℂ) • wTensorValue H k :=
    S_c_1_actual_fixed_lift_scalar_cocycle_v1.appendixCCechComputedPrimitiveRay moorePenrose
      localPrimitive P lower R hR δ m c i z (nestedTube z hz)
  change IsC1ScalarLiftCocycleOnTube δ r (appendixCReadFixedLift P a) ∧
    IsC1ScalarLiftCocycleOnTube δ r (appendixCGuardedReadFixedLift P R a)
  refine ⟨ofCutRead P pres δ r a H readRay _ ?_,
    ofCutRead P pres δ r a H readRay _ (guardedRead P R r δ nested a)⟩
  intro i j z _ common _ _ _
  exact readAt P a i j z common

end ProjectiveTwistorEinsteinGerms.Cards
