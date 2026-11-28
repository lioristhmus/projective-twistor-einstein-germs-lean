module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fischer_minimum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_holo_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

set_option maxHeartbeats 700000 in
theorem S_c_1_fixed_lift_v4.appendixCFlatRayFrameTransition (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) (valid : z ∈ k5Overlap i j) :
    generationFlatNull P j (k5Transition i j z) =
      k5Multiplier i j z • generationFlatNull P i z := by
  have fi := pres.2.2.2.1 i
  have fj := pres.2.2.2.1 j
  obtain ⟨i₁,i₂⟩ := i
  obtain ⟨j₁,j₂⟩ := j
  funext ⟨a,b⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> fin_cases a <;> fin_cases b <;>
    simp_all [generationFlatNull,generationHilbertFrameSign,nullDir,p1Spinor,p1Hat,
      k5Multiplier,k5Transition,k5FlipPi,k5FlipKappa,k5Overlap,Pi.smul_apply,smul_eq_mul]
  all_goals try field_simp [*]

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

def S_c_1_fixed_lift_v4.appendixCChartRay (P : GenerationPresentation) (s : P1P1Chart) (q : ℂ × ℂ) : MPt :=
  generationHilbertFrameSign s.swap • nullDir (P.physicalChart s.swap) (-q.1, -q.2)

theorem S_c_1_fixed_lift_v4.appendixCChartRayAtContact (P : GenerationPresentation) (i : K5Chart) (z : P9Pt) :
    S_c_1_fixed_lift_v4.appendixCChartRay P i.swap (z 2, z 4) = generationFlatNull P i z := by
  cases i
  rfl

theorem S_c_1_fixed_lift_v4.appendixCChartRayDifferentiable (P : GenerationPresentation) (s : P1P1Chart) (a : Index) :
    Differentiable ℂ (fun q => S_c_1_fixed_lift_v4.appendixCChartRay P s q a) := by
  have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Differentiable ℂ f) :
      Differentiable ℂ (fun q => p1Spinor b (f q) j) := by
    unfold p1Spinor
    split <;> first | exact differentiable_const _ | exact hf
  change Differentiable ℂ (fun q : ℂ × ℂ =>
    generationHilbertFrameSign s.swap * (p1Spinor (P.physicalChart s.swap).1 (-q.1) a.1 *
      p1Spinor (P.physicalChart s.swap).2 (-q.2) a.2))
  exact (differentiable_const _).mul ((spin _ _ _ differentiable_fst.neg).mul
    (spin _ _ _ differentiable_snd.neg))

theorem S_c_1_fixed_lift_v4.c1TensorLinear (k : Index → ℂ) :
    ∃ L : D5Tensor →ₗ[ℂ] D5Poly, ∀ h, L h = wTensorValue h k := by
  refine ⟨∑ a, ∑ b, (k a * k b) • d5Ev2 a b, ?_⟩
  intro h
  simp [wTensorValue, d5Ev2, d5Ev1]

theorem S_c_1_fixed_lift_v4.c1NullContactRay (P : GenerationPresentation) (i : K5Chart) (z : P9Pt) :
    let k := generationFlatNull P i z
    (∑ a, ∑ b, (k a * k b) * metric a b) = 0 := by
  simp [generationFlatNull, nullDir, metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem S_c_1_fixed_lift_v4.c1KillingContraction (ξ : D5Vec) (k : Index → ℂ)
    (hNull : (∑ a, ∑ b, (k a * k b) * metric a b) = 0) :
    wTensorValue (d5Killing ξ) k = (2 : ℂ) • wRayD k (∑ a, k a • ξ a) := by
  have entry (a b : Index) : d5Killing ξ a b = d5PD a (ξ b) + d5PD b (ξ a) -
      ((1 / 2 : ℂ) * metric a b) • d5DivVec ξ := rfl
  have traceScalar : (∑ a, ∑ b, (k a * k b) * ((1 / 2 : ℂ) * metric a b)) = 0 := by
    calc
      _ = (1 / 2 : ℂ) * (∑ a, ∑ b, (k a * k b) * metric a b) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hNull, mul_zero]
  have traceTerm : (∑ a, ∑ b, (k a * k b) • (((1 / 2 : ℂ) * metric a b) • d5DivVec ξ)) = 0 := by
    simp only [smul_smul, ← Finset.sum_smul, traceScalar, zero_smul]
  have swap : (∑ a, ∑ b, (k a * k b) • d5PD b (ξ a)) =
      ∑ a, ∑ b, (k a * k b) • d5PD a (ξ b) := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have derivative : wRayD k (∑ a, k a • ξ a) =
      ∑ a, ∑ b, (k a * k b) • d5PD a (ξ b) := by
    have unpack (f : D5Poly) : wRayD k f = ∑ a, k a • d5PD a f := by
      change ((∑ a, k a • pderiv a : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) f = _
      rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      rfl
    rw [unpack]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp only [wTensorValue, entry, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, traceTerm, sub_zero, swap, derivative, two_smul]

theorem S_c_1_fixed_lift_v4.appendixCTransferFixedPrimitiveClass (P : GenerationPresentation)
    (pres : IsGenerationPresentation P) (δ R : ℝ) (m : ℕ) (h₀ h : d5SymTF m)
    (same : (Submodule.Quotient.mk h : D5C m) = Submodule.Quotient.mk h₀)
    (a : WChart0) (hol : WScalar0 R (m + 1) a)
    (ray : ∀ i, ∀ z ∈ k5Tube δ R,
      let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2, z 4)) = (1 / 2 : ℂ) • wTensorValue h₀.1 k)
    (jump : ∀ i j, ∀ z ∈ k5Tube δ R, z ∈ k5Overlap i j →
      let w := k5Transition i j z
      let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
      w ∈ k5Tube δ R →
      P.liftCorrection m (Submodule.Quotient.mk h₀) i j w =
        k5Multiplier i j z * eval cut (a i.swap (z 2, z 4)) - eval cut (a j.swap (w 2, w 4))) :
    ∃ u : WChart0, WScalar0 R (m + 1) u ∧
      (∀ i, ∀ z ∈ k5Tube δ R,
        let k := generationFlatNull P i z
        wRayD k (u i.swap (z 2, z 4)) = (1 / 2 : ℂ) • wTensorValue h.1 k) ∧
      ∀ i j, ∀ z ∈ k5Tube δ R, z ∈ k5Overlap i j →
        let w := k5Transition i j z
        let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
        w ∈ k5Tube δ R →
        P.liftCorrection m (Submodule.Quotient.mk h) i j w =
          k5Multiplier i j z * eval cut (u i.swap (z 2, z 4)) - eval cut (u j.swap (w 2, w 4)) := by
  have member := same
  rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub, Submodule.subtype_apply,
    Submodule.subtype_apply] at member
  obtain ⟨ξ, hξ, eq⟩ : ∃ ξ ∈ d5HomVec (m + 1), d5Killing ξ = h.1 - h₀.1 := member
  let v : WChart0 := fun s q => ∑ i, S_c_1_fixed_lift_v4.appendixCChartRay P s q i • ξ i
  let u : WChart0 := fun s q => a s q + v s q
  have ξdeg (i : Index) : ξ i ∈ d5Hom (m + 1) :=
    Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp hξ i)
  have vAtContact (i : K5Chart) (z : P9Pt) :
      v i.swap (z 2, z 4) = ∑ j, generationFlatNull P i z j • ξ j := by
    simp only [v, S_c_1_fixed_lift_v4.appendixCChartRayAtContact]
  refine ⟨u, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e s
    let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change DifferentiableOn ℂ (fun q => read (a s q + v s q)) (p1p1ChartDomain R)
    simp only [map_add]
    apply (hol.1 e s).add
    change DifferentiableOn ℂ (fun q => read (∑ i, S_c_1_fixed_lift_v4.appendixCChartRay P s q i • ξ i)) _
    simp only [map_sum, map_smul, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun j _ => (S_c_1_fixed_lift_v4.appendixCChartRayDifferentiable P s j).differentiableOn.mul
      (differentiableOn_const (read (ξ j)))
  · intro s q hq
    exact (d5Hom _).add_mem (hol.2 s q hq)
      ((d5Hom _).sum_mem fun i _ => (d5Hom _).smul_mem _ (ξdeg i))
  · intro i z hz k
    have diff := (S_c_1_fixed_lift_v4.c1KillingContraction ξ k (S_c_1_fixed_lift_v4.c1NullContactRay P i z))
    obtain ⟨L,hL⟩ := S_c_1_fixed_lift_v4.c1TensorLinear k
    have derivative :
        wRayD k (v i.swap (z 2, z 4)) = (1 / 2 : ℂ) • (L h.1 - L h₀.1) := by
      rw [vAtContact, ← map_sub, ← eq, hL, diff]
      module
    change wRayD k (a i.swap (z 2, z 4) + v i.swap (z 2, z 4)) = (1 / 2 : ℂ) • wTensorValue h.1 k
    rw [map_add, derivative, ray i z hz, ← hL h₀.1, ← hL h.1]
    module
  · intro i j z hz common w cut hw
    let c := k5Multiplier i j z
    have global : v j.swap (w 2, w 4) = c • v i.swap (z 2, z 4) := by
      rw [vAtContact, vAtContact, show generationFlatNull P j w = c • generationFlatNull P i z
        from S_c_1_fixed_lift_v4.appendixCFlatRayFrameTransition P pres i j z common]
      simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
    have evalLinear (f : D5Poly) : eval cut (c • f) = c * eval cut f := by
      change aeval cut (c • f) = c * aeval cut f
      rw [map_smul, smul_eq_mul]
    change P.liftCorrection m (Submodule.Quotient.mk h) i j w =
      c * eval cut (a i.swap (z 2,z 4) + v i.swap (z 2,z 4)) -
        eval cut (a j.swap (w 2,w 4) + v j.swap (w 2,w 4))
    rw [same, jump i j z hz common hw, map_add, map_add, global, evalLinear]
    ring

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

theorem S_c_1_fixed_lift_v4.appendixCReadFixedLiftAtOverlap (cocycle : T_5_flat_charts_cocycle)
    (P : GenerationPresentation) (a : WChart0) (i j : K5Chart) (z : P9Pt)
    (common : z ∈ k5Overlap i j) :
    let w := k5Transition i j z
    let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
    appendixCReadFixedLift P a i j w =
      k5Multiplier i j z * eval cut (a i.swap (z 2,z 4)) - eval cut (a j.swap (w 2,w 4)) := by
  intro w cut
  have back : k5Transition j i w = z := (cocycle.2.1 i j z common).2
  simp only [appendixCReadFixedLift, back, cut]

theorem S_c_1_fixed_lift_v4.appendixCConstructedLiftHasFixedPrimitives
    (localPrimitive : T_c_1_local_primitive)
    (cocycle : T_5_flat_charts_cocycle) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (δ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) (hR : (1 : ℝ) < R)
    (h₀ : (m : ℕ) → D5C m → d5SymTF m) (A : (m : ℕ) → D5C m → WChart0)
    (representative : ∀ m c, (Submodule.Quotient.mk (h₀ m c) : D5C m) = c)
    (hA : ∀ m, 2 ≤ m → ∀ c s e, ContinuousOn (fun q => (A m c s q).coeff e)
      (sphere (0 : ℂ) R ×ˢ sphere 0 R))
    (dA : ∀ m, 2 ≤ m → ∀ c s, ∀ q ∈ p1p1ChartDomain R,
      wRayD (appendixCUnitChartRay P s q) (A m c s q) =
        ((m : ℂ) + 1) • appendixCUnitChartInput P m (h₀ m c) s q) :
    HasSec5HolomorphicFixedPrimitives (appendixCSetConstructedLift P R h₀ A) := by
  let P' := appendixCSetConstructedLift P R h₀ A
  have pres' : IsGenerationPresentation P' := pres
  have positive : 0 < R := NNReal.coe_pos.mp (zero_lt_one.trans hR)
  refine ⟨δ, (R : ℝ), hδ, hR, ?_⟩
  intro m hm h
  let c : D5C m := Submodule.Quotient.mk h
  let a := appendixCConstructedPrimitives P R m (h₀ m c) (A m c)
  obtain ⟨hol, ray⟩ := localPrimitive.1 P R positive δ m
    (h₀ m c) (A m c) (hA m hm c) (dA m hm c)
  have same : (Submodule.Quotient.mk h : D5C m) = Submodule.Quotient.mk (h₀ m c) :=
    (representative m c).symm
  apply S_c_1_fixed_lift_v4.appendixCTransferFixedPrimitiveClass P' pres' δ R m (h₀ m c) h same a hol ray
  intro i j z _ common w cut _
  change appendixCReadFixedLift P
    (appendixCConstructedPrimitives P R m (h₀ m (Submodule.Quotient.mk (h₀ m c)))
      (A m (Submodule.Quotient.mk (h₀ m c)))) i j w =
    k5Multiplier i j z * eval cut (a i.swap (z 2,z 4)) - eval cut (a j.swap (w 2,w 4))
  rw [representative m c]
  exact S_c_1_fixed_lift_v4.appendixCReadFixedLiftAtOverlap cocycle P a i j z common

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

theorem S_c_1_fixed_lift_v4.c1ClassUnitPivot (P : GenerationPresentation) (s : P1P1Chart) (q : ℂ × ℂ) :
    appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 := by
  simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]

theorem S_c_1_fixed_lift_v4.c1ClassRayContinuous (P : GenerationPresentation) (s : P1P1Chart) (i : Index) :
    Continuous (fun q => appendixCUnitChartRay P s q i) := by
  have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
      Continuous (fun q => p1Spinor b (f q) j) := by
    unfold p1Spinor
    split <;> first | exact continuous_const | exact hf
  exact (spin _ _ _ continuous_fst.neg).mul (spin _ _ _ continuous_snd.neg)

theorem S_c_1_fixed_lift_v4.c1ClassRayInputContinuous (P : GenerationPresentation) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (e : Index →₀ ℕ) :
    Continuous (fun q => (appendixCClassRayInput P m c s q).1.coeff e) := by
  let read : D5Poly →ₗ[ℂ] ℂ :=
    (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  change Continuous (fun q => read (appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q))
  simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_)
  exact ((S_c_1_fixed_lift_v4.c1ClassRayContinuous P s i).mul (S_c_1_fixed_lift_v4.c1ClassRayContinuous P s j)).mul continuous_const

theorem S_c_1_fixed_lift_v4.appendixCClassMoorePenroseContinuous (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (lower : C1HomogeneousPartial) (P : GenerationPresentation) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (e : Index →₀ ℕ) :
    Continuous (fun q => (appendixCClassMoorePenrose P lower m c s q).coeff e) :=
  (moorePenrose lower).2.1 m (appendixCUnitChartRay P s)
    (appendixCUnitChartPivot P s) (S_c_1_fixed_lift_v4.c1ClassUnitPivot P s) (S_c_1_fixed_lift_v4.c1ClassRayContinuous P s)
    (appendixCClassRayInput P m c s) (S_c_1_fixed_lift_v4.c1ClassRayInputContinuous P m c s) e

theorem S_c_1_fixed_lift_v4.appendixCClassMoorePenroseRight (moorePenrose : T_c_1_ray_moore_penrose.{0}) (lower : C1HomogeneousPartial)
    (P : GenerationPresentation) (m : ℕ) (c : D5C m) (s : P1P1Chart) (q : ℂ × ℂ) :
    wRayD (appendixCUnitChartRay P s q) (appendixCClassMoorePenrose P lower m c s q) =
      ((m : ℂ) + 1) • appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q :=
  (moorePenrose lower).1 m (appendixCUnitChartRay P s q)
    (appendixCUnitChartPivot P s) (S_c_1_fixed_lift_v4.c1ClassUnitPivot P s q) (appendixCClassRayInput P m c s q)

theorem S_c_1_fixed_lift_v4.appendixCFischerMoorePenroseFixedPrimitives (minimum : T_c_1_fischer_minimum)
    (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive)
    (lower : C1HomogeneousPartial)
    (cocycle : T_5_flat_charts_cocycle) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (δ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) (hR : (1 : ℝ) < R) :
    HasSec5HolomorphicFixedPrimitives (appendixCFischerMoorePenrosePresentation P lower R) := by
  unfold appendixCFischerMoorePenrosePresentation
  apply S_c_1_fixed_lift_v4.appendixCConstructedLiftHasFixedPrimitives localPrimitive cocycle P pres δ hδ R hR
  · intro m c
    exact (minimum m c).1
  · intro m _ c s e
    exact (S_c_1_fixed_lift_v4.appendixCClassMoorePenroseContinuous moorePenrose lower P m c s e).continuousOn
  · intro m _ c s q _
    exact S_c_1_fixed_lift_v4.appendixCClassMoorePenroseRight moorePenrose lower P m c s q

end

section

open FixedTangent MvPolynomial Metric Set Filter
open scoped Topology

theorem S_c_1_fixed_lift_v4.c1Bidisc (R : ℝ) :
    p1p1ChartDomain R = ball (0 : ℂ) R ×ˢ ball 0 R := by
  ext q
  simp [p1p1ChartDomain, p1p1Domain, Metric.mem_ball, dist_zero_right]

theorem S_c_1_fixed_lift_v4.c1TubeInAngle {δ r R : ℝ} (nested : r ≤ R) {w : P9Pt} (hw : w ∈ k5Tube δ r) :
    (w 2, w 4) ∈ p1p1ChartDomain R := by
  rw [S_c_1_fixed_lift_v4.c1Bidisc]
  simpa only [mem_prod, mem_ball, dist_zero_right] using
    And.intro (hw.2.2.2.1.trans_le nested) (hw.2.2.2.2.trans_le nested)

theorem S_c_1_fixed_lift_v4.appendixCAngularGuardAtTube (R r δ : ℝ) (nested : r ≤ R)
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ k5Tube δ r) (overlap : w ∈ k5Overlap j i)
    (hz : k5Transition j i w ∈ k5Tube δ r) : w ∈ appendixCAngularLiftOverlap R i j :=
  ⟨overlap, S_c_1_fixed_lift_v4.c1TubeInAngle nested hw, S_c_1_fixed_lift_v4.c1TubeInAngle nested hz⟩

theorem S_c_1_fixed_lift_v4.appendixCGuardedReadFixedLiftAtOverlap (cocycle : T_5_flat_charts_cocycle)
    (P : GenerationPresentation) (R r δ : ℝ) (nested : r ≤ R) (a : WChart0) (i j : K5Chart)
    (z : P9Pt) (hz : z ∈ k5Tube δ r) (common : z ∈ k5Overlap i j) :
    let w := k5Transition i j z
    let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
    w ∈ k5Tube δ r → appendixCGuardedReadFixedLift P R a i j w =
      k5Multiplier i j z * eval cut (a i.swap (z 2,z 4)) - eval cut (a j.swap (w 2,w 4)) := by
  intro w cut hw
  have reverse := cocycle.2.1 i j z common
  have src : k5Transition j i w ∈ k5Tube δ r := by
    change k5Transition j i (k5Transition i j z) ∈ k5Tube δ r
    rw [reverse.2]
    exact hz
  rw [appendixCGuardedReadFixedLift, ite_eq_left (S_c_1_fixed_lift_v4.appendixCAngularGuardAtTube R r δ nested i j w hw reverse.1 src)]
  exact S_c_1_fixed_lift_v4.appendixCReadFixedLiftAtOverlap cocycle P a i j z common

theorem S_c_1_fixed_lift_v4.c1HomogeneousEvaluationAnalytic (osgood : T_holo_osgood)
    {R : ℝ} {m : ℕ} {a : WChart0} (hol : WScalar0 R m a) (s : P1P1Chart)
    (q : P9Pt → ℂ × ℂ) (x : P9Pt → MPt) (w : P9Pt)
    (qAt : AnalyticAt ℂ q w) (hq : q w ∈ p1p1ChartDomain R)
    (xAt : ∀ i, AnalyticAt ℂ (fun y => x y i) w) :
    AnalyticAt ℂ (fun y => eval (x y) (a s (q y))) w := by
  let I := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have memI (e : Index →₀ ℕ) : e ∈ I ↔ e.degree = m := Set.Finite.mem_toFinset _
  have angleOpen : IsOpen (p1p1ChartDomain R) := by rw [S_c_1_fixed_lift_v4.c1Bidisc]; exact isOpen_ball.prod isOpen_ball
  let g := fun y : P9Pt => ∑ e ∈ I, (a s (q y)).coeff e * ∏ i ∈ e.support, x y i ^ e i
  have gAt : AnalyticAt ℂ g w := by
    apply Finset.analyticAt_fun_sum
    intro e _
    have coeffAt := osgood (ℂ × ℂ) (p1p1ChartDomain R) (fun p => (a s p).coeff e) angleOpen (hol.1 e s)
      (q w) hq
    exact (coeffAt.comp qAt).mul (Finset.analyticAt_fun_prod _ fun i _ => (xAt i).pow (e i))
  apply gAt.congr
  filter_upwards [qAt.continuousAt.tendsto.eventually (angleOpen.mem_nhds hq)] with y hy
  have polys : a s (q y) = ∑ e ∈ I, monomial e ((a s (q y)).coeff e) := by
    apply MvPolynomial.ext
    intro e
    have read : (∑ e' ∈ I, monomial e' ((a s (q y)).coeff e')).coeff e =
        if e ∈ I then (a s (q y)).coeff e else 0 := by simp [coeff_monomial]
    rw [read]
    by_cases he : e ∈ I
    · rw [ite_eq_left he]
    · rw [ite_eq_right he]
      exact (show (a s (q y)).IsHomogeneous m from hol.2 s _ hy).coeff_eq_zero (fun h => he ((memI e).mpr h))
  rw [polys]
  simp only [g, map_sum, eval_monomial, Finsupp.prod]

theorem S_c_1_fixed_lift_v4.c1CutCoordinateAnalytic (P : GenerationPresentation) (i : K5Chart)
    (z : P9Pt → P9Pt) (w : P9Pt) (zAt : ∀ b, AnalyticAt ℂ (fun y => z y b) w) (p : Index) :
    AnalyticAt ℂ (fun y => hitBase (P.physicalChart i) (generationFlatToPhysical (z y)) p) w := by
  let σ := P.physicalChart i
  change AnalyticAt ℂ (fun y => hitBase σ (generationFlatToPhysical (z y)) p) w
  by_cases h0 : p = (p1Hat σ.1,p1Hat σ.2)
  · simpa only [hitBase, ite_eq_left h0] using (analyticAt_const (v := (0 : ℂ)) :
      AnalyticAt ℂ (fun _ : P9Pt => (0 : ℂ)) w)
  by_cases h1 : p = (p1Other σ.1,p1Hat σ.2)
  · simp only [hitBase, ite_eq_right h0, ite_eq_left h1]
    change AnalyticAt ℂ (fun y => - z y 3) w
    exact (zAt 3).neg
  by_cases h2 : p = (p1Hat σ.1,p1Other σ.2)
  · simp only [hitBase, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    exact zAt 1
  · simp only [hitBase, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    change AnalyticAt ℂ (fun y => z y 0 + z y 4 * z y 3) w
    exact (zAt 0).add ((zAt 4).mul (zAt 3))

theorem S_c_1_fixed_lift_v4.c1LiftOverlapOpen (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have part (u : Prop) (v : Fin 5) : IsOpen {p : P9Pt | u → p v ≠ 0} := by
    classical
    by_cases h : u
    · have ne : IsOpen {p : P9Pt | p v ≠ 0} := isOpen_ne_fun (continuous_apply v) continuous_const
      simpa only [h, true_implies] using ne
    · simp [h]
  exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)

theorem S_c_1_fixed_lift_v4.appendixCGuardedReadFixedLiftAnalytic (osgood : T_holo_osgood)
    (contact : T_5_flat_charts_holo_contact) (contactDiff : T_5_flat_charts_contact)
    (cocycle : T_5_flat_charts_cocycle)
    (P : GenerationPresentation) (R : ℝ) (m : ℕ) (a : WChart0) (hol : WScalar0 R m a)
    (i j : K5Chart) : AnalyticOnNhd ℂ (appendixCGuardedReadFixedLift P R a i j)
      (appendixCAngularLiftOverlap R i j) := by
  intro w hw
  let z := k5Transition j i
  let q := fun p : P9Pt => (p 2,p 4)
  let cut := fun p : P9Pt => hitBase (P.physicalChart i) (generationFlatToPhysical (z p))
  have sourceOpen := S_c_1_fixed_lift_v4.c1LiftOverlapOpen j i
  have targetOpen := S_c_1_fixed_lift_v4.c1LiftOverlapOpen i j
  have zDiff (v : Fin 5) : DifferentiableOn ℂ (fun y => z y v) (k5Overlap j i) := by
    intro y hy
    let proj : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj v
    have diff : DifferentiableAt ℂ (proj ∘ z) y :=
      proj.differentiableAt.comp y (contactDiff.1 j i y hy).1
    exact diff.differentiableWithinAt
  have zAt (v : Fin 5) : AnalyticAt ℂ (fun y => z y v) w :=
    osgood P9Pt (k5Overlap j i) (fun y => z y v) sourceOpen (zDiff v) w hw.1
  have allZ : AnalyticAt ℂ z w := AnalyticAt.pi zAt
  have qAt (p : P9Pt) : AnalyticAt ℂ q p :=
    ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).analyticAt p).prod
      ((ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)).analyticAt p)
  have mulAt : AnalyticAt ℂ (k5Multiplier i j) (z w) :=
    osgood P9Pt (k5Overlap i j) (k5Multiplier i j) targetOpen (contact.1.1 i j) (z w)
      (cocycle.2.1 j i w hw.1).1
  have aAt := S_c_1_fixed_lift_v4.c1HomogeneousEvaluationAnalytic osgood hol i.swap (q ∘ z) cut w
    ((qAt (z w)).comp allZ) hw.2.2 (S_c_1_fixed_lift_v4.c1CutCoordinateAnalytic P i z w zAt)
  have bAt := S_c_1_fixed_lift_v4.c1HomogeneousEvaluationAnalytic osgood hol j.swap q cut w (qAt w) hw.2.1
    (S_c_1_fixed_lift_v4.c1CutCoordinateAnalytic P i z w zAt)
  have raw : AnalyticAt ℂ (appendixCReadFixedLift P a i j) w := ((mulAt.comp allZ).mul aAt).sub bAt
  apply raw.congr
  have angleOpen : IsOpen (p1p1ChartDomain R) := by rw [S_c_1_fixed_lift_v4.c1Bidisc]; exact isOpen_ball.prod isOpen_ball
  filter_upwards [sourceOpen.mem_nhds hw.1, (qAt w).continuousAt.tendsto.eventually (angleOpen.mem_nhds hw.2.1),
    ((qAt (z w)).comp allZ).continuousAt.tendsto.eventually (angleOpen.mem_nhds hw.2.2)] with y edge tgt src
  rw [appendixCGuardedReadFixedLift, ite_eq_left (show y ∈ appendixCAngularLiftOverlap R i j from ⟨edge,tgt,src⟩)]

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

theorem S_c_1_fixed_lift_v4.c1ClassRayInputCombine (P : GenerationPresentation) (m : ℕ) (f g : D5C m)
    (α : ℂ) (s : P1P1Chart) (q : ℂ × ℂ) :
    appendixCClassRayInput P m (f + α • g) s q =
      appendixCClassRayInput P m f s q + α • appendixCClassRayInput P m g s q := by
  let k := appendixCUnitChartRay P s q
  let c := generationHilbertFrameSign s.swap / (2 * ((m : ℂ) + 1))
  let L : D5Tensor →ₗ[ℂ] D5Poly := c • ∑ a, ∑ b, (k a * k b) • d5Ev2 a b
  have value (h : d5SymTF m) : L h.1 = appendixCUnitChartInput P m h s q := by
    simp [L, c, k, appendixCUnitChartInput, wTensorValue, d5Ev2, d5Ev1]
  apply Subtype.ext
  let H := appendixCFischerClassSection m
  change appendixCUnitChartInput P m (H (f + α • g)) s q =
    appendixCUnitChartInput P m (H f) s q + α • appendixCUnitChartInput P m (H g) s q
  simp only [← value, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]

theorem S_c_1_fixed_lift_v4.c1ClassMoorePenroseCombine (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (m : ℕ) (f g : D5C m) (α : ℂ) (s : P1P1Chart) (q : ℂ × ℂ) :
    appendixCClassMoorePenrose P lower m (f + α • g) s q =
      appendixCClassMoorePenrose P lower m f s q + α • appendixCClassMoorePenrose P lower m g s q := by
  simp only [appendixCClassMoorePenrose, S_c_1_fixed_lift_v4.c1ClassRayInputCombine, map_add, map_smul, Submodule.coe_add,
    Submodule.coe_smul]

theorem S_c_1_fixed_lift_v4.c1AngleBidisc (R : ℝ) :
    p1p1ChartDomain R = ball (0 : ℂ) R ×ˢ ball 0 R := by
  ext q
  simp [p1p1ChartDomain, p1p1Domain, Metric.mem_ball, dist_zero_right]

theorem S_c_1_fixed_lift_v4.c1ComputedClassPrimitivesCombine (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive) (lower : C1HomogeneousPartial)
    (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ) (f g : D5C m) (α : ℂ) (s : P1P1Chart)
    (q : ℂ × ℂ) (hq : q ∈ p1p1ChartDomain R) :
    appendixCComputedClassPrimitives P lower R m (f + α • g) s q =
      appendixCComputedClassPrimitives P lower R m f s q + α • appendixCComputedClassPrimitives P lower R m g s q := by
  let A : D5C m → (ℂ × ℂ → D5Poly) := fun c => appendixCClassMoorePenrose P lower m c s
  let b : D5C m → (ℂ × ℂ → D5Poly) := fun c => appendixCUnitChartInput P m (appendixCFischerClassSection m c) s
  have aComb : A (f + α • g) = fun p => A f p + α • A g p :=
    funext (S_c_1_fixed_lift_v4.c1ClassMoorePenroseCombine P lower m f g α s)
  have bComb : b (f + α • g) = fun p => b f p + α • b g p := by
    funext p
    exact congrArg Subtype.val (S_c_1_fixed_lift_v4.c1ClassRayInputCombine P m f g α s p)
  let C := appendixCCorrectedPrimitive R R m (appendixCUnitChartPivot P s) (appendixCUnitChartRay P s)
    (fun _ => X (appendixCUnitChartPivot P s))
  change C (A (f + α • g)) (b (f + α • g)) q = C (A f) (b f) q + α • C (A g) (b g) q
  rw [aComb, bComb]
  exact localPrimitive.2.1 R R m (appendixCUnitChartPivot P s) (appendixCUnitChartRay P s)
    (fun _ => X (appendixCUnitChartPivot P s)) (A f) (A g) (b f) (b g) α
    (S_c_1_fixed_lift_v4.appendixCClassMoorePenroseContinuous moorePenrose lower P m f s)
    (S_c_1_fixed_lift_v4.appendixCClassMoorePenroseContinuous moorePenrose lower P m g s) q ((S_c_1_fixed_lift_v4.c1AngleBidisc R) ▸ hq)

theorem S_c_1_fixed_lift_v4.appendixCGuardedC1LiftCombine (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive) (lower : C1HomogeneousPartial)
    (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ) (f g : D5C m) (α : ℂ) :
    let Q := appendixCGuardedC1Presentation P lower R
    Q.liftCorrection m (f + α • g) = Q.liftCorrection m f + α • Q.liftCorrection m g := by
  intro Q
  funext i j w
  let a := appendixCComputedClassPrimitives P lower R m
  change appendixCGuardedReadFixedLift P R (a (f + α • g)) i j w =
    appendixCGuardedReadFixedLift P R (a f) i j w + α • appendixCGuardedReadFixedLift P R (a g) i j w
  by_cases hw : w ∈ appendixCAngularLiftOverlap R i j
  · let z := k5Transition j i w
    let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
    have src := S_c_1_fixed_lift_v4.c1ComputedClassPrimitivesCombine moorePenrose localPrimitive lower P R m f g α i.swap (z 2,z 4) hw.2.2
    have dst := S_c_1_fixed_lift_v4.c1ComputedClassPrimitivesCombine moorePenrose localPrimitive lower P R m f g α j.swap (w 2,w 4) hw.2.1
    simp only [appendixCGuardedReadFixedLift, ite_eq_left hw, appendixCReadFixedLift]
    change k5Multiplier i j z * eval cut (a (f + α • g) i.swap (z 2,z 4)) -
      eval cut (a (f + α • g) j.swap (w 2,w 4)) = _
    simp only [a, src, dst, map_add, MvPolynomial.smul_eval, smul_eq_mul]
    ring
  · simp [appendixCGuardedReadFixedLift, hw]

theorem S_c_1_fixed_lift_v4.appendixCGuardedC1LiftZero (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive) (lower : C1HomogeneousPartial)
    (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ) :
    (appendixCGuardedC1Presentation P lower R).liftCorrection m 0 = 0 := by
  let Q := appendixCGuardedC1Presentation P lower R
  have diag := S_c_1_fixed_lift_v4.appendixCGuardedC1LiftCombine moorePenrose localPrimitive lower P R m 0 0 (1 : ℂ)
  have eq : Q.liftCorrection m 0 = Q.liftCorrection m 0 + Q.liftCorrection m 0 := by
    simpa only [smul_zero, add_zero, one_smul] using diag
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem S_c_1_fixed_lift_v4.c1ComputedPrimitivesSpec (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive)
    (lower : C1HomogeneousPartial) (P : GenerationPresentation)
    (R : ℝ≥0) (hR : 0 < R) (δ : ℝ) (m : ℕ) (c : D5C m) :
    let a := appendixCComputedClassPrimitives P lower R m c
    WScalar0 R (m + 1) a ∧
    ∀ i, ∀ z ∈ k5Tube δ R, let k := generationFlatNull P i z
      wRayD k (a i.swap (z 2,z 4)) = (1/2 : ℂ) • wTensorValue (appendixCFischerClassSection m c).1 k :=
  localPrimitive.1 P R hR δ m (appendixCFischerClassSection m c)
    (appendixCClassMoorePenrose P lower m c)
    (fun s e => (S_c_1_fixed_lift_v4.appendixCClassMoorePenroseContinuous moorePenrose lower P m c s e).continuousOn)
    (fun s q _ => S_c_1_fixed_lift_v4.appendixCClassMoorePenroseRight moorePenrose lower P m c s q)

theorem S_c_1_fixed_lift_v4.appendixCGuardedC1LiftAnalytic (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive)
    (lower : C1HomogeneousPartial) (osgood : T_holo_osgood)
    (contact : T_5_flat_charts_holo_contact) (contactDiff : T_5_flat_charts_contact)
    (cocycle : T_5_flat_charts_cocycle) (P : GenerationPresentation) (R : ℝ≥0) (hR : 0 < R)
    (m : ℕ) (c : D5C m) (i j : K5Chart) :
    AnalyticOnNhd ℂ ((appendixCGuardedC1Presentation P lower R).liftCorrection m c i j)
      (appendixCAngularLiftOverlap R i j) :=
  S_c_1_fixed_lift_v4.appendixCGuardedReadFixedLiftAnalytic osgood contact contactDiff cocycle P R (m + 1)
    (appendixCComputedClassPrimitives P lower R m c) (S_c_1_fixed_lift_v4.c1ComputedPrimitivesSpec moorePenrose localPrimitive lower P R hR 1 m c).1 i j

theorem S_c_1_fixed_lift_v4.appendixCGuardedC1FixedPrimitivesOn (minimum : T_c_1_fischer_minimum)
    (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive)
    (lower : C1HomogeneousPartial) (cocycle : T_5_flat_charts_cocycle)
    (P : GenerationPresentation) (pres : IsGenerationPresentation P) (R : ℝ≥0) (r δ : ℝ)
    (hR : 0 < R) (nested : r ≤ R) (m : ℕ) (h : d5SymTF m) :
    let Q := appendixCGuardedC1Presentation P lower R
    ∃ u : WChart0, WScalar0 r (m + 1) u ∧
      (∀ i, ∀ z ∈ k5Tube δ r, let k := generationFlatNull Q i z
        wRayD k (u i.swap (z 2,z 4)) = (1/2 : ℂ) • wTensorValue h.1 k) ∧
      ∀ i j, ∀ z ∈ k5Tube δ r, z ∈ k5Overlap i j →
        let w := k5Transition i j z
        let cut := hitBase (Q.physicalChart i) (generationFlatToPhysical z)
        w ∈ k5Tube δ r →
        Q.liftCorrection m (Submodule.Quotient.mk h) i j w =
          k5Multiplier i j z * eval cut (u i.swap (z 2,z 4)) - eval cut (u j.swap (w 2,w 4)) := by
  intro Q
  have presQ : IsGenerationPresentation Q := pres
  let c : D5C m := Submodule.Quotient.mk h
  let h₀ := appendixCFischerClassSection m c
  let a := appendixCComputedClassPrimitives P lower R m c
  obtain ⟨hol, ray⟩ := S_c_1_fixed_lift_v4.c1ComputedPrimitivesSpec moorePenrose localPrimitive lower P R hR δ m c
  have angles : p1p1ChartDomain r ⊆ p1p1ChartDomain R := by
    rw [S_c_1_fixed_lift_v4.c1AngleBidisc, S_c_1_fixed_lift_v4.c1AngleBidisc]
    exact fun _ hq => ⟨ball_subset_ball nested hq.1, ball_subset_ball nested hq.2⟩
  have inner : WScalar0 r (m + 1) a := ⟨fun e i => (hol.1 e i).mono angles, fun i q hq => hol.2 i q (angles hq)⟩
  have innerRay (i : K5Chart) (z : P9Pt) (hz : z ∈ k5Tube δ r) :
      let k := generationFlatNull Q i z
      wRayD k (a i.swap (z 2,z 4)) = (1/2 : ℂ) • wTensorValue h₀.1 k := by
    exact ray i z ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1.trans_le nested,hz.2.2.2.2.trans_le nested⟩
  have representative : (Submodule.Quotient.mk h₀ : D5C m) = c := (minimum m c).1
  apply S_c_1_fixed_lift_v4.appendixCTransferFixedPrimitiveClass Q presQ δ r m h₀ h representative.symm a inner innerRay
  intro i j z hz common w cut hw
  change appendixCGuardedReadFixedLift P R
      (appendixCComputedClassPrimitives P lower R m (Submodule.Quotient.mk h₀)) i j w = _
  rw [representative]
  exact S_c_1_fixed_lift_v4.appendixCGuardedReadFixedLiftAtOverlap cocycle P R r δ nested a i j z hz common hw

theorem S_c_1_fixed_lift_v4.appendixCGuardedC1FixedPrimitives (minimum : T_c_1_fischer_minimum)
    (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive)
    (lower : C1HomogeneousPartial) (cocycle : T_5_flat_charts_cocycle)
    (P : GenerationPresentation) (pres : IsGenerationPresentation P) (R : ℝ≥0) (r δ : ℝ)
    (hδ : 0 < δ) (hr : 1 < r) (nested : r < R) :
    HasSec5HolomorphicFixedPrimitives (appendixCGuardedC1Presentation P lower R) :=
  ⟨δ,r,hδ,hr,fun m _ h => S_c_1_fixed_lift_v4.appendixCGuardedC1FixedPrimitivesOn minimum moorePenrose localPrimitive lower cocycle P pres R r δ
    (NNReal.coe_pos.mp (zero_lt_one.trans (hr.trans nested))) nested.le m h⟩

theorem S_c_1_fixed_lift_v4.appendixCGuardedC1CochainOperations (minimum : T_c_1_fischer_minimum)
    (moorePenrose : T_c_1_ray_moore_penrose.{0})
    (localPrimitive : T_c_1_local_primitive)
    (lower : C1HomogeneousPartial) (osgood : T_holo_osgood)
    (contact : T_5_flat_charts_holo_contact) (contactDiff : T_5_flat_charts_contact)
    (cocycle : T_5_flat_charts_cocycle) (P : GenerationPresentation) (pres : IsGenerationPresentation P)
    (R : ℝ≥0) (r δ : ℝ) (hδ : 0 < δ) (hr : 1 < r) (nested : r < R)
    (repairZero : P.repair 0 = 0)
    (repairCombine : ∀ (f g : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (α : ℂ),
      P.repair (f + α • g) = P.repair f + α • P.repair g) :
    IsC1FixedCochainOperations (appendixCGuardedC1Presentation P lower R) := by
  have hR : 0 < R := NNReal.coe_pos.mp (zero_lt_one.trans (hr.trans nested))
  refine ⟨fun m _ => ⟨S_c_1_fixed_lift_v4.appendixCGuardedC1LiftZero moorePenrose localPrimitive lower P R m,
    S_c_1_fixed_lift_v4.appendixCGuardedC1LiftCombine moorePenrose localPrimitive lower P R m⟩, repairZero, repairCombine, ?_⟩
  intro m _ h
  obtain ⟨u, hol, ray, jump⟩ := S_c_1_fixed_lift_v4.appendixCGuardedC1FixedPrimitivesOn minimum moorePenrose localPrimitive lower cocycle
    P pres R r δ hR nested.le m h
  let v : K5Chart → K5Dir → D5Poly := fun i q => u i.swap (q 0,q 1)
  refine ⟨δ,r,v,hδ,hr,?_,?_,?_⟩
  · intro i j
    exact (S_c_1_fixed_lift_v4.appendixCGuardedC1LiftAnalytic moorePenrose localPrimitive lower osgood contact contactDiff
      cocycle P R hR m (Submodule.Quotient.mk h) i j).mono (fun w hw =>
        S_c_1_fixed_lift_v4.appendixCAngularGuardAtTube R r δ nested.le i j w hw.1 hw.2.1 hw.2.2)
  · intro i z hz
    have angles : (z 2,z 4) ∈ p1p1ChartDomain r := by
      exact ⟨⟨hz.2.2.2.1, False.elim⟩, ⟨hz.2.2.2.2, False.elim⟩⟩
    change u i.swap (z 2,z 4) ∈ d5Hom (m + 1) ∧
      wRayD (generationFlatNull (appendixCGuardedC1Presentation P lower R) i z) (u i.swap (z 2,z 4)) =
        (1 / 2 : ℂ) • wTensorValue h.1 (generationFlatNull (appendixCGuardedC1Presentation P lower R) i z)
    exact ⟨hol.2 i.swap (z 2,z 4) angles, ray i z hz⟩
  · intro i j z hz common w cut hw
    simpa [v, k5GraphQ] using jump i j z hz common hw

end

universe u

/-- Coefficientwise continuity at level 0 follows by transporting the parameter
family to its homeomorphic copy at level u. The two fibrewise clauses are
independent of the parameter universe. -/
theorem S_c_1_fixed_lift_v4.moorePenroseTypeZero
    (moorePenrose : T_c_1_ray_moore_penrose.{u}) : T_c_1_ray_moore_penrose.{0} := by
  intro lower
  refine ⟨(moorePenrose lower).1, ?_, (moorePenrose lower).2.2⟩
  intro m X _ k a ka hk b hb e
  have down : Continuous (ULift.down : ULift.{u} X → X) := continuous_uliftDown
  have up : Continuous (ULift.up : X → ULift.{u} X) := continuous_uliftUp
  have lifted := (moorePenrose lower).2.1 m
    (fun q : ULift.{u} X => k q.down) a (fun q => ka q.down)
    (fun i => (hk i).comp down) (fun q => b q.down) (fun j => (hb j).comp down) e
  exact lifted.comp up

theorem S_c_1_fixed_lift_v4 (minimum : T_c_1_fischer_minimum)
    (moorePenroseAtLevel : T_c_1_ray_moore_penrose.{u}) (localPrimitive : T_c_1_local_primitive)
    (cocycle : T_5_flat_charts_cocycle) (osgood : T_holo_osgood)
    (contact : T_5_flat_charts_holo_contact) (contactDiff : T_5_flat_charts_contact) : T_c_1_fixed_lift := by
  have moorePenrose := S_c_1_fixed_lift_v4.moorePenroseTypeZero moorePenroseAtLevel
  intro lower
  exact ⟨S_c_1_fixed_lift_v4.appendixCFischerMoorePenroseFixedPrimitives minimum moorePenrose localPrimitive lower cocycle,
    S_c_1_fixed_lift_v4.appendixCGuardedC1FixedPrimitives minimum moorePenrose localPrimitive lower cocycle,
    S_c_1_fixed_lift_v4.appendixCGuardedC1LiftZero moorePenrose localPrimitive lower,
    S_c_1_fixed_lift_v4.appendixCGuardedC1LiftCombine moorePenrose localPrimitive lower,
    S_c_1_fixed_lift_v4.appendixCGuardedC1LiftAnalytic moorePenrose localPrimitive lower osgood contact contactDiff cocycle,
    S_c_1_fixed_lift_v4.appendixCGuardedC1CochainOperations minimum moorePenrose localPrimitive lower
      osgood contact contactDiff cocycle⟩

end ProjectiveTwistorEinsteinGerms.Cards
