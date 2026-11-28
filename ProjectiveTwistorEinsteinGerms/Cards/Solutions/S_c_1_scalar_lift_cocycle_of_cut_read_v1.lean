module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_scalar_lift_cocycle_of_cut_read
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_ray_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_weighted_eval_on_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Metric

theorem S_c_1_scalar_lift_cocycle_of_cut_read_v1.appendixCCechMultiplierNonzero (i j : K5Chart) (z : P9Pt)
    (valid : z ∈ k5Overlap i j) : k5Multiplier i j z ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := valid
  unfold k5Multiplier
  apply mul_ne_zero
  · split
    · exact one_ne_zero
    · rename_i h
      exact inv_ne_zero (h₁ h)
  · split
    · exact one_ne_zero
    · rename_i h
      exact inv_ne_zero (h₂ h)

set_option maxHeartbeats 700000 in
/-- The two fixed slices meet the same affine ray. Use the target frame, so
the displacement parameter is determined by its unit pivot and frame sign. -/
theorem S_c_1_scalar_lift_cocycle_of_cut_read_v1.appendixCCechCutTransition (P : GenerationPresentation)
    (pres : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) (valid : z ∈ k5Overlap i j) :
    let w := k5Transition i j z
    let x := appendixCCechCut P i z
    let t := -x (p1Other j.2, p1Other j.1) * generationHilbertFrameSign j
    appendixCCechCut P j w = wHitPoint x (generationFlatNull P j w) t := by
  intro w x t
  have fi := pres.2.2.2.1 i
  have fj := pres.2.2.2.1 j
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  funext ⟨a, b⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> fin_cases a <;> fin_cases b <;>
    simp_all [w, x, t, appendixCCechCut, generationFlatToPhysical, generationFlatNull,
      generationHilbertFrameSign, hitBase, wHitPoint, nullDir, p1Spinor, p1Hat, p1Other,
      k5Transition, k5FlipPi, k5FlipKappa, k5Overlap, Pi.smul_apply, smul_eq_mul]
  all_goals field_simp [*]
  all_goals ring

/-- Transport only the second edge to the first source cut. Its weighted
difference is constant along the same affine ray, and the middle primitive
then cancels by the contact multiplier cocycle. -/
theorem S_c_1_scalar_lift_cocycle_of_cut_read_v1 (cocycle : T_5_flat_charts_cocycle)
    (rayTransition : T_c_1_cech_ray_transition) (weightedEval : T_c_1_cech_weighted_eval_on_ray) :
    T_c_1_scalar_lift_cocycle_of_cut_read := by
  intro P pres δ r a H readRay L readCut
  have diagonal (i : K5Chart) (z : P9Pt) (hz : z ∈ k5Tube δ r) : L i i z = 0 := by
    have self := cocycle.1 i z
    have value := readCut i i z hz self.1 (by rwa [self.2.1])
    simpa only [self.2.1, self.2.2, one_mul, sub_self] using value
  have triple (i j k : K5Chart) (z : P9Pt) (hz : z ∈ k5Tube δ r) (edge : z ∈ k5Overlap i j) :
      let w := k5Transition i j z
      w ∈ k5Tube δ r → w ∈ k5Overlap j k →
      let v := k5Transition j k w
      v ∈ k5Tube δ r → L i k v = k5Multiplier j k w * L i j w + L j k v := by
    intro w hw next v hv
    have comp := cocycle.2.2.1 i j k z edge next
    have turn : v = k5Transition i k z := comp.2.1
    have weight : k5Multiplier j k w * k5Multiplier i j z = k5Multiplier i k z := comp.2.2
    let x := appendixCCechCut P i z
    let t := -x (p1Other j.2, p1Other j.1) * generationHilbertFrameSign j
    have cut : appendixCCechCut P j w = wHitPoint x (generationFlatNull P j w) t :=
      S_c_1_scalar_lift_cocycle_of_cut_read_v1.appendixCCechCutTransition P pres i j z edge
    have frame : generationFlatNull P k v = k5Multiplier j k w • generationFlatNull P j w :=
      rayTransition P pres j k w next
    let f := a j.swap (w 2, w 4)
    let g := a k.swap (v 2, v 4)
    have hf : wRayD (generationFlatNull P j w) f =
        (1 / 2 : ℂ) • wTensorValue H (generationFlatNull P j w) := readRay j w hw
    have hg : wRayD (k5Multiplier j k w • generationFlatNull P j w) g =
        (1 / 2 : ℂ) • wTensorValue H (k5Multiplier j k w • generationFlatNull P j w) := by
      have read : wRayD (generationFlatNull P k v) g =
          (1 / 2 : ℂ) • wTensorValue H (generationFlatNull P k v) := readRay k v hv
      rwa [frame] at read
    have secondCut : k5Multiplier j k w * eval (appendixCCechCut P j w) f -
        eval (appendixCCechCut P j w) g = k5Multiplier j k w * eval x f - eval x g := by
      rw [cut]
      exact weightedEval (k5Multiplier j k w)
        (S_c_1_scalar_lift_cocycle_of_cut_read_v1.appendixCCechMultiplierNonzero j k w next)
        (generationFlatNull P j w) H f g hf hg x t
    have direct : L i k v =
        k5Multiplier i k z * eval x (a i.swap (z 2, z 4)) - eval x g := by
      simpa only [← turn] using readCut i k z hz comp.1 (turn ▸ hv)
    rw [direct, readCut i j z hz edge hw, readCut j k w hw next hv]
    change k5Multiplier i k z * eval x (a i.swap (z 2, z 4)) - eval x g =
      k5Multiplier j k w * (k5Multiplier i j z * eval x (a i.swap (z 2, z 4)) - eval x f) +
        (k5Multiplier j k w * eval (appendixCCechCut P j w) f - eval (appendixCCechCut P j w) g)
    rw [secondCut, ← weight]
    ring
  refine ⟨diagonal, ?_, triple⟩
  intro i j z hz edge w hw
  have back := cocycle.2.1 i j z edge
  have sum : 0 = k5Multiplier j i w * L i j w + L j i z := by
    simpa only [back.2, diagonal i z hz] using
      triple i j i z hz edge hw back.1 (by rwa [back.2])
  calc
    L j i z = (k5Multiplier j i w * L i j w + L j i z) - k5Multiplier j i w * L i j w := by ring
    _ = -(k5Multiplier j i w * L i j w) := by rw [← sum, zero_sub]

end ProjectiveTwistorEinsteinGerms.Cards
