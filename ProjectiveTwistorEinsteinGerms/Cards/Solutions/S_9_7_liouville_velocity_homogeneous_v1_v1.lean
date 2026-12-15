module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_liouville_velocity_homogeneous_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

private abbrev TimePhase := ℂ × F1PhasePt

private def scaleCLM (b : ℂ) : F1PhasePt →L[ℂ] F1PhasePt :=
  (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (b • ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def phaseTimeScale (b : ℂ) : TimePhase →L[ℂ] TimePhase :=
  (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
    ((scaleCLM b).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))

private theorem scaleCLM_inverse (b : ℂ) (hb : b ≠ 0) (x : F1PhasePt) :
    scaleCLM b (scaleCLM b⁻¹ x) = x := by
  apply Prod.ext
  · rfl
  · change b • b⁻¹ • x.2 = x.2
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]

theorem S_9_7_liouville_velocity_homogeneous_v1_v1 :
    T_9_7_liouville_velocity_homogeneous_v1 := by
  intro F scale H hF a b q hb
  let x : TimePhase := (a, q)
  let S := scaleCLM b
  let S' := scaleCLM b⁻¹
  let J := phaseTimeScale b
  let J' := phaseTimeScale b⁻¹
  let e : TimePhase := (1, 0)
  have hSJ (y : TimePhase) : J (J' y) = y := by
    exact Prod.ext rfl (scaleCLM_inverse b hb y.2)
  have hJS (y : TimePhase) : J' (J y) = y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change b⁻¹ • (b • y.2.2) = y.2.2
        rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hE (y : TimePhase) : F (J y) = S (F y) := hF y.1 b y.2 hb
  have hE' (y : TimePhase) : F (J' y) = S' (F y) := hF y.1 b⁻¹ y.2 (inv_ne_zero hb)
  have hForward : (fun y => S (F (J' y))) = F := by
    funext y
    rw [← hE (J' y), hSJ]
  have hBackward : (fun y => S' (F (J y))) = F := by
    funext y
    rw [← hE' (J y), hJS]
  have hDiff : DifferentiableAt ℂ F x ↔ DifferentiableAt ℂ F (J x) := by
    constructor
    · intro h
      have hx : DifferentiableAt ℂ F (J' (J x)) := by
        rw [hJS]
        exact h
      rw [← hForward]
      exact S.differentiableAt.comp (J x) (hx.comp (J x) J'.differentiableAt)
    · intro h
      rw [← hBackward]
      exact S'.differentiableAt.comp x (h.comp x J.differentiableAt)
  have hVelocity : fderiv ℂ F (J x) e = S (fderiv ℂ F x e) := by
    by_cases h : DifferentiableAt ℂ F x
    · have h' := hDiff.mp h
      have hA := h'.hasFDerivAt.comp x (J.hasFDerivAt (x := x))
      have hB := (S.hasFDerivAt (x := F x)).comp x h.hasFDerivAt
      have hC := (hA.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hE y).symm)).unique hB
      have he : J e = e := by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · change b • (0 : F1Coord) = 0
            exact smul_zero b
      have hV := congrArg (fun L : TimePhase →L[ℂ] F1PhasePt => L e) hC
      change fderiv ℂ F (J x) (J e) = S (fderiv ℂ F x e) at hV
      rwa [he] at hV
    · rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt
        (fun h' => h (hDiff.mpr h'))]
      simp
  change (∑ i : Fin 3, (F (J x)).2 i * (fderiv ℂ F (J x) e).1 i) =
    b * (∑ i : Fin 3, (F x).2 i * (fderiv ℂ F x e).1 i)
  rw [hE, hVelocity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (b * (F x).2 i) * (fderiv ℂ F x e).1 i = _
  rw [mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards

end
