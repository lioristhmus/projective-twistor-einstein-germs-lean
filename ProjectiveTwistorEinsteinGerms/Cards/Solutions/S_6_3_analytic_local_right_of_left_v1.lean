module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- A holomorphic left inverse on a neighborhood forces a right inverse
on an actual open target neighborhood in the same finite dimension. -/
private theorem analyticLocalRightOfLeft {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (F J : E → E) (a : E)
    (af : AnalyticAt ℂ F a) (aj : AnalyticAt ℂ J (F a))
    (left : ∀ᶠ x in 𝓝 a, J (F x) = x) :
    ∀ᶠ y in 𝓝 (F a), F (J y) = y := by
  have d := (aj.differentiableAt.hasFDerivAt.comp a af.differentiableAt.hasFDerivAt)
  have h : HasFDerivAt (id : E → E) ((fderiv ℂ J (F a)).comp (fderiv ℂ F a)) a :=
    d.congr_of_eventuallyEq (left.mono fun x hx => hx.symm)
  have e := h.unique (hasFDerivAt_id a)
  have inj : Function.Injective (fderiv ℂ F a) := by
    intro x y eq
    have l (v : E) : fderiv ℂ J (F a) (fderiv ℂ F a v) = v :=
      congrArg (fun L : E →L[ℂ] E => L v) e
    exact (l x).symm.trans ((congrArg (fderiv ℂ J (F a)) eq).trans (l y))
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℂ F a).toLinearMap) rfl).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ F a) (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have strict : HasStrictFDerivAt F (L : E →L[ℂ] E) a := af.hasStrictFDerivAt
  rw [← strict.map_nhds_eq_of_equiv]
  exact left.mono fun x hx => congrArg F hx

/-- The card `T_6_3_analytic_local_right_of_left`. -/
theorem S_6_3_analytic_local_right_of_left_v1 :
    T_6_3_analytic_local_right_of_left := by
  unfold T_6_3_analytic_local_right_of_left
  intro E x_2 x_3 x_4 x_5 F J a af aj left
  exact @analyticLocalRightOfLeft E x_2 x_3 x_4 x_5 F J a af aj left

end ProjectiveTwistorEinsteinGerms.Cards
