module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section CompactParameterInverse

open FixedTangent PlaneWaves CoordinateFields Set

/-- Invert the same map jointly near a compact embedded center. It is
enough for the derivative in the variables being inverted to be a unit. -/
theorem S_6_2_compact_parameter_inverse_v1.compactParameterInverse
    (compactSkyAnalyticInverse : T_6_3_compact_sky_analytic_inverse) {E X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [CompleteSpace X]
    (A : E × X → X) (C : Set (E × X)) (compact : IsCompact C)
    (embedded : InjOn (fun z => (z.1,A z)) C)
    (analytic : ∀ z ∈ C, AnalyticAt ℂ A z)
    (regular : ∀ z ∈ C, ∃ L : X ≃L[ℂ] X,
      HasFDerivAt (fun x => A (z.1,x)) (L : X →L[ℂ] X) z.2) :
    let H := fun z : E × X => (z.1,A z)
    ∃ (U V : Set (E × X)) (J : E × X → X),
      IsOpen U ∧ C ⊆ U ∧ IsOpen V ∧ H '' C ⊆ V ∧
      MapsTo (fun z => (z.1,J z)) V U ∧
      (∀ z ∈ U, J (H z) = z.2) ∧
      (∀ z ∈ V, A (z.1,J z) = z.2) ∧ AnalyticOnNhd ℂ J V := by
  let H := fun z : E × X => (z.1,A z)
  have hT (z : E × X) (hz : z ∈ C) : ∃ L : (E × X) ≃L[ℂ] (E × X),
      HasFDerivAt H (L : (E × X) →L[ℂ] (E × X)) z := by
    obtain ⟨L,hL⟩ := regular z hz
    let D := fderiv ℂ A z
    let d := (ContinuousLinearMap.fst ℂ E X).prod D
    have dA : HasFDerivAt A D z := (analytic z hz).differentiableAt.hasFDerivAt
    have vert := dA.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) z.1 z.2)
    have onX (v : X) : D (0,v) = L v :=
      congrArg (fun B : X →L[ℂ] X => B v) (vert.unique hL)
    have inj : Function.Injective d := by
      intro u v eq
      have h0 : d (u-v) = 0 := by rw [map_sub,eq,sub_self]
      have first : (d (u-v)).1 = ((0 : E × X)).1 := congrArg (fun q : E × X => q.1) h0
      have second : (d (u-v)).2 = ((0 : E × X)).2 := congrArg (fun q : E × X => q.2) h0
      change (u-v).1 = 0 at first
      change D (u-v) = 0 at second
      have pv : (0,(u-v).2) = u-v := Prod.ext first.symm rfl
      rw [← pv,onX,← map_zero L] at second
      have sx := L.injective second
      exact sub_eq_zero.mp (Prod.ext first sx)
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := d.toLinearMap) rfl).mp inj
    let iso := ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr surj)
    refine ⟨iso,?_⟩
    rw [show (iso : (E × X) →L[ℂ] (E × X)) = d from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hasFDerivAt_fst.prodMk dA
  obtain ⟨U,V,B,ou,cu,ov,cv,_,maps,left,right,ana⟩ :=
    compactSkyAnalyticInverse H C compact embedded
      (fun z hz => analyticAt_fst.prod (analytic z hz)) hT
  refine ⟨U,V,fun z => (B z).2,ou,cu,ov,cv,?_,?_,?_,?_⟩
  · intro z hz
    have e : H (B z) = z := right hz
    have ep : (H (B z)).1 = z.1 := congrArg (fun q : E × X => q.1) e
    have pair : (z.1,(B z).2) = (B z) := Prod.ext ep.symm rfl
    change (z.1,(B z).2) ∈ U
    rw [pair]
    exact maps hz
  · intro z hz
    exact congrArg (fun q : E × X => q.2) (left hz)
  · intro z hz
    have e : H (B z) = z := right hz
    have ep : (H (B z)).1 = z.1 := congrArg (fun q : E × X => q.1) e
    have ex : (H (B z)).2 = z.2 := congrArg (fun q : E × X => q.2) e
    have pair : (z.1,(B z).2) = (B z) := Prod.ext ep.symm rfl
    rw [pair]
    exact ex
  · exact fun z hz => analyticAt_snd.comp (ana z hz)

end CompactParameterInverse

/-- Invert the same map jointly near a compact embedded center (`compactParameterInverse`). -/
theorem S_6_2_compact_parameter_inverse_v1
    (compactSkyAnalyticInverse : T_6_3_compact_sky_analytic_inverse) :
    T_6_2_compact_parameter_inverse :=
  S_6_2_compact_parameter_inverse_v1.compactParameterInverse compactSkyAnalyticInverse

end ProjectiveTwistorEinsteinGerms.Cards
