module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_rehit_basepoint_from_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_rehit_incidence_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_incidence_jet_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

theorem S_9_7_adjacent_rehit_basepoint_from_incidence_v1_v1
    (hFlatInverse : T_9_7_flat_rehit_incidence_inverse_v1)
    (hUnique : T_9_7_finite_incidence_jet_uniqueness_v1)
    (hCompose : T_6_jet_multivariate_comp_congruent) :
    T_9_7_adjacent_rehit_basepoint_from_incidence_v1 := by
  intro P hP i z N g g' χ χ' X X' q a x₀ obs F G hF hG hFlat hX hX' hX₀ hX₀' hSame hValue
  obtain ⟨D, hD, _⟩ := hFlatInverse P hP i z
  let v₀ := D x₀
  let toPoint := fun p : ℂ × (Fin 4 → ℂ) => (p.1, D.symm p.2)
  let F' := F ∘ toPoint
  let G' := G ∘ toPoint
  let Y := D ∘ X
  let Y' := D ∘ X'
  have hToPoint : AnalyticAt ℂ toPoint (0, v₀) :=
    analyticAt_fst.prod ((D.symm.toContinuousLinearMap.analyticAt v₀).comp (f := fun p : ℂ × (Fin 4 → ℂ) => p.2) analyticAt_snd)
  have hTo₀ : toPoint (0, v₀) = (0, x₀) := Prod.ext rfl (D.symm_apply_apply x₀)
  have hF' : AnalyticAt ℂ F' (0, v₀) := hF.comp_of_eq hToPoint hTo₀
  have hG' : AnalyticAt ℂ G' (0, v₀) := hG.comp_of_eq hToPoint hTo₀
  have hBack : Tendsto D.symm (𝓝 v₀) (𝓝 x₀) := by
    simpa only [v₀, D.symm_apply_apply] using
      (D.symm.continuous.continuousAt (x := v₀)).tendsto
  have hReduced : (fun v => F' (0, v)) =ᶠ[𝓝 v₀] id := by
    filter_upwards [hBack.eventually hFlat] with v hv
    have he : F (0, D.symm v) = D (D.symm v) := by
      change ![(k5Jet1 (g 0 (D.symm v)) q) 0, (k5Jet1 (g 0 (D.symm v)) q) 1,
        (k5Jet1 (g 0 (D.symm v)) q) 3, χ 0 (D.symm v) a] = _
      rw [hv.1, hv.2, hD]
    exact he.trans (D.apply_symm_apply v)
  have hDeriv : HasFDerivAt (fun v => F' (0, v))
      ((ContinuousLinearEquiv.refl ℂ (Fin 4 → ℂ)) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) v₀ :=
    (hasFDerivAt_id v₀).congr_of_eventuallyEq hReduced
  have hY : AnalyticAt ℂ Y 0 := (D.toContinuousLinearMap.analyticAt _).comp hX
  have hY' : AnalyticAt ℂ Y' 0 := (D.toContinuousLinearMap.analyticAt _).comp hX'
  have hY₀ : Y 0 = v₀ := congrArg D hX₀
  have hY₀' : Y' 0 = v₀ := congrArg D hX₀'
  have hObs : jetTruncVec N (fun ε => F' (ε, Y ε)) =
      jetTruncVec N (fun ε => G' (ε, Y' ε)) := by
    simpa only [F', G', toPoint, Y, Y', Function.comp_apply, D.symm_apply_apply] using hValue
  have hYeq := hUnique (Fin 4) N F' G' Y Y' v₀ (ContinuousLinearEquiv.refl ℂ _)
    hF' hG' hDeriv hY hY' hY₀ hY₀' (hBack.eventually hSame) hObs
  funext j
  let U := fun x : ℂ × (Fin 4 → ℂ) => D.symm x.2 j
  let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hu : AnalyticAt ℂ U (0, Y 0) :=
    (pr.analyticAt _).comp ((D.symm.toContinuousLinearMap.analyticAt _).comp (f := fun p : ℂ × (Fin 4 → ℂ) => p.2) analyticAt_snd)
  have h := hCompose (Fin 4) N U U Y Y' hY hY' hu hu (Filter.Eventually.of_forall fun _ => rfl) hYeq
  change jetTrunc N (fun ε => X ε j) = jetTrunc N (fun ε => X' ε j)
  simpa only [U, Y, Y', Function.comp_apply, D.symm_apply_apply] using h

end ProjectiveTwistorEinsteinGerms.Cards

end
