module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_spatial_jet_germ_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_9_7_spatial_jet_germ_congruence_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_spatial_jet_germ_congruence_v1 := by
  intro E _ _ N F G x hF hG hJets v
  let L := fun t : ℂ => x + t • v
  let J := fun p : ℂ × ℂ => (p.1, L p.2)
  let S := fun ε : ℂ => (ε, x)
  have hL : ∀ t, HasDerivAt L v t := fun t => by
    simpa [L] using ((hasDerivAt_id t).smul_const v).const_add x
  have hLA : AnalyticAt ℂ L 0 :=
    analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt 0)
  have hL0 : L 0 = x := by simp [L]
  have hJA : AnalyticAt ℂ J (0, 0) :=
    analyticAt_fst.prod (hLA.comp_of_eq analyticAt_snd rfl)
  have hJ0 : J (0, 0) = (0, x) := Prod.ext rfl hL0
  have hSA : AnalyticAt ℂ S 0 := analyticAt_id.prod analyticAt_const
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ),
      jetTrunc N (fun ε => (F ∘ J) (ε, t)) = jetTrunc N (fun ε => (G ∘ J) (ε, t)) :=
    hLA.continuousAt.eventually (hL0.symm ▸ hJets)
  have hLine := hCal.2.1.2.2.2.1 N (hF.comp_of_eq hJA hJ0) (hG.comp_of_eq hJA hJ0) hNear
  have hEval (A : ℂ × E → ℂ) (hA : AnalyticAt ℂ A (0, x)) :
      (fun ε => fderiv ℂ A (ε, x) (0, v)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => deriv (fun t => (A ∘ J) (ε, t)) 0) := by
    filter_upwards [hSA.continuousAt.eventually hA.eventually_analyticAt] with ε hε
    have hI : HasDerivAt (fun t : ℂ => (ε, L t)) (0, v) 0 := by
      simpa using ((hasFDerivAt_const ε (0 : ℂ)).prodMk (hL 0).hasFDerivAt).hasDerivAt
    have hE : HasFDerivAt A (fderiv ℂ A (ε, x)) (ε, L 0) := by
      rw [hL0]
      exact hε.differentiableAt.hasFDerivAt
    exact (hE.comp_hasDerivAt (0 : ℂ) hI).deriv.symm
  exact (hCal.1.2.1 N (hEval F hF)).trans (hLine.trans (hCal.1.2.1 N (hEval G hG)).symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
