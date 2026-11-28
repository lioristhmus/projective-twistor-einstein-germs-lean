module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_equal_phase_coeff_of_scalar_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open GenericAnalyticGeodesic (State inverseField vectorField)

open scoped Topology

private def positionComponent (i : Index) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ Point Point)

private def velocityComponent (i : Index) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ Point Point)

private theorem ampCoeff_subtract (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) n = ampTaylorCoeff f n - ampTaylorCoeff g n := by
  simp only [ampTaylorCoeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, smul_sub]

/-- Scalar coordinate amplitude jets determine every retained coefficient of
the difference of two analytic phases. -/
private theorem equalPhaseCoeff_of_scalarJets
    (clm : T_6_jet_coeff_clm_comp) (reads : T_6_jet_coeff_trunc_formula)
    (N n : ℕ) (hn : n ≤ N) (f g : ℂ → State)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (pos : ∀ i, jetTrunc N (fun ε => (f ε).1 i) = jetTrunc N (fun ε => (g ε).1 i))
    (vel : ∀ i, jetTrunc N (fun ε => (f ε).2 i) = jetTrunc N (fun ε => (g ε).2 i)) :
    ampTaylorCoeff (fun ε => f ε - g ε) n = 0 := by
  have vanish (P : State →L[ℂ] ℂ)
      (hP : jetTrunc N (fun ε => P (f ε)) = jetTrunc N (fun ε => P (g ε))) :
      P (ampTaylorCoeff (fun ε => f ε - g ε) n) = 0 := by
    have ha : AnalyticAt ℂ (fun ε => f ε - g ε) 0 := hf.sub hg
    have fp : AnalyticAt ℂ (fun ε => P (f ε)) 0 := (P.analyticAt (f 0)).comp (f := f) hf
    have gp : AnalyticAt ℂ (fun ε => P (g ε)) 0 := (P.analyticAt (g 0)).comp (f := g) hg
    have e := congrArg (fun z => jetCoeff N z n) hP
    rw [reads, reads, ite_eq_left hn, ite_eq_left hn] at e
    rw [← clm State ℂ P _ ha]
    simp only [map_sub]
    rw [ampCoeff_subtract _ _ fp gp, e, sub_self]
  apply Prod.ext
  · funext i
    exact vanish (positionComponent i) (pos i)
  · funext i
    exact vanish (velocityComponent i) (vel i)

/-- The card `T_6_3_equal_phase_coeff_of_scalar_jets`. -/
theorem S_6_3_equal_phase_coeff_of_scalar_jets_v1
    (h1 : T_6_jet_coeff_clm_comp)
    (h2 : T_6_jet_coeff_trunc_formula) :
    T_6_3_equal_phase_coeff_of_scalar_jets := by
  unfold T_6_3_equal_phase_coeff_of_scalar_jets
  intro N n hn f g hf hg pos vel
  exact @equalPhaseCoeff_of_scalarJets h1 h2 N n hn f g hf hg pos vel

end ProjectiveTwistorEinsteinGerms.Cards
