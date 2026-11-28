module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_phase_readout_jets_eq_of_coeff_difference
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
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

private theorem ampCoeff_subtract (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) n = ampTaylorCoeff f n - ampTaylorCoeff g n := by
  simp only [ampTaylorCoeff, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, smul_sub]

/-- Equality of the retained coefficients of two phases gives equality of
the amplitude jets after an actual linear readout. -/
private theorem phaseReadoutJets_eq_of_coeffDifference
    (clm : T_6_jet_coeff_clm_comp) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ) (f g : ℂ → State)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (zero : ∀ n ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) n = 0)
    (P : State →L[ℂ] ℂ) :
    jetTrunc N (fun ε => P (f ε)) = jetTrunc N (fun ε => P (g ε)) := by
  apply (basic N).2.2.2.2.2
  intro n hn
  have fP : AnalyticAt ℂ (fun ε => P (f ε)) 0 := (P.analyticAt (f 0)).comp (f := f) hf
  have gP : AnalyticAt ℂ (fun ε => P (g ε)) 0 := (P.analyticAt (g 0)).comp (f := g) hg
  rw [reads, reads, ite_eq_left hn, ite_eq_left hn, ← sub_eq_zero,
    ← ampCoeff_subtract _ _ fP gP]
  simp only [← map_sub]
  have diff : AnalyticAt ℂ (fun ε => f ε - g ε) 0 := hf.sub hg
  rw [clm State ℂ P _ diff, zero n hn, map_zero]

/-- The card `T_6_3_phase_readout_jets_eq_of_coeff_difference`. -/
theorem S_6_3_phase_readout_jets_eq_of_coeff_difference_v1
    (h1 : T_6_jet_coeff_clm_comp)
    (h2 : T_6_jet_coeff_trunc_formula)
    (h3 : T_5_jet_coeff_basic) :
    T_6_3_phase_readout_jets_eq_of_coeff_difference := by
  unfold T_6_3_phase_readout_jets_eq_of_coeff_difference
  intro N f g hf hg zero P
  exact @phaseReadoutJets_eq_of_coeffDifference h1 h2 h3 N f g hf hg zero P

end ProjectiveTwistorEinsteinGerms.Cards
