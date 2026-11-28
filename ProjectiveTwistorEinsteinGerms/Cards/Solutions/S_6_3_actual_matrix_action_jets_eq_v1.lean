module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_action_jets_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

/-- Truncation respects the action of the ordinary moving matrix on the
ordinary moving vector. -/
private theorem actualMatrixActionJets_eq (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (hRing : T_6_jet_trunc_ring_hom) (N : ℕ)
    (E F : ℂ → Matrix Index Index ℂ) (v w : ℂ → Point)
    (hE : ∀ i j, AnalyticAt ℂ (fun ε => E ε i j) 0)
    (hF : ∀ i j, AnalyticAt ℂ (fun ε => F ε i j) 0)
    (hv : AnalyticAt ℂ v 0) (hw : AnalyticAt ℂ w 0)
    (matrix : ∀ i j, jetTrunc N (fun ε => E ε i j) = jetTrunc N (fun ε => F ε i j))
    (vector : jetTruncVec N v = jetTruncVec N w) :
    jetTruncVec N (fun ε => (E ε).mulVec (v ε)) =
      jetTruncVec N (fun ε => (F ε).mulVec (w ε)) := by
  funext i
  have av := analyticAt_pi_iff.mp hv
  have aw := analyticAt_pi_iff.mp hw
  change jetTrunc N (fun ε => ∑ j, E ε i j * v ε j) =
    jetTrunc N (fun ε => ∑ j, F ε i j * w ε j)
  rw [jetTrunc_finset_sum hRing N Finset.univ _ (fun j _ => (hE i j).fun_mul (av j)),
    jetTrunc_finset_sum hRing N Finset.univ _ (fun j _ => (hF i j).fun_mul (aw j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hRing N _ _ (hE i j) (av j)).2.1, (hRing N _ _ (hF i j) (aw j)).2.1, matrix i j,
    show jetTrunc N (fun ε => v ε j) = jetTrunc N (fun ε => w ε j) from congrFun vector j]

/-- The card `T_6_3_actual_matrix_action_jets_eq`. -/
theorem S_6_3_actual_matrix_action_jets_eq_v1
    (h1 : T_6_3_jet_trunc_finset_sum)
    (h2 : T_6_jet_trunc_ring_hom) :
    T_6_3_actual_matrix_action_jets_eq := by
  unfold T_6_3_actual_matrix_action_jets_eq
  intro N E F v w hE hF hv hw matrix vector
  exact @actualMatrixActionJets_eq (fun _ => h1) h2 N E F v w hE hF hv hw matrix vector

end ProjectiveTwistorEinsteinGerms.Cards
