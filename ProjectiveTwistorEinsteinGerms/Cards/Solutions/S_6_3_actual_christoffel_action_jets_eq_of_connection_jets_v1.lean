module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_christoffel_action_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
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

/-- The contractions use the two fixed actual vectors at the same spatial
point. The particular case (v = w) is the acceleration in the hit data. -/
private theorem actualChristoffelActionJets_eq_of_connectionJets (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum)
    (hRing : T_6_jet_trunc_ring_hom)
    (N : ℕ) (g h : ℂ → MetricField) (x v w : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0, x))
    (hh : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => h u.1 u.2 i j) (0, x))
    (hgd : (g 0 x).det ≠ 0) (hhd : (h 0 x).det ≠ 0)
    (same : ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) x a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) x a b m))
    (m : Index) :
    jetTrunc N (fun ε => christoffelAction (g ε) x v w m) =
      jetTrunc N (fun ε => christoffelAction (h ε) x v w m) := by
  let Γ (f : ℂ → MetricField) (a b : Index) (ε : ℂ) :=
    connection (f ε) (inverseField f ε) x a b m
  have gA (a b : Index) : AnalyticAt ℂ (Γ g a b) 0 := analyticAt_amplitude_slice
    (GenericAnalyticGeodesic.analyticAt_connection_joint g hg hgd a b m)
  have hA (a b : Index) : AnalyticAt ℂ (Γ h a b) 0 := analyticAt_amplitude_slice
    (GenericAnalyticGeodesic.analyticAt_connection_joint h hh hhd a b m)
  have row (f : ℂ → MetricField) (hf : ∀ a b : Index, AnalyticAt ℂ (Γ f a b) 0)
      (a b : Index) : AnalyticAt ℂ (fun ε => Γ f a b ε * v a * w b) 0 :=
    ((hf a b).fun_mul analyticAt_const).fun_mul analyticAt_const
  have tj (f : ℂ → MetricField) (hf : ∀ a b : Index, AnalyticAt ℂ (Γ f a b) 0)
      (a b : Index) :
      jetTrunc N (fun ε => Γ f a b ε * v a * w b) =
        jetTrunc N (Γ f a b) * algebraMap ℂ (JetAlgebra N) (v a) *
          algebraMap ℂ (JetAlgebra N) (w b) := by
    have k := (hRing N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2
    rw [(hRing N (fun ε => Γ f a b ε * v a) (fun _ => w b)
      ((hf a b).fun_mul analyticAt_const) analyticAt_const).2.1,
      (hRing N (Γ f a b) (fun _ => v a) (hf a b) analyticAt_const).2.1,
      k (v a), k (w b)]
  change jetTrunc N (fun ε => ∑ a, ∑ b, Γ g a b ε * v a * w b) =
    jetTrunc N (fun ε => ∑ a, ∑ b, Γ h a b ε * v a * w b)
  rw [jetTrunc_finset_sum hRing N Finset.univ _ (fun a _ =>
      Finset.univ.analyticAt_fun_sum fun b _ => row g gA a b),
    jetTrunc_finset_sum hRing N Finset.univ _ (fun a _ =>
      Finset.univ.analyticAt_fun_sum fun b _ => row h hA a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [jetTrunc_finset_sum hRing N Finset.univ _ (fun b _ => row g gA a b),
    jetTrunc_finset_sum hRing N Finset.univ _ (fun b _ => row h hA a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [tj g gA a b, tj h hA a b, show jetTrunc N (Γ g a b) = jetTrunc N (Γ h a b) from same a b m]

/-- The card `T_6_3_actual_christoffel_action_jets_eq_of_connection_jets`. -/
theorem S_6_3_actual_christoffel_action_jets_eq_of_connection_jets_v1
    (h1 : T_6_3_analytic_at_amplitude_slice)
    (h2 : T_6_3_jet_trunc_finset_sum)
    (h3 : T_6_jet_trunc_ring_hom) :
    T_6_3_actual_christoffel_action_jets_eq_of_connection_jets := by
  unfold T_6_3_actual_christoffel_action_jets_eq_of_connection_jets
  intro N g h x v w hg hh hgd hhd same m
  exact @actualChristoffelActionJets_eq_of_connectionJets h1 (fun _ => h2) h3 N g h x v w hg hh hgd hhd same m

end ProjectiveTwistorEinsteinGerms.Cards
