module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Finite spatial jet derivative, Hamiltonian log-slice calculus, and
additivity/multiplicativity of the truncated negative directional exponential
on analytic `A_N`-valued germs (Section 5, `FiniteSpatialJetDerivative` ..
`FiniteGermExpReadback`). -/
def T_5_moser_directional_exp_v1 : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (f : E → JetAlgebra N) (x v : E) (r : ℕ), r ≤ N →
    jetCoeff N (finiteSpatialJetDerivative N f x v) r =
      fderiv ℂ (fun y => jetCoeff N (f y) r) x v) ∧
  (∀ (N r : ℕ), r ≤ N → ∀ (c : ℕ → ℕ → ℂ),
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r =
      hamiltonianLogSlice N r c) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N r : ℕ) (f : ℕ → ℕ → E → ℂ) (x v : E),
    (∀ i < N, ∀ j ≤ N, AnalyticAt ℂ (f i j) x) →
    let F := fun z => hamiltonianLogSlice N r (fun i j => f i j z)
    AnalyticAt ℂ F x ∧ fderiv ℂ F x v =
      hamiltonianLogSlice N r (fun i j => fderiv ℂ (f i j) x v)) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) (f : E → JetAlgebra N) (x : E),
    finiteDirectionalLog N V f x = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ _ (fderiv ℂ (fun y => jetCoeff N (f y) j) x (V i x)) * parameter N ^ (i + 1 + j)) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) (x : E),
    (∀ i < N, AnalyticAt ℂ (V i) x) →
    ∀ (f g : E → JetAlgebra N),
    (∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) i) x) →
    (∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (g y) i) x) →
    finiteDirectionalExp N V (f + g) x = finiteDirectionalExp N V f x + finiteDirectionalExp N V g x) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) (x : E),
    (∀ i < N, AnalyticAt ℂ (V i) x) →
    ∀ (f g : E → JetAlgebra N),
    (∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) i) x) →
    (∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (g y) i) x) →
    finiteDirectionalExp N V (f * g) x = finiteDirectionalExp N V f x * finiteDirectionalExp N V g x)

end ProjectiveTwistorEinsteinGerms.Cards
