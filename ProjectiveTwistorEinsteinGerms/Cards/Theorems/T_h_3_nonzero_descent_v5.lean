module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

/-- H.3, L4692–4695. On a cover of the punctured cone by connected
relatively open sets, suppose the nonzero comparison ratios form a
cocycle, locally constant in the cone and analytic in the parameter.
The solution normalized on a chosen chart is analytic and generates
all scalar solutions over each parameter, with no square constraint. -/
def T_h_3_nonzero_descent_v5 : Prop :=
  ∀ {E α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (Z : α → Set F1QuadricPt) (o : α)
    (c : E → α → α → F1QuadricPt → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let solves := fun s (b : α → ℂ) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, b i * c s i j z = b j
    IsOpen S →
    (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ s ∈ S, ∀ i j, (∀ z ∈ U i ∩ U j, c s i j z ≠ 0) ∧
      (∀ z ∈ U i ∩ U j, ∀ᶠ y in 𝓝[U i ∩ U j] z, c s i j y = c s i j z) ∧
      ∀ k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) →
    ∃ b : E → α → ℂ,
      (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S) ∧
      ∀ s ∈ S, b s o = 1 ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
        ∀ f, solves s f → ∀ i, f i = f o * b s i

end ProjectiveTwistorEinsteinGerms.Cards
end
