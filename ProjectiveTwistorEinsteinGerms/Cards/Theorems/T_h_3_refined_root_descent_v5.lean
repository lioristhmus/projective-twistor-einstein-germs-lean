module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

/-- H.3, L4695. The ratio of two square-normalized root cocycles on
any connected open refinement of the punctured cone is pulled back
from the parameter base. After fixing one frame the comparison is
unique and varies locally constantly. No slit trivializations are inputs.
Any other scalar solution differs by one scalar, of square one if
both solutions respect the square. -/
def T_h_3_refined_root_descent_v5 : Prop :=
  ∀ {E α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (Z : α → Set F1QuadricPt) (o : α)
    (c : E → α → α → F1QuadricPt → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let solves := fun s (b : α → ℂ) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, b i * c s i j z = b j
    IsOpen S →
    (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ s ∈ S, ∀ i j, ContinuousOn (c s i j) (U i ∩ U j) ∧
      (∀ z ∈ U i ∩ U j, c s i j z ^ 2 = 1) ∧
      ∀ k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) →
    (∀ i j, ∀ z ∈ U i ∩ U j, ContinuousOn (fun s => c s i j z) S) →
    ∃ b : E → α → ℂ,
      (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧
        ∀ s ∈ S, ∀ᶠ t in 𝓝 s, b t i = b s i) ∧
      ∀ s ∈ S, b s o = 1 ∧ (∀ i, b s i ^ 2 = 1) ∧ solves s (b s) ∧
        ∀ f, solves s f → (∀ i, f i = f o * b s i) ∧
          ((∀ i, f i ^ 2 = 1) ↔ f o ^ 2 = 1)

end ProjectiveTwistorEinsteinGerms.Cards
end
