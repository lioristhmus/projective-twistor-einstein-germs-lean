module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

/-- A forward conic chart gives an open partial homeomorphism on its
entire source, with the prescribed inverse on the image. Around a
marked incidence there is a single open conic subwindow carried into
the varying admissible sets for all nearby parameters. -/
def T_h_3_native_open_embedding_v5 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (W : Set E) (X Y : Set F1PhasePt) (f r : E → F1PhasePt → F1PhasePt)
    (k j : E → F1ZSym → F1ZSym),
    H3ConicPairV5 W X Y f r k j →
    (∀ p ∈ W, MapsTo (f p) X Y) →
    ∀ p₀ ∈ W, ∀ q₀ ∈ X, ∀ A : E → Set F1PhasePt,
    (∀ p ∈ W, f1IsConic (A p)) →
    (∀ᶠ t : E × F1PhasePt in 𝓝 (p₀, f p₀ q₀), t.2 ∈ A t.1) →
    ∃ (N : Set E) (U : Set F1PhasePt),
      IsOpen N ∧ p₀ ∈ N ∧ N ⊆ W ∧ IsOpen U ∧ f1IsConic U ∧ q₀ ∈ U ∧ U ⊆ X ∧
      ∀ p ∈ N, ∃ a : OpenPartialHomeomorph F1PhasePt F1PhasePt,
        (a : F1PhasePt → F1PhasePt) = f p ∧ (a.symm : F1PhasePt → F1PhasePt) = r p ∧
        a.source = X ∧ a.target ⊆ Y ∧ MapsTo a U (A p)

end ProjectiveTwistorEinsteinGerms.Cards
end
