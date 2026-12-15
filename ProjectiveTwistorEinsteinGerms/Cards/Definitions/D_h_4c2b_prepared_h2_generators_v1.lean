module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- The local-map and family clauses of a selected H.2 quantization on one
of its actual buffered pairs. The phase is read in the target-to-source
direction of the operator pullback. -/
def h4H2FamilyLiftOnV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U V : Set F1PhasePt)
    (φ : E → F1PhasePt → F1PhasePt) (L : E → F1ZSym → F1ZSym) : Prop :=
  IsOpen U ∧ f1IsConic U ∧ IsOpen V ∧ f1IsConic V ∧
  (∀ μ ∈ Ω, f1IsLocalOpMap U V (L μ) (fun P q => P (φ μ q))) ∧
  (∀ m (P : E → F1ZSym), h2FamilyIsAnalytic m Ω U P →
    h2FamilyIsAnalytic m Ω V (fun μ => L μ (P μ)))

/-- The cyclic operator lift used by the actual standard intertwiner. -/
def h4CyclicModuleSymbolV1 (v : OpModSec) : F1ZSym :=
  fun d y p => v d (y 1,y 2) (p 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
