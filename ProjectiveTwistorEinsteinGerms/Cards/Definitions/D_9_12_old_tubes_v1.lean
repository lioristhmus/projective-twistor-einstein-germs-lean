module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Intermediate conic domains in the two original charts. Here T and S
are smaller standard tubes in T₀ and S₀. The forward phase follows
T → M → N → S, and the reverse phase follows S → Y → X → T₀.
In particular the reverse need not land in T. The old inner target W
and reverse domain V are retained for the two cancellation laws. -/
structure h912OldTubesV1 {E : Type} (Ω : Set E)
    (T₀ S₀ T S X Y M N Ui Uj W V : Set F1PhasePt)
    (i iInv j jInv Φ Ψ : E → F1PhasePt → F1PhasePt) : Prop where
  subT : T ⊆ T₀
  subS : S ⊆ S₀
  openX : IsOpen X
  conicX : f1IsConic X
  subX : X ⊆ Ui ∩ W
  openY : IsOpen Y
  conicY : f1IsConic Y
  subY : Y ⊆ Uj ∩ V
  openM : IsOpen M
  conicM : f1IsConic M
  subM : M ⊆ X
  openN : IsOpen N
  conicN : f1IsConic N
  subN : N ⊆ Y
  toM : ∀ p ∈ Ω, MapsTo (i p) T M
  toN : ∀ p ∈ Ω, MapsTo (Φ p) M N
  toS : ∀ p ∈ Ω, MapsTo (jInv p) N S
  toY : ∀ p ∈ Ω, MapsTo (j p) S Y
  toX : ∀ p ∈ Ω, MapsTo (Ψ p) Y X
  toT : ∀ p ∈ Ω, MapsTo (iInv p) X T₀

end ProjectiveTwistorEinsteinGerms.Cards
end
