module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4 and J.6, first equation for a separately prescribed target
transition. An ordinary open phase agreement through the chosen point
gives a common conic window. The comparison works on every such window.
It identifies any previously chosen overlap unit for these very maps
and transfers joint analyticity to any representatives agreeing there.
The independent target and the original chart changes are inputs. -/
def T_9_12_gauged_edge_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {B Bt : Set E} {X J M Z N St Ut Vt Wt : Set F1PhasePt}
    {Ψi Φ Gj Ψj t r : E → F1PhasePt → F1PhasePt}
    {ki φ Aj kj φt R : E → F1ZSym → F1ZSym},
    h912RechartedEdgeV1 B X J M Z N Ψi Φ Gj Ψj ki φ Aj kj →
    h912InverseEdgeV1 Bt St Ut Vt Wt t r φt R →
    (∀ p₀ ∈ B, p₀ ∈ Bt → ∀ z₀ ∈ Z, z₀ ∈ Wt → z₀ ∈ f1ConicSector →
      ∀ H : Set (E × F1PhasePt), IsOpen H → (p₀,z₀) ∈ H →
      (∀ x ∈ H, h912RechartPhaseV1 Ψi Φ Gj x.1 x.2 = t x.1 x.2) →
      ∃ (Ω : Set E) (G : Set F1PhasePt),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bt ∧
        IsOpen G ∧ f1IsConic G ∧ z₀ ∈ G ∧ G ⊆ Z ∧ G ⊆ Wt ∧ G ⊆ f1ConicSector ∧
        ∀ p ∈ Ω, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (t p) G) ∧
    ∀ Ω G, IsOpen Ω → Ω ⊆ B → Ω ⊆ Bt → IsOpen G → f1IsConic G →
      G ⊆ Z → G ⊆ Wt → G ⊆ f1ConicSector →
      (∀ p ∈ Ω, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (t p) G) →
      ∃ U : E → F1ZSym,
        h912GaugedEdgeV1 Ω X J (N ∩ St) G N Ψi Φ Gj Ψj t ki φ Aj kj φt U ∧
        (∀ p ∈ Ω, ∀ z ∈ G,
          Ψi p z ∈ M ∧ Φ p (Ψi p z) ∈ J ∧ t p z ∈ N ∩ Vt ∧ t p z ∈ St ∧
          Ψj p (t p z) = Φ p (Ψi p z) ∧ r p (t p z) = z) ∧
        (∀ p ∈ Ω, ∀ {Bj Sj Uj Vj Wj},
          h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj → p ∈ Bj → J ⊆ Uj → N ⊆ Vj →
          ∀ {ι κ : Type} (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
            (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym)
            (T : ι → ι → κ → κ → F1ZSym),
          h4c2cHasOperatorOverlapUnits O I h k T →
          ∀ i j a b, ki p = k i a → kj p = k j b → φ p = O.phiOp i j →
          φt p = I.phiOp a b → J ⊆ O.UOp j →
          ∀ W, IsOpen W → f1IsConic W → W ⊆ G → W ⊆ opCompDov O I h i j a b →
          EqOn (fun z => opCompPhaseMap O h j b
            (f1ContactSymplect (I.phiY a b) (I.cY a b) z)) (fun z => Φ p (Ψi p z)) W →
          f1ZEqOn W (T i j a b) (U p)) ∧
        ∀ Δ W, IsOpen Δ → Δ ⊆ Ω → IsOpen W → f1IsConic W → W ⊆ G →
          ∀ Q : E → F1ZSym, (∀ p ∈ Δ, f1ZEqOn W (Q p) (U p)) →
          h912SymbolEquationV1 0 Δ W U Q ∧ h912SymbolEquationV1 0 Δ W
            (fun p => f1ZAdjoint 0 (U p)) (fun p => f1ZAdjoint 0 (Q p))

end ProjectiveTwistorEinsteinGerms.Cards
end
