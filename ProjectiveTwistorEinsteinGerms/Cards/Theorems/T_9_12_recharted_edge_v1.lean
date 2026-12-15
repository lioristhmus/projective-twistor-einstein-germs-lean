module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4 and J.6, first equation in transported coordinates. Start with
one old overlap and two quantized changes into transverse charts. Every
admissible old phase point has a conic neighbourhood D on which both
images are retained for a common open range of the passive parameter.
The new transition is the literal composite, before any further choice
of normalized comparison with an independent target. -/
def T_9_12_recharted_edge_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B Bi Bj : Set E} {S U Si Ui Vi Wi Sj Uj Vj Wj : Set F1PhasePt}
    {Φ Gi Ψi Gj Ψj : E → F1PhasePt → F1PhasePt}
    {φ Ai ki Aj kj : E → F1ZSym → F1ZSym},
    h912ForwardEdgeV1 B S U Φ φ →
    h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Ψi Ai ki →
    h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj →
    ∀ p₀ ∈ B, p₀ ∈ Bi → p₀ ∈ Bj →
    ∀ q₀ ∈ U, q₀ ∈ Wi → Φ p₀ q₀ ∈ Wj →
    ∃ (Ω : Set E) (D J M Z N : Set F1PhasePt),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
      IsOpen D ∧ f1IsConic D ∧ q₀ ∈ D ∧ D ⊆ M ∧
      M ⊆ U ∧ M ⊆ Wi ∧ J ⊆ Wj ∧ Z ⊆ Vi ∧ N ⊆ Vj ∧
      (∀ p ∈ Ω, ∀ q ∈ D,
        Gi p q ∈ Z ∧ Φ p q ∈ J ∧ Gj p (Φ p q) ∈ N ∧
        h912RechartPhaseV1 Ψi Φ Gj p (Gi p q) = Gj p (Φ p q)) ∧
      h912RechartedEdgeV1 Ω (S ∩ Uj) J M Z N Ψi Φ Gj Ψj ki φ Aj kj

end ProjectiveTwistorEinsteinGerms.Cards
end
