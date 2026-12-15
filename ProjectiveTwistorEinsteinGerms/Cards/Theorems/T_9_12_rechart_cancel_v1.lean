module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_edge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4 and J.6 on a double overlap. Rechart a transition and its
actual inverse by the same two chart changes. In any prescribed open
parameter neighbourhood and open conic symbol sources at the two
marked phases, smaller windows retain those phases and work for every
order and every analytic test family. The two literal composites agree
with the identity there, including all joint finite jets. -/
def T_9_12_rechart_cancel_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B Bi Bj : Set E} {S U V W Si Ui Vi Wi Sj Uj Vj Wj : Set F1PhasePt}
    {Φ Ψ Gi Hi Gj Hj : E → F1PhasePt → F1PhasePt}
    {φ ψ Ai Ki Aj Kj : E → F1ZSym → F1ZSym},
    h912InverseEdgeV1 B S U V W Φ Ψ φ ψ →
    h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Hi Ai Ki →
    h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Hj Aj Kj →
    ∀ p ∈ B, p ∈ Bi → p ∈ Bj → ∀ q ∈ W, q ∈ Wi → Φ p q ∈ Wj →
    let xi := Gi p q
    let xj := Gj p (Φ p q)
    let F := h912RechartOpV1 Ki φ Aj
    let R := h912RechartOpV1 Kj ψ Ai
    ∀ (Ω₀ : Set E) (Xi Xj : Set F1PhasePt),
      IsOpen Ω₀ → p ∈ Ω₀ →
      IsOpen Xi → f1IsConic Xi → xi ∈ Xi →
      IsOpen Xj → f1IsConic Xj → xj ∈ Xj →
      ∃ (Ω : Set E) (Zi Zj : Set F1PhasePt),
        IsOpen Ω ∧ p ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
        IsOpen Zi ∧ f1IsConic Zi ∧ xi ∈ Zi ∧ Zi ⊆ Xi ∧ Zi ⊆ Vi ∧
        IsOpen Zj ∧ f1IsConic Zj ∧ xj ∈ Zj ∧ Zj ⊆ Xj ∧ Zj ⊆ Vj ∧
        ∀ Δ : Set E, IsOpen Δ → Δ ⊆ Ω → ∀ m : ℤ,
          (∀ P : E → F1ZSym, f4FamilyIsAnalytic m Δ Xi P →
            h912SymbolEquationV1 m Δ Zi (fun a => F a (R a (P a))) P) ∧
          (∀ Q : E → F1ZSym, f4FamilyIsAnalytic m Δ Xj Q →
            h912SymbolEquationV1 m Δ Zj (fun a => R a (F a (Q a))) Q)

end ProjectiveTwistorEinsteinGerms.Cards
end
