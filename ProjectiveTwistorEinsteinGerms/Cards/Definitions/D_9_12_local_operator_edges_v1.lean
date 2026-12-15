module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- A single operator family A from S to U, over the phase map Φ from
U to S. Locality and transport refer to the given family, including
restriction of its passive parameter domain. -/
structure h912ForwardEdgeV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (S U : Set F1PhasePt) (Φ : E → F1PhasePt → F1PhasePt)
    (A : E → F1ZSym → F1ZSym) : Prop where
  paramOpen : IsOpen Ω
  srcOpen : IsOpen S
  srcConic : f1IsConic S
  tgtOpen : IsOpen U
  tgtConic : f1IsConic U
  cont : ContinuousOn (fun x : E × F1PhasePt => Φ x.1 x.2) (Ω ×ˢ U)
  homog : ∀ p ∈ Ω, ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 →
    Φ p (q.1, c • q.2) = ((Φ p q).1, c • (Φ p q).2)
  maps : ∀ p ∈ Ω, MapsTo (Φ p) U S
  sheaf : ∀ p ∈ Ω, f1IsSheafLocalOpMap S U (A p) (Φ p)
  transport : ∀ (B : Set E) (X Y : Set F1PhasePt),
    IsOpen B → B ⊆ Ω → IsOpen X → f1IsConic X → X ⊆ S →
    IsOpen Y → f1IsConic Y → Y ⊆ U → (∀ p ∈ B, MapsTo (Φ p) Y X) →
    H4JointAnalyticOpTransportV1 B X Y A

/-- An edge with a local inverse R from U to V. The forward phase sends
W into V and the inverse phase sends V into U. The two cancellation
laws are on possibly different smaller domains, as in H.2. -/
structure h912InverseEdgeV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (S U V W : Set F1PhasePt) (Φ Ψ : E → F1PhasePt → F1PhasePt)
    (A R : E → F1ZSym → F1ZSym) : Prop where
  fwd : h912ForwardEdgeV1 Ω S U Φ A
  rev : h912ForwardEdgeV1 Ω U V Ψ R
  revSub : V ⊆ S
  innerOpen : IsOpen W
  innerConic : f1IsConic W
  innerSub : W ⊆ U
  innerMaps : ∀ p ∈ Ω, MapsTo (Φ p) W V
  left : ∀ p ∈ Ω, ∀ q ∈ U, Ψ p (Φ p q) = q
  cancelSrc : ∀ p ∈ Ω, ∀ X Y Z : Set F1PhasePt,
    IsOpen X → f1IsConic X → X ⊆ S →
    IsOpen Y → f1IsConic Y → Y ⊆ U →
    IsOpen Z → f1IsConic Z → Z ⊆ V → Z ⊆ X →
    MapsTo (Φ p) Y X → MapsTo (Ψ p) Z Y →
    ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Z (R p (A p P)) P
  cancelTgt : ∀ p ∈ Ω, ∀ Y Z I : Set F1PhasePt,
    IsOpen Y → f1IsConic Y → Y ⊆ U →
    IsOpen Z → f1IsConic Z → Z ⊆ V →
    IsOpen I → f1IsConic I → I ⊆ W → I ⊆ Y →
    MapsTo (Ψ p) Z Y → MapsTo (Φ p) I Z →
    ∀ m P, f1ZIsAnalytic m Y P → f1ZEqOn I (A p (R p P)) P

end ProjectiveTwistorEinsteinGerms.Cards
end
