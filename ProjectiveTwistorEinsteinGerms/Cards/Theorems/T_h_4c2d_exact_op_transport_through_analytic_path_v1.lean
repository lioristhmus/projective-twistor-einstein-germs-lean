module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Analytic transport composes on matched windows. A literal old operator
can then be read from that analytic path and an analytic normalization,
provided the exact local identity on inputs is proved for this old operator.
The adjoint of the normalizing symbol lives on the same output window.
A second clause transports across an existing intertwining square, using
a local analytic return and its exact cancellation rather than global map equality. -/
def T_h_4c2d_exact_op_transport_through_analytic_path_v1 : Prop :=
  (∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Ω : Set B) (Us Um Ut : Set F1PhasePt)
    (K₁ K₂ old : B → F1ZSym → F1ZSym) (C : B → F1ZSym),
    H4JointAnalyticOpTransportV1 Ω Us Um K₁ →
    H4JointAnalyticOpTransportV1 Ω Um Ut K₂ →
    f4FamilyIsAnalytic 0 Ω Ut C →
    f4FamilyIsAnalytic 0 Ω Ut (fun s => f1ZAdjoint 0 (C s)) →
    (∀ (m : ℤ) (P : B → F1ZSym), f4FamilyIsAnalytic m Ω Us P → ∀ s ∈ Ω,
      f1ZEqOn Ut (old s (P s))
        (f1ZProd m 0 (f1ZProd 0 m (C s) (K₂ s (K₁ s (P s)))) (f1ZAdjoint 0 (C s)))) →
    H4JointAnalyticOpTransportV1 Ω Us Ut old) ∧
  (∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Ω : Set B) (Us Um Ut : Set F1PhasePt)
    (K KInv old : B → F1ZSym → F1ZSym) (known : ℤ → B → F1ZSym → F1ZSym)
    (pullback : B → (F1PhasePt → ℂ) → F1PhasePt → ℂ),
    H4JointAnalyticOpTransportV1 Ω Um Ut KInv →
    (∀ s ∈ Ω, f1IsLocalOpMap Um Ut (KInv s) (pullback s)) →
    (∀ (m : ℤ) (P : B → F1ZSym), f4FamilyIsAnalytic m Ω Us P →
      f4FamilyIsAnalytic m Ω Um (fun s => known m s (P s))) →
    (∀ (m : ℤ) (P : B → F1ZSym), f4FamilyIsAnalytic m Ω Us P → ∀ s ∈ Ω,
      f1ZEqOn Um (K s (old s (P s))) (known m s (P s))) →
    (∀ (m : ℤ) (P : B → F1ZSym), f4FamilyIsAnalytic m Ω Us P → ∀ s ∈ Ω,
      f1ZEqOn Ut (KInv s (K s (old s (P s)))) (old s (P s))) →
    H4JointAnalyticOpTransportV1 Ω Us Ut old)

end ProjectiveTwistorEinsteinGerms.Cards

end
