module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Full coefficient Leibniz rule for one chosen F.4 sheaf transport.
The hypotheses retain the representative and the fixed-input differential
equation on the same real windows. -/
def T_9_7_actual_time_sheaf_leibniz_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D : Set ℂ) (Ω : Set E) (Src Big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym),
    f4IsClassicalTubeFlow D Ω Src ∅ Big H Φ Ψ →
    (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ Big, Φ a μ q ∈ Src → Ψ a μ (Φ a μ q) = q) →
    f4FamilyIsAnalytic 1 (D ×ˢ Ω) Big (fun x : ℂ × E => B x.1 x.2) →
    (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ Big, f1Principal 1 (B a μ) q = H a μ q) →
    ∀ (μ : E), μ ∈ Ω →
    ∀ (A : Set ℂ) (V W : Set F1PhasePt) (L : ℂ → F1ZSym → F1ZSym),
    IsOpen A → A ⊆ D → IsOpen V → f1IsConic V → V ⊆ Src →
    IsOpen W → f1IsConic W → W ⊆ Big →
    (∀ a ∈ A, MapsTo (Φ a μ) W V) →
    (∀ a ∈ A, f1IsLocalOpMap V W (L a) (fun f q => f (Φ a μ q))) →
    (∀ a ∈ A, ∀ m P, f1ZIsAnalytic m V P →
      f1ZEqOn W (L a P)
        (f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) m P a)) →
    (∀ a ∈ A, ∀ m P, f1ZIsAnalytic m V P → ∀ q ∈ W, ∀ d : ℤ,
      HasDerivAt (fun s => L s P d q.1 q.2)
        (f1ZComm 1 m (B a μ) (L a P) d q.1 q.2) a) →
    ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m A V P →
      let P' := fun a d y p => deriv (fun s => P s d y p) a
      f4FamilyIsAnalytic m A W (fun a => L a (P a)) ∧
      f4FamilyIsAnalytic m A V P' ∧
      (∀ a ∈ A, ∀ q ∈ W, ∀ d : ℤ,
        HasDerivAt (fun s => L s (P s) d q.1 q.2)
          (f1ZComm 1 m (B a μ) (L a (P a)) d q.1 q.2 + L a (P' a) d q.1 q.2) a)

end ProjectiveTwistorEinsteinGerms.Cards

end
