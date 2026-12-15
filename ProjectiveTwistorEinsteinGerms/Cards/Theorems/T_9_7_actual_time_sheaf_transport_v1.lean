module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The same arbitrary-endpoint normal transport is a single sheaf operator
at every time, on all mapped local inputs. Its coefficient derivative is
computed in the original time. -/
def T_9_7_actual_time_sheaf_transport_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D : Set ℂ) (Ω : Set E) (U_src U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym),
    f4IsClassicalTubeFlow D Ω U_src ∅ U_big H Φ Ψ →
    (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ U_big, Φ a μ q ∈ U_src → Ψ a μ (Φ a μ q) = q) →
    f4FamilyIsAnalytic 1 (D ×ˢ Ω) U_big (fun x : ℂ × E => B x.1 x.2) →
    (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ U_big, f1Principal 1 (B a μ) q = H a μ q) →
    (∀ a ∈ D, ∀ μ ∈ Ω, f1ZEqOn U_big (f1ZAdjoint 1 (B a μ)) (f1ZSmul (-1) (B a μ))) →
    ∃ L : ℂ → E → F1ZSym → F1ZSym,
      (∀ a ∈ D, ∀ μ ∈ Ω, f1IsSheafLocalOpMap U_src U_big (L a μ) (Φ a μ)) ∧
      (∀ a ∈ D, ∀ μ ∈ Ω, ∀ V_src W_tgt : Set F1PhasePt, ∀ (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        W_tgt ⊆ U_big → MapsTo (Φ a μ) W_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn W_tgt (L a μ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P a)) ∧
      (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (Ω' : Set E') (t : E' → ℂ) (g : E' → E)
        (V_src W_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ω' → AnalyticOnNhd ℂ t Ω' → AnalyticOnNhd ℂ g Ω' →
        (∀ x ∈ Ω', t x ∈ D ∧ g x ∈ Ω) →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ x ∈ Ω', MapsTo (Φ (t x) (g x)) W_tgt V_src) →
        f4FamilyIsAnalytic m Ω V_src P →
        f4FamilyIsAnalytic m Ω' W_tgt (fun x => L (t x) (g x) (P (g x)))) ∧
      (∀ a ∈ D, ∀ μ ∈ Ω, ∀ V_src : Set F1PhasePt, ∀ (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src → f1ZIsAnalytic m V_src P →
        ∀ q ∈ U_big, Φ a μ q ∈ V_src → ∀ d : ℤ,
        HasDerivAt (fun τ => L τ μ P d q.1 q.2)
          (f1ZComm 1 m (B a μ) (L a μ P) d q.1 q.2) a)

end ProjectiveTwistorEinsteinGerms.Cards

end
