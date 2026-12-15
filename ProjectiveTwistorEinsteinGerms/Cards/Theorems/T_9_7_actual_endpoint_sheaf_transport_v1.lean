module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Sheaf-local form of the very same F.4 flow at amplitude one. The symbol
representative is independent of its order bound on every mapped conic subpair,
and preserves joint analytic symbol families there. Only the endpoint must
map the tested target into the tested source. -/
def T_9_7_actual_endpoint_sheaf_transport_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t : Set ℂ) (Ω' : Set E) (U_src U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym),
    (1 : ℂ) ∈ D_t →
    f4IsClassicalTubeFlow D_t Ω' U_src ∅ U_big H Φ Ψ →
    (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, Φ t μ q ∈ U_src → Ψ t μ (Φ t μ q) = q) →
    f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') U_big (fun x => B x.1 x.2) →
    (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) →
    (∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) →
    ∃ k : E → F1ZSym → F1ZSym,
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_big (k μ) (Φ 1 μ)) ∧
      (∀ μ ∈ Ω', ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_big → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (k μ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1)) ∧
      (∀ (Ω1 : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ω1 → Ω1 ⊆ Ω' →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_big →
        (∀ μ ∈ Ω1, Set.MapsTo (Φ 1 μ) V_tgt V_src) →
        h2FamilyIsAnalytic m Ω1 V_src P →
        h2FamilyIsAnalytic m Ω1 V_tgt (fun μ => k μ (P μ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
