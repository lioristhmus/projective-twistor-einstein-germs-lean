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

/-- The literal reverse F.6 relative transport has an order-independent
sheaf representative at amplitude one. -/
def T_9_7_stored_reverse_flow_sheaf_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : ℝ) (Ω : Set E) (O_big O_src_big O_src O_mid O_tgt : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym),
    1 < R →
    f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R) Ω O_src_big O_mid O_big H Φ Ψ →
    f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R) Ω O_src O_tgt O_big H Φ Ψ →
    (∀ a ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω, MapsTo (Ψ a μ) O_src O_mid) →
    O_tgt ⊆ O_mid →
    f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R ×ˢ Ω) O_big (fun x => B x.1 x.2) →
    (∀ a ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω, ∀ q ∈ O_big, f1Principal 1 (B a μ) q = H a μ q) →
    (∀ a ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω, f1ZEqOn O_big (f1ZAdjoint 1 (B a μ)) (f1ZSmul (-1) (B a μ))) →
    let M := Metric.ball (1 : ℂ) ((R - 1) / 4) ×ˢ Ω
    let PhiRev := fun (s : ℂ) (x : ℂ × E) q => f4RevPhi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s q
    let PsiRev := fun (s : ℂ) (x : ℂ × E) q => f4RevPsi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s q
    let Brev := fun (s : ℂ) (x : ℂ × E) => f1ZSmul (-1) (B (x.1 - s) x.2)
    ∃ k : (ℂ × E) → F1ZSym → F1ZSym,
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap O_tgt O_mid (k (1, μ)) (Ψ 1 μ)) ∧
      (∀ μ ∈ Ω, ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O_tgt →
        V_tgt ⊆ O_mid → MapsTo (Ψ 1 μ) V_tgt V_src → f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (k (1, μ) P)
          (f4NormalTransportZ (fun s => Brev s (1, μ))
            (fun s => PhiRev s (1, μ)) (fun s => PsiRev s (1, μ)) m P 1)) ∧
      (∀ (M' : Set (ℂ × E)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : (ℂ × E) → F1ZSym),
        IsOpen M' → M' ⊆ M →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O_tgt →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ O_mid →
        (∀ x ∈ M', MapsTo (PhiRev 1 x) V_tgt V_src) →
        h2FamilyIsAnalytic m M' V_src P →
        h2FamilyIsAnalytic m M' V_tgt (fun x => k x (P x)))

end ProjectiveTwistorEinsteinGerms.Cards

end
