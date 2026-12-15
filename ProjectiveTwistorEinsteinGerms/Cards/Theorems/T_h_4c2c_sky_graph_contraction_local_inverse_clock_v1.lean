module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_sky_graph_contraction_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The same actual graph transports support endpoint differentiation for symbols
analytic on any prescribed conic subwindow containing the reference point. -/
def T_h_4c2c_sky_graph_contraction_local_inverse_clock_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : ℝ) (D : Set ℂ) (Ω : Set E) (μ₀ : E) (V : Set H3ModQ)
    (f : ℂ × E × H3ModQ → ℂ) (U : Set F1PhasePt) (pt₀ : F1PhasePt),
    let A := Metric.ball (0 : ℂ) R
    let Φ := h4ContractionPhaseV1 f 1
    let Ψ := h4ContractionPhaseV1 f (-1)
    let H := fun a μ pt => h4ContractionSpeedV1 f (a, μ, h3BaseQ pt) * pt.2 0
    let B := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (a, μ, q))
    let Q := fun a μ m P => f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) m P a
    let Qr := fun a μ m P =>
      f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a - s) μ))
        (f4RevPhi (fun t => Φ t μ) (fun t => Ψ t μ) a)
        (f4RevPsi (fun t => Φ t μ) (fun t => Ψ t μ) a) m P a
    0 < R → Metric.closedBall 0 R ⊆ D → IsOpen D →
    IsOpen Ω → μ₀ ∈ Ω → IsOpen V →
    AnalyticOnNhd ℂ f (D ×ˢ Ω ×ˢ V) →
    (∀ a ∈ Metric.closedBall 0 R, ∀ q ∈ V, f (a, μ₀, q) = f (0, μ₀, q)) →
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector → pt₀ ∈ U → h3BaseQ pt₀ ∈ V →
    ∃ (Ω' : Set E) (Big Src Tgt Rev Inv : Set F1PhasePt)
      (L K : ℂ → E → F1ZSym → F1ZSym),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      (∀ W ∈ ({Big, Src, Tgt, Rev, Inv} : Set (Set F1PhasePt)),
        IsOpen W ∧ f1IsConic W ∧ pt₀ ∈ W) ∧
      Inv ⊆ Rev ∧ Rev ⊆ Tgt ∧ Tgt ⊆ Src ∧ Src ⊆ Big ∧ Big ⊆ U ∧
      (∀ a ∈ A, ∀ μ ∈ Ω',
        MapsTo (Φ a μ) Tgt Src ∧ MapsTo (Ψ a μ) Rev Tgt ∧ MapsTo (Φ a μ) Inv Rev) ∧
      f4IsClassicalTubeFlow A Ω' Src Inv Big H Φ Ψ ∧
      (∀ a μ pt, Ψ a μ (Φ a μ pt) = pt) ∧
      f4FamilyIsAnalytic 1 (A ×ˢ Ω') Big (fun x : ℂ × E => B x.1 x.2) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ pt ∈ Big, f1Principal 1 (B a μ) pt = H a μ pt) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω',
        f1IsSheafLocalOpMap Src Big (L a μ) (Φ a μ) ∧
        f1IsSheafLocalOpMap Inv Tgt (K a μ) (Ψ a μ)) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Src → W ⊆ Big →
        MapsTo (Φ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (L a μ P) (Q a μ m P)) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
        MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (K a μ P) (Qr a μ m P)) ∧
      (∀ (A' : Set ℂ) (V' W : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen A' → A' ⊆ A → IsOpen V' → f1IsConic V' → V' ⊆ Src →
        IsOpen W → f1IsConic W → W ⊆ Big →
        (∀ a ∈ A', ∀ μ ∈ Ω', MapsTo (Φ a μ) W V') →
        f4FamilyIsAnalytic m Ω' V' P →
        f4FamilyIsAnalytic m (A' ×ˢ Ω') W (fun x => L x.1 x.2 (P x.2))) ∧
      (∀ a₀ ∈ A, ∃ A' : Set ℂ, IsOpen A' ∧ a₀ ∈ A' ∧ A' ⊆ A ∧
        ∀ (Ω₁ : Set E) (V' W : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
          IsOpen Ω₁ → Ω₁ ⊆ Ω' → IsOpen V' → f1IsConic V' → V' ⊆ Inv →
          IsOpen W → f1IsConic W → W ⊆ Tgt →
          (∀ a ∈ A', ∀ μ ∈ Ω₁, MapsTo (Ψ a μ) W V') →
          f4FamilyIsAnalytic m Ω' V' P →
          f4FamilyIsAnalytic m (A' ×ˢ Ω₁) W (fun x => K x.1 x.2 (P x.2))) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V' : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Src → f1ZIsAnalytic m V' P →
        ∀ q ∈ Big, Φ a μ q ∈ V' → ∀ d : ℤ,
        HasDerivAt (fun τ => L τ μ P d q.1 q.2)
          (f1ZComm 1 m (B a μ) (L a μ P) d q.1 q.2) a) ∧
      (∀ (Yin : Set F1PhasePt),
        IsOpen Yin → f1IsConic Yin → pt₀ ∈ Yin → Yin ⊆ Inv →
        ∃ (Ω'' : Set E) (X_mid Y_test X_eval : Set F1PhasePt),
        IsOpen Ω'' ∧ μ₀ ∈ Ω'' ∧ Ω'' ⊆ Ω' ∧
        IsOpen X_mid ∧ f1IsConic X_mid ∧ pt₀ ∈ X_mid ∧ X_mid ⊆ Rev ∧ X_mid ⊆ Yin ∧
        IsOpen Y_test ∧ f1IsConic Y_test ∧ pt₀ ∈ Y_test ∧ Y_test ⊆ Yin ∧
        IsOpen X_eval ∧ f1IsConic X_eval ∧ pt₀ ∈ X_eval ∧ X_eval ⊆ X_mid ∧
        (∀ a ∈ A, ∀ μ ∈ Ω'', MapsTo (Ψ a μ) X_mid Yin ∧
          MapsTo (Φ a μ) Y_test X_mid ∧ MapsTo (Ψ a μ) X_eval Y_test) ∧
        ∀ a ∈ A, ∀ μ ∈ Ω'', ∀ m P, f1ZIsAnalytic m Yin P →
          ∀ q ∈ X_eval, ∀ d : ℤ,
          HasDerivAt (fun s => K s μ P d q.1 q.2)
            (-(K a μ (f1ZComm 1 m (B a μ) P) d q.1 q.2)) a)

end ProjectiveTwistorEinsteinGerms.Cards

end
