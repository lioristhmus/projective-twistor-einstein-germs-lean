module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- One actual graph clock with the same forward and reverse transports
throughout its local symbol identities and derivatives. -/
structure H3ActualChartClockV1
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {β : P1P1Chart} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i) (R : ℝ) (U : Set F1PhasePt) where
  Ω : Set MPt
  Big : Set F1PhasePt
  Src : Set F1PhasePt
  Tgt : Set F1PhasePt
  Rev : Set F1PhasePt
  Inv : Set F1PhasePt
  L : ℂ → MPt → F1ZSym → F1ZSym
  K : ℂ → MPt → F1ZSym → F1ZSym
  Ωclose : Set MPt
  Mid : Set F1PhasePt
  Test : Set F1PhasePt
  Eval : Set F1PhasePt
  cert :
    let A := Metric.ball (0 : ℂ) R
    let pt₀ := h4ReferenceSkyPhaseV1 0 1
    let f := G.contracted
    let Φ := h4ContractionPhaseV1 f 1
    let Ψ := h4ContractionPhaseV1 f (-1)
    let H := fun a μ pt => h4ContractionSpeedV1 f (a, μ, h3BaseQ pt) * pt.2 0
    let B := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (a, μ, q))
    let Q := fun a μ m P => f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) m P a
    let Qr := fun a μ m P =>
      f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a - s) μ))
        (f4RevPhi (fun t => Φ t μ) (fun t => Ψ t μ) a)
        (f4RevPsi (fun t => Φ t μ) (fun t => Ψ t μ) a) m P a
    IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
    (∀ t ∈ A, ∀ μ ∈ Ω, x + t • μ ∈ G.W) ∧
    (∀ W ∈ ({Big, Src, Tgt, Rev, Inv} : Set (Set F1PhasePt)),
      IsOpen W ∧ f1IsConic W ∧ pt₀ ∈ W) ∧
    Inv ⊆ Rev ∧ Rev ⊆ Tgt ∧ Tgt ⊆ Src ∧ Src ⊆ Big ∧ Big ⊆ U ∧
    (∀ a ∈ A, ∀ μ ∈ Ω,
      MapsTo (Φ a μ) Tgt Src ∧ MapsTo (Ψ a μ) Rev Tgt ∧ MapsTo (Φ a μ) Inv Rev) ∧
    f4IsClassicalTubeFlow A Ω Src Inv Big H Φ Ψ ∧
    (∀ a μ pt, Ψ a μ (Φ a μ pt) = pt) ∧
    f4FamilyIsAnalytic 1 (A ×ˢ Ω) Big (fun x : ℂ × MPt => B x.1 x.2) ∧
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ pt ∈ Big, f1Principal 1 (B a μ) pt = H a μ pt) ∧
    (∀ a ∈ A, ∀ μ ∈ Ω,
      f1IsSheafLocalOpMap Src Big (L a μ) (Φ a μ) ∧
      f1IsSheafLocalOpMap Inv Tgt (K a μ) (Ψ a μ)) ∧
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ V' W : Set F1PhasePt, ∀ m P,
      IsOpen V' → f1IsConic V' → V' ⊆ Src → W ⊆ Big →
      MapsTo (Φ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (L a μ P) (Q a μ m P)) ∧
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ V' W : Set F1PhasePt, ∀ m P,
      IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
      MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (K a μ P) (Qr a μ m P)) ∧
    (∀ (A' : Set ℂ) (V' W : Set F1PhasePt) (m : ℤ) (P : MPt → F1ZSym),
      IsOpen A' → A' ⊆ A → IsOpen V' → f1IsConic V' → V' ⊆ Src →
      IsOpen W → f1IsConic W → W ⊆ Big →
      (∀ a ∈ A', ∀ μ ∈ Ω, MapsTo (Φ a μ) W V') →
      f4FamilyIsAnalytic m Ω V' P →
      f4FamilyIsAnalytic m (A' ×ˢ Ω) W (fun x => L x.1 x.2 (P x.2))) ∧
    (∀ a₀ ∈ A, ∃ A' : Set ℂ, IsOpen A' ∧ a₀ ∈ A' ∧ A' ⊆ A ∧
      ∀ (Ω₁ : Set MPt) (V' W : Set F1PhasePt) (m : ℤ) (P : MPt → F1ZSym),
        IsOpen Ω₁ → Ω₁ ⊆ Ω → IsOpen V' → f1IsConic V' → V' ⊆ Inv →
        IsOpen W → f1IsConic W → W ⊆ Tgt →
        (∀ a ∈ A', ∀ μ ∈ Ω₁, MapsTo (Ψ a μ) W V') →
        f4FamilyIsAnalytic m Ω V' P →
        f4FamilyIsAnalytic m (A' ×ˢ Ω₁) W (fun x => K x.1 x.2 (P x.2))) ∧
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ V' : Set F1PhasePt, ∀ m P,
      IsOpen V' → f1IsConic V' → V' ⊆ Src → f1ZIsAnalytic m V' P →
      ∀ q ∈ Big, Φ a μ q ∈ V' → ∀ d : ℤ,
      HasDerivAt (fun τ => L τ μ P d q.1 q.2)
        (f1ZComm 1 m (B a μ) (L a μ P) d q.1 q.2) a) ∧
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ W_s W_t : Set F1PhasePt,
      IsOpen W_s → f1IsConic W_s → W_s ⊆ Rev →
      IsOpen W_t → f1IsConic W_t → W_t ⊆ Inv →
      MapsTo (Ψ a μ) W_s Inv → MapsTo (Φ a μ) W_t W_s →
      (∀ m P, f1ZIsAnalytic m Src P → f1ZEqOn W_s (K a μ (L a μ P)) P) ∧
      (∀ m P, f1ZIsAnalytic m Tgt P → f1ZEqOn W_t (L a μ (K a μ P)) P)) ∧
    IsOpen Ωclose ∧ (0 : MPt) ∈ Ωclose ∧ Ωclose ⊆ Ω ∧
    IsOpen Mid ∧ f1IsConic Mid ∧ pt₀ ∈ Mid ∧ Mid ⊆ Rev ∧
    IsOpen Test ∧ f1IsConic Test ∧ pt₀ ∈ Test ∧ Test ⊆ Inv ∧
    IsOpen Eval ∧ f1IsConic Eval ∧ pt₀ ∈ Eval ∧ Eval ⊆ Mid ∧
    (∀ a ∈ A, ∀ μ ∈ Ωclose, MapsTo (Ψ a μ) Mid Inv ∧
      MapsTo (Φ a μ) Test Mid ∧ MapsTo (Ψ a μ) Eval Test) ∧
    ∀ a ∈ A, ∀ μ ∈ Ωclose, ∀ m P, f1ZIsAnalytic m Inv P →
      ∀ q ∈ Eval, ∀ d : ℤ,
      HasDerivAt (fun s => K s μ P d q.1 q.2)
        (-(K a μ (f1ZComm 1 m (B a μ) P) d q.1 q.2)) a
  local_cert :
    let A := Metric.ball (0 : ℂ) R
    let pt₀ := h4ReferenceSkyPhaseV1 0 1
    let f := G.contracted
    let Φ := h4ContractionPhaseV1 f 1
    let Ψ := h4ContractionPhaseV1 f (-1)
    let B := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (a, μ, q))
    ∀ Y : Set F1PhasePt, IsOpen Y → f1IsConic Y → pt₀ ∈ Y → Y ⊆ Inv →
      ∃ (Θ : Set MPt) (X_mid Y_test X_eval : Set F1PhasePt),
        IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧ Θ ⊆ Ω ∧
        IsOpen X_mid ∧ f1IsConic X_mid ∧ pt₀ ∈ X_mid ∧ X_mid ⊆ Rev ∧ X_mid ⊆ Y ∧
        IsOpen Y_test ∧ f1IsConic Y_test ∧ pt₀ ∈ Y_test ∧ Y_test ⊆ Y ∧
        IsOpen X_eval ∧ f1IsConic X_eval ∧ pt₀ ∈ X_eval ∧ X_eval ⊆ X_mid ∧
        (∀ a ∈ A, ∀ μ ∈ Θ, MapsTo (Ψ a μ) X_mid Y ∧
          MapsTo (Φ a μ) Y_test X_mid ∧ MapsTo (Ψ a μ) X_eval Y_test) ∧
        (∀ a ∈ A, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m Y P →
          f1ZEqOn X_eval (K a μ (L a μ P)) P ∧ f1ZEqOn Y_test (L a μ (K a μ P)) P) ∧
        ∀ a ∈ A, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m Y P →
          ∀ q ∈ X_eval, ∀ d : ℤ,
          HasDerivAt (fun s => K s μ P d q.1 q.2)
            (-(K a μ (f1ZComm 1 m (B a μ) P) d q.1 q.2)) a

end ProjectiveTwistorEinsteinGerms.Cards
