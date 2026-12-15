module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Evolve a given fixed edge with the given two chart clocks. The order-one
generator and the common two-variable family belong to these same maps. -/
def T_h_3_given_chart_clock_edge_derivative_v2 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V : Set F1PhasePt)
    (F : H3ActualChartClockV1 G R U) (J : H3ActualChartClockV1 K R V)
    (Θ : Set MPt) (Xi Xj W N : Set F1PhasePt) (P₀ : F1PhasePt → F1PhasePt)
    (φ : F1ZSym → F1ZSym),
    let A := Metric.ball (0 : ℂ) R
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψj := h4ContractionPhaseV1 K.contracted (-1)
    let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
    let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
    let ψ := fun a μ => F.L a μ ∘ φ ∘ J.K a μ
    IsOpen Θ → Θ ⊆ F.Ω → Θ ⊆ J.Ω →
    IsOpen Xi → f1IsConic Xi → Xi ⊆ F.Src →
    IsOpen Xj → f1IsConic Xj → Xj ⊆ J.Tgt →
    IsOpen N → f1IsConic N → N ⊆ J.Inv →
    IsOpen W → f1IsConic W → W ⊆ F.Big →
    (∀ a ∈ A, ∀ μ ∈ Θ, MapsTo (Φi a μ) W Xi) →
    (∀ a ∈ A, ∀ μ ∈ Θ, MapsTo (Ψj a μ) Xj N) →
    (∀ a ∈ A, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m N P →
      ∀ q ∈ Xj, ∀ d : ℤ, HasDerivAt (fun s => J.K s μ P d q.1 q.2)
        (-(J.K a μ (f1ZComm 1 m (Bj a μ) P) d q.1 q.2)) a) →
    f1IsLocalOpMap Xj Xi φ (fun f p => f (P₀ p)) →
    (∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
      f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun p => φ (P p))) →
    (∀ m (P : ℂ × MPt → F1ZSym), f4FamilyIsAnalytic m (A ×ˢ Θ) N P →
      f4FamilyIsAnalytic m (A ×ˢ Θ) W (fun p => ψ p.1 p.2 (P p))) ∧
    f4FamilyIsAnalytic 1 (A ×ˢ Θ) W (fun p : ℂ × MPt => f1ZSub (Bi p.1 p.2) (ψ p.1 p.2 (Bj p.1 p.2))) ∧
    ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m N P →
      f4FamilyIsAnalytic m A W (fun a => ψ a μ P) ∧
      ∀ a ∈ A, ∀ p ∈ W, ∀ d : ℤ,
        HasDerivAt (fun s => ψ s μ P d p.1 p.2)
          (f1ZComm 1 m (f1ZSub (Bi a μ) (ψ a μ (Bj a μ))) (ψ a μ P) d p.1 p.2) a

end ProjectiveTwistorEinsteinGerms.Cards
