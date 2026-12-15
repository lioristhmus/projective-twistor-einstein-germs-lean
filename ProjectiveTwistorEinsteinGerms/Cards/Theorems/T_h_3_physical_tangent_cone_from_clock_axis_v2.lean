module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- The physical angular maps of a moving fixed-algebroid edge determine
the actual angular inverse, relative scale and initial-one half-density. -/
def T_h_3_physical_tangent_cone_from_clock_axis_v2 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
    (R : ℝ) (Ω : Set MPt) (W : Set F1PhasePt) (Va : Set G1Q)
    (Γ : ℂ → MPt → F1PhasePt → F1PhasePt) (Δ : ℂ → MPt → F1ZSym),
    let A := Metric.ball (0 : ℂ) R
    let h := fun a μ q => h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1))
    let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
    1 < R → IsOpen Ω → (0 : MPt) ∈ Ω →
    IsOpen W → f1IsConic W → h4ReferenceSkyPhaseV1 0 1 ∈ W →
    IsOpen Va → (0 : G1Q) ∈ Va →
    (∀ a ∈ A, ∀ μ ∈ Ω, h3IsTangentSkewOp W (Δ a μ)) →
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ Va, h a μ q = (K.point (x₀ + a • μ) (G.U (x₀ + a • μ,q))).2.1) →
      (∀ q ∈ Va, ∀ t : ℂ, t ≠ 0 → h4ReferenceSkyPhaseV1 q t ∈ W) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => h x.1.1 x.1.2 x.2 i)
        ((A ×ˢ Ω) ×ˢ Va)) →
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => k x.1.1 x.1.2 x.2)
        ((A ×ˢ Ω) ×ˢ Va) →
      (∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ Va,
        k a μ q ≠ 0 ∧
        (∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
          h4ReferenceSkyPhaseV1 (h a μ q) (k a μ q * t)) ∧
        (∀ c : Fin 2, HasDerivAt (fun s => h s μ q c)
          (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 0 1) +
           g2CoeffV (Δ a μ) 1 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 1 1)) a) ∧
        HasDerivAt (fun s => k s μ q)
          (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (k a μ) q (Pi.single 0 1) +
           g2CoeffV (Δ a μ) 1 q * fderiv ℂ (k a μ) q (Pi.single 1 1) -
           g2CoeffB (Δ a μ) q * k a μ q) a) →
    ∃ (r : ℝ) (Ω' : Set MPt) (r₀ r₁ r₂ rB s₀ s₁ s₂ : ℝ)
      (χ η : ℂ → MPt → G1Q → G1Q) (lam J : ℂ → MPt → G1Q → ℂ),
      let D := Metric.ball (0 : ℂ) r
      let V₀ := Metric.ball (0 : G1Q) r₀
      let V₁ := Metric.ball (0 : G1Q) r₁
      let V₂ := Metric.ball (0 : G1Q) r₂
      let V_B := Metric.ball (0 : G1Q) rB
      let L₀ := Metric.ball (0 : G1Q) s₀
      let L₁ := Metric.ball (0 : G1Q) s₁
      let L₂ := Metric.ball (0 : G1Q) s₂
      1 < r ∧ r < R ∧ IsOpen Ω' ∧ 0 ∈ Ω' ∧ Ω' ⊆ Ω ∧
      0 < r₀ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < rB ∧
      0 < s₀ ∧ s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < r₀ ∧
      g1Tube V_B rB rB ⊆ W ∧
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => χ x.1.1 x.1.2 x.2 i) ((D ×ˢ Ω') ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => η x.1.1 x.1.2 x.2 i) ((D ×ˢ Ω') ×ˢ V_B)) ∧
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => lam x.1.1 x.1.2 x.2) ((D ×ˢ Ω') ×ˢ V_B) ∧
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => J x.1.1 x.1.2 x.2) ((D ×ˢ Ω') ×ˢ V_B) ∧
      (∀ μ ∈ Ω', g2IsTangentConeFlow D V₀ V₁ V₂ V_B (fun a => Δ a μ)
        (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ)) ∧
      (∀ μ ∈ Ω', g2IsTangentConeFlow D L₀ L₁ L₂ V_B (fun a => Δ a μ)
        (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ)) ∧
      (∀ a ∈ D, ∀ μ ∈ Ω', MapsTo (χ a μ) L₂ V₀) ∧
      ∀ a ∈ D, ∀ μ ∈ Ω', ∀ q ∈ V_B,
        let x := x₀ + a • μ
        χ a μ q = h a μ q ∧ h 0 μ q = q ∧
        χ a μ q = (K.point x (G.U (x,q))).2.1 ∧
        x ∈ G.W ∧ x ∈ K.W ∧ q ∈ G.VNew ∧ G.U (x,q) ∈ K.VOld ∧ k a μ q ≠ 0 ∧
        η a μ q = (G.point x (K.U (x,q))).2.1 ∧
        lam a μ q = k a μ q / k 0 μ (χ a μ q) ∧
        ∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
          h4ReferenceSkyPhaseV1 (χ a μ q) (k a μ q * t)


end ProjectiveTwistorEinsteinGerms.Cards
