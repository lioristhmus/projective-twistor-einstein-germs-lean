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


/-- A fixed actual sky path has a tangent cone flow on two nested collars
inside any two prescribed angular and conic neighborhoods of its center. -/
def T_h_4c2c_fixed_sky_edge_tangent_flow_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x₀ : MPt}
    {b₁ b₂ : Bool} {u₀ : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
    (R : ℝ) (Ω Ωkeep : Set MPt) (Yj W Wkeep : Set F1PhasePt) (Akeep : Set G1Q)
    (ψ : ℂ → MPt → F1ZSym → F1ZSym) (Δ : ℂ → MPt → F1ZSym),
    let A := Metric.ball (0 : ℂ) R
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let g' := K.JInv ∘ g ∘ G.J
    let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
    let Φ := h4CentralContactLiftV1 g' c'
    let Φi := h4ContractionPhaseV1 G.contracted 1
    let Ψj := h4ContractionPhaseV1 K.contracted (-1)
    let Γ := fun a μ p => Ψj a μ (Φ (Φi a μ p))
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    1 < R → IsOpen Ω → 0 ∈ Ω → IsOpen Ωkeep → 0 ∈ Ωkeep →
    IsOpen Yj → f1IsConic Yj → IsOpen W → f1IsConic W →
    IsOpen Wkeep → f1IsConic Wkeep → p₀ ∈ Wkeep → Wkeep ⊆ W →
    IsOpen Akeep → 0 ∈ Akeep →
    (∀ m P, f1ZIsAnalytic m Yj P →
      f4FamilyIsAnalytic m (A ×ˢ Ω) W (fun x : ℂ × MPt => ψ x.1 x.2 P)) →
    (∀ μ ∈ Ω, ∀ m P, f1ZIsAnalytic m Yj P →
      f4FamilyIsAnalytic m A W (fun a => ψ a μ P) ∧
      ∀ a ∈ A, ∀ p ∈ W, ∀ d : ℤ, HasDerivAt (fun s => ψ s μ P d p.1 p.2)
        (f1ZComm 1 m (Δ a μ) (ψ a μ P) d p.1 p.2) a) →
    (∀ a ∈ A, ∀ μ ∈ Ω,
      f1IsLocalOpMap Yj W (ψ a μ) (fun f p => f (Γ a μ p)) ∧
      h3IsTangentSkewOp W (Δ a μ) ∧
      ∀ p ∈ W ∩ h3Lambda0Set,
        let x := x₀ + a • μ
        let q := h3BaseQ p
        let u := G.U (x,q)
        let y := G.point x u
        let q' := (K.point x u).2.1
        let t' := (c' y)⁻¹ * p.2 0
        q' ∈ K.VNew ∧ K.U (x,q') = u ∧ t' ≠ 0 ∧ Γ a μ p = h4ReferenceSkyPhaseV1 q' t') →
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
      let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
      1 < r ∧ r < R ∧ IsOpen Ω' ∧ 0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ Ω' ⊆ Ωkeep ∧
      0 < s₀ ∧ s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < r₀ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧ r₂ < rB ∧
      g1Tube V_B rB rB ⊆ Wkeep ∧ V_B ⊆ Akeep ∧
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
      ∀ a ∈ D, ∀ μ ∈ Ω', ∀ q ∈ V_B, k a μ q ≠ 0 ∧
        (∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
          h4ReferenceSkyPhaseV1 (χ a μ q) (k a μ q * t)) ∧
        lam a μ q = k a μ q / k 0 μ (χ a μ q)

end ProjectiveTwistorEinsteinGerms.Cards
