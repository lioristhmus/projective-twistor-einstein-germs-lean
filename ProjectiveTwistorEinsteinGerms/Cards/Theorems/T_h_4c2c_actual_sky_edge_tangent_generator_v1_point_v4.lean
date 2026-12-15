module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- On two original charts of one actual labelled sky, their fixed central contact
charts and the opposite graph displacements give a comparison preserving the
reference Legendrian. The order-one principal generator difference vanishes there
at every nonzero scale of the very same physical point. -/
def T_h_4c2c_actual_sky_edge_tangent_generator_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      ∀ x₀ ∈ W_sky, ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i j : ι),
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j →
        ∀ R : ℝ, 0 < R →
        ∃ (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
          (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
          (A : Set ℂ) (Ω : Set MPt) (V : Set H3ModQ) (C : Set H2ContactPt),
          let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
          let g' := K.JInv ∘ g ∘ G.J
          let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
          let lift := f1ContactSymplect (h2ToP9Pt ∘ g' ∘ p9ToH2Pt) (c' ∘ p9ToH2Pt)
          let Φ := h4ContractionPhaseV1 G.contracted 1
          let Ψ := h4ContractionPhaseV1 K.contracted (-1)
          let B := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
          let B' := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
          IsOpen A ∧ Metric.closedBall (0 : ℂ) R ⊆ A ∧ IsOpen Ω ∧ 0 ∈ Ω ∧
          IsOpen V ∧ 0 ∈ V ∧ V ⊆ G.VNew ∧ IsOpen C ∧ 0 ∈ C ∧
          C ⊆ G.CNew ∧ MapsTo (h2ToP9Pt ∘ G.J) C (O.OY i j) ∧
          MapsTo (g ∘ G.J) C K.COld ∧ MapsTo g' C K.CNew ∧ g' 0 = 0 ∧
          AnalyticOnNhd ℂ g' C ∧ AnalyticOnNhd ℂ c' C ∧
          (∀ y ∈ C, c' y ≠ 0 ∧ ∀ v,
            h2Alpha (g' y) (fderiv ℂ g' y v) = c' y * h2Alpha y v) ∧
          (∀ a ∈ A, ∀ μ ∈ Ω, x₀ + a • μ ∈ G.W ∩ K.W) ∧
          AnalyticOnNhd ℂ G.contracted (A ×ˢ Ω ×ˢ G.VNew) ∧
          AnalyticOnNhd ℂ K.contracted (A ×ˢ Ω ×ˢ K.VNew) ∧
          ∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ V,
            let x := x₀ + a • μ
            let u := G.U (x,q)
            let y := G.point x u
            let y' := K.point x u
            let q' := y'.2.1
            u ∈ G.VOld ∩ K.VOld ∧ y ∈ C ∧ y.2.1 = q ∧
            q' ∈ K.VNew ∧ K.U (x,q') = u ∧ g' y = y' ∧
            ∀ t : ℂ, t ≠ 0 →
              let t' := (c' y)⁻¹ * t
              let p := h4ReferenceSkyPhaseV1 q t
              let p' := h4ReferenceSkyPhaseV1 q' t'
              t' ≠ 0 ∧
              Φ a μ p = f1ContactToPhase (h2ToP9Pt y) t ∧
              lift (Φ a μ p) = f1ContactToPhase (h2ToP9Pt y') t' ∧
              Ψ a μ (lift (Φ a μ p)) = p' ∧
              t * h4ContractionSpeedV1 G.contracted (a,μ,q) =
                t' * h4ContractionSpeedV1 K.contracted (a,μ,q') ∧
              f1Principal 1 (B a μ) p -
                f1Principal 1 (B' a μ) (Ψ a μ (lift (Φ a μ p))) = 0

end ProjectiveTwistorEinsteinGerms.Cards
