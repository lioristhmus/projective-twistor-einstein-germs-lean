module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- The actual labelled skies of an independent presentation have a local analytic graph
in one contact chart held fixed at the central sky. The label-to-graph angle map and its
inverse keep the same points of the original presentation. -/
def T_h_4c2c_actual_independent_sky_central_graph_v1_point_v4 : Prop :=
  ∀ (ι : Type) (Lam : ℂ) (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      ∀ (x₀ : MPt), x₀ ∈ W_sky → ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (i : ι),
        AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i →
        let Y := fun (x : MPt) (u : H3ModQ) =>
          p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i)
        ∃ (W : Set MPt) (V_old V_new : Set H3ModQ) (C_new C_old : Set H2ContactPt)
          (J JInv : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
          (U : MPt × H3ModQ → H3ModQ) (f : MPt × H3ModQ → ℂ),
          let qOf := fun (x : MPt) (u : H3ModQ) => (JInv (Y x u)).2.1
          let Γ : MPt → H3ModQ → H2ContactPt := fun x q =>
            (f (x,q), q, fun k => -(fderiv ℂ (fun w => f (x,w)) q (Pi.single k 1)))
          IsOpen W ∧ x₀ ∈ W ∧ W ⊆ W_sky ∧
          IsOpen V_old ∧ u₀ ∈ V_old ∧ IsOpen V_new ∧ (0 : H3ModQ) ∈ V_new ∧
          IsOpen C_new ∧ (0 : H2ContactPt) ∈ C_new ∧
          IsOpen C_old ∧ Y x₀ u₀ ∈ C_old ∧ MapsTo h2ToP9Pt C_old (O.UY i) ∧
          J 0 = Y x₀ u₀ ∧ JInv (Y x₀ u₀) = 0 ∧
          AnalyticOnNhd ℂ J C_new ∧ AnalyticOnNhd ℂ JInv C_old ∧ AnalyticOnNhd ℂ c C_new ∧
          MapsTo J C_new C_old ∧ MapsTo JInv C_old C_new ∧ LeftInvOn JInv J C_new ∧ LeftInvOn J JInv C_old ∧
          (∀ y ∈ C_new, c y ≠ 0 ∧ ∀ v, h2Alpha (J y) (fderiv ℂ J y v) = c y * h2Alpha y v) ∧
          (∀ y ∈ C_old, ∀ v,
            h2Alpha (JInv y) (fderiv ℂ JInv y v) = (c (JInv y))⁻¹ * h2Alpha y v) ∧
          (∀ x ∈ W, ∀ u ∈ V_old, AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) i ∧ Y x u ∈ C_old) ∧
          AnalyticOnNhd ℂ (fun p : MPt × H3ModQ => qOf p.1 p.2) (W ×ˢ V_old) ∧
          AnalyticOnNhd ℂ U (W ×ˢ V_new) ∧ AnalyticOnNhd ℂ f (W ×ˢ V_new) ∧
          (∀ x ∈ W, qOf x u₀ ∈ V_new) ∧
          (∀ x ∈ W, ∀ q ∈ V_new, U (x,q) ∈ V_old ∧ qOf x (U (x,q)) = q ∧
            Γ x q ∈ C_new ∧ JInv (Y x (U (x,q))) = Γ x q ∧ J (Γ x q) = Y x (U (x,q))) ∧
          (∀ x ∈ W, ∀ u ∈ V_old, qOf x u ∈ V_new →
            U (x,qOf x u) = u ∧ JInv (Y x u) = Γ x (qOf x u)) ∧
          (∀ q ∈ V_new, f (x₀,q) = 0 ∧ U (x₀,q) = q + u₀) ∧
          ∀ R : ℝ, 0 < R →
            ∃ (D : Set ℂ) (Ω : Set MPt),
              IsOpen D ∧ Metric.closedBall (0 : ℂ) R ⊆ D ∧ IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
              (∀ a ∈ D, ∀ μ ∈ Ω, x₀ + a • μ ∈ W) ∧
              AnalyticOnNhd ℂ (fun p : ℂ × MPt × H3ModQ => f (x₀ + p.1 • p.2.1,p.2.2))
                (D ×ˢ Ω ×ˢ V_new) ∧
              ∀ a ∈ Metric.closedBall (0 : ℂ) R, ∀ q ∈ V_new,
                f (x₀ + a • (0 : MPt),q) = f (x₀,q)

end ProjectiveTwistorEinsteinGerms.Cards

end
