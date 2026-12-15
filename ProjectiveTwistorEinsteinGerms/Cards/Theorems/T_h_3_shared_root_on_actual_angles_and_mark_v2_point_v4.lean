module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- Read the same calibrated physical-label root in each of the three moving
angular charts, retaining the open angular domain `Vnew`, the `Rcal.base`
inclusion, and the explicit holomorphic nonvanishing `Rcal.squareCoord` frame
calibration on `Z × Vnew`, together with the angular Jacobian square formula
and the cocycle product at the mark on any bounded closed time disc. -/
def T_h_3_shared_root_on_actual_angles_and_mark_v2_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsH3PointAlgebroidV4 Lam O →
    ∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
      ∀ x ∈ W₀, ∀ (Rcal : H3GeometricRootV4 O) (β : P1P1Chart) (u : H3ModQ)
        (I : Fin 3 → ι) (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)),
        h3PointSkyDataV4 O x → x ∈ Rcal.base →
        (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧
          (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
        (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0,u 1), (1 : ℂ)) ∈ O.modDom x (I a)) →
        ∃ (Z : Set MPt) (V Vnew : Set H3ModQ) (F : Fin 3 → MPt × H3ModQ → ℂ),
          let angle := fun a (p : MPt × H3ModQ) => ((G a).point p.1 p.2).2.1
          let label := fun a (p : MPt × H3ModQ) => (p.1,(G a).U p)
          let oldAngle := fun a (p : MPt × H3ModQ) =>
            p1p1Coord β (O.modPatch (I a)) (((G a).U p) 0, ((G a).U p) 1)
          let χ := fun a b z q => angle b (label a (z,q))
          let root := fun a b (p : MPt × H3ModQ) =>
            O.rootTrans (I a) (I b) p.1 β.1 β.2 (p.2 0,p.2 1)
          let c := fun a b (p : MPt × H3ModQ) =>
            root a b p * F b (p.1,angle b p) / F a (p.1,angle a p)
          let r := fun a b p => c a b (label a p)
          IsOpen Z ∧ x ∈ Z ∧ Z ⊆ Rcal.base ∧ IsOpen V ∧ u ∈ V ∧ IsOpen Vnew ∧ (0 : H3ModQ) ∈ Vnew ∧
          (∀ a, AnalyticOnNhd ℂ (F a) (Z ×ˢ Vnew) ∧
            (∀ p ∈ Z ×ˢ V, angle a p ∈ Vnew) ∧
            ∀ p ∈ Z ×ˢ Vnew, F a p ≠ 0 ∧
              F a p ^ 2 * Rcal.squareCoord p.1 (I a) (oldAngle a p) *
                (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a (p.1, v), 1)) p.2).det = 1) ∧
          (∀ p ∈ Z ×ˢ V, c 0 1 p * c 1 2 p = c 0 2 p) ∧
          (∀ a b, ∀ P : Set (MPt × H3ModQ), P ⊆ (G a).W ×ˢ (G a).VNew →
            MapsTo (label a) P (Z ×ˢ V) → AnalyticOnNhd ℂ (r a b) P) ∧
          (∀ a b (z : MPt) (q : H3ModQ),
            label a (z,q) ∈ Z ×ˢ V →
            z ∈ (G a).W → z ∈ (G b).W → q ∈ (G a).VNew →
            (G a).U (z,q) ∈ (G b).VOld → χ a b z q ∈ (G b).VNew →
            r a b (z,q) ≠ 0 ∧ (r a b (z,q)) ^ 2 = (g2JacQ (χ a b z) q).det) ∧
          (∀ z, (z,u) ∈ Z ×ˢ V →
            (∀ a, (G a).U (z,angle a (z,u)) = u) ∧
            (∀ a b, r a b (z,angle a (z,u)) ≠ 0) ∧
            r 0 1 (z,angle 0 (z,u)) * r 1 2 (z,angle 1 (z,u)) =
              r 0 2 (z,angle 0 (z,u))) ∧
          ∀ (H : Fin 3 → Set H3ModQ), (∀ a, IsOpen (H a) ∧ 0 ∈ H a) →
            ∀ R : ℝ, 0 < R →
            ∃ Ω : Set MPt, IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
              ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ μ ∈ Ω,
                x + t • μ ∈ Z ∧ ∀ a, angle a (x + t • μ,u) ∈ H a

end ProjectiveTwistorEinsteinGerms.Cards
