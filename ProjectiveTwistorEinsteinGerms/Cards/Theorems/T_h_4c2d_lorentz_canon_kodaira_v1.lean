module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2a0a: Global Isometry Pullback and Canonical Hit-Chart Kodaira Law
(`T_h_4c2d_lorentz_canon_kodaira_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
packaging the first half of the geometric helpers consumed by `S3.1b2a`:

1. **Global isometry pullback**: `IsFixedMarkIsometryVia φ gN G` extends to the whole analytic ball
   `Metric.ball 0 ρ_N` as a bilinear pullback identity with injective differential `fderiv ℂ φ x`.
2. **Canonical hit-chart Kodaira law**: for any canonical ray realization `(S_can, C_can)` of a
   normal Einstein germ `gN` equipped with hit flow `(F_N, γ_N)`, on a small hit window
   (`‖hitBase c w‖ < r_c`, `‖w 3‖ < 7/4`, `‖w 4‖ < 7/4`) the canonical chart point `(lab.symm c, w)`
   represents `C_can.Q (hitBase c w) c.1 c.2 (hitDir w)`, satisfies
   `skyKod C_can ... u = metricPair (gN (hitBase c w)) (canonDir F_N c w) u` for all `u : MPt`,
   and sends `canonHitAt` pairs to `AtlasSame C_can` pairs.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2a0a: global isometry pullback identity and canonical hit-chart Kodaira law
with hit-overlap compatibility. -/
def T_h_4c2d_lorentz_canon_kodaira_v1 : Prop :=
  -- (1) Global isometry pullback identity & injectivity of fderiv on Metric.ball 0 ρ_N
  (∀ {r_G ρ_N : ℝ} {G gN : MetricField} {φ : Point → Point},
    0 < ρ_N →
    (∀ a b, AnalyticOnNhd ℂ (fun x => G x a b) (Metric.ball 0 r_G)) →
    (∀ a b, AnalyticOnNhd ℂ (fun x => gN x a b) (Metric.ball 0 ρ_N)) →
    (∀ x ∈ Metric.ball (0 : Point) ρ_N, (gN x).det ≠ 0) →
    AnalyticOnNhd ℂ φ (Metric.ball 0 ρ_N) →
    (∀ x ∈ Metric.ball (0 : Point) ρ_N, φ x ∈ Metric.ball 0 r_G) →
    IsFixedMarkIsometryVia φ gN G →
    (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ u v : Point,
      metricPair (G (φ x)) (fderiv ℂ φ x u) (fderiv ℂ φ x v) = metricPair (gN x) u v) ∧
    (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ u : Point, fderiv ℂ φ x u = 0 → u = 0)) ∧
  -- (2) Canonical hit-chart skyKod identification and hit-overlap compatibility
  (∀ {Λ : ℂ} {gN : MetricField} {F_N : Point → Matrix Index Index ℂ}
      {γ_N : Point → Point → ℂ → Point} {ρ_N r_big Tm_N : ℝ}
      {κ : Type} [Fintype κ] {S_can : RayTuple κ} {C_can : CalibratedAffineTuple κ},
    IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N →
    gN 0 = FixedTangent.metric →
    IsRayObjectT Λ S_can → IsCanonicalRayOf Λ gN S_can →
    IsCalibratedAffineObject Λ C_can → CalibratedAffineRecovers C_can gN →
    (match S_can with
      | (U', O', phi', alpha', c', Q', _, _, _, _, _) =>
        (∀ j, C_can.U j ⊆ U' j) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O' (Q' 0 ab1 ab2 z0) j →
          atlasCoord phi' (Q' 0 ab1 ab2 z0) j ∈ C_can.U j) ∧
        C_can.O = (fun i j => O' i j ∩ C_can.U i ∩ (phi' i j) ⁻¹' C_can.U j) ∧
        C_can.phi = phi' ∧ C_can.alpha = alpha' ∧ C_can.c = c' ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi' (C_can.Q x ab1 ab2 z) (Q' x ab1 ab2 z))) →
    ∃ (lab : κ ≃ Bool × Bool) (r_c : ℝ), 0 < r_c ∧ r_c ≤ r_big ∧
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_c → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
        w ∈ C_can.U (lab.symm c) ∧
        AtlasSame C_can.O C_can.phi (lab.symm c, w) (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)) ∧
        ∀ u : MPt,
          skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w) u c.1 c.2 (hitDir w) (lab.symm c) =
            metricPair (gN (hitBase c w)) (canonDir F_N c w) u) ∧
      (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_c → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
        ‖hitBase d w'‖ < r_c → ‖w' 3‖ < 7 / 4 → ‖w' 4‖ < 7 / 4 →
        (∃ s τ : ℂ, canonHitAt F_N γ_N Tm_N (hitBase c w) (canonDir F_N c w) d w' s τ) →
        AtlasSame C_can.O C_can.phi (lab.symm c, w) (lab.symm d, w')))

end ProjectiveTwistorEinsteinGerms.Cards

end
