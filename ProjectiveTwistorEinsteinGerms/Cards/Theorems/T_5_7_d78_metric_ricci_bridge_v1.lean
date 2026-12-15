module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Appendix D.7–D.8 Independent Metric and Geodesic Bridge (`T_5_7_d78_metric_ricci_bridge_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving the first half of the
non-circular Appendix D.7–D.8 geometric bridge on an independent `CalibratedAffineTuple ι`
(NO input metric and NO rank-6 tractor bundle):

1. Unique lifted compact skies on every sky near `0`, and trivial-torsor non-admission
   (`C.a = 0 → ¬ IsCalibratedAffineObject Λ C`).
2. Local biholomorphic inverse `j_A⁻¹` of `(q, τ) : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ` at every
   sky point near `0`.
3. Existence and germ uniqueness of the derived analytic symmetric nondegenerate metric germ `g`
   (`CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric`) from the contact-Kodaira /
   vertical-derivative pairing `affineVerticalPairing`.
4. Every `τ`-linear `q`-fiber (`tauRay u = tau0 + lam * (u - u0)`, `lam ≠ 0`) is an affinely
   parametrized null geodesic of `g`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_5_7_d78_metric_ricci_bridge_v1 : Prop :=
  -- (1) Lifted sky uniqueness and trivial-torsor non-admission
  (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
      (∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ,
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1 →
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2 →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i) ∧
      (C.a = (fun _ _ _ => 0) →
        ∀ Λ : ℂ, ¬ IsCalibratedAffineObject Λ C)) ∧
  -- (2) Local biholomorphic inverse `j_A⁻¹`
  (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
        let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
        let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
        (∀ k : Fin 5, AnalyticAt ℂ (fun y => q y k) (x, z)) ∧
        AnalyticAt ℂ tauF (x, z) ∧
        ∃ e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ),
          (x, z) ∈ e.source ∧ (∀ y, e y = jA y) ∧
          ContDiffAt ℂ 2 e (x, z) ∧ ContDiffAt ℂ 2 e.symm (jA (x, z)) ∧
          (∀ p : Index, AnalyticAt ℂ (fun u => (e.symm u).1 p) (jA (x, z))) ∧
          AnalyticAt ℂ (fun u => (e.symm u).2.1) (jA (x, z)) ∧
          AnalyticAt ℂ (fun u => (e.symm u).2.2) (jA (x, z))) ∧
  -- (3) Existence and germ uniqueness of the derived analytic metric `g`
  (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
          ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u) →
      (∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric) ∧
      (∀ g1 g2 : MetricField, CalibratedAffineRecovers C g1 → CalibratedAffineRecovers C g2 →
        g1 =ᶠ[𝓝 (0 : MPt)] g2)) ∧
  -- (4) Every τ-linear q-fiber is an affinely parametrized null geodesic of `g`
  (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      ∀ g : MetricField, CalibratedAffineRecovers C g →
      ∀ᶠ x0 in 𝓝 (0 : MPt),
        ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
          (D : Set ℂ) (u0 : ℂ),
          IsOpen D → u0 ∈ D → gamma u0 = x0 →
          DifferentiableOn ℂ gamma D → DifferentiableOn ℂ z D →
          (∀ u ∈ D, AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i ∧
            atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc) →
          ∀ lam : ℂ, lam ≠ 0 →
            (∀ u ∈ D, C.tau (gamma u) ab1 ab2 (z u) i = C.tau (gamma u0) ab1 ab2 (z u0) i + lam * (u - u0)) →
            metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 ∧
            HasDerivAt (deriv gamma)
              (-christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0)) u0)

end ProjectiveTwistorEinsteinGerms.Cards

end
