module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Appendix D.8 Master Schwarzian–Ricci Identity and Independent Einstein Recognition (`T_5_7_d78_schwarzian_ricci_einstein_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving the second half of the
non-circular Appendix D.7–D.8 geometric bridge on an independent `CalibratedAffineTuple ι`:

1. **Master Schwarzian–Ricci Identity along EVERY `IsTangentSkyGraph`**:
   For any `CalibratedAffineTuple ι` satisfying `IsSkyIncidence`, `IsCalibratedAffineSkyLift`,
   and recovering `g` (`CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric`), there is a
   neighborhood `W ∈ 𝓝 (0 : MPt)` such that:
   - along every `IsTangentSkyGraph`, `tauRay` is analytic with `deriv tauRay u0 ≠ 0` and
     `scalarSchwarzian tauRay u0 - 2 * opticalPotential Sgr u0 = -Ric_g(γ u0)(γ' u0, γ' u0)`;
   - for every `x ∈ W` and every nonzero `g x`-null vector `k`, there exists a regular
     `IsTangentSkyGraph` through `(x, lam • k)` (`lam ≠ 0`).
2. **Independent Einstein Recognition (Definition 5.6 → `𝔈_Λ`, all `Λ : ℂ`, including `Λ = 0`)**:
   `IsCalibratedAffineObject Λ C → (∃ g, CalibratedAffineRecovers C g ∧ IsMarkedEinsteinGerm Λ g) ∧
     ∀ g, CalibratedAffineRecovers C g → IsMarkedEinsteinGerm Λ g`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix

def T_5_7_d78_schwarzian_ricci_einstein_v1 : Prop :=
  -- (1) Master Schwarzian–Ricci identity & existence of tangent-sky graphs along every null ray
  (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      ∀ g : MetricField, CalibratedAffineRecovers C g → g 0 = FixedTangent.metric →
        ∃ W ∈ 𝓝 (0 : MPt),
          (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
            IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            ∀ u0 ∈ D, gamma u0 ∈ W →
              AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
              scalarSchwarzian tauRay u0 - 2 * opticalPotential Sgr u0 =
                -metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
                  (gamma u0))) (deriv gamma u0) (deriv gamma u0)) ∧
          (∀ x ∈ W, ∀ k : MPt, k ≠ 0 → metricPair (g x) k k = 0 →
            ∃ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ) (lam : ℂ),
              lam ≠ 0 ∧ (0 : ℂ) ∈ D ∧ gamma 0 = x ∧ deriv gamma 0 = lam • k ∧
              IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr)) ∧
  -- (2) Independent Einstein recognition from Definition 5.6 (all Λ : ℂ, including Λ = 0)
  (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
      (∃ g : MetricField, CalibratedAffineRecovers C g ∧ IsMarkedEinsteinGerm Λ g) ∧
      ∀ g : MetricField, CalibratedAffineRecovers C g → IsMarkedEinsteinGerm Λ g)

end ProjectiveTwistorEinsteinGerms.Cards

end
