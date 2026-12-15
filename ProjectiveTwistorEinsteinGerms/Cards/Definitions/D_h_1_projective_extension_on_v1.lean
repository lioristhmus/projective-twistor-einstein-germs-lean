module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual region of the projective-extension clause of Definition 5.6. The
point test is on the incidence base, and the graph, affine cut, and optical
solution pair are those of the same object. -/
def h1ProjectiveExtensionOn {ι : Type} (C : CalibratedAffineTuple ι) (W : Set MPt) : Prop :=
  ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
    (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
    IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
    let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
    let kappa : ℂ → ℂ := opticalPotential Sgr
    ∀ u0 ∈ D, gamma u0 ∈ W →
      AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
      scalarSchwarzian tauRay u0 = 2 * kappa u0 ∧
      ∀ y1 y2 : ℂ → ℂ,
        IsRayOpticalSolution kappa D y1 → IsRayOpticalSolution kappa D y2 →
        y1 u0 ≠ 0 → y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0 ≠ 0 →
        IsProjectiveAffineExtension tauRay (fun u => y2 u / y1 u) u0

end ProjectiveTwistorEinsteinGerms.Cards

end
