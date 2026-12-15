module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped BigOperators Topology

/-- A jointly analytic contact frame map that preserves the contact form through
order N lifts to a jointly analytic, homogeneous phase map preserving the
Liouville form through the same order. Its analytic representative may have
nonzero defects above order N. -/
def T_9_7_finite_contact_liouville_lift_v1 : Prop :=
  ∀ (N : ℕ) (Z : ℂ → P9Pt → P9Pt) (c : ℂ → P9Pt → ℂ) (q : F1PhasePt),
    q ∈ f1ConicSector →
    let z := f1PhaseToContact q
    let F := fun ε => f1ContactSymplect (Z ε) (c ε)
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 p.2) (0, z) →
    c 0 z ≠ 0 →
    (∀ w : P9Pt, jetTrunc N (fun ε => k5Alpha (Z ε z) (fderiv ℂ (Z ε) z w)) =
      jetTrunc N (fun ε => c ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z w)) →
    AnalyticAt ℂ (fun p : ℂ × F1PhasePt => F p.1 p.2) (0, q) ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), F ε q ∈ f1ConicSector) ∧
    (∀ (ε a : ℂ), a ≠ 0 → F ε (q.1, a • q.2) = ((F ε q).1, a • (F ε q).2)) ∧
    ∀ v : F1PhasePt,
      jetTrunc N (fun ε => ∑ i : Fin 3, (F ε q).2 i * (fderiv ℂ (F ε) q v).1 i) =
        algebraMap ℂ (JetAlgebra N) (∑ i : Fin 3, q.2 i * v.1 i)

end ProjectiveTwistorEinsteinGerms.Cards

end
