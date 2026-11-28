module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

/-- Once the exact normalized contact law reads each scalar multiplier on its
actual overlap, its amplitude coefficients are determined by the stored
point map and its spatial differential. The stored inverse is read at the
same source argument. -/
def T_6_3_stored_interchart_multiplier_jets_of_contact_germs : Prop :=
  ∀ (N : ℕ), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (Z : ℂ → StoredRayTuple ℂ), ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (let A := fun u : ℂ × P9Pt => storedPoint (Y u.1) i j u.2
    let B := fun u : ℂ × P9Pt => storedPoint (Z u.1) i j u.2
    let e₀ : P9Pt := Pi.single 0 1
    let q := fun (M : ℂ × P9Pt → P9Pt) ε =>
      k5AlphaCLM (M (ε,z)) (fderiv ℂ (fun w => M (ε,w)) z e₀)
    AnalyticAt ℂ A (0,z) → AnalyticAt ℂ B (0,z) →
    (∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => A (ε,w)) = jetTruncVec N (fun ε => B (ε,w))) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Y ε (.multiplier i j false) z = q A ε ∧
      Y ε (.multiplier i j false) z * Y ε (.multiplier i j true) z = 1) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Z ε (.multiplier i j false) z = q B ε ∧
      Z ε (.multiplier i j false) z * Z ε (.multiplier i j true) z = 1) →
    ∀ inv : Bool, jetTrunc N (fun ε => Y ε (.multiplier i j inv) z) =
      jetTrunc N (fun ε => Z ε (.multiplier i j inv) z))

end ProjectiveTwistorEinsteinGerms.Cards
