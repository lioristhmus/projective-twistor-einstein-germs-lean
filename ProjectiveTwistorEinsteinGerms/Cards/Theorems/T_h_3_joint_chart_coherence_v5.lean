module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology Matrix

/-- The analytic pointed pullbacks agree on entire common open balls.
Their inverses and all mixed parameter-point jets, including those of
every jointly analytic read of a pulled-back module, agree there too. -/
def T_h_3_joint_chart_coherence_v5 : Prop :=
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Ω : Set B) (L : B → ℂ) (g h : B → MetricField),
    (∀ b ∈ Ω, IsMarkedEinsteinGerm (L b) (g b) ∧ IsMarkedEinsteinGerm (L b) (h b) ∧
      germPlusRecord (L b) (h b) = germPlusRecord (L b) (g b) ∧
      germMinusRecord (L b) (h b) = germMinusRecord (L b) (g b)) →
    ∀ (U : Set B) (r : ℝ) (F G : B × MPt → MPt),
      IsOpen U → U ⊆ Ω → 0 < r →
      (∀ b ∈ U, IsFixedMarkIsometryVia (fun x => F (b,x)) (g b) (h b)) →
      (∀ y ∈ U ×ˢ ball (0 : MPt) r, AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
        G (y.1, F y) = y.2 ∧ F (y.1, G y) = y.2) →
    ∀ (V : Set B) (s : ℝ) (F' G' : B × MPt → MPt),
      IsOpen V → V ⊆ Ω → 0 < s →
      (∀ b ∈ V, IsFixedMarkIsometryVia (fun x => F' (b,x)) (g b) (h b)) →
      (∀ y ∈ V ×ˢ ball (0 : MPt) s, AnalyticAt ℂ F' y ∧ AnalyticAt ℂ G' y ∧
        G' (y.1, F' y) = y.2 ∧ F' (y.1, G' y) = y.2) →
      ∀ y ∈ (U ∩ V) ×ˢ ball (0 : MPt) (min r s),
        F y = F' y ∧ G y = G' y ∧
        F =ᶠ[𝓝 y] F' ∧ G =ᶠ[𝓝 y] G' ∧
        (∀ n, h5JetEq n y F F' ∧ h5JetEq n y G G') ∧
        ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
          (read : B × MPt → X),
          AnalyticAt ℂ (fun q : B × MPt => read (q.1,F q)) y →
          ∀ n, h5JetEq n y (fun q => read (q.1,F q)) (fun q => read (q.1,F' q))

end ProjectiveTwistorEinsteinGerms.Cards
end
