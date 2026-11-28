module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalEinstein
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalGermUniqueness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open Spinor HighestCurvature FiniteCurvature TensorCurvature
open ActualFullRiemannJets ActualMetricCovariantSlotCommutator
open ActualPointMarkedScalarProjection FormalOriginalCompletedCurvature
open FormalNormalMetric FormalParallelRicci
open scoped BigOperators Topology Matrix

def T_a_4_formal_marked_normal_uniqueness : Prop :=
  (∀ (R : Type) [CommRing R] [Algebra ℂ R] (U : FreeLists R) (Λ : R),
    ∃! g : Metric R, IsMarkedMetric g ∧ GeodesicNormal g ∧ HasCompletedCurvature g U Λ) ∧
  (∀ (R : Type) [CommRing R] [Algebra ℂ R] (U : FreeLists R) (Λ : R) (g : Metric R),
    IsMarkedMetric g → GeodesicNormal g → HasCompletedCurvature g U Λ →
      ∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c) ∧
  (∀ (g h : MetricField) (Λ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) →
    (∀ i j, AnalyticAt ℂ (fun x => h x i j) 0) →
    (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) →
    (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i) →
    g 0 = metric → h 0 = metric →
    (∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c) →
    (∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c = Λ * h x b c) →
    (∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0) →
    (∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0) →
    (∀ r, sourceProjection r Λ
      (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet g) 0) =
      sourceProjection r Λ (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0)) →
    g =ᶠ[𝓝 0] h)

end ProjectiveTwistorEinsteinGerms.Cards
