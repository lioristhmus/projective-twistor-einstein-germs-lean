module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalEinstein
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalGermUniqueness

/-!
# The objects of `𝔈_Λ`: marked holomorphic Einstein four-germs (manuscript line 168)

A marked holomorphic Einstein four-germ is represented in the marked coordinates:
the coordinate space is `Point = (SpinIndex × SpinIndex → ℂ)`, so the coordinate
basis at the origin is the fixed spin frame `S ⊗ S'` (the full spin marking), and
the fixed tangent form at the mark is `g 0 = metric` (`η = ε ⊗ ε`). The metric
germ is given by a representative `g : MetricField`; only its germ at `0` enters
(`AnalyticAt` at `0` and `∀ᶠ x in 𝓝 0`). The Einstein condition is
`Ric(g) = Λ g` near the mark, with the actual Ricci trace `a ↦ R(a,b)c`.

Objects are identified by fixed-mark isometry: an analytic map germ `F` with
`F 0 = 0`, derivative the identity at `0` (it preserves the marked tangent and
spin frame, with the identity spin lift) and `F^* h = g` near `0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- `g` represents an object of `𝔈_Λ`: an analytic symmetric metric germ at the mark,
with fixed tangent form `η` at the mark and `Ric(g) = Λ g` near the mark. -/
def IsMarkedEinsteinGerm (Λ : ℂ) (g : MetricField) : Prop :=
  (∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
  (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧
  g 0 = metric ∧
  (∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
    WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
      x b c = Λ * g x b c)

/-- Fixed-mark isometry from the germ of `g` to the germ of `h`: an analytic map germ
fixing the mark, with identity derivative there, pulling `h` back to `g` near the mark. -/
def FixedMarkIsometric (g h : MetricField) : Prop :=
  ∃ F : Point → Point, AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
    HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0 ∧
    ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g

end ProjectiveTwistorEinsteinGerms.Cards
