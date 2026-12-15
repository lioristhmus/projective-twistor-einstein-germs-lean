module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_metric_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology Matrix

/-- Theorem 9.12 and J.6. At amplitude one, regeneration from the two
complete records of a marked family gives its normal metric and radial
frame throughout the common ball, including all joint finite jets.
The given chart and its inverse realize the two marked isometries.
Every such isometry agrees with the corresponding chart as a germ with
all point jets. No regularity of a choice of isometries is required. -/
def T_9_12_mixed_normal_window_v1 : Prop :=
  ∀ {k ℓ : ℕ} {P : GenerationPresentation} {a : GenerationInput ℓ}
    {W : CartanGenerationWitness ℓ} {Ω : Set (H1PassiveParameterV1 k)}
    {Λ : H1PassiveParameterV1 k → ℂ} {r d s w : ℝ}
    {G N E : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ ψ : H1PassiveParameterV1 k × Point → Point}
    (A : GenerationParam ℓ → H1PassiveParameterV1 k),
    IsGenerationInput a → IsCartanGenerationWitness P a W →
    Thm912ComplexNormalWindowV1 Ω Λ r d s w G N E φ ψ →
    (∀ q ∈ Ω, IsMarkedEinsteinGerm (Λ q) (fun x => G (q, x))) →
    AnalyticOnNhd ℂ A a.base →
    (∀ p ∈ a.base, A p ∈ Ω ∧ a.label p = Λ (A p) ∧
      generationPlus (a.input p) = germPlusRecord (Λ (A p)) (fun x => G (A p, x)) ∧
      generationMinus (a.input p) = germMinusRecord (Λ (A p)) (fun x => G (A p, x))) →
    let b := min W.radius d
    0 < b ∧ ∀ p ∈ a.base,
      let g : MetricField := fun x => G (A p, x)
      let h : MetricField := fun x => N (A p, x)
      let e : MetricField := fun x => E (A p, x)
      let f := fun x => φ (A p, x)
      let u := fun x => ψ (A p, x)
      EqOn (W.metric p 1) h (Metric.ball 0 b) ∧
      EqOn (W.frame p 1) e (Metric.ball 0 b) ∧
      Thm912MatrixGermJetsV1 (W.metric p 1) h ∧
      Thm912MatrixGermJetsV1 (W.frame p 1) e ∧
      IsFixedMarkIsometryVia f (W.metric p 1) g ∧
      IsFixedMarkIsometryVia u g (W.metric p 1) ∧
      (∀ η, IsFixedMarkIsometryVia η (W.metric p 1) g → Thm912MarkedGermJetsV1 η f) ∧
      (∀ ξ, IsFixedMarkIsometryVia ξ g (W.metric p 1) → Thm912MarkedGermJetsV1 ξ u) ∧
      ∀ x ∈ Metric.ball (0 : Point) b, ∀ i j n,
        h5JetEq n (p, x) (fun z => W.metric z.1 1 z.2 i j)
          (fun z => N (A z.1, z.2) i j) ∧
        h5JetEq n (p, x) (fun z => W.frame z.1 1 z.2 i j)
          (fun z => E (A z.1, z.2) i j)

end ProjectiveTwistorEinsteinGerms.Cards
end
