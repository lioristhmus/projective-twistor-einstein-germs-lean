module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

/-- A nonempty test of the projective entry, on the entire amplitude disk.
The same charts and family recover the flat germ, including at zero and
at one.  The latter comparison is to the actual point selection. -/
def T_9_12_flat_projective_family_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasSameRootedIndependentCounit P pick →
    HasSameRootedRetainedIndependentCounitProjective P pick →
    HasGeneratedProjectiveReturnV4 src →
    ∃ δ ρ : ℝ, let a := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ)
      IsDoubleChiralZeroInput (germInput 0 flatMetricField δ ρ) ∧
      ∃ (ha : IsGenerationInput a) (u : SameSourceAnalyticRequest P a)
        (v : SameSourceOverlapRequest u.Tc) (hp : (0 : GenerationParam 0) ∈ pick.domain a ha u v)
        (W : Set (GenerationParam 0)) (Tin : ℝ) (n m : ℕ) (α : Type) (fin : Fintype α)
        (Δ : ConditionedDiagramData 0 Empty Empty Empty Empty)
        (O : GenerationParam 0 → ℂ → IndependentOperatorTuple (Fin n)),
        letI := fin
        let a₀ := {a with base := W}
        let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
        let L := fun p t => t * a.label p
        1 < Tin ∧ (0 : GenerationParam 0) ∈ W ∧ IsGenerationInput a₀ ∧
        IsConditionedFiniteDiagram a₀ Tin Δ ∧
        ∃ G : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := Fin m)
            a₀ Tin 1 Δ L O sites,
          IsH1SeparatedAtRetainedIncidenceV1Projective G ∧
          ∃ (J : Set ℂ) (r : ℝ) (g : ℂ → MetricField),
            IsOpen J ∧ closedBall (0 : ℂ) 1 ⊆ J ∧ J ⊆ ball 0 Tin ∧ 0 < r ∧
            (∀ i j, AnalyticOnNhd ℂ (fun x : ℂ × MPt => g x.1 x.2 i j)
              (J ×ˢ ball (0 : MPt) r)) ∧
            (∀ z ∈ closedBall (0 : ℂ) 1, ((0,z),(0 : MPt)) ∈ G.base.pointCore ∧
              IsIndependentOperatorObjectV2 0 (O 0 z) ∧
              CalibratedAffineRecovers (opToCalibratedAffine (O 0 z)) (g z) ∧
              IsMarkedEinsteinGerm 0 (g z) ∧ FixedMarkIsometric (g z) flatMetricField) ∧
            HasGeneratedFibreReturnV4 0 (pick.operator a ha u v 0 hp) (O 0 1) (g 1)

end ProjectiveTwistorEinsteinGerms.Cards
end
