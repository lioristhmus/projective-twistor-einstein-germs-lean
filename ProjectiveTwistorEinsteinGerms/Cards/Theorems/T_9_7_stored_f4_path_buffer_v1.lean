module

public import Mathlib.Topology.MetricSpace.Thickening
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Uniform actual double through quadruple contact paths and the fractional
forward/inverse path needed by F.4, with the same fixed zero reference. -/
def T_9_7_stored_f4_path_buffer_v1 : Prop :=
  ∀ {n : ℕ} (P : GenerationPresentation) (a : GenerationInput n)
    (W : CartanGenerationWitness n) (B : AnalyticGenerationNormalization n) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < B.Tc →
    let A := fun (i j : K5Chart) (p : GenerationParam n) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
    ∃ (Ω : Set (GenerationParam n)) (O : K5Chart → K5Chart → Set P9Pt),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      (∀ i j, IsOpen (O i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ O i j) ∧
      (∀ i j p, p ∈ Ω → Set.EqOn (A i j p 0) (A₀ i j) (tube (O i j))) ∧
      ∀ (i j k l : K5Chart) (V : K5Chart → Set P9Pt),
        let J : Set K5Chart := {i,j,k,l}
        let C₀ := {z : P9Pt | CompactModelSky z ∧ ∀ v : J, CompactModelSkyOverlap i v.1 z}
        (∀ v ∈ J, IsOpen (V v) ∧ Set.MapsTo (k5Transition i v) C₀ (V v)) →
        ∃ (Ω₀ : Set (GenerationParam n)) (δ : ℝ),
          IsOpen Ω₀ ∧ a.retained ⊆ Ω₀ ∧ Ω₀ ⊆ Ω ∧ 0 < δ ∧
          ∀ p ∈ Ω₀, ∀ s ∈ closedBall (0 : ℂ) Rs, ∀ ε ∈ closedBall (0 : ℂ) Re,
          ∀ σ ∈ Icc (0 : ℝ) 1, ∀ q ∈ tube (Metric.cthickening δ C₀),
            let t := s * ε
            let t' := ((1 - σ : ℝ) : ℂ) * s * ε
            let In := fun (u v : K5Chart) (b : ℂ) (x : F1PhasePt) =>
              x ∈ tube (O u v) ∧ f1PhaseToContact x ∈ (B.ray p b).2.1 u v
            let qj := A i j p t q
            let qk := A j k p t qj
            let q₁ := A i j p t' q
            let q₂ := A₀ j i q₁
            let q₃ := A₀ i j q₂
            In i j t q ∧ In j k t qj ∧ In k l t qk ∧
            qj ∈ tube (V j) ∧ qk ∈ tube (V k) ∧ A k l p t qk ∈ tube (V l) ∧
            In i j t' q ∧ In j i 0 q₁ ∧ In i j 0 q₂ ∧ In j i t q₃ ∧
            A j i p t q₃ ∈ tube (V i)

end ProjectiveTwistorEinsteinGerms.Cards

end
