module

public import Mathlib.Topology.MetricSpace.Thickening
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- A common closed spatial buffer, uniform on an open parameter parent,
retains the compact graph cores of all specified finite itineraries. Each
step uses the actual stored contact and homogeneous phase transition at its
assigned time. -/
def T_9_7_stored_compact_phase_paths_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ R : ℝ, 1 < R → R < B.Tc →
    ∃ (Ω : Set (GenerationParam k)) (O : K5Chart → K5Chart → Set P9Pt),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      (∀ i j, IsOpen (O i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ O i j) ∧
      (∀ i j p₀, p₀ ∈ Ω → Set.EqOn
        (f1ContactSymplect (storedPoint (B.Y p₀ 0) i j) (B.Y p₀ 0 (.multiplier i j false)))
        (f1ContactSymplect (k5Transition i j) (k5Multiplier i j))
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ O i j}) ∧
      ∀ (E γ χ : Type) [TopologicalSpace E] [Fintype γ] [Fintype χ]
        (C : Set E) (p : E → GenerationParam k) (τ : χ → E → ℂ),
        IsCompact C → Continuous p → (∀ b, Continuous (τ b)) →
        Set.MapsTo p C a.retained → (∀ b, Set.MapsTo (τ b) C (Metric.ball 0 R)) →
        ∀ (J : Set K5Chart) (i₀ : J) (path : γ → List (J × χ)) (V : γ → J → Set P9Pt),
          let C₀ := {z : P9Pt | CompactModelSky z ∧ ∀ j : J, CompactModelSkyOverlap i₀.1 j.1 z}
          (∀ b j, IsOpen (V b j) ∧ Set.MapsTo (k5Transition i₀.1 j.1) C₀ (V b j)) →
          let D := p ⁻¹' Ω ∩ ⋂ b, (τ b) ⁻¹' Metric.ball (0 : ℂ) R
          let A := fun (i j : J) (b : χ) (e : E) (z : P9Pt) =>
            storedPoint (B.Y (p e) (τ b e)) i.1 j.1 z
          let L := fun (i j : J) (b : χ) (e : E) (q : F1PhasePt) =>
            f1ContactSymplect (A i j b e) (B.Y (p e) (τ b e) (.multiplier i.1 j.1 false)) q
          let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
          let contactDomain := fun (b : γ) (l : List (J × χ)) => l.foldr
            (fun edge (next : J → Set (E × P9Pt)) i =>
              (D ×ˢ O i.1 edge.1.1) ∩ (fun x => (x.1, A i edge.1 edge.2 x.1 x.2)) ⁻¹' next edge.1)
            (fun j => D ×ˢ V b j)
          let phaseDomain := fun (b : γ) (l : List (J × χ)) => l.foldr
            (fun edge (next : J → Set (E × F1PhasePt)) i =>
              ((D ×ˢ tube (O i.1 edge.1.1)) ∩
                {x | f1PhaseToContact x.2 ∈ (B.ray (p x.1) (τ edge.2 x.1)).2.1 i.1 edge.1.1}) ∩
              (fun x => (x.1, L i edge.1 edge.2 x.1 x.2)) ⁻¹' next edge.1)
            (fun j => D ×ˢ tube (V b j))
          ∃ (G : Set E) (δ : ℝ), IsOpen G ∧ C ⊆ G ∧ G ⊆ D ∧ 0 < δ ∧
            ∀ b,
              G ×ˢ Metric.cthickening δ C₀ ⊆ contactDomain b (path b) i₀ ∧
              G ×ˢ tube (Metric.cthickening δ C₀) ⊆ phaseDomain b (path b) i₀

end ProjectiveTwistorEinsteinGerms.Cards

end
