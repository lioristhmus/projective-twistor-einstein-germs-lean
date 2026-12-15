module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped BigOperators

/-- Both F.4 classical edge flows for every pair of charts, with one passive
neighborhood of the retained set. They share their outer cone, Hamiltonian
and actual inverse. The smaller inverse image lies in the intermediate
target, as required by the parent hierarchy. -/
def T_9_7_stored_two_level_phase_parents_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < B.Tc →
    let A := fun (u v : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) u v) (B.Y p t (.multiplier u v false))
    let reference := fun (u v : K5Chart) => f1ContactSymplect (k5Transition u v) (k5Multiplier u v)
    let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
    let E := ℂ × GenerationParam k
    let T := Metric.ball (0 : ℂ) Rs
    ∃ Ω : Set (GenerationParam k), IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      ∀ i j : K5Chart,
        let Φ := fun (s : ℂ) (μ : E) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
        let Ψ := fun (s : ℂ) (μ : E) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
        let ψ := fun (x : ℂ × E × F1PhasePt) => Φ x.1 x.2.1 x.2.2
        let H := fun (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
          ((Φ s μ q).2 r * (fderiv ℂ ψ (s, μ, q) (1, 0, 0)).1 r)
        let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
        ∃ U_big U_mid U_tgt V_mid V_src : Set P9Pt,
          (∀ U ∈ ({U_big, U_mid, U_tgt} : Set (Set P9Pt)),
            IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U) ∧
          (∀ V ∈ ({V_mid, V_src} : Set (Set P9Pt)),
            IsOpen V ∧ {z | CompactModelSkyOverlap j i z} ⊆ V) ∧
          U_tgt ⊆ U_mid ∧ U_mid ⊆ U_big ∧ V_src ⊆ V_mid ∧
          let O_big := tube U_big
          let O_src_big := O_big ∩ (reference i j) ⁻¹' tube V_mid
          let O_src := O_big ∩ (reference i j) ⁻¹' tube V_src
          let O_mid := tube U_mid
          let O_tgt := tube U_tgt
          O_src ⊆ O_src_big ∧ tube {z | CompactModelSkyOverlap i j z} ⊆ O_src ∧
          f4IsClassicalTubeFlow T M O_src_big O_mid O_big H Φ Ψ ∧
          f4IsClassicalTubeFlow T M O_src O_tgt O_big H Φ Ψ ∧
          ∀ s ∈ T, ∀ μ ∈ M,
            let S := B.ray μ.2 (s * μ.1)
            IsRayObjectT ((s * μ.1) * a.label μ.2) S ∧
            MapsTo (Ψ s μ) O_src O_mid ∧
            (∀ q ∈ O_big, f1PhaseToContact q ∈ S.2.1 i j ∧
              Φ s μ q = reference j i (A i j μ.2 (s * μ.1) q)) ∧
            (∀ q ∈ O_tgt, reference i j (Φ s μ q) = A i j μ.2 (s * μ.1) q) ∧
            (∀ q ∈ tube V_src, f1PhaseToContact q ∈ S.2.1 j i ∧
              reference j i q ∈ O_src ∧ Ψ s μ (reference j i q) = A j i μ.2 (s * μ.1) q)

end ProjectiveTwistorEinsteinGerms.Cards

end
