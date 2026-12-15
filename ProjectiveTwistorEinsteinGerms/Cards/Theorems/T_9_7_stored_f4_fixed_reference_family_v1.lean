module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped BigOperators

/-- The original stored overlap family, with the single H.5 reference
table, supplies the full analytic F.4 input on the actual fixed parents
retaining the double, triple and quadruple sky cores and the exact
principal action of the stored phase. -/
def T_9_7_stored_f4_fixed_reference_family_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < B.Tc →
    ∀ isFwd : K5Chart → K5Chart → Bool,
    (∀ i j, i ≠ j → isFwd i j = !isFwd j i) → (∀ i, isFwd i i = false) →
    let E := ℂ × GenerationParam k
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let A₀ := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let Φ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
    let Ψ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
    let H := fun i j (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
      (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × E × F1PhasePt => Φ i j x.1 x.2.1 x.2.2)
        (s, μ, q) (1, 0, 0)).1 r
    let tube := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
    let C₂ := fun i j : K5Chart => {z : P9Pt | CompactModelSkyOverlap i j z}
    let C₃ := fun i j l : K5Chart => C₂ i j ∩ C₂ i l
    let C₄ := fun i j l m : K5Chart => C₂ i j ∩ (C₂ i l ∩ C₂ i m)
    ∃ (Ω : Set (GenerationParam k))
      (O_big O_src_big O_src O_mid O_tgt O_par O : K5Chart → K5Chart → Set F1PhasePt)
      (O3_par O3 : K5Chart → K5Chart → K5Chart → Set F1PhasePt)
      (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set F1PhasePt),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      (∀ i j, tube (C₂ i j) ⊆ O i j) ∧
      (∀ i j l, tube (C₃ i j l) ⊆ O3 i j l) ∧
      (∀ i j l m, tube (C₄ i j l m) ⊆ O4 i j l m) ∧
      (∀ i j, ∀ s ∈ Metric.ball (0 : ℂ) Rs, ∀ μ ∈ Metric.ball (0 : ℂ) Re ×ˢ Ω,
        ∀ q ∈ O_par i j,
          f1PhaseToContact q ∈ (B.ray μ.2 (s * μ.1)).2.1 i j ∧
          ∀ f : F1PhasePt → ℂ,
            f4OrientedClassicalAction isFwd (fun u v g w => g (A₀ u v w))
              (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s f q =
              f (A i j μ.2 (s * μ.1) q)) ∧
      f4IsBoundedContactOverlapFamily Rs (Metric.ball 0 Re ×ˢ Ω) isFwd (fun i => tube (B.D.chart i))
        O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 h5K5RefOp
        (fun i j f q => f (A₀ i j q)) H Φ Ψ

end ProjectiveTwistorEinsteinGerms.Cards

end
