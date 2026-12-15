module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_reference_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped BigOperators

/-- The actual geometric parents for F.4, including the two relative flows
over the same outer domain, the fractional forward/inverse composition,
and the five edge tests on one common retained parameter neighborhood.
The oriented principal action equals the stored phase. A reference table
locally analytic over the H.5 phase supplies all five operator domain tests. -/
def T_9_7_stored_f4_geometric_hierarchy_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < B.Tc →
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
    let T := Metric.ball (0 : ℂ) Rs
    let C₂ := fun i j : K5Chart => {z : P9Pt | CompactModelSkyOverlap i j z}
    let C₃ := fun i j l : K5Chart => C₂ i j ∩ C₂ i l
    let C₄ := fun i j l m : K5Chart => C₂ i j ∩ (C₂ i l ∩ C₂ i m)
    ∃ (Ω : Set (GenerationParam k))
      (U_big U_mid U_tgt V_mid V_src O_par O : K5Chart → K5Chart → Set P9Pt)
      (O3_par O3 : K5Chart → K5Chart → K5Chart → Set P9Pt)
      (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set P9Pt),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
      let Q := fun i j => U_tgt i j ∩ V_src j i
      let Edge := fun i j X Y =>
        (∀ p ∈ Ω, EqOn (A i j p 0) (A₀ i j) (tube X)) ∧
        ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) (Rs * Re), ∀ q ∈ tube X,
          f1PhaseToContact q ∈ (B.ray p t).2.1 i j ∧ A i j p t q ∈ tube (Y ∩ Q j i)
      (∀ i j,
        let O_big := tube (U_big i j)
        let O_mid := tube (U_mid i j)
        let O_tgt := tube (U_tgt i j)
        let O_src_big := O_big ∩ (A₀ i j) ⁻¹' tube (V_mid i j)
        let O_src := O_big ∩ (A₀ i j) ⁻¹' tube (V_src i j)
        U_big i j ⊆ B.D.chart i ∧ U_tgt i j ⊆ U_mid i j ∧ U_mid i j ⊆ U_big i j ∧
        O_src ⊆ O_src_big ∧ tube (C₂ i j) ⊆ O_src ∧
        f4IsClassicalTubeFlow T M O_src_big O_mid O_big (H i j) (Φ i j) (Ψ i j) ∧
        f4IsClassicalTubeFlow T M O_src O_tgt O_big (H i j) (Φ i j) (Ψ i j) ∧
        (∀ s ∈ T, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ μ ∈ M, ∀ q ∈ tube (O_par i j),
          Ψ i j s μ (Φ i j (((1 - σ : ℝ) : ℂ) * s) μ q) ∈ O_tgt) ∧
        ∀ s ∈ T, ∀ μ ∈ M,
          MapsTo (Ψ i j s μ) O_src O_mid ∧
          (∀ q ∈ O_tgt, A₀ i j (Φ i j s μ q) = A i j μ.2 (s * μ.1) q) ∧
          (∀ q ∈ tube (V_src i j),
            A₀ j i q ∈ O_src ∧ Ψ i j s μ (A₀ j i q) = A j i μ.2 (s * μ.1) q)) ∧
      (∀ i j, IsOpen (O_par i j) ∧ C₂ i j ⊆ O_par i j ∧
        O_par i j ⊆ B.D.chart i ∧ O_par i j ⊆ Q i j ∧ Edge i j (O_par i j) (B.D.chart j)) ∧
      (∀ i j, IsOpen (O i j) ∧ C₂ i j ⊆ O i j ∧ O i j ⊆ O_par i j ∧ Edge i j (O i j) (O_par j i)) ∧
      (∀ i j l, IsOpen (O3_par i j l) ∧ C₃ i j l ⊆ O3_par i j l ∧
        O3_par i j l ⊆ O_par i j ∧ O3_par i j l ⊆ O_par i l ∧ Edge i j (O3_par i j l) (O j l)) ∧
      (∀ i j l, IsOpen (O3 i j l) ∧ C₃ i j l ⊆ O3 i j l ∧
        O3 i j l ⊆ O3_par i j l ∧ O3 i j l ⊆ O i j ∧ O3 i j l ⊆ O i l ∧
        Edge i j (O3 i j l) (O3_par j l i)) ∧
      (∀ i j l m, IsOpen (O4 i j l m) ∧ C₄ i j l m ⊆ O4 i j l m ∧
        O4 i j l m ⊆ O3 i j l ∧ O4 i j l m ⊆ O3 i l m ∧ O4 i j l m ⊆ O3 i j m ∧
        Edge i j (O4 i j l m) (O3 j l m)) ∧
      let E₀ := fun i j (f : F1PhasePt → ℂ) q => f (A₀ i j q)
      let Act := fun (isFwd : K5Chart → K5Chart → Bool) (i j : K5Chart) (s : ℂ) (μ : E) =>
        f4OrientedClassicalAction isFwd E₀ (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
      (∀ isFwd i j, ∀ s ∈ T, ∀ μ ∈ M, ∀ q ∈ tube (O_par i j), ∀ f,
        Act isFwd i j s μ f q = f (A i j μ.2 (s * μ.1) q)) ∧
      (∀ isFwd i j l, ∀ s ∈ T, ∀ μ ∈ M, ∀ q ∈ tube (O3 i j l), ∀ f,
        Act isFwd i j s μ (Act isFwd j l s μ f) q = Act isFwd i l s μ f q) ∧
      let O_src := fun i j => tube (U_big i j) ∩ (A₀ i j) ⁻¹' tube (V_src i j)
      let O_tgt := fun i j => tube (U_tgt i j)
      ∀ (isFwd : K5Chart → K5Chart → Bool) (φ₀ : K5Chart → K5Chart → F1ZSym → F1ZSym),
        (∀ i j (X Y : Set F1PhasePt), X ⊆ f1ConicSector → Y ⊆ f1ConicSector →
          IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y →
          MapsTo (h5TrialRefPhase i j) Y X →
          f4IsAnalyticLocalOpMap X Y (φ₀ i j) (fun f q => f (h5TrialRefPhase i j q))) →
        (∀ i j, f4EdgeDomainCompat Rs M isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j
          (tube (B.D.chart j)) (tube (O_par i j))) ∧
        (∀ i j, f4EdgeDomainCompat Rs M isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j
          (tube (O_par j i)) (tube (O i j))) ∧
        (∀ i j l, f4EdgeDomainCompat Rs M isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j
          (tube (O j l)) (tube (O3_par i j l))) ∧
        (∀ i j l, f4EdgeDomainCompat Rs M isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j
          (tube (O3_par j l i)) (tube (O3 i j l))) ∧
        ∀ i j l m, f4EdgeDomainCompat Rs M isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j
          (tube (O3 j l m)) (tube (O4 i j l m))

end ProjectiveTwistorEinsteinGerms.Cards

end
