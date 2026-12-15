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

/-- The actual stored analytic descent with the fixed reference and all
parent inclusions and local reference maps used by its F.7 triple jets. -/
def T_9_7_stored_oriented_analytic_triple_parents_v1 : Prop :=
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
      (O_par O : K5Chart → K5Chart → Set F1PhasePt)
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
      (∀ i j, IsOpen (O_par i j) ∧ f1IsConic (O_par i j) ∧ O_par i j ⊆ f1ConicSector ∧
        IsOpen (O i j) ∧ f1IsConic (O i j) ∧ O i j ⊆ O_par i j) ∧
      (∀ i j p, p ∈ Ω → EqOn (A i j p 0) (A₀ i j) (O_par i j)) ∧
      (∀ i j, MapsTo (A₀ i j) (O_par i j) (tube (B.D.chart j))) ∧
      (∀ i j, MapsTo (A₀ i j) (O i j) (O_par j i)) ∧
      let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
      let U := fun i => tube (B.D.chart i)
      let φ₀ := h5K5RefOp
      let E₀ := fun i j f q => f (A₀ i j q)
      let B_fwd : K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j s μ =>
        f1OfDrop 1 (f1SkewLift (H i j s μ))
      let φ : K5Chart → K5Chart → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j s μ =>
        f4OrientedOverlapMap isFwd φ₀ (fun u v b => B_fwd u v b μ)
          (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
      let B_act : K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j s μ =>
        f4OrientedGen isFwd φ₀ (fun u v b => B_fwd u v b μ)
          (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
      let E_cl : K5Chart → K5Chart → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) :=
        fun i j s μ => f4OrientedClassicalAction isFwd E₀ (fun u v b => Φ u v b μ)
          (fun u v b => Ψ u v b μ) i j s
      let R_tr : K5Chart → K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j l s μ =>
        f4TripleGen (φ i j s μ 1) (φ j l s μ 1) (φ l i s μ 1)
          (B_act i j s μ) (B_act j l s μ) (B_act i l s μ)
      let C : K5Chart → K5Chart → K5Chart → ℂ → E → F1ZSym :=
        fun i j l s μ => f4NegUnitZ (fun b => R_tr i j l b μ) s
      (∀ i j,
        f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) Rs ×ˢ M) (O_par i j)
          (fun x => B_act i j x.1 x.2) ∧
        ∀ s ∈ Metric.ball (0 : ℂ) Rs, ∀ μ ∈ M,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_act i j s μ))
            (f1ZSmul (-1) (B_act i j s μ))) ∧
      f4IsAnalyticRelativeDescent Rs M U O_par O O3_par O3 O4 φ₀ φ B_act C E_cl ∧
      f1IsRefHalfDensityAtlas U O O3 O4 φ₀ E₀ ∧
      (∀ i j l, IsOpen (O3_par i j l) ∧ f1IsConic (O3_par i j l) ∧
        O3_par i j l ⊆ O_par i j ∧ O3_par i j l ⊆ O_par i l) ∧
      (∀ i j, f1IsLocalOpMap (O_par j i) (O i j) (φ₀ i j) (E₀ i j)) ∧
      (∀ i j l, f1IsLocalOpMap (O j l) (O3_par i j l) (φ₀ i j) (E₀ i j)) ∧
      (∀ i j l, f1IsLocalOpMap (O3_par j l i) (O3 i j l) (φ₀ i j) (E₀ i j)) ∧
      (∀ i j l m P, f1ZIsAnalytic m (O_par l i) P →
        f1ZEqOn (O3 i j l) (φ₀ i j (φ₀ j l P)) (φ₀ i l P))

end ProjectiveTwistorEinsteinGerms.Cards

end
