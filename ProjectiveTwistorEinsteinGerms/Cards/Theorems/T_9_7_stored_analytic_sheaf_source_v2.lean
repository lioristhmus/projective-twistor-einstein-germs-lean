module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped BigOperators

/-- One choice of the actual F.6 parents, with the original affine
readout and a single sheaf descent on those parents with the actual
triple and quadruple units. -/
def T_9_7_stored_analytic_sheaf_source_v2 : Prop :=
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
      let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
      let U := fun i => tube (B.D.chart i)
      let T := Metric.ball (0 : ℂ) Rs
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
      let E_cl : K5Chart → K5Chart → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun i j s μ =>
        f4OrientedClassicalAction isFwd E₀ (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
      let R_tr : K5Chart → K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j l s μ =>
        f4TripleGen (φ i j s μ 1) (φ j l s μ 1) (φ l i s μ 1)
          (B_act i j s μ) (B_act j l s μ) (B_act i l s μ)
      let C : K5Chart → K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j l s μ =>
        f4NegUnitZ (fun b => R_tr i j l b μ) s
      (∀ i j, tube (C₂ i j) ⊆ O i j) ∧
      (∀ i j l, tube (C₃ i j l) ⊆ O3 i j l) ∧
      (∀ i j l m, tube (C₄ i j l m) ⊆ O4 i j l m) ∧
      f4IsBoundedContactOverlapFamily Rs M isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ₀ E₀ H Φ Ψ ∧
      ((1 : ℂ) ∈ T ∧ f4IsAnalyticRelativeDescent Rs M U O_par O O3_par O3 O4 φ₀ φ B_act C E_cl) ∧
      (∀ i j, ∀ s ∈ T, ∀ μ ∈ M, ∀ q ∈ O_par i j,
        f1PhaseToContact q ∈ (B.ray μ.2 (s * μ.1)).2.1 i j ∧
        A i j μ.2 (s * μ.1) q ∈ U j ∧
        ∀ f : F1PhasePt → ℂ, E_cl i j s μ f q = f (A i j μ.2 (s * μ.1) q)) ∧
      (∀ i j, ∀ s ∈ T, ∀ μ ∈ M,
        let Y := B.Y μ.2 (s * μ.1)
        let c := Y (.multiplier i j false)
        let b := fun z => -c z * (storedAffine Y i j (z, 0)).2
        let X := storedPoint Y i j
        let Hg := f1UnitOfNeg1 (f1InvHomLift b)
        f1ZIsAnalytic 0 (O i j) Hg ∧ f1FirstUnitClass (O i j) Hg ∧
        EqOn (f1UnitLog Hg) (f1InvHomLift b) (O i j) ∧
        ∀ (τ_j : P9Pt → ℂ) (F : F1ZSym),
          f1ZIsAnalytic 0 (U j) F → f1FirstUnitClass (U j) F →
          EqOn (f1UnitLog F) (f1InvHomLift τ_j) (U j) →
          let G := f1ZProd 0 0 Hg (φ i j s μ 0 F)
          f1FirstUnitClass (O i j) G ∧
          EqOn (f1UnitLog G) (f1InvHomLift (fun z => c z * τ_j (X z) + b z)) (O i j) ∧
          ∀ q ∈ O i j, ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
            let z := f1PhaseToContact q
            τ_j (X z) = (storedAffine Y i j (z, t)).2 →
            f1UnitLog G q = (q.2 0)⁻¹ * t) ∧
      ∃ op : K5Chart → K5Chart → E → F1ZSym → F1ZSym,
        (∀ i μ, op i i μ = id) ∧
        (∀ i j, ∀ μ ∈ M, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j μ) (A i j μ.2 μ.1)) ∧
        (∀ i j, ∀ μ ∈ M, ∀ (Vs Vt : Set F1PhasePt),
          IsOpen Vs → f1IsConic Vs → Vs ⊆ U j →
          IsOpen Vt → f1IsConic Vt → Vt ⊆ O_par i j →
          MapsTo (A i j μ.2 μ.1) Vt Vs →
          ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (op i j μ P) (φ i j 1 μ m P)) ∧
        ∀ μ ∈ M,
          f1IsStructuredQuantization U O O3 O4 (fun i j => op i j μ) (fun i j l => C i j l 1 μ)
            (fun i j f q => f (A i j μ.2 μ.1 q)) ∧
          (∀ i j l Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ U l →
            IsOpen Vt → f1IsConic Vt → Vt ⊆ O3 i j l → MapsTo (A i l μ.2 μ.1) Vt Vs →
            ∀ m P, f1ZIsAnalytic m Vs P →
            f1ZEqOn Vt (op i j μ (op j l μ P))
              (f1ZProd m 0 (f1ZProd 0 m (C i j l 1 μ) (op i l μ P)) (f1ZAdjoint 0 (C i j l 1 μ)))) ∧
          (∀ i j X Y, IsOpen X → f1IsConic X → X ⊆ U i →
            IsOpen Y → f1IsConic Y → Y ⊆ O i j → Y ⊆ X →
            ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op i j μ (op j i μ P)) P)

end ProjectiveTwistorEinsteinGerms.Cards

end
