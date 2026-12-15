module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_operator_comparison_windows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

/-- H.5 and J.6. The chosen source sheaf operators transport arbitrary
local analytic symbol families, including after analytic changes of
passive parameters. On each mapped pair of open cones the same operators
and the oriented F.4 formula agree in all orders and mixed jets. At
amplitude one, read the chosen output through its two refinements.
Every phase of every actual double has such neighborhoods inside any
specified source and target windows. Only the stored family is varied. -/
def T_9_12_generated_local_transport_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := ℂ × GenerationParam k
    let M := Metric.ball (0 : ℂ) v.Re ×ˢ Ω
    let tube := fun V : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ V}
    let U := fun i => tube (B.D.chart i)
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let Φ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
    let Ψ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
    let H := fun i j (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
      (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × E × F1PhasePt =>
        Φ i j x.1 x.2.1 x.2.2) (s, μ, q) (1, 0, 0)).1 r
    let b := fun i j s μ => f1OfDrop 1 (f1SkewLift (H i j s μ))
    let φ := fun i j s μ => f4OrientedOverlapMap v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let f := fun i j (μ : E) => A i j μ.2 μ.1
    let law := fun i j (Δ : Set E) (X Y : Set F1PhasePt) =>
      ∀ m (F : E → F1ZSym), f4FamilyIsAnalytic m Δ X F →
        h912SymbolEquationV1 m Δ Y (fun μ => D.op i j μ (F μ))
          (fun μ => φ i j 1 μ m (F μ))
    IsOpen Ω ∧ a.retained ⊆ Ω ∧ (∀ p ∈ Ω, ((1 : ℂ), p) ∈ M) ∧
    (∀ i j, tube {z | CompactModelSkyOverlap i j z} ⊆ D.O i j ∧ D.O i j ⊆ D.O_par i j ∧
      h912ForwardEdgeV1 M (U j) (D.O_par i j) (f i j) (D.op i j) ∧
      (∀ {ℓ : ℕ} (π : H1PassiveParameterV1 ℓ → E) (Δ : Set (H1PassiveParameterV1 ℓ)),
        IsOpen Δ → AnalyticOnNhd ℂ π Δ → MapsTo π Δ M →
        h912ForwardEdgeV1 Δ (U j) (D.O_par i j) (fun p => f i j (π p))
          (fun p => D.op i j (π p))) ∧
      ∀ Δ X Y, IsOpen Δ → Δ ⊆ M → IsOpen X → f1IsConic X → X ⊆ U j →
        IsOpen Y → f1IsConic Y → Y ⊆ D.O_par i j →
        (∀ μ ∈ Δ, MapsTo (f i j μ) Y X) → law i j Δ X Y) ∧
    ∀ p, ∀ hp : p ∈ Ω,
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let μ : E := (1,p)
      ∃ (C₀ : CalibratedAffineTuple K5Chart) (n : ℕ) (C₁ : CalibratedAffineTuple (Fin n))
        (ref : Fin n → K5Chart) (ref' : Fin out.n → Fin n),
        let r := ref ∘ ref'
        HasH5StoredSkyRestriction C₀ (B.ray p 1) ∧
        h4IsCalibratedAffineFiniteRefinement C₀ C₁ ref ∧
        h4IsCalibratedAffineFiniteRefinement C₁ (opToCalibratedAffine O) ref' ∧
        IsIndependentOperatorObjectV2 (a.label p) O ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
          (∃ i, AtlasInChart O.OY (O.Q x a b z) i) ∧
          ∀ t : ℂ, t ≠ 0 → ∀ i j, AtlasInChart O.OY (O.Q x a b z) i →
            AtlasInChart O.OY (O.Q x a b z) j →
            f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t ∈ O.OOp i j) ∧
        ∀ i j, O.UOp j ⊆ U (r j) ∧ O.OOp i j ⊆ D.O (r i) (r j) ∧
          EqOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (f (r i) (r j) μ) (O.OOp i j) ∧
          O.phiOp i j = D.op (r i) (r j) μ ∧
          ∀ q ∈ O.OOp i j, ∀ X V, IsOpen X → f1IsConic X → X ⊆ O.UOp j →
            f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ X →
            IsOpen V → f1IsConic V → V ⊆ O.OOp i j → q ∈ V →
            ∃ (Δ : Set E) (Y : Set F1PhasePt),
              IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ M ∧ IsOpen Y ∧ f1IsConic Y ∧ q ∈ Y ∧ Y ⊆ V ∧
              (∀ ν ∈ Δ, MapsTo (f (r i) (r j) ν) Y X) ∧
              h912ForwardEdgeV1 Δ X Y (f (r i) (r j)) (D.op (r i) (r j)) ∧
              law (r i) (r j) Δ X Y ∧
              ∀ m (F : E → F1ZSym), f4FamilyIsAnalytic m Δ X F →
                f1ZEqOn Y (O.phiOp i j (F μ)) (φ (r i) (r j) 1 μ m (F μ))

end ProjectiveTwistorEinsteinGerms.Cards
end
