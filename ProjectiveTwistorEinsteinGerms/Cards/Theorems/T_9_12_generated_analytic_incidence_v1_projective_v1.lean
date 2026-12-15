module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

/-- J.6, original side. Read the selected operator through its own two
refinements, with the original slit root and the same oriented analytic
descent. The fixed parent operators transport joint families. Their
restrictions agree in every degree on every mapped local conic pair.
All actual double, triple and quadruple phases lie on those parents.
Every angle is read in the original ray atlas, including the compact
central charts even when a selected label differs from a model label. -/
def T_9_12_generated_analytic_incidence_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := ℂ × GenerationParam k
    let M := Metric.ball (0 : ℂ) v.Re ×ˢ Ω
    let T := Metric.ball (0 : ℂ) v.Rs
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
    let G := fun i j s μ => f4OrientedGen v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let C := fun i j l s μ => f4NegUnitZ (fun t =>
      f4TripleGen (φ i j t μ 1) (φ j l t μ 1) (φ l i t μ 1)
        (G i j t μ) (G j l t μ) (G i l t μ)) s
    let E₀ := fun i j f q => f (f1ContactSymplect (k5Transition i j) (k5Multiplier i j) q)
    let Ecl := fun i j s μ => f4OrientedClassicalAction v.isFwd E₀
      (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let K := fun i j => {z : P9Pt | CompactModelSkyOverlap i j z}
    IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
    (1 : ℂ) ∈ T ∧ (∀ p ∈ Ω, ((1 : ℂ), p) ∈ M) ∧
    (∀ i j, tube (K i j) ⊆ D.O i j ∧ D.O i j ⊆ D.O_par i j) ∧
    (∀ i j l, tube (K i j ∩ K i l) ⊆ D.O3 i j l) ∧
    (∀ i j l d, tube (K i j ∩ (K i l ∩ K i d)) ⊆ D.O4 i j l d) ∧
    f4IsAnalyticRelativeDescent v.Rs M U D.O_par D.O D.O3_par D.O3 D.O4 h5K5RefOp φ G C Ecl ∧
    (∀ i j, ∀ s ∈ T, ∀ μ ∈ M, ∀ q ∈ D.O_par i j,
      f1PhaseToContact q ∈ (B.ray μ.2 (s * μ.1)).2.1 i j ∧
      A i j μ.2 (s * μ.1) q ∈ U j ∧
      ∀ f : F1PhasePt → ℂ, Ecl i j s μ f q = f (A i j μ.2 (s * μ.1) q)) ∧
    (∀ i j, ∀ μ ∈ M, f1IsSheafLocalOpMap (U j) (D.O_par i j) (D.op i j μ) (A i j μ.2 μ.1)) ∧
    (∀ i j m (F : E → F1ZSym), f4FamilyIsAnalytic m M (U j) F →
      f4FamilyIsAnalytic m M (D.O_par i j) (fun μ => D.op i j μ (F μ))) ∧
    (∀ i j l, f4FamilyIsAnalytic 0 M (D.O3 i j l) (fun μ => C i j l 1 μ) ∧
      f4FamilyIsAnalytic 0 M (D.O3 i j l) (fun μ => f1ZAdjoint 0 (C i j l 1 μ))) ∧
    ∀ p, ∀ hp : p ∈ Ω,
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let R := out.root
      let S := B.ray p 1
      let Y := B.Y p 1
      let μ : E := (1, p)
      ∃ (C₀ : CalibratedAffineTuple K5Chart) (g : MetricField)
        (n : ℕ) (C₁ : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
        (ref' : Fin out.n → Fin n) (patch : Fin n → P1P1Chart)
        (frame : MPt → Fin n → ℂ × ℂ → ℂ),
        let r := ref ∘ ref'
        IsCalibratedAffineObject (a.label p) C₀ ∧ IsCalibratedAffineObject (a.label p) C₁ ∧
        HasH5StoredSkyRestriction C₀ S ∧
        h4IsCalibratedAffineFiniteRefinement C₀ C₁ ref ∧
        h4IsCalibratedAffineFiniteRefinement C₁ (opToCalibratedAffine O) ref' ∧
        IsIndependentOperatorObjectV2 (a.label p) O ∧ h4HasOrder0SymbolLaw O ∧
        RayRecoversT S g ∧ CalibratedAffineRecovers (opToCalibratedAffine O) g ∧
        germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
        germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
        (∀ i, R.index i = i ∧ R.X i = univ ∧ R.V i = {q | sameSourceKeep O 0 i q}) ∧
        (∀ i s, R.standard i s = id) ∧
        (∀ i s q, (R.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
        J6SkyCoveringRootAtlas O (fun _ => (0 : MPt)) R ∧
        (∀ i, O.modPatch i = patch (ref' i)) ∧
        (∀ x i q, O.skyFrame x i q = frame x (ref' i) q) ∧
        (∀ i, O.UOp i ⊆ U (r i)) ∧
        (∀ i j, O.OOp i j ⊆ D.O (r i) (r j)) ∧
        (∀ i j l, O.O3Op i j l ⊆ D.O3 (r i) (r j) (r l)) ∧
        (∀ i j l d, O.O4Op i j l d ⊆ D.O4 (r i) (r j) (r l) (r d)) ∧
        (∀ i j, ∀ y ∈ O.OY i j,
          y ∈ S.2.1 (r i) (r j) ∧
          O.phiY i j y = storedPoint Y (r i) (r j) y ∧
          O.cY i j y = Y (.multiplier (r i) (r j) false) y ∧ O.cY i j y ≠ 0 ∧
          ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
            storedAffine Y (r i) (r j) (y,t) =
              (O.phiY i j y, (O.cY i j y)⁻¹ * t + O.u1Shift i j y)) ∧
        (∀ i j, EqOn (f1ContactSymplect (O.phiY i j) (O.cY i j))
          (A (r i) (r j) p 1) (O.OOp i j)) ∧
        (∀ i j, O.phiOp i j = D.op (r i) (r j) μ) ∧
        (∀ i j l, O.COp i j l = C (r i) (r j) (r l) 1 μ) ∧
        (∀ i j Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O.UOp j →
          IsOpen Vt → f1IsConic Vt → Vt ⊆ O.OOp i j →
          MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) Vt Vs →
          ∀ m Q, f1ZIsAnalytic m Vs Q → f1ZEqOn Vt (O.phiOp i j Q) (φ (r i) (r j) 1 μ m Q)) ∧
        (∀ i j, ∀ q ∈ O.OOp i j,
          let clock := fun z => -Y (.multiplier (r i) (r j) false) z *
            (storedAffine Y (r i) (r j) (z,0)).2
          f1UnitLog (O.u1Torsor i j) q = -f1InvHomLift clock q) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
          (∃ i, AtlasInChart O.OY (O.Q x a b z) i) ∧
          (∀ i, AtlasInChart O.OY (O.Q x a b z) i →
            AtlasSame S.2.1 S.2.2.1 (r i, atlasCoord O.phiY (O.Q x a b z) i) (S.2.2.2.2.2.1 x a b z) ∧
            O.tau x a b z i = C₀.tau x a b z (r i)) ∧
          ∀ t : ℂ, t ≠ 0 → ∀ i j l d, AtlasInChart O.OY (O.Q x a b z) i →
            AtlasInChart O.OY (O.Q x a b z) j → AtlasInChart O.OY (O.Q x a b z) l →
            AtlasInChart O.OY (O.Q x a b z) d →
            let q := f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t
            q ∈ O.OOp i j ∧ q ∈ O.O3Op i j l ∧ q ∈ O.O4Op i j l d ∧
            q ∈ D.O (r i) (r j) ∧ q ∈ D.O3 (r i) (r j) (r l) ∧
            q ∈ D.O4 (r i) (r j) (r l) (r d)) ∧
        (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (I : K5Chart) (w : ℂ × ℂ),
          P1P1Same a b z I.2 I.1 w ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧
          ∀ i, AtlasInChart O.OY (O.Q 0 a b z) i →
            AtlasSame S.2.1 S.2.2.1 (r i, atlasCoord O.phiY (O.Q 0 a b z) i)
              (I, ![0, 0, w.1, 0, w.2])) ∧
        ∀ (I J : K5Chart) (w w' : ℂ × ℂ), ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
          ‖w'.1‖ ≤ 1 → ‖w'.2‖ ≤ 1 → P1P1Same I.2 I.1 w J.2 J.1 w' →
          let y : P9Pt := ![0, 0, w.1, 0, w.2]
          CompactModelSkyOverlap I J y ∧
          AtlasSame S.2.1 S.2.2.1 (I,y) (J, ![0, 0, w'.1, 0, w'.2]) ∧
          ∀ t : ℂ, t ≠ 0 → f1ContactToPhase y t ∈ D.O I J

end ProjectiveTwistorEinsteinGerms.Cards
end
