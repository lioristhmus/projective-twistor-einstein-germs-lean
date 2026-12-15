module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

/-- F.4 to H.5 for the supplied overlap packet. The actual sheaf operators
take analytic symbol families to analytic families on the common parent.
The same triple units and adjoints have joint estimates there on their triple
domains. At every passive parameter, local triples and inverses hold on the
given conic domains. The homotopy time is one while the amplitude varies. -/
def T_9_12_generated_same_packet_quantization_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} (a : GenerationInput k)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
    (B : AnalyticGenerationNormalization k) (D : SameRootedClockSkyOverlaps k),
    IsGenerationInput a → IsLaunchAnalyticNormalization P a u.W B →
    B.Tc = u.Tc → SameRootedClockSkyOverlapSpec u v B D →
    let Ω := D.Ω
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
    let G := fun i j s μ => f4OrientedGen v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let C := fun i j l s μ => f4NegUnitZ (fun t =>
      f4TripleGen (φ i j t μ 1) (φ j l t μ 1) (φ l i t μ 1)
        (G i j t μ) (G j l t μ) (G i l t μ)) s
    let O := D.O
    let O3 := D.O3
    let O4 := D.O4
    let op := D.op
    (∀ μ ∈ M, μ.1 ∈ Metric.closedBall 0 B.Tc) ∧
    (∀ i j, O i j ⊆ D.O_par i j) ∧
    (∀ i j m (F : E → F1ZSym), f4FamilyIsAnalytic m M (U j) F →
      f4FamilyIsAnalytic m M (D.O_par i j) (fun μ => D.op i j μ (F μ))) ∧
    (∀ i j l, f4FamilyIsAnalytic 0 M (D.O3 i j l) (fun μ => C i j l 1 μ) ∧
      f4FamilyIsAnalytic 0 M (D.O3 i j l) (fun μ => f1ZAdjoint 0 (C i j l 1 μ))) ∧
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
