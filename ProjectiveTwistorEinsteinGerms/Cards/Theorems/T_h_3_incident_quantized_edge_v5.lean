module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

/-- An actual overlap of two charts centered on the original sky.
The phase, the scale and the quantized overlap here are computed from
the vertices and the given algebroid. -/
def T_h_3_incident_quantized_edge_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (back : D → ι → ι → F1ZSym → F1ZSym)
    (Ω₀ : Set D) (P : Set (D × MPt)) (i j : ι)
    (a b : H3JointVertexV5 (D × MPt))
    (Ui Uj : Set ((D × MPt) × H3ModQ)) (p : D × MPt) (v w : H3ModQ),
    let move := fun (m : D × MPt) (q : H3ModQ) =>
      let u := p1p1Coord ((O m.1).modPatch i) ((O m.1).modPatch j) (q 0,q 1)
      (![u.1,u.2] : H3ModQ)
    let χInv := fun (m : D × MPt) (q : H3ModQ) =>
      let u := p1p1Coord ((O m.1).modPatch j) ((O m.1).modPatch i) (q 0,q 1)
      (![u.1,u.2] : H3ModQ)
    let edge := fun y : (D × MPt) × H3ModQ =>
      ((y.2 0,y.2 1), (1 : ℂ)) ∈ opModDomOv (O y.1.1) y.1.2 i j
    let Φ := fun (μ : D × MPt) z => b.r μ
      (f1ContactSymplect ((O μ.1).phiY i j) ((O μ.1).cY i j) (a.f μ z))
    let ΦInv := fun (μ : D × MPt) z => a.r μ
      (f1ContactSymplect ((O μ.1).phiY j i) ((O μ.1).cY j i) (b.f μ z))
    let scale := fun μ (q : H3ModQ) => (Φ μ (![0,q 0,q 1], ![1,0,0])).2 0
    let send := fun (μ : D × MPt) Q => a.up μ ((O μ.1).phiOp i j (b.down μ Q))
    let rev := fun (μ : D × MPt) Q => b.up μ (back μ.1 i j (a.down μ Q))
    let site := fun l (c : H3JointVertexV5 (D × MPt)) (U : Set ((D × MPt) × H3ModQ)) =>
      H3VertexRealizesV5 O l c ∧ IsOpen U ∧ ∀ y ∈ U,
        y.1 ∈ P ∧ y.1 ∈ c.W ∧ y.2 ∈ c.V ∧
        ((y.2 0,y.2 1), (1 : ℂ)) ∈ (O y.1.1).modDom y.1.2 l
    H3PassiveInvertibleEdgesV5 Ω₀ O back →
    (∀ l, ∀ d ∈ Ω₀, ∀ᶠ d' in 𝓝 d, (O d').modPatch l = (O d).modPatch l) →
    (∀ μ ∈ P, let X := O μ.1
      μ.1 ∈ Ω₀ ∧ IsHoloAtlas 5 X.UY X.OY X.phiY ∧
      IsHoloContact X.UY X.OY X.phiY X.alphaY X.cY ∧
      IsSkyChartCompatible X.OY X.phiY (X.Q μ.2) ∧
      ∀ d : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart X.OY d i →
        AtlasInChart X.OY d j → f1ContactToPhase (atlasCoord X.phiY d i) t ∈ X.OOp i j) →
    site i a Ui → site j b Uj → (p,v) ∈ Ui → (p,w) ∈ Uj →
    P1P1Same ((O p.1).modPatch i).1 ((O p.1).modPatch i).2 (v 0,v 1)
      ((O p.1).modPatch j).1 ((O p.1).modPatch j).2 (w 0,w 1) →
    ∃ (Ω : Set (D × MPt)) (Vs Vt : Set H3ModQ) (zs ts zt tt : ℝ),
      (p,v) ∈ Ω ×ˢ Vt ∧ Ω ⊆ P ∧
    (IsOpen (Ω) ∧
    IsOpen (Vs) ∧ IsPreconnected (Vs) ∧
    IsOpen (Vt) ∧ IsPreconnected (Vt) ∧
    0 < (zs) ∧ 0 < (ts) ∧ 0 < (zt) ∧ 0 < (tt) ∧
    AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ) p.1 p.2)
      ((Ω) ×ˢ h3Tube (Vt) (zt) (tt)) ∧
    AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv) p.1 p.2)
      ((Ω) ×ˢ h3Tube (Vs) (zs) (ts)) ∧
    AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move) p.1 p.2) ((Ω) ×ˢ (Vt)) ∧
    AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv) p.1 p.2) ((Ω) ×ˢ (Vs)) ∧
    AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale) p.1 p.2) ((Ω) ×ˢ (Vt)) ∧
    ((Ω) ×ˢ (Vt)) ⊆ Ui ∧
    MapsTo (fun p => (p.1, move p.1 p.2)) ((Ω) ×ˢ (Vt)) (Uj) ∧
    (∀ p ∈ (Ω) ×ˢ (Vt), edge p) ∧
    (∀ μ ∈ (Ω), ∀ q ∈ (Vt),
      (move) μ q ∈ (Vs) ∧ (χInv) μ ((move) μ q) = q ∧ (scale) μ q ≠ 0) ∧
    (∀ μ ∈ (Ω),
      Set.MapsTo ((Φ) μ) (h3Tube (Vt) (zt) (tt)) (h3Tube (Vs) (zs) (ts)) ∧
      (∀ pt ∈ h3Tube (Vt) (zt) (tt), (ΦInv) μ ((Φ) μ pt) = pt) ∧
      (∀ pt ∈ h3Tube (Vt) (zt) (tt), ∀ c : ℂ, c ≠ 0 →
        (Φ) μ (pt.1, c • pt.2) = (((Φ) μ pt).1, c • ((Φ) μ pt).2)) ∧
      (∀ pt ∈ h3Tube (Vt) (zt) (tt), ∀ v : F1PhasePt,
        ∑ a : Fin 3, ((Φ) μ pt).2 a * (fderiv ℂ ((Φ) μ) pt v).1 a =
          ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ (Vt), ∀ t : ℂ, t ≠ 0 →
        (Φ) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move) μ q 0, (move) μ q 1], ![(scale) μ q * t, 0, 0]))) ∧
    (∀ μ ∈ (Ω), f1IsSheafLocalOpMap (h3Tube (Vs) (zs) (ts)) (h3Tube (Vt) (zt) (tt)) ((send) μ) ((Φ) μ)) ∧
    (∀ μ ∈ (Ω), f1IsSheafLocalOpMap (h3Tube (Vt) (zt) (tt)) (h3Tube (Vs) (zs) (ts)) ((rev) μ) ((ΦInv) μ)) ∧
    (∀ μ ∈ (Ω), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs) (zs) (ts) →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt) (zt) (tt) →
      Set.MapsTo ((Φ) μ) V2 V1 → Set.MapsTo ((ΦInv) μ) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev) μ ((send) μ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send) μ ((rev) μ Q)) Q)) ∧
    (∀ μ ∈ Ω, ∀ q ∈ h3Tube (Vt) (zt) (tt),
      Φ μ q ∈ h3Tube (Vs) (zs) (ts) →
      ∃ y x, H3LocalOperatorGermV5 μ q y (a.up) ∧
        H3LocalOperatorGermV5 μ.1 y x (fun b => (O b).phiOp (i) (j)) ∧
        H3LocalOperatorGermV5 μ x (Φ μ q) (b.down)) ∧
    (∀ μ ∈ Ω, ∀ q ∈ h3Tube (Vs) (zs) (ts),
      ΦInv μ q ∈ h3Tube (Vt) (zt) (tt) →
      ∃ y x, H3LocalOperatorGermV5 μ q y (b.up) ∧
        H3LocalOperatorGermV5 μ.1 y x (fun b => back b (i) (j)) ∧
        H3LocalOperatorGermV5 μ x (ΦInv μ q) (a.down))) ∧
    h3Tube Vt zt tt ⊆ h3Tube a.V a.z a.θ ∧
    h3Tube Vs zs ts ⊆ h3Tube b.V b.z b.θ ∧
    ∀ μ ∈ Ω, μ ∈ a.W ∧ μ ∈ b.W ∧
      ∀ z ∈ h3Tube Vt zt tt, a.f μ z ∈ (O μ.1).OOp i j ∧
      f1ContactSymplect ((O μ.1).phiY i j) ((O μ.1).cY i j) (a.f μ z) =
        b.f μ (Φ μ z)

end ProjectiveTwistorEinsteinGerms.Cards
end
