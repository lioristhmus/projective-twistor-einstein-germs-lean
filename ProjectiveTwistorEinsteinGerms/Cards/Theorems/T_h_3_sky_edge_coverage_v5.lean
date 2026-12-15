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

/-- Every pair in the marked cover lies in a compatible quantized
overlap. The edge maps are computed on the original sites. -/
def T_h_3_sky_edge_coverage_v5 : Prop :=
  ∀ {D ι β : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (back : D → ι → ι → F1ZSym → F1ZSym)
    (Ω₀ : Set D) (P : Set (D × MPt))
    (N : β → H3JointVertexV5 (D × MPt)) (ref : β → ι) (U : β → Set ((D × MPt) × H3ModQ))
    (M : ℕ) (index : Fin M → β) (angle : Fin M → P1P1Chart)
    (core : Fin M → Set ((D × MPt) × H3ModQ)),
    let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
      let u := p1p1Coord ((O μ.1).modPatch (ref a)) ((O μ.1).modPatch (ref b)) (q 0,q 1)
      (![u.1,u.2] : H3ModQ)
    let edge := fun a b (y : (D × MPt) × H3ModQ) =>
      ((y.2 0,y.2 1), (1 : ℂ)) ∈ opModDomOv (O y.1.1) y.1.2 (ref a) (ref b)
    let lift := fun a => (N a).up
    let lower := fun a => (N a).down
    let send := fun a b (μ : D × MPt) Q => lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ Q))
    let rev := fun a b (μ : D × MPt) Q => lift b μ (back μ.1 (ref a) (ref b) (lower a μ Q))
    H3PassiveInvertibleEdgesV5 Ω₀ O back →
    (∀ l, ∀ d ∈ Ω₀, ∀ᶠ d' in 𝓝 d, (O d').modPatch l = (O d).modPatch l) →
    (∀ i j, ∀ μ ∈ P, let X := O μ.1
      μ.1 ∈ Ω₀ ∧ IsHoloAtlas 5 X.UY X.OY X.phiY ∧
      IsHoloContact X.UY X.OY X.phiY X.alphaY X.cY ∧
      IsSkyChartCompatible X.OY X.phiY (X.Q μ.2) ∧
      ∀ d : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart X.OY d i →
        AtlasInChart X.OY d j → f1ContactToPhase (atlasCoord X.phiY d i) t ∈ X.OOp i j) →
    (∀ l, H3VertexRealizesV5 O (ref l) (N l) ∧ IsOpen (U l) ∧ ∀ y ∈ U l,
        y.1 ∈ P ∧ y.1 ∈ (N l).W ∧ y.2 ∈ (N l).V ∧
        ((y.2 0,y.2 1), (1 : ℂ)) ∈ (O y.1.1).modDom y.1.2 (ref l)) →
    (∀ l, ∀ y ∈ core l, y ∈ U (index l) ∧ (O y.1.1).modPatch (ref (index l)) = angle l) →
    let pair := fun (a b : Fin M) => {p : (D × MPt) × H3ModQ | p ∈ core a ∧
      ∃ y : H3ModQ, (p.1,y) ∈ core b ∧ P1P1Same (angle a).1 (angle a).2
        (p.2 0,p.2 1) (angle b).1 (angle b).2 (y 0,y 1)}
    ∃ (I : Type) (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
      (zs ts zt tt : I → ℝ),
      let Φ := fun e (μ : D × MPt) z => (N (k e)).r μ
        (f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e))) ((N (i e)).f μ z))
      let ΦInv := fun e (μ : D × MPt) z => (N (i e)).r μ
        (f1ContactSymplect ((O μ.1).phiY (ref (k e)) (ref (i e))) ((O μ.1).cY (ref (k e)) (ref (i e))) ((N (k e)).f μ z))
      let χInv := fun e => move (k e) (i e)
      let scale := fun e μ (q : H3ModQ) => (Φ e μ (![0,q 0,q 1], ![1,0,0])).2 0
      (∀ a b, ∀ p ∈ pair a b, ∃ e, i e = index a ∧ k e = index b ∧
        p ∈ Ω e ×ˢ Vt e) ∧
      (∀ e, Ω e ⊆ P) ∧
      (∀ e,
        IsOpen (Ω e) ∧
        IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
        IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
        0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
        AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
          ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
        AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
          ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
        AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
        AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
        AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
        ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
        MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
        (∀ p ∈ (Ω e) ×ˢ (Vt e), edge (i e) (k e) p) ∧
        (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
          (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
        (∀ μ ∈ (Ω e),
          Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
          (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
          (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
            (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
          (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
            ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
              ∑ a : Fin 3, pt.2 a * v.1 a) ∧
          (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
            (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
        (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
        (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
        (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
          Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
          (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
          (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
        (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vt e) (zt e) (tt e),
          Φ e μ q ∈ h3Tube (Vs e) (zs e) (ts e) →
          ∃ y x, H3LocalOperatorGermV5 μ q y (lift (i e)) ∧
            H3LocalOperatorGermV5 μ.1 y x (fun b => (O b).phiOp (ref (i e)) (ref (k e))) ∧
            H3LocalOperatorGermV5 μ x (Φ e μ q) (lower (k e))) ∧
        (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vs e) (zs e) (ts e),
          ΦInv e μ q ∈ h3Tube (Vt e) (zt e) (tt e) →
          ∃ y x, H3LocalOperatorGermV5 μ q y (lift (k e)) ∧
            H3LocalOperatorGermV5 μ.1 y x (fun b => back b (ref (i e)) (ref (k e))) ∧
            H3LocalOperatorGermV5 μ x (ΦInv e μ q) (lower (i e)))) ∧
      ∀ e, h3Tube (Vt e) (zt e) (tt e) ⊆ h3Tube (N (i e)).V (N (i e)).z (N (i e)).θ ∧
        h3Tube (Vs e) (zs e) (ts e) ⊆ h3Tube (N (k e)).V (N (k e)).z (N (k e)).θ ∧
        ∀ μ ∈ Ω e, μ ∈ (N (i e)).W ∧ μ ∈ (N (k e)).W ∧
        ∀ z ∈ h3Tube (Vt e) (zt e) (tt e), (N (i e)).f μ z ∈ (O μ.1).OOp (ref (i e)) (ref (k e)) ∧
        f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e)))
          ((N (i e)).f μ z) = (N (k e)).f μ (Φ e μ z)

end ProjectiveTwistorEinsteinGerms.Cards
end
