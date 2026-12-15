module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric
open scoped Matrix

/-- Relative H.3 in the original angular coordinates. A single geometric
root supplies all the square coordinates. Refine the compact parents
simultaneously, choose one holomorphic frame per refined chart, and use
it on every incident edge. On any actual overlap with holomorphic angular
change the resulting symbol is holomorphic and nonzero, has the angular
Jacobian as its square, and retains the original passive canonical factor.
A new choice of square frames changes the symbols by the indicated signs. -/
def T_h_3_relative_root_symbol_v5 : Prop :=
  ∀ (D ι α : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype α]
    (O : D → IndependentOperatorTuple ι) (R : ∀ b, H3GeometricRootV4 (O b))
    (ref : α → ι) (X K : α → Set ((D × MPt) × H3ModQ)),
    let square := fun a (p : (D × MPt) × H3ModQ) =>
      (R p.1.1).squareCoord p.1.2 (ref a) (p.2 0, p.2 1)
    let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
      let s := (O μ.1).modPatch (ref a)
      let t := (O μ.1).modPatch (ref b)
      let u := p1p1Coord s t (q 0, q 1)
      (![u.1, u.2] : H3ModQ)
    let root := fun a b (μ : D × MPt) (q : H3ModQ) =>
      let A := O μ.1
      let s := A.modPatch (ref a)
      A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1)
    let edge := fun a b (p : (D × MPt) × H3ModQ) =>
      ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref a) (ref b)
    (∀ a, IsCompact (K a) ∧ K a ⊆ X a ∧ IsOpen (X a) ∧
      AnalyticOnNhd ℂ (square a) (X a) ∧
      ∀ p ∈ X a, p.1.2 ∈ (R p.1.1).base ∧
        ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) →
    (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
      let A := O p.1.1
      let s := A.modPatch (ref a)
      let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
      AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
      root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
      A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
        r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ S : ∀ a, Finset ↥(K a),
    let β := Σ a, ↥(S a)
    ∃ (Ω : β → Set (D × MPt)) (V : β → Set H3ModQ)
      (g : β → (D × MPt) → H3ModQ → ℂ),
      let U := fun i => Ω i ×ˢ V i
      let χ := fun (i j : β) => move i.1 j.1
      let value := fun (f : β → (D × MPt) → H3ModQ → ℂ) (i j : β) (μ : D × MPt) q =>
        root i.1 j.1 μ q * f i μ q / f j μ (χ i j μ q)
      let frame := fun (f : β → (D × MPt) → H3ModQ → ℂ) =>
        ∀ i, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => f i p.1 p.2) (U i) ∧
          ∀ p ∈ U i, f i p.1 p.2 ≠ 0 ∧ f i p.1 p.2 ^ 2 = square i.1 p
      (∀ i, IsOpen (Ω i) ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
        i.2.val.val ∈ U i ∧ U i ⊆ X i.1) ∧
      (∀ a, ∀ z ∈ K a, ∃ c : ↥(S a), closedBall z δ ⊆ U ⟨a,c⟩) ∧
      frame g ∧
      (∀ i j (W : Set ((D × MPt) × H3ModQ)), W ⊆ U i →
        MapsTo (fun p => (p.1, χ i j p.1 p.2)) W (U j) →
        (∀ p ∈ W, edge i.1 j.1 p) →
        AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => χ i j p.1 p.2) W →
        AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => value g i j p.1 p.2) W ∧
        ∀ p ∈ W,
          let μ := p.1
          let q := p.2
          let A := O μ.1
          let a := ref i.1
          let b := ref j.1
          let s := A.modPatch a
          value g i j μ q ≠ 0 ∧
          value g i j μ q ^ 2 =
            (fderiv ℂ (fun w => χ i j μ w 0) q ![1,0] * fderiv ℂ (fun w => χ i j μ w 1) q ![0,1] -
             fderiv ℂ (fun w => χ i j μ w 0) q ![0,1] * fderiv ℂ (fun w => χ i j μ w 1) q ![1,0]) ∧
          A.totalCanonCocycle a b μ.2 s.1 s.2 (q 0, q 1) * square i.1 p =
            value g i j μ q ^ 2 * square j.1 (μ, χ i j μ q) * A.baseCanonFactor a b μ.2) ∧
      ∀ f, frame f →
        let ε := fun i (p : (D × MPt) × H3ModQ) => f i p.1 p.2 / g i p.1 p.2
        (∀ i, AnalyticOnNhd ℂ (ε i) (U i) ∧ ∀ p ∈ U i, ε i p ^ 2 = 1) ∧
        ∀ i j, ∀ p ∈ U i, (p.1, χ i j p.1 p.2) ∈ U j →
          value f i j p.1 p.2 =
            value g i j p.1 p.2 * ε i p / ε j (p.1, χ i j p.1 p.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
