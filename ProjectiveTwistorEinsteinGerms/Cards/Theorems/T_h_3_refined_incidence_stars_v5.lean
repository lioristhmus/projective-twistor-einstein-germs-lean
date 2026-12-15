module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter Topology
open scoped Matrix

/-- Subdivide the relative closed stars subordinate to arbitrary
vertex parents. Each supplied chart can have its own quantization.
The parents need only cover at zero displacement; the construction
preserves the whole passive compactum and gives one positive radius
before any number of old or refined incidences are specified. -/
def T_h_3_refined_incidence_stars_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (W : Set (D × MPt)) (B : Set D) (O : D → IndependentOperatorTuple ι)
    (R : ∀ b, H3GeometricRootV4 (O b)),
    IsCompact B →
    (∀ i : ι, ∀ p ∈ W, ∀ᶠ b' in 𝓝 p.1, (O b').modPatch i = (O p.1).modPatch i) →
    let X₀ := fun i => {p : (D × MPt) × H3ModQ | p.1 ∈ W ∧
      ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 i}
    (∃ (n : ℕ) (ref : Fin n → ι) (σ : Fin n → P1P1Chart)
      (K : Fin n → Set ((D × MPt) × H3ModQ)) (r : ℝ),
      let same := fun (β : P1P1Chart) w (l : Fin n) (u : H3ModQ) =>
        P1P1Same β.1 β.2 w (σ l).1 (σ l).2 (u 0,u 1)
      let star := fun {m : ℕ} (a : Fin (m+1) → Fin n) (β : P1P1Chart) =>
        {t : (D × MPt) × H3ModQ | t.2 ∈ closedBall 0 2 ∧
          ∀ b, ∃ y : H3ModQ, (t.1,y) ∈ K (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
      0 < r ∧
      (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ X₀ (ref i) ∧ (O p.1.1).modPatch (ref i) = σ i) ∧
      (∀ p ∈ B ×ˢ ({0} : Set MPt), ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
        closedBall (p,u) r ⊆ K i) ∧
      (∀ m (a : Fin (m+1) → Fin n) β, IsCompact (star a β)) ∧
      (∀ m (a : Fin (m+1) → Fin n) p (β : P1P1Chart) w,
        (∀ b, ∃ y, (p,y) ∈ K (a b) ∧ same β w (a b) y) →
        ∃ γ, ∃ u : H3ModQ, (p,u) ∈ star a γ ∧ P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
    let X := fun a => X₀ (ref a)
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
        ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) ∧
    (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
      let A := O p.1.1
      let s := A.modPatch (ref a)
      let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
      AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
      root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
      A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
        r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2)) →
    ∀ {γ : Type} (lab : γ → ι) (dom : γ → Set ((D × MPt) × H3ModQ)),
      (∀ j, IsOpen (dom j)) →
      (∀ b ∈ B, ∀ i, ∀ u : H3ModQ, ((b,0),u) ∈ X₀ i →
        ∃ j, lab j = i ∧ ((b,0),u) ∈ dom j) →
    ∃ (n : ℕ) (index : Fin n → γ) (σ : Fin n → P1P1Chart)
      (K : Fin n → Set ((D × MPt) × H3ModQ)) (r : ℝ),
      let ref := lab ∘ index
      let same := fun (β : P1P1Chart) w (l : Fin n) (u : H3ModQ) =>
        P1P1Same β.1 β.2 w (σ l).1 (σ l).2 (u 0,u 1)
      let star := fun {m : ℕ} (a : Fin (m+1) → Fin n) (β : P1P1Chart) =>
        {t : (D × MPt) × H3ModQ | t.2 ∈ closedBall 0 2 ∧
          ∀ b, ∃ y : H3ModQ, (t.1,y) ∈ K (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
      0 < r ∧
      (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ dom (index i) ∧ p ∈ X₀ (ref i) ∧ (O p.1.1).modPatch (ref i) = σ i) ∧
      (∀ p ∈ B ×ˢ ({0} : Set MPt), ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
        closedBall (p,u) r ⊆ K i) ∧
      (∀ m (a : Fin (m+1) → Fin n) β, IsCompact (star a β)) ∧
      (∀ m (a : Fin (m+1) → Fin n) p (β : P1P1Chart) w,
        (∀ b, ∃ y, (p,y) ∈ K (a b) ∧ same β w (a b) y) →
        ∃ γ, ∃ u : H3ModQ, (p,u) ∈ star a γ ∧ P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
    let X := fun a => X₀ (ref a) ∩ dom (index a)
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
        ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) ∧
    (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
      let A := O p.1.1
      let s := A.modPatch (ref a)
      let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
      AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
      root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
      A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
        r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
