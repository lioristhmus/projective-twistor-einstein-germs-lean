module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- Refine the selected calibrated sky on prescribed labelled angular
cells. Retain both comparisons, actual coefficient germs and whole
parameter domains, and choose the sky frames jointly there. -/
def T_h_1_joint_calibrated_refinement_v1 : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Set F) (r d : ℝ) (V : Set P9Pt)
    (Y : K5Chart → F × MPt → ℂ × ℂ → P9Pt)
    (C : F → CalibratedAffineTuple K5Chart) (L : F → ℂ)
    {n : ℕ} (ref : Fin n → K5Chart) (U : Fin n → Set P9Pt)
    (K : Fin n → Set (ℂ × ℂ)),
    let B := ball (0 : MPt) d
    let P := A ×ˢ B
    let I := closedBall (0 : ℂ × ℂ) 1
    let J := ball (0 : ℂ × ℂ) r
    let τ := fun j => ((ref j).2,(ref j).1)
    IsOpen A → A.Nonempty → 0 < d → 1 < r →
    (∀ i, ∀ q ∈ I, ∃ j, ref j = i ∧ q ∈ K j) →
    (∀ j, IsOpen (U j) ∧ U j ⊆ V ∧ IsCompact (K j) ∧ K j ⊆ I ∧
      ∀ t ∈ P, MapsTo (Y (ref j) t) (K j) (U j)) →
    (∀ s ∈ A, let Z := C s
      IsCalibratedAffineObject (L s) Z ∧ h4IsDarbouxCalibratedAffine Z ∧
      Z.U = (fun _ => V) ∧
      (∀ b e, IsAtlasHolOn Z.O Z.phi (B ×ˢ univ)
        (fun y : MPt × (ℂ × ℂ) => Z.Q y.1 b e y.2)) ∧
      ∀ x ∈ B, IsSkyAt Z.O Z.phi Z.alpha Z.c Z.Q x) →
    (∀ t ∈ P, let Z := C t.1
      (∀ b e q i, AtlasInChart Z.O (Z.Q t.2 b e q) i ↔
        ∃ w ∈ J, P1P1Same b e q i.2 i.1 w ∧ Y i t w ∈ V) ∧
      ∀ b e q i w, P1P1Same b e q i.2 i.1 w →
        AtlasInChart Z.O (Z.Q t.2 b e q) i →
        w ∈ J ∧ Y i t w ∈ V ∧ atlasCoord Z.phi (Z.Q t.2 b e q) i = Y i t w) →
    (∀ b e i, let H := {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ P ∧
        AtlasInChart (C z.1.1).O ((C z.1.1).Q z.1.2 b e z.2) i}
      IsOpen H ∧ AnalyticOnNhd ℂ (fun z => atlasCoord (C z.1.1).phi
        ((C z.1.1).Q z.1.2 b e z.2) i) H) →
    ∃ (Z : F → CalibratedAffineTuple (Fin n)) (frame : F → MPt → Fin n → ℂ × ℂ → ℂ),
      (∀ s ∈ A, let H := Z s; let X := C s
        ∃ (h_to : CalibratedAffineHom K5Chart (Fin n))
          (h_from : CalibratedAffineHom (Fin n) K5Chart),
      IsCalibratedAffineObject (L s) H ∧
      h4IsDarbouxCalibratedAffine H ∧
      H.U = U ∧
      (∀ a b, H.O a b = {y ∈ X.O (ref a) (ref b) | y ∈ U a ∧ X.phi (ref a) (ref b) y ∈ U b}) ∧
      (∀ a b, H.phi a b = X.phi (ref a) (ref b)) ∧
      (∀ a, H.alpha a = X.alpha (ref a)) ∧
      (∀ a b, H.c a b = X.c (ref a) (ref b)) ∧
      (∀ a b, H.a a b = X.a (ref a) (ref b)) ∧
      (∀ x ab1 ab2 z a, H.tau x ab1 ab2 z a = X.tau x ab1 ab2 z (ref a)) ∧
      H.e0 = X.e0 ∧ H.beta0 = X.beta0 ∧
      (∀ a b, IsAtlasHolOn H.O H.phi (B ×ˢ Set.univ)
        (fun y : MPt × (ℂ × ℂ) => H.Q y.1 a b y.2)) ∧
      (∀ x ∈ B, IsSkyAt H.O H.phi H.alpha H.c H.Q x) ∧
      (∀ x ∈ B, ∀ (a b : Bool) (z : ℂ × ℂ) (i : Fin n),
        AtlasInChart H.O (H.Q x a b z) i →
        AtlasInChart X.O (X.Q x a b z) (ref i) ∧
        atlasCoord H.phi (H.Q x a b z) i = atlasCoord X.phi (X.Q x a b z) (ref i)) ∧
      (∀ x ∈ B, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a ∧
          AtlasSame X.O X.phi (ref a, atlasCoord H.phi (H.Q x ab1 ab2 z) a) (X.Q x ab1 ab2 z)) ∧
        (∀ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a →
          AtlasSame X.O X.phi (ref a, atlasCoord H.phi (H.Q x ab1 ab2 z) a) (X.Q x ab1 ab2 z)) ∧
        (∀ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a ↔
          AtlasInChart X.O (X.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord X.phi (X.Q x ab1 ab2 z) (ref a) ∈ U a)) ∧
      h_to.base = id ∧ h_from.base = id ∧
      (∀ i, h_to.Vsrc i = {y ∈ X.U i | ∃ a : Fin n, y ∈ X.O i (ref a) ∧ X.phi i (ref a) y ∈ U a}) ∧
      (∀ i a y, h_to.unit i a y = X.c i (ref a) y ∧ h_to.shift i a y = X.a i (ref a) y) ∧
      (∀ (p : K5Chart × P9Pt) (q : Fin n × P9Pt),
        AtlasMapsTo X.O X.phi H.O H.phi h_to.Vsrc h_to.f p q ↔
          ∃ a y, y ∈ U a ∧ AtlasSame X.O X.phi p (ref a, y) ∧ AtlasSame H.O H.phi (a, y) q) ∧
      IsCalibratedAffineComparison X H h_to ∧
      IsCalibratedAffineComparison H X h_from ∧
      CalibratedAffineComparisonGermEq X X
        (h4CompAffHom H h_to h_from) (idCalibratedAffineHom X) ∧
      CalibratedAffineComparisonGermEq H H
        (h4CompAffHom X h_from h_to) (idCalibratedAffineHom H)) ∧
      (∀ t ∈ P, ∀ b e q j, let R := Z t.1
        (AtlasInChart R.O (R.Q t.2 b e q) j ↔
          ∃ w ∈ J, P1P1Same b e q (τ j).1 (τ j).2 w ∧ Y (ref j) t w ∈ U j) ∧
        (∀ w, P1P1Same b e q (τ j).1 (τ j).2 w → AtlasInChart R.O (R.Q t.2 b e q) j →
          w ∈ J ∧ Y (ref j) t w ∈ U j ∧ atlasCoord R.phi (R.Q t.2 b e q) j = Y (ref j) t w)) ∧
      let D := fun b e j => {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ P ∧
        AtlasInChart (Z z.1.1).O ((Z z.1.1).Q z.1.2 b e z.2) j}
      (∀ b e j, IsOpen (D b e j) ∧ AnalyticOnNhd ℂ (fun z => atlasCoord (Z z.1.1).phi
        ((Z z.1.1).Q z.1.2 b e z.2) j) (D b e j)) ∧
      (∀ i, AnalyticOnNhd ℂ (fun u => frame u.1.1 u.1.2 i u.2)
        (D (τ i).1 (τ i).2 i)) ∧
      (∀ s b c, IsAtlasHolOn (Z s).O (Z s).phi
        ({x | (s,x) ∈ P} ×ˢ Set.univ) (fun y => (Z s).Q y.1 b c y.2)) ∧
      (∀ s x, (s,x) ∈ P → ∀ i q,
        AtlasInChart (Z s).O ((Z s).Q x (τ i).1 (τ i).2 q) i →
        AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => frame s p.1 i p.2) (x,q) ∧ frame s x i q ≠ 0) ∧
      ∀ s x, (s,x) ∈ P → ∀ i j (q : ℂ × ℂ),
        let σ := τ i
        let τ := τ j
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart (Z s).O ((Z s).Q x σ.1 σ.2 q) i →
        AtlasInChart (Z s).O ((Z s).Q x σ.1 σ.2 q) j →
        (Z s).c i j (atlasCoord (Z s).phi ((Z s).Q x σ.1 σ.2 q) i) * frame s x i q =
          h4P1RootTrans σ τ q * frame s x j (p1p1Coord σ τ q)

end ProjectiveTwistorEinsteinGerms.Cards
end
