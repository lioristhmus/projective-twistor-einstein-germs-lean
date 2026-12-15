module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Restrict the prescribed quantization to any finite calibrated
subatlas landing in the same double, triple and quadruple parents.
The operation on each edge and both sides of the associator remain
the original operators (not merely isomorphic sheaves). -/
def T_h_1_given_quantized_cover_v1 : Prop :=
  ∀ (Lam : ℂ) (C₀ : CalibratedAffineTuple K5Chart)
    (U : K5Chart → Set F1PhasePt) (O_par O : K5Chart → K5Chart → Set F1PhasePt)
    (O3 : K5Chart → K5Chart → K5Chart → Set F1PhasePt)
    (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set F1PhasePt)
    (op : K5Chart → K5Chart → F1ZSym → F1ZSym) (C : K5Chart → K5Chart → K5Chart → F1ZSym)
    (A : K5Chart → K5Chart → F1PhasePt → F1PhasePt),
    (∀ i q, q ∈ f1ConicSector → f1PhaseToContact q ∈ C₀.U i → q ∈ U i) →
    (∀ i j q, q ∈ f1ConicSector → f1PhaseToContact q ∈ C₀.O i j →
      f1ContactSymplect (C₀.phi i j) (C₀.c i j) q = A i j q) →
    (∀ i j l m q, q ∈ f1ConicSector → f1PhaseToContact q ∈ C₀.O i j →
      f1PhaseToContact q ∈ C₀.O i l → f1PhaseToContact q ∈ C₀.O i m →
      q ∈ O i j ∧ q ∈ O3 i j l ∧ q ∈ O4 i j l m) →
    f1IsStructuredQuantization U O O3 O4 op C (fun i j f q => f (A i j q)) →
    (∀ i j, O i j ⊆ O_par i j) →
    (∀ i j, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j) (A i j)) →
    (∀ i j k X Y, IsOpen X → f1IsConic X → X ⊆ U k →
      IsOpen Y → f1IsConic Y → Y ⊆ O3 i j k → MapsTo (A i k) Y X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op i j (op j k P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k) (op i k P)) (f1ZAdjoint 0 (C i j k)))) →
    (∀ i j X Y, IsOpen X → f1IsConic X → X ⊆ U i →
      IsOpen Y → f1IsConic Y → Y ⊆ O i j → Y ⊆ X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op i j (op j i P)) P) →
    ∀ {n : ℕ} (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart),
      IsCalibratedAffineObject Lam C' →
      (∀ a, C'.U a ⊆ C₀.U (ref a)) →
      (∀ a b, C'.O a b ⊆ C₀.O (ref a) (ref b)) →
      (∀ a b, C'.phi a b = C₀.phi (ref a) (ref b)) →
      (∀ a b, C'.c a b = C₀.c (ref a) (ref b)) →
      let U' := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.U a}
      let O' := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b}
      let A' := fun a b => f1ContactSymplect (C'.phi a b) (C'.c a b)
      let O3' := fun a b c => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C'.O a b ∧
        C'.phi a b (f1PhaseToContact q) ∈ C'.O b c ∧ f1PhaseToContact q ∈ C'.O a c}
      let O4' := fun a b c d => {q ∈ O3' a b c | q ∈ O3' a c d ∧ q ∈ O3' a b d ∧ A' a b q ∈ O3' b c d}
      (∀ a b, O' a b ⊆ O (ref a) (ref b)) ∧
      (∀ a b c, O3' a b c ⊆ O3 (ref a) (ref b) (ref c)) ∧
      (∀ a b c d, O4' a b c d ⊆ O4 (ref a) (ref b) (ref c) (ref d)) ∧
      let op' := fun a b => op (ref a) (ref b)
      let C' := fun a b c => C (ref a) (ref b) (ref c)
      f1IsStructuredQuantization U' O' O3' O4' op' C' (fun a b f q => f (A' a b q)) ∧
      (∀ a b, f1IsSheafLocalOpMap (U' b) (O' a b) (op' a b) (A' a b)) ∧
      (∀ a b c X Y, IsOpen X → f1IsConic X → X ⊆ U' c →
        IsOpen Y → f1IsConic Y → Y ⊆ O3' a b c → MapsTo (A' a c) Y X →
        ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b c P))
          (f1ZProd m 0 (f1ZProd 0 m (C' a b c) (op' a c P)) (f1ZAdjoint 0 (C' a b c)))) ∧
      (∀ a b X Y, IsOpen X → f1IsConic X → X ⊆ U' a →
        IsOpen Y → f1IsConic Y → Y ⊆ O' a b → Y ⊆ X →
        ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (op' a b (op' b a P)) P)

end ProjectiveTwistorEinsteinGerms.Cards

end
