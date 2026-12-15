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

/-- A finite marked Darboux refinement carrying the literal analytic
comparisons and triple units of a prescribed cotangent atlas. -/
def T_9_7_prescribed_quantized_refinement_v1 : Prop :=
  ∀ (Lam : ℂ) (C₀ : CalibratedAffineTuple K5Chart)
    (U : K5Chart → Set F1PhasePt) (O_par O : K5Chart → K5Chart → Set F1PhasePt)
    (O3 : K5Chart → K5Chart → K5Chart → Set F1PhasePt)
    (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set F1PhasePt)
    (op : K5Chart → K5Chart → F1ZSym → F1ZSym) (C : K5Chart → K5Chart → K5Chart → F1ZSym)
    (A : K5Chart → K5Chart → F1PhasePt → F1PhasePt),
    IsCalibratedAffineObject Lam C₀ → h4IsDarbouxCalibratedAffine C₀ →
    (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
      AtlasInChart C₀.O (C₀.Q 0 i.2 i.1 q) i ∧
      atlasCoord C₀.phi (C₀.Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2]) →
    (∀ i q, q ∈ f1ConicSector → f1PhaseToContact q ∈ C₀.U i → q ∈ U i) →
    (∀ i j q, q ∈ f1ConicSector → f1PhaseToContact q ∈ C₀.O i j →
      f1ContactSymplect (C₀.phi i j) (C₀.c i j) q = A i j q) →
    (∀ i j q, q ∈ f1ConicSector → CompactModelSkyOverlap i j (f1PhaseToContact q) → q ∈ O i j) →
    (∀ i j l q, q ∈ f1ConicSector → CompactModelSkyOverlap i j (f1PhaseToContact q) →
      CompactModelSkyOverlap i l (f1PhaseToContact q) → q ∈ O3 i j l) →
    (∀ i j l m q, q ∈ f1ConicSector → CompactModelSkyOverlap i j (f1PhaseToContact q) →
      CompactModelSkyOverlap i l (f1PhaseToContact q) → CompactModelSkyOverlap i m (f1PhaseToContact q) →
      q ∈ O4 i j l m) →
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
    ∃ (n : ℕ) (C' : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
      (modPatch : Fin n → P1P1Chart) (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ) (W_sky : Set MPt)
      (h_to : CalibratedAffineHom K5Chart (Fin n)) (h_from : CalibratedAffineHom (Fin n) K5Chart),
      IsCalibratedAffineObject Lam C' ∧ h4IsDarbouxCalibratedAffine C' ∧
      h4IsCalibratedAffineFiniteRefinement C₀ C' ref ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C₀ C' h_to ∧ IsCalibratedAffineComparison C' C₀ h_from ∧
      CalibratedAffineComparisonGermEq C₀ C₀ (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C₀) ∧
      CalibratedAffineComparisonGermEq C' C' (h4CompAffHom C₀ h_from h_to) (idCalibratedAffineHom C') ∧
      W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      (∀ x ∈ W_sky, ∀ (a b : Bool) (q : ℂ × ℂ), ∃ i, modPatch i = (a, b) ∧ AtlasInChart C'.O (C'.Q x a b q) i) ∧
      (∀ a : Fin n,
        let σ := modPatch a
        let D_a := {p : MPt × (ℂ × ℂ) | p.1 ∈ W_sky ∧ AtlasInChart C'.O (C'.Q p.1 σ.1 σ.2 p.2) a}
        IsOpen D_a ∧ AnalyticOnNhd ℂ (fun p => skyFrame p.1 a p.2) D_a ∧ ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
      (∀ x : MPt, ∀ a b : Fin n, ∀ q : ℂ × ℂ, x ∈ W_sky →
        let σ := modPatch a
        let τ := modPatch b
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart C'.O (C'.Q x σ.1 σ.2 q) a → AtlasInChart C'.O (C'.Q x σ.1 σ.2 q) b →
        C'.c a b (atlasCoord C'.phi (C'.Q x σ.1 σ.2 q) a) * skyFrame x a q =
          h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) ∧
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
