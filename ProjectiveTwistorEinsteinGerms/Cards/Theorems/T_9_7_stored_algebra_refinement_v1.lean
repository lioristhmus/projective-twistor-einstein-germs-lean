module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Restrict the supplied operator comparisons and units to the same finite
contact refinement, before choosing the modules. -/
def T_9_7_stored_algebra_refinement_v1 : Prop :=
  ∀ (ι κ : Type) (ref : κ → ι)
    (U : ι → Set F1PhasePt) (O_par O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (op : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym)
    (A : ι → ι → F1PhasePt → F1PhasePt)
    (U' : κ → Set F1PhasePt) (O' : κ → κ → Set F1PhasePt)
    (O3' : κ → κ → κ → Set F1PhasePt) (O4' : κ → κ → κ → κ → Set F1PhasePt)
    (A' : κ → κ → F1PhasePt → F1PhasePt),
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
    (∀ a, IsOpen (U' a) ∧ f1IsConic (U' a) ∧ U' a ⊆ U (ref a)) →
    (∀ a b, IsOpen (O' a b) ∧ f1IsConic (O' a b) ∧ O' a b ⊆ U' a ∧
      O' a b ⊆ O (ref a) (ref b) ∧ EqOn (A' a b) (A (ref a) (ref b)) (O' a b) ∧
      MapsTo (A' a b) (O' a b) (O' b a)) →
    (∀ a b c, IsOpen (O3' a b c) ∧ f1IsConic (O3' a b c) ∧
      O3' a b c ⊆ O' a b ∧ O3' a b c ⊆ O' a c ∧
      O3' a b c ⊆ O3 (ref a) (ref b) (ref c) ∧ MapsTo (A' a b) (O3' a b c) (O' b c)) →
    (∀ a b c d, IsOpen (O4' a b c d) ∧ f1IsConic (O4' a b c d) ∧
      O4' a b c d ⊆ O3' a b c ∧ O4' a b c d ⊆ O3' a c d ∧ O4' a b c d ⊆ O3' a b d ∧
      O4' a b c d ⊆ O4 (ref a) (ref b) (ref c) (ref d) ∧
      MapsTo (A' a b) (O4' a b c d) (O3' b c d)) →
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
