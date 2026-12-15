module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6 in the two specified module charts. Given the local
inner comparison of operator transitions, twist the original module
transition by the adjoint. It is semilinear in all orders, solves the
third equation uniquely, has the specified inverse followed in the
correct order, and preserves the original degree-zero symbol and germ. -/
def T_9_12_gauged_module_fibre_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {Ai Aj K A : F1ZSym → F1ZSym} {M Z J S : Set F1PhasePt}
    {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {U : F1ZSym},
    OpIsLocallyStandardModuleAtV2 O x →
    OpModOvPair O x i j Zj Zi → OpModOvPair O x j i Zi Zj →
    h912RechartedModuleV1 O x i Ai M Z Zi →
    h912RechartedModuleV1 O x j Aj J S Zj → g5IsNormalizedUnitary Z U →
    (∀ m P, f1ZIsAnalytic m S P →
      f1ZIsAnalytic m Z (A P) ∧ f1ZEqOn Z (K P) (g5Ad U m (A P))) →
    (∀ l b, opModIsAnalytic l Zj b → ∀ m P, f1ZIsAnalytic m S P →
      f1ZIsAnalytic m Z (K P) ∧
      opModEqOn Zi (O.tauMod x i j (h912RechartActV1 O x j Aj P b))
        (h912RechartActV1 O x i Ai (K P) (O.tauMod x i j b))) →
    ∀ {R : OpModSec → OpModSec},
    (∀ l a, opModIsAnalytic l Zi a →
      opModIsAnalytic l Zj (R a) ∧ opModEqOn Zi (O.tauMod x i j (R a)) a) →
    let act := h912RechartActV1 O x i Ai
    let actJ := h912RechartActV1 O x j Aj
    let tr := O.tauMod x i j
    let tr' := fun b => act (f1ZAdjoint 0 U) (tr b)
    let back := fun b => R (act U b)
    h4IsOpModSemiOn S Zj Zi actJ act A tr' ∧
    (∀ l b, opModIsAnalytic l Zj b →
      opModEqOn Zi (tr b) (act U (tr' b)) ∧ opModEqOn Zj (back (tr' b)) b ∧
      ∀ a, opModIsAnalytic l Zi a → opModEqOn Zi (tr b) (act U a) → opModEqOn Zi a (tr' b)) ∧
    (∀ l a, opModIsAnalytic l Zi a →
      opModIsAnalytic l Zj (back a) ∧ opModEqOn Zi (tr' (back a)) a ∧
      ∀ m P, f1ZIsAnalytic m S P →
        opModEqOn Zj (back (act (A P) a)) (actJ P (back a))) ∧
    (∀ b : H1SymbolSection Zj,
      (∀ y ∈ Zi, opModPrincipal 0 (tr' b.val) y.1 y.2 = opModPrincipal 0 (tr b.val) y.1 y.2) ∧
      ∃ (h₁ : opModIsAnalytic 0 Zi (tr' b.val)) (h₂ : opModIsAnalytic 0 Zi (tr b.val)),
        ∀ y (hy : y ∈ Zi) (L : OpModDomLiftsInto O x i M Zi),
          (Quot.mk _ ⟨M,Zi,L,hy,⟨tr' b.val,h₁⟩⟩ : H1RootGermV1 O x i y) =
          Quot.mk _ ⟨M,Zi,L,hy,⟨tr b.val,h₂⟩⟩)

end ProjectiveTwistorEinsteinGerms.Cards
end
