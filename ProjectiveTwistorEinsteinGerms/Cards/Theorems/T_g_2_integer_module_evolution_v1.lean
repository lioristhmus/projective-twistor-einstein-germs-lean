module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The actual G.2 Volterra evolution descends to integer-indexed module
sections. Every valid filtration bound gives the same descended operator.
The zero-padding identity also holds for the exact reverse evolution. -/
def T_g_2_integer_module_evolution_v1 : Prop :=
  ∀ (B : ℂ → F1ZSym) (χ η : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ),
    let S := fun a m => g2TangentEvol B χ η lam J m a
    let SInv := fun a m => g2TangentEvolInv B χ η lam J a m
    let Z := fun (s : ℕ) (m : G1ModForm) (k : ℕ) (q : G1Q) (t : ℂ) =>
      if k < s then 0 else m (k-s) q t
    (∀ (a : ℂ) (s : ℕ) (m : G1ModForm), S a (Z s m) = Z s (S a m) ∧
      SInv a (Z s m) = Z s (SInv a m)) ∧
    ∀ (D : Set ℂ) (V₀ V₁ V₂ V_B : Set G1Q),
      g2IsTangentConeFlow D V₀ V₁ V₂ V_B B χ η lam J →
      ∀ V : Set G1Q, IsOpen V → V ⊆ V₂ →
      let Eval := fun a => V₁ ∩ χ a ⁻¹' V
      ∃ E : ℂ → OpModSec → OpModSec,
        (∀ a ∈ D, ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
          opModEqOn (h1SymbolCone (Eval a)) (E a v)
            (opModOfH3Form d (S a (opModToH3Form d v)))) ∧
        (∀ a ∈ D, ∀ L : Set G1Q, IsOpen L → L ⊆ V →
          ∀ d (v w : OpModSec), opModIsAnalytic d (h1SymbolCone V) v →
          opModIsAnalytic d (h1SymbolCone V) w → opModEqOn (h1SymbolCone L) v w →
          opModEqOn (h1SymbolCone (V₁ ∩ χ a ⁻¹' L)) (E a v) (E a w)) ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
          opModEqOn (h1SymbolCone (Eval 0)) (E 0 v) v) ∧
        ∀ a ∈ D, ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
          ∀ qt ∈ g1ConeDom (Eval a), E a v d (qt.1 0,qt.1 1) qt.2 =
            J a qt.1 * v d (χ a qt.1 0,χ a qt.1 1) (lam a qt.1 * qt.2)

end ProjectiveTwistorEinsteinGerms.Cards
