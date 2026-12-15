module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- The original H.1 transitions on a marked triple, supplied by restrictions
of the given chart standardizations and the original analytic overlap maps. -/
def T_h_3_actual_marked_germ_triple_v1_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (I : Fin 3 → ι) (D : Fin 3 → Set F1PhasePt) (S : Fin 3 → Set ((ℂ × ℂ) × ℂ))
    (p : Fin 3 → (ℂ × ℂ) × ℂ)
    (V : Fin 3 → Set H3ModQ) (rZ rΘ : Fin 3 → ℝ)
    (phase : Fin 3 → F1PhasePt → F1PhasePt) (st : Fin 3 → F1ZSym → F1ZSym)
    (iso isoInv : Fin 3 → OpModSec → OpModSec),
    IsH3PointAlgebroidV4 Lam O → OpIsLocallyStandardModuleAtV2 O x →
    (∀ a, OpModDomLiftsInto O x (I a) (D a) (S a) ∧ p a ∈ S a ∧
      H1ChosenStraighteningV1 O x (I a) (p a).1 (V a) (rZ a) (rΘ a)
        (phase a) (st a) (iso a) (isoInv a)) →
    let edge := fun a b : Fin 3 => a < b
    let Φ := fun a b : Fin 3 => f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
    let ang := fun a b : Fin 3 => fun w : (ℂ × ℂ) × ℂ =>
      (p1p1Coord (O.modPatch (I a)) (O.modPatch (I b)) w.1,w.2)
    (∀ a b, edge a b → OpModOvPair O x (I a) (I b) (S b) (S a) ∧
      D a ⊆ O.OOp (I a) (I b) ∧ ang a b (p a) = p b ∧
      ∃ c : ℂ, c ≠ 0 ∧ Φ a b (h1SymbolSkyLift O x (I a) (p a)) =
        h1SymbolSkyLift O x (I b) ((p b).1,c)) →
    D 0 ⊆ O.O3Op (I 0) (I 1) (I 2) →
    S 0 ⊆ opModDom3 O x (I 0) (I 1) (I 2) →
    S 2 ⊆ opModDomOv O x (I 2) (I 1) ∩ opModDomOv O x (I 2) (I 0) →
    ∃ (U : Fin 3 → Set F1PhasePt) (W : Fin 3 → Set ((ℂ × ℂ) × ℂ)),
      (∀ a, U a ⊆ D a ∧ W a ⊆ S a ∧ OpModDomLiftsInto O x (I a) (U a) (W a) ∧ p a ∈ W a) ∧
      ∃ E : ∀ a b : Fin 3, edge a b → H1RootGermV1 O x (I b) (p b) → H1RootGermV1 O x (I a) (p a),
        (∀ a b (hab : edge a b),
          ∀ (hLb : OpModDomLiftsInto O x (I b) (U b) (W b)) (hp_b : p b ∈ W b)
            (hLa : OpModDomLiftsInto O x (I a) (U a) (W a)) (hp_a : p a ∈ W a)
            (v : H1SymbolSection (W b)) (h : opModIsAnalytic 0 (W a) (O.tauMod x (I a) (I b) v.val)),
          E a b hab (Quot.mk _ ⟨U b,W b,hLb,hp_b,v⟩) =
            Quot.mk _ ⟨U a,W a,hLa,hp_a,⟨O.tauMod x (I a) (I b) v.val,h⟩⟩) ∧
        ∀ v, E 0 1 (by decide) (E 1 2 (by decide) v) = E 0 2 (by decide) v
  
end ProjectiveTwistorEinsteinGerms.Cards

end
