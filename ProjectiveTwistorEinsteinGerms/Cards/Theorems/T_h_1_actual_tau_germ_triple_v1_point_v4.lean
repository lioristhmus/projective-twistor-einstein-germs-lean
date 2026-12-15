module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- The three actual module transitions on a common retained triple
induce an exact cocycle on all intrinsic degree-zero germs. Each corner
is realized by its given analytic straightening on the indicated window. -/
def T_h_1_actual_tau_germ_triple_v1_point_v4 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (I : Fin 3 → ι) (U : Fin 3 → Set F1PhasePt) (W : Fin 3 → Set ((ℂ × ℂ) × ℂ))
    (p : Fin 3 → (ℂ × ℂ) × ℂ),
    IsH3PointAlgebroidV4 Lam O → OpIsLocallyStandardModuleAtV2 O x →
    (∀ a, OpModDomLiftsInto O x (I a) (U a) (W a)) → (∀ a, p a ∈ W a) →
    (∀ a, ∃ (A : H1SymbolStdChart O x (I a) (U a) (W a) (p a))
      (S : H1ChosenStraighteningPhaseInverseV1 A.V A.rZ A.rTheta A.phase)
      (_op : H1ChosenStraighteningOperatorInverseV1 S A.straight),
      H1ChosenStraighteningV1 O x (I a) (p a).1 A.V A.rZ A.rTheta A.phase A.straight A.iso A.inv ∧
      S.U = U a ∧ h1SymbolCone A.V = W a) →
    let edge := fun a b : Fin 3 => a < b
    let Φ := fun a b : Fin 3 => f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
    (∀ a b, edge a b →
      OpModOvPair O x (I a) (I b) (W b) (W a) ∧ U a ⊆ O.OOp (I a) (I b) ∧
      Set.MapsTo (Φ a b) (U a) (U b) ∧
      ∃ c : ℂ, c ≠ 0 ∧ Φ a b (h1SymbolSkyLift O x (I a) (p a)) =
        h1SymbolSkyLift O x (I b) ((p b).1,c)) →
    U 0 ⊆ O.O3Op (I 0) (I 1) (I 2) →
    W 0 ⊆ opModDom3 O x (I 0) (I 1) (I 2) →
    W 2 ⊆ opModDomOv O x (I 2) (I 1) ∩ opModDomOv O x (I 2) (I 0) →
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
