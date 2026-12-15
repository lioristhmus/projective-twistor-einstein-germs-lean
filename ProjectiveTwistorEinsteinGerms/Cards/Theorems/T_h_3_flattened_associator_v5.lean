module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- H.3, lines 4680–4690. On compatible conic windows of one operator atlas,
straightening transports the old normalized associator and its conjugation
law to the flattened overlaps. The middle inverse is only required on
analytic symbols of the old middle window. No module data are required. -/
def T_h_3_flattened_associator_v5 : Prop :=
  ∀ (ι : Type) (O : IndependentOperatorTuple ι) (a b c : ι)
    (A B D U V W : Set F1PhasePt) (La Rb Lb Rc : F1ZSym → F1ZSym)
    (pa rb pb rc : F1PhasePt → F1PhasePt),
    f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
      (opClassicalSymbolMap O.phiY O.cY) →
    (∀ i j, f1IsSheafLocalOpMap (O.UOp j) (O.OOp i j) (O.phiOp i j)
      (f1ContactSymplect (O.phiY i j) (O.cY i j))) →
    (∀ i j k X Y,
      IsOpen X → f1IsConic X → X ⊆ O.UOp k →
      IsOpen Y → f1IsConic Y → Y ⊆ O.O3Op i j k →
      MapsTo (f1ContactSymplect (O.phiY i k) (O.cY i k)) Y X →
      ∀ m P, f1ZIsAnalytic m X P →
        f1ZEqOn Y (O.phiOp i j (O.phiOp j k P))
          (g5Ad (O.COp i j k) m (O.phiOp i k P))) →
    IsOpen A → f1IsConic A → A ⊆ O.O3Op a b c →
    IsOpen B → f1IsConic B → B ⊆ O.OOp b c →
    IsOpen D → f1IsConic D → D ⊆ O.UOp c →
    MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) A B →
    MapsTo (f1ContactSymplect (O.phiY b c) (O.cY b c)) B D →
    MapsTo (f1ContactSymplect (O.phiY a c) (O.cY a c)) A D →
    MapsTo pa U A →
    f1IsLocalOpMap A U La (fun f q => f (pa q)) →
    f1IsLocalOpMap V B Rb (fun f q => f (rb q)) →
    f1IsLocalOpMap B V Lb (fun f q => f (pb q)) →
    f1IsLocalOpMap W D Rc (fun f q => f (rc q)) →
    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B (Rb (Lb Q)) Q) →
    g5IsNormalizedUnitary U (La (O.COp a b c)) ∧
    ∀ m P, f1ZIsAnalytic m W P →
      f1ZEqOn U ((La ∘ O.phiOp a b ∘ Rb) ((Lb ∘ O.phiOp b c ∘ Rc) P))
        (g5Ad (La (O.COp a b c)) m ((La ∘ O.phiOp a c ∘ Rc) P))

end ProjectiveTwistorEinsteinGerms.Cards
end
