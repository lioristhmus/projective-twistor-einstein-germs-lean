module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.1–H.3. On the original double overlap, the roundtrip is conjugation
by the product of the mixed and diagonal associators. Correct the opposite
edge by the adjoint of that same unit. One sheaf map, independent of order,
inverts the original arrow on every matched pair of open subcones. -/
def T_h_3_origin_inverse_v6 : Prop :=
  ∀ {ι : Type} {s : RawCentralContactSeed ι} (X : H3InitialSimpleV4 s), X.Valid →
  ∀ i j : ι,
    let g := f1ContactSymplect (s.phi i j) (s.c i j)
    let r := f1ContactSymplect (s.phi j i) (s.c j i)
    let C := f1ZProd 0 0 (X.COp j i j) (X.COp j j j)
    let back := h4AdUnit (X.OOp j i) (f1ZAdjoint 0 C) ∘ X.phiOp j i
    LeftInvOn r g (X.OOp i j) ∧
    f1IsSheafLocalOpMap (X.OOp j i) (X.OOp j i) (X.phiOp j i ∘ X.phiOp i j) id ∧
    f1IsSheafLocalOpMap (X.OOp i j) (X.OOp j i) back r ∧
    ∀ V, IsOpen V → f1IsConic V → V ⊆ X.OOp j i →
      g5IsNormalizedUnitary V C ∧
      (∀ m P, f1ZIsAnalytic m V P →
        f1ZEqOn V (X.phiOp j i (X.phiOp i j P)) (g5Ad C m P)) ∧
      (∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (back (X.phiOp i j P)) P) ∧
      ∀ U, IsOpen U → f1IsConic U → U ⊆ X.OOp i j → MapsTo r V U →
        (∀ m Q, f1ZIsAnalytic m U Q →
          f1ZEqOn V (back Q) (g5Ad (f1ZAdjoint 0 C) m (X.phiOp j i Q))) ∧
        (MapsTo g U V → ∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn U (X.phiOp i j (back Q)) Q)

end ProjectiveTwistorEinsteinGerms.Cards
end
