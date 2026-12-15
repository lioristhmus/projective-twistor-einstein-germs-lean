module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.1–H.3. On the original joint parents, the tests on the three
position symbols of each directed arrow suffice. The inverse family
is constructed from the original associators, without a joint hypothesis
on those units, on the corrected inverse or on a moving simple. -/
def T_h_3_origin_back_v6 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (s : RelativeContactSeed E ι) (S : E → RawCentralContactSeed ι)
    (A : ∀ b, H3InitialSimpleV4 (S b)) (Ω : Set E),
    IsOpen Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).O = s.O b ∧ (S b).phi = s.phi b ∧ (S b).c = s.c b) →
    (∀ b ∈ Ω, (A b).Valid) →
    (∀ b ∈ Ω, ∀ i j, ∀ y ∈ (A b).OOp i j,
      ∃ (Δ : Set E) (U : Set F1PhasePt), b ∈ Δ ∧ Δ ⊆ Ω ∧ y ∈ U ∧
        (∀ p ∈ Δ, U ⊆ (A p).OOp i j) ∧
        ∀ l : Fin 3, f4FamilyIsAnalytic 0 Δ U (fun p => (A p).phiOp i j (f1ZCoordY l))) →
    ∀ (O : E → IndependentOperatorTuple ι),
      (∀ b ∈ Ω, (O b).OOp = (A b).OOp ∧ (O b).phiY = (S b).phi ∧
        (O b).cY = (S b).c ∧ (O b).phiOp = (A b).phiOp) →
      let back := fun b i j => h4AdUnit ((A b).OOp j i)
        (f1ZAdjoint 0 (f1ZProd 0 0 ((A b).COp j i j) ((A b).COp j j j))) ∘ (A b).phiOp j i
      H3PassiveInvertibleEdgesV5 Ω O back

end ProjectiveTwistorEinsteinGerms.Cards
end
