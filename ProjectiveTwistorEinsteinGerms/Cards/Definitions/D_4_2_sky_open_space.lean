module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
public import Mathlib.Topology.Sets.Opens
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Topology TopologicalSpace

theorem skySpinP1Same_symm {a b : Bool} {t u : ℂ} (h : P1Same a t b u) : P1Same b u a t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨ne.symm,inv_ne_zero nz,(inv_inv _).symm⟩

theorem skySpinP1Same_trans {a b c : Bool} {t u v : ℂ}
    (h : P1Same a t b u) (k : P1Same b u c v) : P1Same a t c v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,_,rfl⟩
  · exact k
  · rcases k with ⟨rfl,rfl⟩ | ⟨bc,_,rfl⟩
    · exact Or.inr ⟨ab,by assumption,rfl⟩
    · exact Or.inl ⟨by cases a <;> cases b <;> cases c <;> simp_all,(inv_inv _).symm⟩

/-- Equality of representatives in the four standard charts of the sky. -/
def skySpinSetoid : Setoid ((Bool × Bool) × (ℂ × ℂ)) where
  r p q := P1P1Same p.1.1 p.1.2 p.2 q.1.1 q.1.2 q.2
  iseqv := ⟨fun _ => ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,
    fun h => ⟨skySpinP1Same_symm h.1,skySpinP1Same_symm h.2⟩,
    fun h k => ⟨skySpinP1Same_trans h.1 k.1,skySpinP1Same_trans h.2 k.2⟩⟩

/-- The product of the two spin projective lines, glued by the chart transitions of the sky. -/
def SkySpinPoint := Quotient skySpinSetoid

def skySpinChart (a b : Bool) (z : ℂ × ℂ) : SkySpinPoint := Quotient.mk skySpinSetoid ((a,b),z)

/-- A subset of the sky is open exactly when its pullback to each standard product chart is open. -/
instance : TopologicalSpace SkySpinPoint where
  IsOpen V := ∀ a b, IsOpen (skySpinChart a b ⁻¹' V)
  isOpen_univ := fun _ _ => isOpen_univ
  isOpen_inter := fun _ _ h k a b => (h a b).inter (k a b)
  isOpen_sUnion := by
    intro sets h a b
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun V hV => h V hV a b

/-- Read a genuine open in each standard chart. -/
def skyOpenPatchOfOpen (V : Opens SkySpinPoint) : SkyOpenPatch where
  domain a b := skySpinChart a b ⁻¹' V
  isOpen := V.isOpen
  invariant := fun h => by
    change skySpinChart _ _ _ ∈ V ↔ skySpinChart _ _ _ ∈ V
    rw [show skySpinChart _ _ _ = skySpinChart _ _ _ from Quotient.sound (s := skySpinSetoid) h]

/-- Membership in a saturated sky patch, descended to the quotient. -/
def skyOpenOfPatch (W : SkyOpenPatch) : Opens SkySpinPoint where
  carrier := Quotient.lift (fun p => p.2 ∈ W.domain p.1.1 p.1.2)
    (fun _ _ h => propext (W.invariant h))
  is_open' := W.isOpen

end ProjectiveTwistorEinsteinGerms.Cards
