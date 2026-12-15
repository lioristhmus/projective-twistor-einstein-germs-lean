module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- H.3, L4649, L4692–4695, on a fixed fibre. Given the local comparisons
and their triple ratio law, a single family of nonzero weights with any
chosen nonzero normalization intertwines every representative having the
same germ comparison and symbol. The scalar solutions form one line. -/
def T_h_3_fibre_glue_v5 : Prop :=
  ∀ {ι α : Type} (Y : IndependentOperatorTuple ι) (x : MPt)
    (Z : α → Set F1QuadricPt) (o : α) (label : α → ι) (A : α → H3FibreWindowV5)
    (q : α → F1QuadricPt → H3ModQ) (Q : α → α → F1QuadricPt → OpModSec → OpModSec)
    (J : α → α → H3ModQ → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let c := fun i j z => h3FibreRatioV5 Y x (label i) (label j) (A i) (A j) (J i j) (q i z)
    let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * c i j z = b j
    (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ i, ContinuousOn (q i) (U i)) →
    (∀ i j, ∀ z ∈ U i ∩ U j, H3FibreGermRatioV5 Y x (label i) (label j)
      (A i) (A j) (q i z) (Q i j z) (J i j)) →
    (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z * c j k z = c i k z) →
    ∀ r : ℂ, r ≠ 0 → ∃ b : α → ℂ, b o = r ∧ (∀ i, b i ≠ 0) ∧ solves b ∧
      (∀ f, solves f → ∀ i, f i = (f o / r) * b i) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
        H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z) Q' (J i j) →
        let u := q i z
        let w := h3FibreMoveV5 Y (label i) (label j) u
        ∀ T S : Set H3ModQ, IsOpen T → u ∈ T → IsOpen S → w ∈ S →
          ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ T ∩ (A i).V ∧
            IsOpen W ∧ w ∈ W ∧ W ⊆ S ∩ (A j).V ∧
            let Wi := h1SymbolCone X
            let Wj := h1SymbolCone W
            OpModOvPair Y x (label i) (label j) Wj Wi ∧
            OpModOvPair Y x (label j) (label i) Wi Wj ∧
            (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
            ∀ d v, opModIsAnalytic d Wj v →
              opModEqOn Wi
                (opModSmul (b i) ((A i).read (Y.tauMod x (label i) (label j) ((A j).back v))))
                (Q' (opModSmul (b j) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
