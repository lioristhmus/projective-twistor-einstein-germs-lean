module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Topology

/-- Restrict a supplied relative H.1 germ to a smaller open parameter window.
Both the actual embedding into the same separated ambient and the specified
old chart representative of each retained row are inherited literally. -/
def T_h_4c2d_h1_restrict_same_germ_v1 : Prop :=
  ∀ {k : ℕ} {ι Z : Type} [TopologicalSpace Z] {I : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (U V : Set (H1PassiveParameterV1 k)), IsOpen U → U ⊆ V →
    let A := fun i => ↥(h4c2dActualGermChartV1 O V i)
    let B := fun i => ↥(h4c2dActualGermChartV1 O U i)
    ∀ (cap : ∀ i, Set (A i)) (e : ∀ i, ↥(cap i) → Z),
      (∀ i, IsOpen (cap i)) →
      (∀ i, IsOpenEmbedding (e i)) →
      (∀ i j (x : ↥(cap i)) (y : ↥(cap j)),
        e i x = e j y ↔
          x.val.val.1 = y.val.val.1 ∧ AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY
            (O x.val.val.1.1 x.val.val.1.2).phiY (i, x.val.val.2) (j, y.val.val.2)) →
      ∀ (tag : I → ι) (old : ∀ a, ↥(cap (tag a))),
        (∀ a, (old a).val.val.1 ∈ U) →
      ∃ (cap' : ∀ i, Set (B i)) (e' : ∀ i, ↥(cap' i) → Z),
        (∀ i, IsOpen (cap' i)) ∧ (∀ i, IsOpenEmbedding (e' i)) ∧
        (∀ i (x : ↥(cap' i)), ∃ y : ↥(cap i),
          y.val.val = x.val.val ∧ e' i x = e i y) ∧
        (∀ i j (x : ↥(cap' i)) (y : ↥(cap' j)),
          e' i x = e' j y ↔
            x.val.val.1 = y.val.val.1 ∧ AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY
              (O x.val.val.1.1 x.val.val.1.2).phiY (i, x.val.val.2) (j, y.val.val.2)) ∧
        (∀ a, ∃ x : ↥(cap' (tag a)),
          x.val.val = (old a).val.val ∧ e' (tag a) x = e (tag a) (old a))

end ProjectiveTwistorEinsteinGerms.Cards

end
