module

public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent FormalNormalMetric

def T_a_3_coeff_ricci_contraction_step : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R),
    FormalNormalMetric.IsMarkedMetric g →
    ∀ (r : ℕ) (F : FormalOrderedCovariantJets.Tensor R r) (t : Index) (v : Fin r → Index)
      (b c : Index),
      (∑ a : Index, ∑ d : Index, inverse g a d *
        FormalOrderedCovariantJets.step g F (Sum.elim (Fin.cons t v) ![a, b, c, d])) =
      MvPowerSeries.pderiv t
          (∑ a : Index, ∑ d : Index, inverse g a d * F (Sum.elim v ![a, b, c, d])) -
        (∑ i : Fin r, ∑ m : Index, christoffel g m t (v i) *
          ∑ a : Index, ∑ d : Index,
            inverse g a d * F (Sum.elim (Function.update v i m) ![a, b, c, d])) -
        (∑ m : Index, christoffel g m t b *
          ∑ a : Index, ∑ d : Index, inverse g a d * F (Sum.elim v ![a, m, c, d])) -
        (∑ m : Index, christoffel g m t c *
          ∑ a : Index, ∑ d : Index, inverse g a d * F (Sum.elim v ![a, b, m, d]))

end ProjectiveTwistorEinsteinGerms.Cards
