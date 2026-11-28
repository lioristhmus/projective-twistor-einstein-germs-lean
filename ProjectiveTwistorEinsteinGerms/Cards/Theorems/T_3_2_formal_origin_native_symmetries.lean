module

public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

def T_3_2_formal_origin_native_symmetries : Prop :=
  ∀ g : FormalNormalMetric.Metric ℂ, FormalNormalMetric.IsMarkedMetric g → ∀ r : ℕ,
    let Φ : TensorCurvature.Family := fun s => TensorCurvature.tensor (r := s)
      (fun (v : Fin s → Index) (a b c d : Index) =>
        MvPowerSeries.constantCoeff
          (FormalOrderedCovariantJets.curvatureJet g s (Sum.elim v ![a, b, c, d])))
    TensorCurvature.NativeAlgebraic (Φ r) ∧ TensorCurvature.nativeInnermost r (Φ r) ∧
      TensorCurvature.NativeCommutatorAt r Φ

end ProjectiveTwistorEinsteinGerms.Cards
