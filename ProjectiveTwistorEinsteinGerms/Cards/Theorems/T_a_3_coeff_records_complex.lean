module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_a_3_coeff_records_complex : Prop :=
  ∀ (g : FormalNormalMetric.Metric ℂ) (Λ : ℂ) (U : FreeLists ℂ),
    FreeRecordsOver g Λ U ↔
      ∀ r : ℕ, sourceProjection r Λ
        (TensorCurvature.rawOfFamily (fun s => TensorCurvature.tensor (r := s)
          (fun (v : Fin s → Index) (a b c d : Index) =>
            MvPowerSeries.constantCoeff
              (FormalOrderedCovariantJets.curvatureJet g s (Sum.elim v ![a, b, c, d]))))) = U r

end ProjectiveTwistorEinsteinGerms.Cards
