module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Change of adapted coordinates by a spin pair (manuscript 168, check 2.4-D).
For `s ∈ SL(2,ℂ) × SL(2,ℂ)` and `L = L_s = FullSpinGroup.vectorAction s`:
(a) if `g` is a marked Einstein germ, so is `L^* g`, and its free records are those of `g`
changed by the finite spin frame change `s` (`FiniteSpinCovariantAction.changedFrame`);
(b) if `F` is a fixed-mark isometry from `g` to `h`, then `L⁻¹ ∘ F ∘ L` is one from `L^* g` to
`L^* h`;
(c) `g` and `h` are fixed-mark isometric exactly when `L^* g` and `L^* h` are. -/
def T_2_4_adapted_coordinates_change : Prop :=
  ∀ (Λ : ℂ) (s : FullSpinGroup.Spin) (g h : MetricField),
    (IsMarkedEinsteinGerm Λ g →
      IsMarkedEinsteinGerm Λ
          (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g) ∧
        ∀ r : ℕ,
          germPlusRecord Λ
              (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g) r =
            FiniteSpinCovariantAction.changedFrame s (r + 4) r (germPlusRecord Λ g r) ∧
          germMinusRecord Λ
              (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g) r =
            FiniteSpinCovariantAction.changedFrame s r (r + 4) (germMinusRecord Λ g r)) ∧
    (∀ F : Point → Point, IsFixedMarkIsometryVia F g h →
      IsFixedMarkIsometryVia
        (fun y => (FullSpinGroup.vectorAction s).symm (F (FullSpinGroup.vectorAction s y)))
        (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g)
        (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) h)) ∧
    (FixedMarkIsometric g h ↔
      FixedMarkIsometric
        (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) g)
        (ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction s)) h))

end ProjectiveTwistorEinsteinGerms.Cards
