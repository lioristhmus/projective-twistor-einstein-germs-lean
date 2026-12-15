module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_projective_calibration
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Appendix D.9, 3522. If the complex overlap is calibrated near the mark, continuity
of its top-left adapted entry and its marked value select the section-preserving branch
on a neighborhood. This is the germ conclusion, with the moving optical section equation. -/
def T_5_7_calibrated_section_germ : Prop :=
  ∀ (Zi Zj : Type) [TopologicalSpace Zj] (o : Zj) (φ : Zj → Zi)
    (si : Zi → P57State ℂ) (sj : Zj → P57State ℂ) (B : Zj → P57Matrix ℂ) (c : Zj → ℂˣ),
    let T := p57Adapt φ si sj B
    ContinuousAt (fun z => T z 0 0) o → T o 0 0 = 1 →
    (∀ᶠ z in 𝓝 o, (B z).det = (c z : ℂ) ∧ p57PreservesInfinity (T z) ∧
      p57HasCalibratedSlope (T z) (c z)) →
    ∀ᶠ z in 𝓝 o, T z 0 0 = 1 ∧ T z = p57Triangle (T z 0 1) (c z) ∧
      (B z).mulVec (p57Column (sj z)) = p57Column (si (φ z))

end ProjectiveTwistorEinsteinGerms.Cards
