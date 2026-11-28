module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

/-- Internal auxiliary card (§6.3). Fixed-argument jet equality survives a moving analytic readback in
the second map, jointly over the first map's whole spatial germ. -/
def T_6_3_joint_readout_jets_after_composition : Prop :=
  ∀ {X ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι] [Fintype κ] (N : ℕ) (F G : ℂ × X → ι → ℂ) (J I : ℂ × (ι → ℂ) → κ → ℂ) (x : X) (w : ι → ℂ),
    (F (0,x) = w) →
    (AnalyticAt ℂ F (0,x)) →
    (AnalyticAt ℂ G (0,x)) →
    (AnalyticAt ℂ J (0,w)) →
    (AnalyticAt ℂ I (0,w)) →
    (∀ᶠ p in 𝓝 x, jetTruncVec N (fun ε => F (ε,p)) = jetTruncVec N (fun ε => G (ε,p))) →
    (∀ᶠ y in 𝓝 w, jetTruncVec N (fun ε => J (ε,y)) = jetTruncVec N (fun ε => I (ε,y))) →
    (AnalyticAt ℂ (fun z : ℂ × X => J (z.1,F z)) (0,x) ∧
    AnalyticAt ℂ (fun z : ℂ × X => I (z.1,G z)) (0,x) ∧
    ∀ᶠ p in 𝓝 x, jetTruncVec N (fun ε => J (ε,F (ε,p))) =
      jetTruncVec N (fun ε => I (ε,G (ε,p))))

end ProjectiveTwistorEinsteinGerms.Cards
