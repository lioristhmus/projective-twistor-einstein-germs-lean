module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Compare the stored graph and the selected angle at the same physical launch
before substituting the marked four-evaluation inverse. -/
def T_6_3_stored_pre_eval_sky_rows_from_model_jets : Prop :=
  ∀ (N : ℕ), ∀ (i : K5Chart), ∀ (q : K5Dir), ∀ (Yf : ℂ → StoredRayTuple ℂ), ∀ (Yc : ℂ → StoredRayTuple ℂ), ∀ (Zf : ℂ × (Point × K5Dir) → P9Pt), ∀ (Zc : ℂ × (Point × K5Dir) → P9Pt), (let b := ((0 : ℂ),(0 : Point),q)
    let Uf := fun z : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Yf z.1) i z.2.1 z.2.2
    let Uc := fun z : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Yc z.1) i z.2.1 z.2.2
    AnalyticAt ℂ Zf (0,(0 : Point),-q) → AnalyticAt ℂ Zc (0,(0 : Point),-q) →
    AnalyticAt ℂ Uf b → AnalyticAt ℂ Uc b → Uf b = -q → Uc b = -q →
    (∀ᶠ p : Point × K5Dir in 𝓝 (0,-q),
      jetTruncVec N (fun ε => Zf (ε,p)) = jetTruncVec N (fun ε => Zc (ε,p))) →
    (∀ᶠ z in 𝓝 b, let w := Zf (z.1,z.2.1,Uf z)
      w 2 = z.2.2 0 ∧ w 4 = z.2.2 1 ∧ Yf z.1 (.graphBeforeEvaluation i) z.2 = k5GraphU w) →
    (∀ᶠ z in 𝓝 b, let w := Zc (z.1,z.2.1,Uc z)
      w 2 = z.2.2 0 ∧ w 4 = z.2.2 1 ∧ Yc z.1 (.graphBeforeEvaluation i) z.2 = k5GraphU w) →
    ∀ᶠ p : Point × K5Dir in 𝓝 (0,q),
      jetTruncVec N (fun ε => Uf (ε,p)) = jetTruncVec N (fun ε => Uc (ε,p)) ∧
      jetTrunc N (fun ε => Yf ε (.graphBeforeEvaluation i) p) =
        jetTrunc N (fun ε => Yc ε (.graphBeforeEvaluation i) p))

end ProjectiveTwistorEinsteinGerms.Cards
