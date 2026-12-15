module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_source_affine_comparison

/-!
# Section 8.1 Coboundary Invariance Interfaces (`D_8_1_coboundary_invariance_defs_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) packaging the
coboundary invariance of the fixed-rule generator and prescribed normalizer under
`OriginalInputEquiv` (manuscript §8.1 L1513): identical canonical free-record dictionary,
identical finite stages and stored jets at all orders `(N, d)`, literal transfer of Cartan and
analytic witnesses, exact analytic stored-tuple equality on neighborhoods of the compact sky,
and the identity `P81SourceComparison.identity` on contact and affine transitions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Two `k`-parameter generation inputs represent the same original cohomology family: identical
parameter domains and numerical labels, with cohomologous original source representatives at
every base parameter. -/
def GenerationInputCohomologous {k : ℕ} (a₁ a₂ : GenerationInput k) : Prop :=
  a₁.base = a₂.base ∧ a₁.retained = a₂.retained ∧ a₁.label = a₂.label ∧
  ∀ p ∈ a₁.base, OriginalInputEquiv (a₁.input p) (a₂.input p)

/-- Identity contact-affine comparison between two normalized analytic outputs `B₁, B₂` at
`ε = 1` and parameter `p`: on every chart `i`, `P81SourceComparison.identity` preserves the
model contact form `k5AlphaCLM`, acts as the identity on `P81AffineChart`, and near every
compact model sky overlap `CompactModelSkyOverlap i j z` the stored contact transitions,
multipliers, optical matrices, Cauchy states, and affine transitions of `B₁` and `B₂` agree
identically. -/
def IsIdentityNormalizedComparisonAtOne {k : ℕ}
    (B₁ B₂ : AnalyticGenerationNormalization k) (p : GenerationParam k) : Prop :=
  ∀ i : K5Chart,
    let U : Set P9Pt := B₁.D.chart i ∩ B₂.D.chart i
    ∃ hU : IsOpen U,
      let I_id := P81SourceComparison.identity U hU
      I_id.IsContactAffine k5AlphaCLM k5AlphaCLM ∧
      AnalyticOnNhd ℂ I_id.affine I_id.affineSource ∧
      Set.EqOn I_id.affine id I_id.affineSource ∧
      ∀ j : K5Chart, ∀ z : P9Pt, CompactModelSkyOverlap i j z →
        ∃ (W : Set P9Pt) (ρ : ℝ),
          IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ 0 < ρ ∧
          ∀ w ∈ W,
            I_id.ray w = w ∧
            storedPoint (B₁.Y p 1) i j w = storedPoint (B₂.Y p 1) i j w ∧
            (∀ inv : Bool,
              B₁.Y p 1 (.multiplier i j inv) w = B₂.Y p 1 (.multiplier i j inv) w) ∧
            (∀ inv : Bool,
              storedOptical (B₁.Y p 1) i j inv w = storedOptical (B₂.Y p 1) i j inv w) ∧
            (∀ q : Fin 2,
              B₁.Y p 1 (.cauchy i q) w = B₂.Y p 1 (.cauchy i q) w) ∧
            ∀ t ∈ Metric.ball (0 : ℂ) ρ,
              I_id.affine (w, t) = (w, t) ∧
              storedAffine (B₁.Y p 1) i j (w, t) = storedAffine (B₂.Y p 1) i j (w, t)

end ProjectiveTwistorEinsteinGerms.Cards

end
