module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Helper Card D3a: Radial-Scaling Series Tail, First-Lift Prefix, and Log-Flow Filtration

Pure statement card (zero `T_*` / `C_*` imports) providing the four core finite-prefix lemmas
feeding Block I-D Card D3 (`T_5_9_stage_prefix_determination_v1`):
1. **Radial-scaling `HasSum` tail lemma**: any analytic function `F` on open `U ⊆ ℂ^p` given by a
   pointwise `HasSum` of terms `f n` that vanish for `n < m` and scale homogeneously by `t ^ n`
   along the normal variables `S` lies in `k5LocIdeal S U m` (zero extra uniformity hypotheses!).
2. **S-4 `P.liftCorrection` `HasSum` tail**: for any `IsP59RepairPresentation P`, if two S-4
   class sequences agree for all `r < d`, then the difference of their analytic `HasSum` totals
   lies in `k5Ideal U (d + 3)`.
3. **`p59FirstLiftLog` finite prefix**: if two `IsOriginalInput` pairs agree on `(generationPlus,
   generationMinus)` for all `r ≤ d`, then there exist `δ > 0, R > 1` such that
   `p59FirstLiftLog a₁ i j - p59FirstLiftLog a₂ i j ∈ k5Ideal (supplementTubeOverlap δ R j i) (d + 1)`
   for every chart pair `(i, j)`.
4. **`generationPointFromLog` filtration via Eq. (37) (D1)**: if two cubic-gauge logarithm
   sequences agree modulo `k5Ideal V (D + 2)` on `V`, then `generationPointFromLog N h₁ i j` and
   `generationPointFromLog N h₂ i j` agree modulo `k5Ideal U (D + 1)` (`ContactNormalJetEq N D U`)
   with a uniform `-1` normal-derivative drop independent of `N`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

/-- Block I-D Card D3a: radial-scaling `HasSum` tail, S-4 `P.liftCorrection` tail, `p59FirstLiftLog`
finite prefix, and `generationPointFromLog` normal-ideal propagation. -/
def T_5_9_first_lift_prefix_v1 : Prop :=
  -- (1) Radial-scaling `HasSum` tail lemma (pointwise `HasSum` + analyticity ⇒ `k5LocIdeal`)
  (∀ (p : ℕ) (S : Finset (Fin p)) (U : Set (Fin p → ℂ)), IsOpen U →
    ∀ (m : ℕ) (F : (Fin p → ℂ) → ℂ) (f : ℕ → (Fin p → ℂ) → ℂ),
      AnalyticOnNhd ℂ F U →
      (∀ x ∈ U, HasSum (fun n => f n x) (F x)) →
      (∀ n < m, ∀ x ∈ U, f n x = 0) →
      (∀ n, ∀ x ∈ U, ∀ t : ℂ, (fun i => if i ∈ S then t * x i else x i) ∈ U →
        f n (fun i => if i ∈ S then t * x i else x i) = t ^ n * f n x) →
      F ∈ k5LocIdeal S U m) ∧
  -- (2) S-4 `P.liftCorrection` `HasSum` tail in `k5Ideal U (d + 3)`
  (∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    ∀ (d : ℕ) (i j : K5Chart) (U : Set P9Pt), IsOpen U →
      ∀ (c₁ c₂ : (r : ℕ) → D5C (r + 2)) (F₁ F₂ : P9Pt → ℂ),
        AnalyticOnNhd ℂ F₁ U → AnalyticOnNhd ℂ F₂ U →
        (∀ r < d, c₁ r = c₂ r) →
        (∀ w ∈ U, HasSum (fun r : ℕ => P.liftCorrection (r + 2) (c₁ r) i j w) (F₁ w)) →
        (∀ w ∈ U, HasSum (fun r : ℕ => P.liftCorrection (r + 2) (c₂ r) i j w) (F₂ w)) →
        (fun w => F₁ w - F₂ w) ∈ k5Ideal U (d + 3)) ∧
  -- (3) `p59FirstLiftLog` finite prefix on `supplementTubeOverlap δ R j i`
  (∀ (d : ℕ) (a₁ a₂ : OriginalInputRep),
    IsOriginalInput a₁ → IsOriginalInput a₂ →
    (∀ r ≤ d, generationPlus a₁ r = generationPlus a₂ r ∧
      generationMinus a₁ r = generationMinus a₂ r) →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ i j : K5Chart,
      (fun z => p59FirstLiftLog a₁ i j z - p59FirstLiftLog a₂ i j z) ∈
        k5Ideal (supplementTubeOverlap δ R j i) (d + 1)) ∧
  -- (4) `generationPointFromLog` normal-ideal propagation (`D + 2 → D`, uniform in `N`)
  (∀ (N D : ℕ) (i j : K5Chart) (U V : Set P9Pt),
    IsOpen U → IsOpen V → U ⊆ k5Overlap i j → MapsTo (k5Transition i j) U V →
    ∀ (h₁ h₂ : ℕ → P9Pt → ℂ),
      (∀ k < N, h₁ (k + 1) ∈ k5CubicGauge V ∧ h₂ (k + 1) ∈ k5CubicGauge V) →
      (∀ k < N, (fun w => h₁ (k + 1) w - h₂ (k + 1) w) ∈ k5Ideal V (D + 2)) →
      ∀ q : Fin 5,
        ContactNormalJetEq N D U
          (fun z => generationPointFromLog N h₁ i j z q)
          (fun z => generationPointFromLog N h₂ i j z q))

end ProjectiveTwistorEinsteinGerms.Cards

end
