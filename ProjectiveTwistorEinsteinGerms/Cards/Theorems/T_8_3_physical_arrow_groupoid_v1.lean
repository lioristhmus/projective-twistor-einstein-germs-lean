module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1

/-!
# Section 8.3 Block PA (Part 2): Source-Dependent Composition, Inverse Law, Exact `SL_2 × SL_2` Associativity, and Metric-Level Theorem 8.3 Milestone

Pure statement card (zero `T_*` / `C_*` / `S_*` imports) completing the metric-level physical
spin-arrow groupoid of Theorem 8.3 (manuscript §8.3, L1641–1667):

1. **Uniqueness and unit/central laws of `IsArrowComposite`:**
   `(h_U(a, A b), K_U(a, A b) A B)` is unique, has left/right identity `(0, 1)`, and satisfies exact
   left/right multiplication with the nontrivial central element `(0, (-1, -1))`.
2. **Source-dependent composition law:**
   For composable short physical spin-isometries `(Ξ₁, A) : g₁ → h` and `(Ξ₂, B) : g₂ → g₁`, the
   composition `Ξ₁ ∘ Ξ₂` is a physical spin-isometry with full spin lift `K_U(a, A b) A B`, base
   point `h_U(a, A b) = Ξ₁ (Ξ₂ 0)`, and source arrow `IsSourceArrow Λ U (h_U(a, A b)) (K_U(a, A b) A B) W`;
   moreover this holds uniformly on a positive ball of `Ξ₂ 0`.
3. **Inverse law `(a, A)⁻¹ = (-A⁻¹ a, A⁻¹)`:**
   Exact double-shift cancellation `IsArrowComposite h ρh Eh a A (-A⁻¹ a) A⁻¹ 0 1` on the entire
   ball `a ∈ ball 0 ρh`, record-level inverse `IsSourceArrow Λ V (-A⁻¹ a) A⁻¹ U`, and local metric
   physical spin-isometry inverse `(Ψ, A⁻¹)` satisfying `Ξ ∘ Ψ =ᶠ id` and `Ψ ∘ Ξ =ᶠ id`.
4. **Exact `SL_2 × SL_2` associativity:**
   Around every physical spin-isometry `(Ξ₁, A) : g₁ → h` with `a = Ξ₁ 0`, there is a positive
   ball `ball 0 δ` on which every triple `(a, A), (b, B), (c, C)` (`b, c ∈ ball 0 δ`) satisfies
   exact associativity `(c, C) ∘ ((b, B) ∘ (a, A)) = ((c, C) ∘ (b, B)) ∘ (a, A)` in
   `Point × (SL_2 × SL_2)`, retaining the exact initialized spin lift including its central sign.
5. **Central kernel non-triviality in the groupoid:**
   `(0, (-1, -1)) ≠ (0, (1, 1))`, its base point map is `id`, its record action is `id`, and it
   composes nontrivially on both sides of every physical arrow `(a, A)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_physical_arrow_groupoid_v1 : Prop :=
  -- (1) Uniqueness and identity / central unit laws of IsArrowComposite
  (∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρ →
    IsRadialFrameOn h ρ E →
      (∀ a A b B c₁ C₁ c₂ C₂,
        IsArrowComposite h ρ E a A b B c₁ C₁ →
        IsArrowComposite h ρ E a A b B c₂ C₂ →
        c₁ = c₂ ∧ C₁ = C₂) ∧
      (∀ a ∈ Metric.ball (0 : Point) ρ, ∀ A : FullSpinGroup.Spin,
        IsArrowComposite h ρ E a A 0 1 a A ∧
        IsArrowComposite h ρ E a A 0 FullSpinGroup.central a (A * FullSpinGroup.central) ∧
        IsArrowComposite h ρ E 0 1 a A a A ∧
        IsArrowComposite h ρ E 0 FullSpinGroup.central a A a (FullSpinGroup.central * A))) ∧
  -- (2) Source-dependent composition law (exact segment form and uniform small-ball form)
  (∀ (Λ : ℂ) (h g₁ g₂ : MetricField) (ρh ρ₁ ρ₂ : ℝ)
      (Eh E₁ : Point → Matrix Index Index ℂ)
      (Ξ₁ Ξ₂ : Point → Point) (A B : FullSpinGroup.Spin) (c : Point) (K : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    IsMarkedNormalEinsteinOn Λ g₁ ρ₁ →
    IsRadialFrameOn g₁ ρ₁ E₁ →
    IsMarkedNormalEinsteinOn Λ g₂ ρ₂ →
    IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A →
    IsPhysicalSpinIsometry g₂ g₁ ρ₁ E₁ Ξ₂ B →
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) • Ξ₂ 0 ∈ Metric.ball (0 : Point) ρ₁ ∧
      AnalyticAt ℂ Ξ₁ ((t : ℂ) • Ξ₂ 0) ∧
      Ξ₁ ((t : ℂ) • Ξ₂ 0) ∈ Metric.ball (0 : Point) ρh ∧
      ActualNonlinearMetricPullback.pullback Ξ₁ h =ᶠ[𝓝 ((t : ℂ) • Ξ₂ 0)] g₁) →
    IsDoubleShift h ρh Eh (Ξ₁ 0) (FullSpinGroup.vectorAction A (Ξ₂ 0)) c K →
      Ξ₁ (Ξ₂ 0) = c ∧
      IsPhysicalSpinIsometry g₂ h ρh Eh (fun y => Ξ₁ (Ξ₂ y)) (K * A * B) ∧
      IsArrowComposite h ρh Eh (Ξ₁ 0) A (Ξ₂ 0) B c (K * A * B) ∧
      IsSourceArrow Λ (germRecordPair Λ h) c (K * A * B) (germRecordPair Λ g₂)) ∧
  (∀ (Λ : ℂ) (h g₁ : MetricField) (ρh ρ₁ : ℝ)
      (Eh E₁ : Point → Matrix Index Index ℂ)
      (Ξ₁ : Point → Point) (A : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    IsMarkedNormalEinsteinOn Λ g₁ ρ₁ →
    IsRadialFrameOn g₁ ρ₁ E₁ →
    IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A →
      ∃ δ > 0, δ ≤ ρ₁ ∧
        ∀ (g₂ : MetricField) (ρ₂ : ℝ) (Ξ₂ : Point → Point) (B : FullSpinGroup.Spin),
          IsMarkedNormalEinsteinOn Λ g₂ ρ₂ →
          IsPhysicalSpinIsometry g₂ g₁ ρ₁ E₁ Ξ₂ B →
          Ξ₂ 0 ∈ Metric.ball (0 : Point) δ →
          ∃! p : Point × FullSpinGroup.Spin,
            IsArrowComposite h ρh Eh (Ξ₁ 0) A (Ξ₂ 0) B p.1 p.2 ∧
            p.1 = Ξ₁ (Ξ₂ 0) ∧
            IsPhysicalSpinIsometry g₂ h ρh Eh (fun y => Ξ₁ (Ξ₂ y)) p.2 ∧
            IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g₂)) ∧
  -- (3) Inverse law (-A⁻¹ a, A⁻¹): double-shift cancellation, record inverse, and local metric inverse
  (∀ (Λ : ℂ) (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
      IsArrowComposite h ρh Eh a A (inverseInstruction a A).1 (inverseInstruction a A).2 0 1) ∧
  (∀ (Λ : ℂ) (h g : MetricField) (ρh ρg : ℝ)
      (Eh Eg : Point → Matrix Index Index ℂ)
      (Ξ : Point → Point) (A : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    IsMarkedNormalEinsteinOn Λ g ρg →
    IsRadialFrameOn g ρg Eg →
    IsPhysicalSpinIsometry g h ρh Eh Ξ A →
      IsSourceArrow Λ (germRecordPair Λ g)
        (inverseInstruction (Ξ 0) A).1 (inverseInstruction (Ξ 0) A).2 (germRecordPair Λ h) ∧
      ((inverseInstruction (Ξ 0) A).1 ∈ Metric.ball (0 : Point) ρg →
        ∃ Ψ : Point → Point,
          IsPhysicalExpMap g ρg Eg
            (inverseInstruction (Ξ 0) A).1 (inverseInstruction (Ξ 0) A).2 Ψ ∧
          IsPhysicalSpinIsometry h g ρg Eg Ψ A⁻¹ ∧
          Ψ 0 = (inverseInstruction (Ξ 0) A).1 ∧
          ((∀ t ∈ Set.Icc (0 : ℝ) 1,
              (t : ℂ) • Ψ 0 ∈ Metric.ball (0 : Point) ρg ∧
              AnalyticAt ℂ Ξ ((t : ℂ) • Ψ 0) ∧
              Ξ ((t : ℂ) • Ψ 0) ∈ Metric.ball (0 : Point) ρh ∧
              ActualNonlinearMetricPullback.pullback Ξ h =ᶠ[𝓝 ((t : ℂ) • Ψ 0)] g) →
            IsPhysicalSpinIsometry h h ρh Eh (fun y => Ξ (Ψ y)) 1 ∧
            (fun y => Ξ (Ψ y)) =ᶠ[𝓝 (0 : Point)] id) ∧
          ((∀ t ∈ Set.Icc (0 : ℝ) 1,
              (t : ℂ) • Ξ 0 ∈ Metric.ball (0 : Point) ρh ∧
              AnalyticAt ℂ Ψ ((t : ℂ) • Ξ 0) ∧
              Ψ ((t : ℂ) • Ξ 0) ∈ Metric.ball (0 : Point) ρg ∧
              ActualNonlinearMetricPullback.pullback Ψ g =ᶠ[𝓝 ((t : ℂ) • Ξ 0)] h) →
            IsPhysicalSpinIsometry g g ρg Eg (fun y => Ψ (Ξ y)) 1 ∧
            (fun y => Ψ (Ξ y)) =ᶠ[𝓝 (0 : Point)] id))) ∧
  -- (4) Exact SL_2 × SL_2 associativity of (c, C) ∘ (b, B) ∘ (a, A)
  (∀ (Λ : ℂ) (h g₁ : MetricField) (ρh ρ₁ : ℝ)
      (Eh E₁ : Point → Matrix Index Index ℂ)
      (Ξ₁ : Point → Point) (A B C : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    IsMarkedNormalEinsteinOn Λ g₁ ρ₁ →
    IsRadialFrameOn g₁ ρ₁ E₁ →
    IsPhysicalSpinIsometry g₁ h ρh Eh Ξ₁ A →
      ∃ δ > 0, δ ≤ ρ₁ ∧
        ∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
          ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
            IsArrowComposite h ρh Eh (Ξ₁ 0) A b B ab AB ∧
            IsArrowComposite h ρh Eh ab AB c C dL LL ∧
            IsArrowComposite g₁ ρ₁ E₁ b B c C bc BC ∧
            IsArrowComposite h ρh Eh (Ξ₁ 0) A bc BC dR LR ∧
            dL = dR ∧ LL = LR) ∧
  -- (5) Nontrivial central element in the physical spin arrow groupoid
  (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
    ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
      IsMarkedNormalEinsteinOn Λ h ρ →
      IsRadialFrameOn h ρ E →
        IsSourceArrow Λ (germRecordPair Λ h) 0 FullSpinGroup.central (germRecordPair Λ h) ∧
        IsPhysicalSpinIsometry h h ρ E id FullSpinGroup.central ∧
        ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1))

end ProjectiveTwistorEinsteinGerms.Cards
