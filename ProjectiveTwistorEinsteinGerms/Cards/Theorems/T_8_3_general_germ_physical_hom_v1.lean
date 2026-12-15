module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1

/-!
# Section 8.3 Additive Bridge (H1 + M1): General Marked Einstein Germ Physical Spin-Isometry Hom Bijection and Unconditional Small-Ball Metric Inverse

Pure statement card (zero `T_*` / `C_*` / `S_*` imports) closing the two Stage 1 audit items for
Branch S1 (Theorem 8.3, manuscript §8.3, L1641–1666):

1. **Canonical normal chart & radial frame of an arbitrary `IsMarkedEinsteinGerm` (H1 foundation):**
   Every arbitrary `IsMarkedEinsteinGerm Λ h` (not assumed in normal coordinates) admits a marked
   geodesic-normal chart `(hN, ρh, Eh, φh, ψh)` with `φh : hN → h` and `ψh : h → hN` mutually
   inverse fixed-mark analytic isometries on `ball 0 ρh`, inducing the genuine `h`-orthonormal
   radial frame `Eh_gen y := jacobian φh (ψh y) * Eh (ψh y)` with `Eh_gen 0 = 1`; moreover
   `(hN, φh, ψh, Eh)` is canonically unique as a germ at `0`.
2. **General `IsMarkedEinsteinGerm` physical spin-isometry Hom bijection & central kernel (H1):**
   For ANY two arbitrary `IsMarkedEinsteinGerm Λ g` and `IsMarkedEinsteinGerm Λ h` (neither assumed
   normal), short source instructions `(a, A)` (`a ∈ ball 0 ρh`,
   `IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPair Λ g)`) are in explicit `∃!` and
   canonical `Equiv` bijection with germ classes `Quot (PhysicalSpinArrowGermEq)` of physical
   spin-isometries `(F, A)` from `g` to `h` retaining full `A ∈ SL_2 × SL_2`, and the central
   arrow `(id, (-1, -1)) ≠ (id, (1, 1))` acts nontrivially on every arbitrary `IsMarkedEinsteinGerm Λ h`.
3. **Unconditional small-ball metric inverse (M1):**
   On every marked normal Einstein ball `(h, ρh, Eh)` and every `A ∈ SL_2 × SL_2`, there exists a
   uniform radius `δ > 0` (`δ ≤ ρh`) such that:
   - (a) Unconditionally (with zero hypotheses on `g`, `ρg`, or segments), every `a ∈ ball 0 δ`
     admits a biholomorphic inverse pair `(Ξ_a, Ψ_a)` with `IsPhysicalExpMap h ρh Eh a A Ξ_a`,
     `Ψ_a 0 = (-A⁻¹ a)`, `Ξ_a ∘ Ψ_a =ᶠ[𝓝 0] id`, `Ψ_a ∘ Ξ_a =ᶠ[𝓝 0] id`, and
     `pullback Ψ_a (pullback Ξ_a h) =ᶠ[𝓝 0] h`;
   - (b) For any marked normal Einstein target `(g, ρg, Eg)` and any physical spin-isometry
     `IsPhysicalSpinIsometry g h ρh Eh Ξ A` with `Ξ 0 ∈ ball 0 δ` and `(-A⁻¹ (Ξ 0)) ∈ ball 0 ρg`,
     there exist unconditionally (zero segment extension hypotheses) a canonical representative
     `Ξ₀` in `Ξ`'s germ class (`PhysicalSpinArrowGermEq (Ξ, A) (Ξ₀, A)`) and an inverse
     `IsPhysicalSpinIsometry h g ρg Eg Ψ A⁻¹` satisfying `Ξ₀ ∘ Ψ =ᶠ[𝓝 0] id`, `Ψ ∘ Ξ₀ =ᶠ[𝓝 0] id`,
     and `Ψ ∘ Ξ =ᶠ[𝓝 0] id`; and if `Ξ` itself is analytic on `ball 0 ρg`, then `Ξ ∘ Ψ =ᶠ[𝓝 0] id`
     and `Ψ ∘ Ξ =ᶠ[𝓝 0] id` hold directly for `Ξ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_general_germ_physical_hom_v1 : Prop :=
  -- (1) Canonical normal chart, radial frame, and germ uniqueness for arbitrary IsMarkedEinsteinGerm
  (∀ (Λ : ℂ) (h : MetricField), IsMarkedEinsteinGerm Λ h →
    (∃ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
      IsMarkedNormalEinsteinOn Λ hN ρh ∧
      IsRadialFrameOn hN ρh Eh ∧
      AnalyticAt ℂ φh 0 ∧ φh 0 = 0 ∧ HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 ∧
      AnalyticAt ℂ ψh 0 ∧ ψh 0 = 0 ∧ HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 ∧
      (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id ∧
      (∀ x ∈ Metric.ball (0 : Point) ρh,
        AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
        ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
        ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h) ∧
      ActualNonlinearMetricPullback.jacobian φh (ψh 0) * Eh (ψh 0) = 1 ∧
      ∀ x ∈ Metric.ball (0 : Point) ρh,
        (ActualNonlinearMetricPullback.jacobian φh (ψh (φh x)) * Eh (ψh (φh x)))ᵀ * h (φh x) *
          (ActualNonlinearMetricPullback.jacobian φh (ψh (φh x)) * Eh (ψh (φh x))) = metric) ∧
    (∀ (hN₁ hN₂ : MetricField) (ρ₁ ρ₂ : ℝ) (E₁ E₂ : Point → Matrix Index Index ℂ)
        (φ₁ ψ₁ φ₂ ψ₂ : Point → Point),
      IsMarkedNormalEinsteinOn Λ hN₁ ρ₁ → IsRadialFrameOn hN₁ ρ₁ E₁ →
      IsMarkedNormalEinsteinOn Λ hN₂ ρ₂ → IsRadialFrameOn hN₂ ρ₂ E₂ →
      AnalyticAt ℂ φ₁ 0 → φ₁ 0 = 0 → HasFDerivAt φ₁ (ContinuousLinearMap.id ℂ Point) 0 →
      ActualNonlinearMetricPullback.pullback φ₁ h =ᶠ[𝓝 (0 : Point)] hN₁ →
      AnalyticAt ℂ ψ₁ 0 → ψ₁ 0 = 0 → HasFDerivAt ψ₁ (ContinuousLinearMap.id ℂ Point) 0 →
      ActualNonlinearMetricPullback.pullback ψ₁ hN₁ =ᶠ[𝓝 (0 : Point)] h →
      AnalyticAt ℂ φ₂ 0 → φ₂ 0 = 0 → HasFDerivAt φ₂ (ContinuousLinearMap.id ℂ Point) 0 →
      ActualNonlinearMetricPullback.pullback φ₂ h =ᶠ[𝓝 (0 : Point)] hN₂ →
      AnalyticAt ℂ ψ₂ 0 → ψ₂ 0 = 0 → HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) 0 →
      ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (0 : Point)] h →
        hN₁ =ᶠ[𝓝 (0 : Point)] hN₂ ∧
        φ₁ =ᶠ[𝓝 (0 : Point)] φ₂ ∧
        ψ₁ =ᶠ[𝓝 (0 : Point)] ψ₂ ∧
        E₁ =ᶠ[𝓝 (0 : Point)] E₂)) ∧
  -- (2) H1: Physical spin-isometry Hom bijection & nontrivial central arrow on arbitrary IsMarkedEinsteinGerm
  (∀ (Λ : ℂ) (g h : MetricField),
    IsMarkedEinsteinGerm Λ g →
    IsMarkedEinsteinGerm Λ h →
    ∀ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
      IsMarkedNormalEinsteinOn Λ hN ρh →
      IsRadialFrameOn hN ρh Eh →
      AnalyticAt ℂ φh 0 → φh 0 = 0 → HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 →
      AnalyticAt ℂ ψh 0 → ψh 0 = 0 → HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 →
      (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id →
      (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id →
      (∀ x ∈ Metric.ball (0 : Point) ρh,
        AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
        ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
        ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h) →
      (∀ p : Point × FullSpinGroup.Spin,
        p.1 ∈ Metric.ball (0 : Point) ρh →
        IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) →
        ∃ F : Point → Point,
          (AnalyticAt ℂ F 0 ∧
            ψh (F 0) ∈ Metric.ball (0 : Point) ρh ∧
            φh (ψh (F 0)) = F 0 ∧
            HasFDerivAt F
              (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
                FullSpinGroup.vectorMatrix p.2)).toContinuousLinearMap 0 ∧
            ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g) ∧
          F 0 = φh p.1 ∧
          ∀ F' : Point → Point,
            AnalyticAt ℂ F' 0 →
            ψh (F' 0) ∈ Metric.ball (0 : Point) ρh →
            φh (ψh (F' 0)) = F' 0 →
            HasFDerivAt F'
              (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F' 0)) * Eh (ψh (F' 0))) *
                FullSpinGroup.vectorMatrix p.2)).toContinuousLinearMap 0 →
            ActualNonlinearMetricPullback.pullback F' h =ᶠ[𝓝 (0 : Point)] g →
            F' 0 = φh p.1 →
            PhysicalSpinArrowGermEq (F', p.2) (F, p.2)) ∧
      (∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψh (F 0) ∈ Metric.ball (0 : Point) ρh →
        φh (ψh (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g →
        ∃! p : Point × FullSpinGroup.Spin,
          p.1 ∈ Metric.ball (0 : Point) ρh ∧
          IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g) ∧
          F 0 = φh p.1 ∧ p.2 = A) ∧
      (∃ e :
        {p : Point × FullSpinGroup.Spin //
          p.1 ∈ Metric.ball (0 : Point) ρh ∧
          IsSourceArrow Λ (germRecordPair Λ h) p.1 p.2 (germRecordPair Λ g)} ≃
        Quot (fun q₁ q₂ : {q : (Point → Point) × FullSpinGroup.Spin //
            AnalyticAt ℂ q.1 0 ∧
            ψh (q.1 0) ∈ Metric.ball (0 : Point) ρh ∧
            φh (ψh (q.1 0)) = q.1 0 ∧
            HasFDerivAt q.1
              (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (q.1 0)) *
                Eh (ψh (q.1 0))) * FullSpinGroup.vectorMatrix q.2)).toContinuousLinearMap 0 ∧
            ActualNonlinearMetricPullback.pullback q.1 h =ᶠ[𝓝 (0 : Point)] g} =>
          PhysicalSpinArrowGermEq q₁.1 q₂.1),
        ∀ q, (e.symm (Quot.mk _ q)).1 = (ψh (q.1.1 0), q.1.2))) ∧
  (∀ (Λ : ℂ) (h : MetricField), IsMarkedEinsteinGerm Λ h →
    ∀ (hN : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point),
      IsMarkedNormalEinsteinOn Λ hN ρh →
      IsRadialFrameOn hN ρh Eh →
      AnalyticAt ℂ φh 0 → φh 0 = 0 → HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 →
      AnalyticAt ℂ ψh 0 → ψh 0 = 0 → HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 →
      (AnalyticAt ℂ (id : Point → Point) 0 ∧
        ψh (id 0) ∈ Metric.ball (0 : Point) ρh ∧
        φh (ψh (id 0)) = id 0 ∧
        HasFDerivAt (id : Point → Point)
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) *
            Eh (ψh (id 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 ∧
        ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 (0 : Point)] h) ∧
      (AnalyticAt ℂ (id : Point → Point) 0 ∧
        ψh (id 0) ∈ Metric.ball (0 : Point) ρh ∧
        φh (ψh (id 0)) = id 0 ∧
        HasFDerivAt (id : Point → Point)
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (id 0)) *
            Eh (ψh (id 0))) * FullSpinGroup.vectorMatrix FullSpinGroup.central)).toContinuousLinearMap 0 ∧
        ActualNonlinearMetricPullback.pullback id h =ᶠ[𝓝 (0 : Point)] h) ∧
      IsSourceArrow Λ (germRecordPair Λ h) 0 FullSpinGroup.central (germRecordPair Λ h) ∧
      ¬ PhysicalSpinArrowGermEq (id, FullSpinGroup.central) (id, 1)) ∧
  -- (3) M1: Unconditional small-ball metric inverse (zero segment hypotheses)
  (∀ (Λ : ℂ) (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ)
      (A : FullSpinGroup.Spin),
    IsMarkedNormalEinsteinOn Λ h ρh →
    IsRadialFrameOn h ρh Eh →
    ∃ δ > 0, δ ≤ ρh ∧
      (∀ a ∈ Metric.ball (0 : Point) δ,
        ∃ Ξ_a Ψ_a : Point → Point,
          IsPhysicalExpMap h ρh Eh a A Ξ_a ∧
          AnalyticAt ℂ Ψ_a 0 ∧
          Ψ_a 0 = (inverseInstruction a A).1 ∧
          (fun y => Ξ_a (Ψ_a y)) =ᶠ[𝓝 (0 : Point)] id ∧
          (fun x => Ψ_a (Ξ_a x)) =ᶠ[𝓝 (0 : Point)] id ∧
          ActualNonlinearMetricPullback.pullback Ψ_a
            (ActualNonlinearMetricPullback.pullback Ξ_a h) =ᶠ[𝓝 (0 : Point)] h) ∧
      (∀ (g : MetricField) (ρg : ℝ) (Eg : Point → Matrix Index Index ℂ) (Ξ : Point → Point),
        IsMarkedNormalEinsteinOn Λ g ρg →
        IsRadialFrameOn g ρg Eg →
        IsPhysicalSpinIsometry g h ρh Eh Ξ A →
        Ξ 0 ∈ Metric.ball (0 : Point) δ →
        (inverseInstruction (Ξ 0) A).1 ∈ Metric.ball (0 : Point) ρg →
        ∃ Ξ₀ Ψ : Point → Point,
          PhysicalSpinArrowGermEq (Ξ, A) (Ξ₀, A) ∧
          IsPhysicalSpinIsometry g h ρh Eh Ξ₀ A ∧
          IsPhysicalExpMap h ρh Eh (Ξ 0) A Ξ₀ ∧
          IsPhysicalSpinIsometry h g ρg Eg Ψ A⁻¹ ∧
          IsPhysicalExpMap g ρg Eg (inverseInstruction (Ξ 0) A).1 A⁻¹ Ψ ∧
          Ψ 0 = (inverseInstruction (Ξ 0) A).1 ∧
          (fun y => Ξ₀ (Ψ y)) =ᶠ[𝓝 (0 : Point)] id ∧
          (fun x => Ψ (Ξ₀ x)) =ᶠ[𝓝 (0 : Point)] id ∧
          (fun x => Ψ (Ξ x)) =ᶠ[𝓝 (0 : Point)] id ∧
          (AnalyticOnNhd ℂ Ξ (Metric.ball (0 : Point) ρg) →
            (fun y => Ξ (Ψ y)) =ᶠ[𝓝 (0 : Point)] id ∧
            (fun x => Ψ (Ξ x)) =ᶠ[𝓝 (0 : Point)] id)))

end ProjectiveTwistorEinsteinGerms.Cards
