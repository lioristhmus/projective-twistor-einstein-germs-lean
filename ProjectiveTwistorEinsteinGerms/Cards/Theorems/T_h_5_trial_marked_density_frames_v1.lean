module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_clock_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_optical_preservation_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- In the auxiliary scale of the actual uncorrected trial, both clock derivatives
select their signed optical roots at the actual moving hit. The source column
is propagated from the source cut; the target column is initialized at the
moving target label. The spatial marking is inherited from the previous stage. -/
def T_h_5_trial_marked_density_frames_v1 : Prop :=
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
    p ∈ a.base → HasFixedRuleSec5Transcript P a E →
    HasNonCircularSec5TrialStageAt P a E N p →
    let C := E.trial N p
    let R := E.trialReadout N p
    let L := (strictTrialRebundle C R).lift
    let K := N + 1
    (jetTrunc K (fun ε => L.density ε 0) = 1) ∧
    ∀ (i j : K5Chart) (z : P9Pt), z ∈ C.overlap i j →
      let w := fun ε => ft4PolyTransition C.point ε i j z
      let h := fun ε => L.hitTime ε i j z
      let d₁ := fun ε => h5TrialClockColumns L ε i z (h ε) 0 0
      let d₂ := fun ε => finiteSourceState L ε j (w ε) 0
      let v₁ := jetTrunc K (fun ε => deriv (h5TrialClockAtHit C R ε i j z) 0)
      let v₂ := jetTrunc K (fun ε => deriv (h5TrialTargetClock C R ε i j z) 0)
      AnalyticAt ℂ d₁ 0 ∧ AnalyticAt ℂ d₂ 0 ∧ d₁ 0 = 1 ∧ d₂ 0 = 1 ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        deriv (h5TrialClockAtHit C R ε i j z) 0 = (d₁ ε)⁻¹ ^ 2 ∧
        deriv (h5TrialTargetClock C R ε i j z) 0 = (d₂ ε)⁻¹ ^ 2) ∧
      -- The coefficients in a central scalar frame with square map beta and mark e.
      -- The physical representatives of the rays and the two clocks stay fixed.
      ∀ (β e : ℂ), β * e ^ 2 = 1 →
        (∀ x : JetAlgebra K,
          (residue K x = e ∧ algebraMap ℂ _ β * x ^ 2 * v₁ = 1) ↔
            x = algebraMap ℂ _ e * jetTrunc K d₁) ∧
        (∀ x : JetAlgebra K,
          (residue K x = e ∧ algebraMap ℂ _ β * x ^ 2 * v₂ = 1) ↔
            x = algebraMap ℂ _ e * jetTrunc K d₂)) ∧
  /- On the same actual affine comparison, normalize the common time by the
  derivative at the marked point. Both sections are then obtained from the
  actual clocks with the independently specified central lifts. -/
  (∀ {ι κ : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
      (h : CalibratedAffineHom ι κ),
    IsCalibratedAffineObject Λ C → IsCalibratedAffineObject Λ D →
    HasH5MatchedRayClockInCharts C D h →
    ∀ (i : ι) (j : κ) (y : P9Pt) (s₀ : ℂ)
      (x : ℂ → MPt) (a b A B : Bool) (q Q : ℂ → ℂ × ℂ),
      y ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,y)) j →
      ContinuousAt x s₀ → x s₀ = 0 →
      (∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (x s) a b (q s)) (i,y) ∧
        AtlasSame D.O D.phi (D.Q (h.base (x s)) A B (Q s))
          (j,atlasCoord D.phi (h.f (i,y)) j)) →
      let u := h.unit i j y
      let τ₁ := fun s => C.tau (x s) a b (q s) i
      let τ₂ := fun s => D.tau (h.base (x s)) A B (Q s) j
      let r₁ := deriv τ₁ s₀
      let r₂ := deriv τ₂ s₀
      AnalyticAt ℂ (deriv τ₁) s₀ → r₁ ≠ 0 →
      let B₁ := C.beta0 / r₁
      let B₂ := D.beta0 / r₂
      let m := D.e0 / C.e0
      r₂ = u⁻¹ * r₁ ∧ B₂ * m ^ 2 = u * B₁ ∧
      ∃ σ₁ σ₂ : ℂ → ℂ,
        AnalyticAt ℂ σ₁ s₀ ∧ AnalyticAt ℂ σ₂ s₀ ∧ σ₁ s₀ = C.e0 ∧ σ₂ s₀ = D.e0 ∧
        (∀ᶠ s in 𝓝 s₀, σ₁ s ≠ 0 ∧ σ₂ s ≠ 0 ∧
          B₁ * σ₁ s ^ 2 = (deriv τ₁ s)⁻¹ ∧
          B₂ * σ₂ s ^ 2 = (deriv τ₂ s)⁻¹ ∧ σ₂ s = m * σ₁ s) ∧
        (∀ σ : ℂ → ℂ, ContinuousAt σ s₀ → σ s₀ = C.e0 →
          (∀ᶠ s in 𝓝 s₀, B₁ * σ s ^ 2 = (deriv τ₁ s)⁻¹) → σ =ᶠ[𝓝 s₀] σ₁) ∧
        (∀ σ : ℂ → ℂ, ContinuousAt σ s₀ → σ s₀ = D.e0 →
          (∀ᶠ s in 𝓝 s₀, B₂ * σ s ^ 2 = (deriv τ₂ s)⁻¹) → σ =ᶠ[𝓝 s₀] σ₂))

end ProjectiveTwistorEinsteinGerms.Cards
end
