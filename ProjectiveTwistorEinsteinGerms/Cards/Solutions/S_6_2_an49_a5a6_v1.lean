module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_a5a6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an29_optical_bundle_hyp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases

/-!
# Proof solution for `T_6_2_an49_a5a6` (Supplier #8, Section 6.2)

Self-contained proof of `AN49A5A6Stmt` (`an47_A5A6_concrete`) inlining `AN20ClockUnit`,
`AN27CoreHits`, `AN43RayRd`, and `AN47OpticsFundJet` as `private` helpers over Tier 1A
definitions, receiving `T_6_2_an29_optical_bundle_hyp`, `T_6_2_an20_clock1`,
`T_4_2_hit_estimates`, and `T_4_2_hit_unique` via `uses`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

private theorem a56_sign_cases (i : K5Chart) :
    generationHilbertFrameSign i = 1 ∨ generationHilbertFrameSign i = -1 := by
  by_cases h : i.1 = i.2
  · left; simp [generationHilbertFrameSign, h]
  · right; simp [generationHilbertFrameSign, h]

private theorem a56_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  rcases a56_sign_cases i with h | h <;> simp [h]

private theorem a56_unit_reparam (i j : K5Chart) {c s μi μj μj' : ℂ}
    (hc : c = (generationHilbertFrameSign j / generationHilbertFrameSign i) * s⁻¹ * μi * μj')
    (hμ : μj * μj' = 1) (hs : s ≠ 0) :
    c = an20Unit i μi / (s * an20Unit j μj) := by
  have hμj : μj ≠ 0 := left_ne_zero_of_mul_eq_one hμ
  have haj : an20Unit j μj ≠ 0 := mul_ne_zero (a56_sign_ne j) hμj
  have key : c * an20Unit j μj = s⁻¹ * an20Unit i μi := by
    unfold an20Unit
    rw [hc]
    rcases a56_sign_cases i with hi | hi <;> rcases a56_sign_cases j with hj | hj <;>
      rw [hi, hj]
    · linear_combination (s⁻¹ * μi) * hμ
    · linear_combination (s⁻¹ * μi) * hμ
    · linear_combination (-(s⁻¹ * μi)) * hμ
    · linear_combination (-(s⁻¹ * μi)) * hμ
  rw [eq_div_iff (mul_ne_zero hs haj)]
  calc c * (s * an20Unit j μj) = s * (c * an20Unit j μj) := by ring
    _ = s * (s⁻¹ * an20Unit i μi) := by rw [key]
    _ = an20Unit i μi := by rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private def a56_Rd (Y : StoredRayTuple ℂ) (ρX : ℝ) (i : K5Chart) (z : P9Pt) : Set ℂ :=
  {u | u / an20ChartUnit Y i z ∈ ball (0 : ℂ) (ρX / 2)}

private def a56_Kappa (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρX : ℝ) (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt)
    (u : ℂ) : ℂ :=
  -(deriv (deriv (fun s => Y (.density false) (an20Ray e F γ Y ρX i z s))) u /
    Y (.density false) (an20Ray e F γ Y ρX i z u))

private theorem a56_Rd_isOpen_convex (Y : StoredRayTuple ℂ) {ρX : ℝ} (hρX : 0 < ρX) (i : K5Chart)
    (z : P9Pt) :
    IsOpen (a56_Rd Y ρX i z) ∧ Convex ℝ (a56_Rd Y ρX i z) ∧ (0 : ℂ) ∈ a56_Rd Y ρX i z := by
  have hmap : a56_Rd Y ρX i z =
      (fun u : ℂ => u * (an20ChartUnit Y i z)⁻¹) ⁻¹' ball (0 : ℂ) (ρX / 2) := by
    ext u
    show u / an20ChartUnit Y i z ∈ ball (0 : ℂ) (ρX / 2) ↔
      u * (an20ChartUnit Y i z)⁻¹ ∈ ball (0 : ℂ) (ρX / 2)
    rw [div_eq_mul_inv u]
  have hlin : IsLinearMap ℝ (fun u : ℂ => u * (an20ChartUnit Y i z)⁻¹) :=
    ⟨fun x y => add_mul x y _, fun r x => smul_mul_assoc r x _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hmap]
    exact (continuous_id.mul continuous_const).isOpen_preimage _ isOpen_ball
  · rw [hmap]
    exact (convex_ball (0 : ℂ) (ρX / 2)).is_linear_preimage hlin
  · show (0 : ℂ) / an20ChartUnit Y i z ∈ ball (0 : ℂ) (ρX / 2)
    rw [zero_div]
    exact mem_ball_self (by linarith)

private theorem a56_rayDensity_Rd (hClock1 : T_6_2_an20_clock1)
    (e : K5Chart ≃ Bool × Bool) (Fr : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Y : StoredRayTuple ℂ) {ρX : ℝ} (hρX : 0 < ρX)
    (i : K5Chart) (z : P9Pt) (hunit : an20ChartUnit Y i z ≠ 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z s)))
        t ∧
      ‖Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z t)) ^ 2 - 1‖ ≤ 1 / 2) :
    ∀ u ∈ a56_Rd Y ρX i z,
      AnalyticAt ℂ (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) u ∧
      Y (.density false) (an20Ray e Fr γ Y ρX i z u) ≠ 0 := by
  unfold T_6_2_an20_clock1 at hClock1
  have hfd : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e Fr γ Y i z)) (ball (0 : ℂ) ρX) :=
    fun t ht => (((hd t ht).1).differentiableAt.pow 2).differentiableWithinAt
  have hfb : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e Fr γ Y i z) t - 1‖ ≤ 1 / 2 :=
    fun t ht => (hd t ht).2
  obtain ⟨_, _, _, hTan, hTmem, _⟩ := hClock1 hρX hfd hfb
  intro u hu
  have hu' : u / an20ChartUnit Y i z ∈ ball (0 : ℂ) (ρX / 2) := hu
  have hTu := (hTmem _ hu').1
  refine ⟨?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun w : ℂ => w / an20ChartUnit Y i z) u :=
      analyticAt_id.div analyticAt_const hunit
    have h2 : AnalyticAt ℂ (an20ClockInv1 (an20Rate Y (an20PhysRay e Fr γ Y i z)) ρX)
        (u / an20ChartUnit Y i z) := hTan _ hu'
    have h3 := (hd _ hTu).1
    have h23 := AnalyticAt.comp
      (g := fun s => Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z s)))
      (f := an20ClockInv1 (an20Rate Y (an20PhysRay e Fr γ Y i z)) ρX) h3 h2
    exact AnalyticAt.comp
      (g := (fun s => Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z s))) ∘
        an20ClockInv1 (an20Rate Y (an20PhysRay e Fr γ Y i z)) ρX)
      (f := fun w : ℂ => w / an20ChartUnit Y i z) h23 h1
  · intro h0
    have hb2 := (hd _ hTu).2
    have e0 : Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z
        (an20ClockInv1 (an20Rate Y (an20PhysRay e Fr γ Y i z)) ρX
          (u / an20ChartUnit Y i z)))) = 0 := h0
    rw [e0] at hb2
    norm_num at hb2

private theorem a56_hypHitTime_mem_Rd (hClock1 : T_6_2_an20_clock1)
    (e : K5Chart ≃ Bool × Bool) (Fr : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Y : StoredRayTuple ℂ) {ρ ρX : ℝ} (hρ : 0 < ρ)
    (hρX : 3 * ρ ≤ ρX) (i j : K5Chart) (z : P9Pt) (hunit : an20ChartUnit Y i z ≠ 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z s)))
        t ∧
      ‖Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z t)) ^ 2 - 1‖ ≤ 1 / 2)
    (hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay e Fr γ Y i z s (p1Hat (e j).1, p1Hat (e j).2) = 0) :
    an49HypHitTime e Fr γ ρ Y i j z ∈ a56_Rd Y ρX i z := by
  unfold T_6_2_an20_clock1 at hClock1
  have hρX0 : 0 < ρX := by linarith
  have hfd : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e Fr γ Y i z)) (ball (0 : ℂ) ρX) :=
    fun t ht => (((hd t ht).1).differentiableAt.pow 2).differentiableWithinAt
  have hfb : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e Fr γ Y i z) t - 1‖ ≤ 1 / 2 :=
    fun t ht => (hd t ht).2
  obtain ⟨_, _, hc, _, _, _⟩ := hClock1 hρX0 hfd hfb
  obtain ⟨he1, _⟩ := Classical.epsilon_spec hex
  have htX := Metric.ball_subset_ball (by linarith : ρ ≤ ρX) he1
  have hb := hc _ htX
  rw [mem_ball_zero_iff] at he1
  show an49HypHitTime e Fr γ ρ Y i j z / an20ChartUnit Y i z ∈ ball (0 : ℂ) (ρX / 2)
  unfold an49HypHitTime
  rw [mul_div_cancel_left₀ _ hunit, mem_ball_zero_iff]
  linarith

private theorem a56_hitInputs (unique : T_4_2_hit_unique) (est : T_4_2_hit_estimates)
    {g : MetricField} {Fr : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g Fr γ ρ₀ R K T) {r Tm Rh : ℝ} (hr : r ≤ R)
    (hTm : Tm ≤ T) (e : K5Chart ≃ Bool × Bool)
    (φ₀ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (choice : IsHitTransition Fr γ Tm Rh e φ₀) (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (hinv : ∀ j, ∀ v ∈ V j, storedMoser Y j true (storedMoser Y j false v) = v)
    (hMemb : ∀ i, ∀ z ∈ V i, storedMoser Y i false z ∈ canonChart r (e i))
    (hμ : ∀ j, ∀ v ∈ V j, Y (.moserMultiplier j false) v * Y (.moserMultiplier j true) v = 1)
    (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ V i ∧ storedMoser Y i false z ∈ hitOverlap Fr γ Tm Rh (e i) (e j) ∧
      φ₀ i j (storedMoser Y i false z) ∈ storedMoser Y j false '' V j)
    (hsp : storedPoint Y i j z = storedMoser Y j true (φ₀ i j (storedMoser Y i false z))) :
    storedPoint Y i j z ∈ V j ∧
    (∃ s τ : ℂ, canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ) ∧
    ∀ s τ : ℂ, canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ →
      (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          hitContactScale Fr γ Tm e φ₀ i j (storedMoser Y i false z) *
          Y (.moserMultiplier i false) z * Y (.moserMultiplier j true) (storedPoint Y i j z) =
        an20ChartUnit Y i z / (s * an20ChartUnit Y j (storedPoint Y i j z)) := by
  have hzi : z ∈ V i := hz.1
  obtain ⟨v, hv, hφv⟩ := hz.2.2
  have hspv : storedPoint Y i j z = v := by rw [hsp, ← hφv, hinv j v hv]
  have hspV : storedPoint Y i j z ∈ V j := by rw [hspv]; exact hv
  have hφ : φ₀ i j (storedMoser Y i false z) = storedMoser Y j false (storedPoint Y i j z) := by
    rw [hspv, hφv]
  obtain ⟨s₀, τ₀, hit₀, _⟩ := (choice i j _ hz.2.1).2
  have hHit : ∃ s τ : ℂ, canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
      (storedMoser Y j false (storedPoint Y i j z)) s τ := ⟨s₀, τ₀, by rw [← hφ]; exact hit₀⟩
  refine ⟨hspV, hHit, fun s τ hit => ?_⟩
  have hw := hMemb i z hzi
  have hw' := hMemb j _ hspV
  have hs : s ≠ 0 := by
    intro h0
    have hb := ((est g Fr γ ρ₀ R K T hflow).2.2 r Tm hr hTm _ _ _ _ _ _ hw hw' hit).2.1
    rw [h0, norm_zero] at hb; norm_num at hb
  have hex : ∃ s' : ℂ, ∃ τ' : ℂ, canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir Fr (e i) (storedMoser Y i false z)) (e j) (φ₀ i j (storedMoser Y i false z))
      s' τ' := ⟨s, τ, by rw [hφ]; exact hit⟩
  obtain ⟨τ₁, h₁⟩ := Classical.epsilon_spec hex
  have hw'' : φ₀ i j (storedMoser Y i false z) ∈ canonChart r (e j) := by rw [hφ]; exact hw'
  have hit' : canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
      (canonDir Fr (e i) (storedMoser Y i false z)) (e j) (φ₀ i j (storedMoser Y i false z))
      s τ := by rw [hφ]; exact hit
  have hspeed : hitSpeed Fr γ Tm e φ₀ i j (storedMoser Y i false z) = s :=
    (unique g Fr γ ρ₀ R K T r Tm hflow hr hTm (e i) (e j) _ _ _ _ s _ τ hw hw'' hw'' h₁ hit').2.1
  unfold hitContactScale
  rw [hspeed]
  exact a56_unit_reparam i j rfl (hμ j _ hspV) hs

private theorem a56_hasDerivAt_inv {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t) (hft : f t ≠ 0) :
    HasDerivAt (fun s => (f s)⁻¹) (-(deriv f t * (f t)⁻¹ * (f t)⁻¹)) t := by
  have hinvA : AnalyticAt ℂ (fun s => (f s)⁻¹) t := hf.inv hft
  have hprod : HasDerivAt (fun s => f s * (f s)⁻¹)
      (deriv f t * (f t)⁻¹ + f t * deriv (fun s => (f s)⁻¹) t) t :=
    hf.differentiableAt.hasDerivAt.mul hinvA.differentiableAt.hasDerivAt
  have hconst : HasDerivAt (fun s => f s * (f s)⁻¹) 0 t := by
    refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_ne hft] with s hs
    exact mul_inv_cancel₀ hs
  have heq : deriv f t * (f t)⁻¹ + f t * deriv (fun s => (f s)⁻¹) t = 0 := hprod.unique hconst
  have hd : deriv (fun s => (f s)⁻¹) t = -(deriv f t * (f t)⁻¹ * (f t)⁻¹) := by
    linear_combination (f t)⁻¹ * heq - deriv (fun s => (f s)⁻¹) t * inv_mul_cancel₀ hft
  rw [← hd]
  exact hinvA.differentiableAt.hasDerivAt

private theorem a56_analyticAt_deriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ∀ u ∈ U, AnalyticAt ℂ f u) {t : ℂ} (ht : t ∈ U) :
    AnalyticAt ℂ (deriv f) t := by
  have hfOn : AnalyticOnNhd ℂ f U := hf
  have hfd : AnalyticAt ℂ (fderiv ℂ f) t := hfOn.fderiv t ht
  have hda0 : AnalyticAt ℂ
      (fun s : ℂ => (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) (fderiv ℂ f s)) t :=
    AnalyticAt.comp (g := ⇑(ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))) (f := fderiv ℂ f)
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _) hfd
  have hda : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ f s 1) t := by simpa using hda0
  refine hda.congr ?_
  filter_upwards [hU.mem_nhds ht] with s hs
  exact ((hf s hs).differentiableAt.hasFDerivAt.hasDerivAt.deriv).symm

private theorem a56_time_hasDeriv (hClock1 : T_6_2_an20_clock1)
    {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) {a s : ℂ}
    (hs : s / a ∈ ball (0 : ℂ) (ρ / 2)) :
    HasDerivAt (fun s => an20ClockInv1 f ρ (s / a))
      ((a * f (an20ClockInv1 f ρ (s / a)))⁻¹) s := by
  unfold T_6_2_an20_clock1 at hClock1
  obtain ⟨-, hd, -, hInvA, hInv, -⟩ := hClock1 hρ hf hb
  have hI : HasDerivAt (an20ClockInv1 f ρ) (deriv (an20ClockInv1 f ρ) (s / a)) (s / a) :=
    (hInvA _ hs).differentiableAt.hasDerivAt
  have hC : HasDerivAt (an20Clock1 f) (f (an20ClockInv1 f ρ (s / a)))
      (an20ClockInv1 f ρ (s / a)) := hd _ (hInv _ hs).1
  have hcomp : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w))
      (f (an20ClockInv1 f ρ (s / a)) * deriv (an20ClockInv1 f ρ) (s / a)) (s / a) :=
    hC.comp (s / a) hI
  have hid : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w)) 1 (s / a) := by
    refine (hasDerivAt_id (s / a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hs] with w hw
    exact (hInv w hw).2
  have huniq := hcomp.unique hid
  have hdiv : HasDerivAt (fun s : ℂ => s / a) a⁻¹ s := by
    simpa using (hasDerivAt_id s).div_const a
  have hall : HasDerivAt (fun s => an20ClockInv1 f ρ (s / a))
      (deriv (an20ClockInv1 f ρ) (s / a) * a⁻¹) s :=
    HasDerivAt.comp (h₂ := an20ClockInv1 f ρ) (h := fun s : ℂ => s / a) s hI hdiv
  rw [eq_inv_of_mul_eq_one_right huniq] at hall
  rw [mul_inv, mul_comm a⁻¹]
  exact hall

private theorem a56_an21Fund_fundamental {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U)
    (σX time : ℂ → ℂ) {m : ℂ} (hm : m ≠ 0) (htime0 : time 0 = 0)
    (hσA : ∀ u ∈ U, AnalyticAt ℂ σX u) (hσne : ∀ u ∈ U, σX u ≠ 0)
    (htd : ∀ u ∈ U, HasDerivAt time ((m * σX u ^ 2)⁻¹) u) :
    IsOpticalFundamentalOn U (fun u => -(deriv (deriv σX) u / σX u)) (an21Fund σX time m) := by
  have hy1 : ∀ (a b : ℂ), ∀ s ∈ U,
      HasDerivAt (an21FundY σX time a b)
        (deriv σX s * (a + b * time s) + (b * m⁻¹) * (σX s)⁻¹) s := by
    intro a b s hs
    have h1 : HasDerivAt (an21FundY σX time a b)
        (deriv σX s * (a + b * time s) + σX s * (0 + b * (m * σX s ^ 2)⁻¹)) s :=
      (hσA s hs).differentiableAt.hasDerivAt.mul
        ((hasDerivAt_const s a).add ((htd s hs).const_mul b))
    have heq : σX s * (0 + b * (m * σX s ^ 2)⁻¹) = (b * m⁻¹) * (σX s)⁻¹ := by
      simp only [zero_add, sq, mul_inv]
      linear_combination b * m⁻¹ * (σX s)⁻¹ * mul_inv_cancel₀ (hσne s hs)
    rwa [heq] at h1
  have hy2 : ∀ (a b : ℂ), ∀ t ∈ U,
      HasDerivAt (deriv (an21FundY σX time a b))
        (-(-(deriv (deriv σX) t / σX t) * an21FundY σX time a b t)) t := by
    intro a b t ht
    have hσ'' : HasDerivAt (deriv σX) (deriv (deriv σX) t) t :=
      (a56_analyticAt_deriv hU hσA ht).differentiableAt.hasDerivAt
    have hA : HasDerivAt (fun s => deriv σX s * (a + b * time s))
        (deriv (deriv σX) t * (a + b * time t) +
          deriv σX t * (0 + b * (m * σX t ^ 2)⁻¹)) t :=
      hσ''.mul ((hasDerivAt_const t a).add ((htd t ht).const_mul b))
    have hB : HasDerivAt (fun s => (b * m⁻¹) * (σX s)⁻¹)
        ((b * m⁻¹) * -(deriv σX t * (σX t)⁻¹ * (σX t)⁻¹)) t :=
      (a56_hasDerivAt_inv (hσA t ht) (hσne t ht)).const_mul (b * m⁻¹)
    have hAB := hA.add hB
    have hD : deriv (deriv σX) t * (a + b * time t) +
          deriv σX t * (0 + b * (m * σX t ^ 2)⁻¹) +
          (b * m⁻¹) * -(deriv σX t * (σX t)⁻¹ * (σX t)⁻¹) =
        -(-(deriv (deriv σX) t / σX t) * an21FundY σX time a b t) := by
      unfold an21FundY
      rw [div_eq_mul_inv]
      simp only [zero_add, sq, mul_inv]
      linear_combination -(deriv (deriv σX) t * (a + b * time t)) * mul_inv_cancel₀ (hσne t ht)
    rw [hD] at hAB
    refine hAB.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hy1 a b s hs).deriv
  refine ⟨hU, h0U, ?_, ?_⟩
  · have e00 : an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0)) 0 = 1 := by
      simp only [an21FundY, htime0, mul_zero, add_zero]
      exact mul_inv_cancel₀ (hσne 0 h0U)
    have e01 : an21FundY σX time 0 (m * σX 0) 0 = 0 := by
      simp only [an21FundY, htime0, mul_zero, add_zero]
    have e10 : deriv (an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0))) 0 = 0 := by
      rw [(hy1 _ _ 0 h0U).deriv, htime0, mul_zero, add_zero]
      linear_combination -(deriv σX 0 * (σX 0)⁻¹) * mul_inv_cancel₀ hm
    have e11 : deriv (an21FundY σX time 0 (m * σX 0)) 0 = 1 := by
      rw [(hy1 _ _ 0 h0U).deriv, htime0, mul_zero, add_zero, mul_zero, zero_add]
      linear_combination (σX 0 * (σX 0)⁻¹) * mul_inv_cancel₀ hm + mul_inv_cancel₀ (hσne 0 h0U)
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [an21Fund, an21FundSol, e00, e01, e10, e11]
  · intro t ht j
    have key : ∀ a b : ℂ,
        HasDerivAt (an21FundY σX time a b) (deriv (an21FundY σX time a b) t) t ∧
        HasDerivAt (deriv (an21FundY σX time a b))
          (-(-(deriv (deriv σX) t / σX t) * an21FundY σX time a b t)) t :=
      fun a b => ⟨(hy1 a b t ht).differentiableAt.hasDerivAt, hy2 a b t ht⟩
    fin_cases j
    · exact key _ _
    · exact key _ _

private theorem a56_an21Fund_jet {U : Set ℂ} (σX time : ℂ → ℂ) (m : ℂ) (hσ0 : σX 0 ≠ 0)
    (hσd : ∀ u ∈ U, DifferentiableAt ℂ σX u) (htd : ∀ u ∈ U, DifferentiableAt ℂ time u) :
    ∀ u ∈ U, opticalCauchyJet σX u = (an21Fund σX time m u).mulVec (opticalCauchyJet σX 0) := by
  have hcomb : (fun s => an21FundSol σX time m 0 s * σX 0 +
      an21FundSol σX time m 1 s * deriv σX 0) = σX := by
    funext s
    simp only [an21FundSol, an21FundY, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination σX s * inv_mul_cancel₀ hσ0
  intro u hu
  have h0 : DifferentiableAt ℂ (an21FundSol σX time m 0) u :=
    (hσd u hu).mul ((differentiableAt_const _).add ((differentiableAt_const _).mul (htd u hu)))
  have h1 : DifferentiableAt ℂ (an21FundSol σX time m 1) u :=
    (hσd u hu).mul ((differentiableAt_const _).add ((differentiableAt_const _).mul (htd u hu)))
  have hderiv : deriv σX u =
      deriv (an21FundSol σX time m 0) u * σX 0 +
      deriv (an21FundSol σX time m 1) u * deriv σX 0 := by
    have hd := ((h0.hasDerivAt.mul_const (σX 0)).add (h1.hasDerivAt.mul_const (deriv σX 0))).deriv
    have hcomb' : ((fun y => an21FundSol σX time m 0 y * σX 0) +
        fun y => an21FundSol σX time m 1 y * deriv σX 0) = σX := hcomb
    rw [hcomb'] at hd
    exact hd
  funext q
  fin_cases q
  · simp only [opticalCauchyJet, an21Fund, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (congrFun hcomb u).symm
  · simp only [opticalCauchyJet, an21Fund, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hderiv

private theorem a56_concrete_hF_hjet (hClock1 : T_6_2_an20_clock1)
    (e : K5Chart ≃ Bool × Bool) (Fr : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Y : StoredRayTuple ℂ) {ρX : ℝ} (hρX : 0 < ρX)
    (i : K5Chart) (z : P9Pt) (hunit : an20ChartUnit Y i z ≠ 0)
    (hd : ∀ t ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z s)))
        t ∧
      ‖Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z t)) ^ 2 - 1‖ ≤ 1 / 2) :
    (IsOpticalFundamentalOn (a56_Rd Y ρX i z) (a56_Kappa e Fr γ ρX Y i z)
        (an49Fu e Fr γ ρX Y i z) ∧
      Convex ℝ (a56_Rd Y ρX i z)) ∧
    ∀ u ∈ a56_Rd Y ρX i z,
      opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) u =
        (an49Fu e Fr γ ρX Y i z u).mulVec
          (opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0) := by
  obtain ⟨hOpen, hConv, h0⟩ := a56_Rd_isOpen_convex Y hρX i z
  have hσ := a56_rayDensity_Rd hClock1 e Fr γ Y hρX i z hunit hd
  have hfd : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e Fr γ Y i z)) (ball (0 : ℂ) ρX) :=
    fun t ht => (((hd t ht).1).differentiableAt.pow 2).differentiableWithinAt
  have hfb : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e Fr γ Y i z) t - 1‖ ≤ 1 / 2 :=
    fun t ht => (hd t ht).2
  have hC1 : T_6_2_an20_clock1 := hClock1
  unfold T_6_2_an20_clock1 at hC1
  obtain ⟨hu0, -, -, -, -, hTu⟩ := hC1 hρX hfd hfb
  have htime0 : an20ClockInv1 (an20Rate Y (an20PhysRay e Fr γ Y i z)) ρX
      (0 / an20ChartUnit Y i z) = 0 := by
    rw [zero_div]
    have h := (hTu 0 (mem_ball_self (by linarith))).2
    rwa [hu0] at h
  have htd : ∀ u ∈ a56_Rd Y ρX i z,
      HasDerivAt (fun s => an20ClockInv1 (an20Rate Y (an20PhysRay e Fr γ Y i z)) ρX
          (s / an20ChartUnit Y i z))
        ((an20ChartUnit Y i z * Y (.density false) (an20Ray e Fr γ Y ρX i z u) ^ 2)⁻¹) u :=
    fun u hu => a56_time_hasDeriv hClock1 hρX hfd hfb hu
  exact ⟨⟨a56_an21Fund_fundamental hOpen h0 _ _ hunit htime0 (fun u hu => (hσ u hu).1)
        (fun u hu => (hσ u hu).2) htd, hConv⟩,
      a56_an21Fund_jet _ _ _ (hσ 0 h0).2 (fun u hu => (hσ u hu).1.differentiableAt)
        (fun u hu => (htd u hu).differentiableAt)⟩

/-- Proof of `T_6_2_an49_a5a6` (Supplier #8) from `T_6_2_an29_optical_bundle_hyp`,
`T_6_2_an20_clock1`, `T_4_2_hit_estimates`, and `T_4_2_hit_unique`. -/
theorem S_6_2_an49_a5a6_v1
    (hA5A6Hyp : T_6_2_an29_optical_bundle_hyp)
    (hClock1 : T_6_2_an20_clock1)
    (est : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique) : T_6_2_an49_a5a6 := by
  unfold T_6_2_an29_optical_bundle_hyp at hA5A6Hyp
  intro g Fr γ ρ₀ R K T hflow r Tm Rh ρ ρX hr0 hr h3 hTm h4 hρ0 hρT hρr h3ρ hρX
    e φ₀ choice Y U O φ hA hO hφS hsp hinv hMemb hμ c hcDef hd hdiff hdMat
  have hρX0 : 0 < ρX := by linarith
  have hμne : ∀ i, ∀ z ∈ U i, Y (.moserMultiplier i false) z ≠ 0 :=
    fun i z hz => left_ne_zero_of_mul_eq_one (hμ i z hz)
  have hunit : ∀ i, ∀ z ∈ U i, an20ChartUnit Y i z ≠ 0 :=
    fun i z hz => mul_ne_zero (a56_sign_ne i) (hμne i z hz)
  have hrate : ∀ i, ∀ z ∈ U i,
      DifferentiableOn ℂ (an20Rate Y (an20PhysRay e Fr γ Y i z)) (ball (0 : ℂ) ρX) ∧
      ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e Fr γ Y i z) t - 1‖ ≤ 1 / 2 :=
    fun i z hz => ⟨fun t ht => (((hd i z hz t ht).1).differentiableAt.pow 2).differentiableWithinAt,
      fun t ht => (hd i z hz t ht).2⟩
  have hHit : ∀ i j, ∀ z ∈ O i j, ∃ s τ : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ :=
    fun i j z hz =>
      (a56_hitInputs unique est hflow hr hTm e φ₀ choice Y U hinv hMemb hμ i j z
        (hO i j z hz) (hsp i j z hz)).2.1
  have hc : ∀ i j, ∀ z ∈ O i j, ∀ s τ : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ →
      c i j z = an20ChartUnit Y i z / (s * an20ChartUnit Y j (storedPoint Y i j z)) :=
    fun i j z hz s τ hit =>
      (hcDef i j z hz).trans
        ((a56_hitInputs unique est hflow hr hTm e φ₀ choice Y U hinv hMemb hμ i j z
          (hO i j z hz) (hsp i j z hz)).2.2 s τ hit)
  have hF : ∀ i, ∀ z ∈ U i,
      IsOpticalFundamentalOn (a56_Rd Y ρX i z) (a56_Kappa e Fr γ ρX Y i z)
        (an49Fu e Fr γ ρX Y i z) ∧ Convex ℝ (a56_Rd Y ρX i z) :=
    fun i z hz => (a56_concrete_hF_hjet hClock1 e Fr γ Y hρX0 i z (hunit i z hz) (hd i z hz)).1
  have hjet : ∀ i, ∀ z ∈ U i, ∀ u ∈ a56_Rd Y ρX i z,
      opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) u =
        (an49Fu e Fr γ ρX Y i z u).mulVec
          (opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0) :=
    fun i z hz => (a56_concrete_hF_hjet hClock1 e Fr γ Y hρX0 i z (hunit i z hz) (hd i z hz)).2
  have hτR : ∀ i j, ∀ z ∈ O i j, an49HypHitTime e Fr γ ρ Y i j z ∈ a56_Rd Y ρX i z := by
    intro i j z hz
    have hzi : z ∈ U i := (hA.2.1 i j).2 hz
    have hres := a56_hitInputs unique est hflow hr hTm e φ₀ choice Y U hinv hMemb hμ i j z
      (hO i j z hz) (hsp i j z hz)
    obtain ⟨s, τ, hit⟩ := hres.2.1
    have hb := ((est g Fr γ ρ₀ R K T hflow).2.2 r Tm hr hTm (e i) (e j) _ _ s τ
      (hMemb i z hzi) (hMemb j _ hres.1) hit).1
    have hex : ∃ t : ℂ, t ∈ ball (0 : ℂ) ρ ∧
        an20PhysRay e Fr γ Y i z t (p1Hat (e j).1, p1Hat (e j).2) = 0 := by
      refine ⟨τ, mem_ball_zero_iff.mpr (lt_of_lt_of_le hb hρr), ?_⟩
      show γ (hitBase (e i) (storedMoser Y i false z))
          (canonDir Fr (e i) (storedMoser Y i false z)) τ (p1Hat (e j).1, p1Hat (e j).2) = 0
      rw [hit.2.1]
      simp [hitBase]
    exact a56_hypHitTime_mem_Rd hClock1 e Fr γ Y hρ0 h3ρ i j z (hunit i z hzi) (hd i z hzi) hex
  have hanal : ∀ i, ∀ z ∈ U i, ∀ u ∈ a56_Rd Y ρX i z,
      AnalyticAt ℂ (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) u :=
    fun i z hz u hu =>
      (a56_rayDensity_Rd hClock1 e Fr γ Y hρX0 i z (hunit i z hz) (hd i z hz) u hu).1
  have hnz : ∀ i, ∀ z ∈ U i, ∀ u ∈ a56_Rd Y ρX i z,
      Y (.density false) (an20Ray e Fr γ Y ρX i z u) ≠ 0 :=
    fun i z hz u hu =>
      (a56_rayDensity_Rd hClock1 e Fr γ Y hρX0 i z (hunit i z hz) (hd i z hz) u hu).2
  exact hA5A6Hyp hflow hr0 hr h3 hTm h4 hρT hρr hρX e Y hA hφS hMemb hHit hrate hunit c hc
    (a56_Rd Y ρX) (a56_Kappa e Fr γ ρX Y) (an49Fu e Fr γ ρX Y) hF hτR hjet hanal hnz hdiff hdMat

end ProjectiveTwistorEinsteinGerms.Cards
