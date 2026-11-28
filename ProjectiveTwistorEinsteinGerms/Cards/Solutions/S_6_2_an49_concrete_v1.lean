module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_concrete
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_facts_core_first
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.Linarith

/-!
# Proof card: concrete analytic optics facts from the per-point bundle (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

private theorem an49c_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem an49c_rayEndpoints {M P : Type} (Ev : P → M) (Γ : ℂ → P) (u T : ℂ → ℂ)
    {a : ℂ} {ρ : ℝ} (ha : a ≠ 0) (hρ : 0 < ρ) (hu0 : u 0 = 0)
    (hT : ∀ w ∈ ball (0 : ℂ) (ρ / 2), T w ∈ ball (0 : ℂ) ρ ∧ u (T w) = w)
    (hTu : ∀ t ∈ ball (0 : ℂ) (ρ / 3), u t ∈ ball (0 : ℂ) (ρ / 2) ∧ T (u t) = t) :
    IsOpen (ball (0 : ℂ) (‖a‖ * ρ / 2)) ∧ Convex ℝ (ball (0 : ℂ) (‖a‖ * ρ / 2)) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) (‖a‖ * ρ / 2) ∧
    an18Ray Ev Γ T a 0 = Ev (Γ 0) ∧
    (∀ τ₀ ∈ ball (0 : ℂ) (ρ / 3), a * u τ₀ ∈ ball (0 : ℂ) (‖a‖ * ρ / 2) ∧
      an18Ray Ev Γ T a (a * u τ₀) = Ev (Γ τ₀)) ∧
    ∀ s ∈ ball (0 : ℂ) (‖a‖ * ρ / 2), ∃ t ∈ ball (0 : ℂ) ρ, an18Ray Ev Γ T a s = Ev (Γ t) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hdiv : ∀ s ∈ ball (0 : ℂ) (‖a‖ * ρ / 2), s / a ∈ ball (0 : ℂ) (ρ / 2) := by
    intro s hs
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_div, div_lt_iff₀ hna]
    linarith
  have h03 : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 3) := mem_ball_self (by linarith)
  have hT0 : T 0 = 0 := by
    have h := (hTu 0 h03).2
    rwa [hu0] at h
  refine ⟨isOpen_ball, convex_ball _ _, mem_ball_self (by have := mul_pos hna hρ; linarith),
    ?_, ?_, ?_⟩
  · show Ev (Γ (T (0 / a))) = Ev (Γ 0)
    rw [zero_div, hT0]
  · intro τ₀ hτ₀
    obtain ⟨hu, hTu'⟩ := hTu τ₀ hτ₀
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_mul]
      have : ‖a‖ * ‖u τ₀‖ < ‖a‖ * (ρ / 2) := mul_lt_mul_of_pos_left hu hna
      linarith
    · show Ev (Γ (T (a * u τ₀ / a))) = Ev (Γ τ₀)
      rw [mul_div_cancel_left₀ _ ha, hTu']
  · intro s hs
    exact ⟨T (s / a), (hT (s / a) (hdiv s hs)).1, rfl⟩

private theorem an49c_rayEnds (hClock1 : T_6_2_an20_clock1)
    {e : K5Chart ≃ Bool × Bool} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {Y : StoredRayTuple ℂ} {ρX : ℝ} (hρX : 0 < ρX)
    (i : K5Chart) (z : P9Pt)
    (hf : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y i z)) (ball (0 : ℂ) ρX))
    (hb : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e F γ Y i z) t - 1‖ ≤ 1 / 2)
    (hμ : Y (.moserMultiplier i false) z ≠ 0)
    (hΓ0 : an20PhysRay e F γ Y i z 0 = hitBase (e i) (storedMoser Y i false z))
    (hIE0 : storedEval Y true (storedEval Y false (an20PhysRay e F γ Y i z 0)) =
      an20PhysRay e F γ Y i z 0)
    (t₀ : ℂ) (ht₀ : t₀ ∈ ball (0 : ℂ) (ρX / 3)) (y₁ : Point)
    (hΓ1 : an20PhysRay e F γ Y i z t₀ = y₁)
    (hIE1 : storedEval Y true (storedEval Y false (an20PhysRay e F γ Y i z t₀)) =
      an20PhysRay e F γ Y i z t₀) :
    storedEval Y true (an20Ray e F γ Y ρX i z 0) = hitBase (e i) (storedMoser Y i false z) ∧
    an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) t₀ ∈
      ball (0 : ℂ) (‖an20ChartUnit Y i z‖ * ρX / 2) ∧
    storedEval Y true (an20Ray e F γ Y ρX i z
      (an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) t₀)) = y₁ ∧
    Y (.density false) (an20Ray e F γ Y ρX i z 0) ≠ 0 := by
  unfold T_6_2_an20_clock1 at hClock1
  have ha : an20ChartUnit Y i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (an49c_sign_ne i) hμ
  obtain ⟨hu0, -, -, -, hT, hTu⟩ := hClock1 hρX hf hb
  obtain ⟨-, -, -, hE0, hE1, -⟩ := an49c_rayEndpoints (storedEval Y false)
    (an20PhysRay e F γ Y i z) (an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)))
    (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y i z)) ρX) ha hρX hu0 hT hTu
  obtain ⟨hmem, hE1'⟩ := hE1 t₀ ht₀
  have hX0 : an20Ray e F γ Y ρX i z 0 = storedEval Y false (an20PhysRay e F γ Y i z 0) := hE0
  have hX1 : an20Ray e F γ Y ρX i z
      (an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) t₀) =
      storedEval Y false (an20PhysRay e F γ Y i z t₀) := hE1'
  refine ⟨?_, hmem, ?_, ?_⟩
  · rw [hX0, hIE0, hΓ0]
  · rw [hX1, hIE1, hΓ1]
  · rw [hX0]
    intro h0
    have hb0 := hb 0 (mem_ball_self hρX)
    have hr0 : an20Rate Y (an20PhysRay e F γ Y i z) 0 = 0 := by
      show Y (.density false) (storedEval Y false (an20PhysRay e F γ Y i z 0)) ^ 2 = 0
      rw [h0]
      norm_num
    rw [hr0, zero_sub, norm_neg, norm_one] at hb0
    norm_num at hb0

theorem S_6_2_an49_concrete_v1 :
    T_6_2_an49_facts_core_first → T_6_2_an20_clock1 → T_6_2_an32_time_clock →
      T_6_2_an49_concrete := by
  intro hFC hClock1 hTimeClock k P a W B hW core p hp ε hε O₀ φ₀ Q₀ hO hφ hQ
    c₁ G₁ H₁ I₁ X₁ T₁ hray Qout hQout ρX ρ δ₁ hδ h4 X τ Fm cu g hX hτ hFm hcontact hcu h
  unfold T_6_2_an49_facts_core_first at hFC
  unfold T_6_2_an32_time_clock at hTimeClock
  subst hX hτ hFm
  have hρX : 0 < ρX := by linarith
  refine hFC hW core hp hε hO hφ hQ hray Qout hQout ?_
  intro i j z hz
  have hpt := h i j z hz
  unfold AN49PointBundle at hpt
  obtain ⟨A, Bb, w₀, e₀, f₀, M, he, hphys, hκ, hΦ, hb, hμ, hopen, hMfA, hMiA, hμd, hα₀, hw₀,
    hlab, hxr, hx, hev, h7, hΓ0, hIE0, ht₀, hΓ1, hIE1, hfj, hbj, hμj, hΓ0j, hIE0j,
    h13⟩ := hpt
  have ha : an20ChartUnit (B.Y p ε) i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (an49c_sign_ne i) hμ
  let Φi : ℂ → ℂ := fun t => (B.Y p ε) (.density false) (storedEval (B.Y p ε) false
    (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t))
  obtain ⟨hUo, hUc, h0U, ht0, hσ0, hmap, hdiff, hne, hclock, hτmem⟩ :=
    hTimeClock (Φ := Φi) ha hδ h4 hΦ (fun t ht => hb t ht)
  have hf : DifferentiableOn ℂ (an20Rate (B.Y p ε)
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z))
      (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => ((hΦ t ht).differentiableAt.pow 2).differentiableWithinAt
  have ht₀' : an35HypRoot P.physicalChart (W.frame p ε) (W.geodesic p ε) ρ (B.Y p ε) i j z ∈
      Metric.ball (0 : ℂ) (ρX / 3) := by
    rw [Metric.mem_ball, dist_zero_right] at ht₀ ⊢
    dsimp only [an35HypRoot]
    linarith
  obtain ⟨e0, -, e1, d0⟩ :=
    an49c_rayEnds hClock1 hρX i z hf hb hμ hΓ0 hIE0 _ ht₀' _ hΓ1 hIE1
  have h03 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (ρX / 3) := Metric.mem_ball_self (by linarith)
  have d12 := (an49c_rayEnds hClock1 hρX j (launchConjugateTransition (B.Y p ε) φ₀ i j z)
    hfj hbj hμj hΓ0j hIE0j 0 h03 _ rfl hIE0j).2.2.2
  refine ⟨A, Bb,
    fun u => -w₀ (an32Time Φi ρX (an20ChartUnit (B.Y p ε) i z) u),
    Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁),
    an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z, w₀, e₀, f₀,
    Metric.ball (0 : ℂ) (4 * δ₁), M,
    an32Time Φi ρX (an20ChartUnit (B.Y p ε) i z),
    fun s => Φi (an32Time Φi ρX (an20ChartUnit (B.Y p ε) i z) s),
    an20ChartUnit (B.Y p ε) i z, he, hphys, hκ, hUo, h0U, hmap, hdiff, hne, ha, ht0, hσ0,
    hclock, hopen, hMfA, hMiA, hμd, hα₀, hx, ?_, hev, fun u _ => (neg_neg _).symm,
    fun u hu => hxr _ (hmap hu), ?_, rfl, hUc, hτmem _ ht₀, e0, e1, h7, hcu i j z hz,
    (hcontact i j z).symm, d0, d12, h13⟩
  · exact (hw₀.comp hdiff hmap).neg
  · intro u hu
    have hl := hlab _ (hmap hu)
    simp only [Prod.fst_neg, Prod.snd_neg, norm_neg]
    exact hl

end ProjectiveTwistorEinsteinGerms.Cards
