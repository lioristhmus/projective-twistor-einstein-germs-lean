module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_rect_param
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_two_chart
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set

open scoped Topology

/-- A uniform tube `ball x₀ r × closedBall 0 R` inside an open set containing
`{x₀} × closedBall 0 R`. -/
theorem S_cousin_p1_two_chart_v1.tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : Set (E × ℂ)) (x₀ : E) (R : ℝ) (hO : IsOpen O)
    (h : ∀ ζ : ℂ, ‖ζ‖ ≤ R → (x₀, ζ) ∈ O) :
    ∃ r > 0, ∀ x ∈ Metric.ball x₀ r, ∀ ζ : ℂ, ‖ζ‖ ≤ R → (x, ζ) ∈ O := by
  have hK : IsCompact ((fun ζ : ℂ => (x₀, ζ)) '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall _ _).image (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => O) hK
    (fun _ => hO) (fun p hp => by
      obtain ⟨ζ, hζ, rfl⟩ := hp
      exact mem_iUnion.2 ⟨(), h ζ (by simpa using hζ)⟩)
  refine ⟨δ, hδ, fun x hx ζ hζ => ?_⟩
  obtain ⟨_, hsub⟩ := hleb (x₀, ζ) ⟨ζ, by simpa using hζ, rfl⟩
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt (Metric.mem_ball.1 hx) ?_
  simpa using hδ

/-- Solve the Cousin problem in each chart on the square `[-(R+1), R+1]²`, restrict to the disc of
radius `R`, and read `F = b_N j - ζ^m b_S j (ζ⁻¹)` (independent of `j`). -/
theorem S_cousin_p1_two_chart_v1 (hR : T_cousin_rect_param) : T_cousin_p1_two_chart := by
  intro E _ _ _ ι m W c x₀ hW hcompat hcov hc hcoc hcm R hR1
  have hR0 : 0 < R := by linarith
  have sol : ∀ s : Bool, ∃ (U : Set (E × ℂ)) (A : ι → E × ℂ → ℂ), IsOpen U ∧
      (∀ z : ℂ, z.re ∈ Icc (-(R + 1)) (R + 1) → z.im ∈ Icc (-(R + 1)) (R + 1) → (x₀, z) ∈ U) ∧
      (∀ i, DifferentiableOn ℂ (A i) (W s i ∩ U)) ∧
      ∀ i j, ∀ p ∈ W s i ∩ W s j ∩ U, c s i j p = A j p - A i p :=
    fun s => hR E ι (W s) (c s) x₀ (-(R + 1)) (R + 1) (-(R + 1)) (R + 1) (hW s)
      (fun z _ _ => hcov s z) (hc s) (hcoc s)
  choose U A hUo hUK hAd hAr using sol
  have hsq : ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      ζ.re ∈ Icc (-(R + 1)) (R + 1) ∧ ζ.im ∈ Icc (-(R + 1)) (R + 1) := by
    intro ζ hζ
    have h1 := Complex.abs_re_le_norm ζ
    have h2 := Complex.abs_im_le_norm ζ
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  set O : Set (E × ℂ) := (U false ∩ ⋃ i, W false i) ∩ (U true ∩ ⋃ i, W true i)
  have hO : IsOpen O := ((hUo false).inter (isOpen_iUnion (hW false))).inter
    ((hUo true).inter (isOpen_iUnion (hW true)))
  obtain ⟨r, hr, htube⟩ := S_cousin_p1_two_chart_v1.tube O x₀ R hO (fun ζ hζ =>
    ⟨⟨hUK false ζ (hsq ζ hζ).1 (hsq ζ hζ).2, mem_iUnion.2 (hcov false ζ)⟩,
      ⟨hUK true ζ (hsq ζ hζ).1 (hsq ζ hζ).2, mem_iUnion.2 (hcov true ζ)⟩⟩)
  -- points of `ball x₀ r × ball 0 R` lie in both `U s` and are covered in both charts
  have inT : ∀ p ∈ Metric.ball x₀ r ×ˢ Metric.ball (0 : ℂ) (R), ∀ s : Bool,
      p ∈ U s ∧ ∃ i, p ∈ W s i := by
    intro p hp s
    have hle : ‖p.2‖ ≤ R := le_of_lt (by simpa using hp.2)
    have hpO := htube p.1 hp.1 p.2 hle
    cases s
    · exact ⟨hpO.1.1, mem_iUnion.1 hpO.1.2⟩
    · exact ⟨hpO.2.1, mem_iUnion.1 hpO.2.2⟩
  have hinv : ∀ ζ : ℂ, R⁻¹ < ‖ζ‖ → ‖ζ⁻¹‖ < R := by
    intro ζ hζ
    rw [norm_inv]
    calc ‖ζ‖⁻¹ < (R⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.2 hR0) hζ
      _ = R := inv_inv _
  classical
  let F : E × ℂ → ℂ := fun p =>
    if h : ∃ j, p ∈ W false j then
      A false h.choose p - p.2 ^ m * A true h.choose (p.1, p.2⁻¹) else 0
  have hFeq : ∀ j (x : E) (ζ : ℂ), x ∈ Metric.ball x₀ r → R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
      (x, ζ) ∈ W false j → F (x, ζ) = A false j (x, ζ) - ζ ^ m * A true j (x, ζ⁻¹) := by
    intro j x ζ hx hζ1 hζ2 hj
    have hζ0 : ζ ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hζ1
      exact absurd hζ1 (not_lt.2 (inv_nonneg.2 hR0.le))
    have hex : ∃ j, (x, ζ) ∈ W false j := ⟨j, hj⟩
    have hN : (x, ζ) ∈ Metric.ball x₀ r ×ˢ Metric.ball (0 : ℂ) (R) :=
      ⟨hx, by simpa using hζ2⟩
    have hS : (x, ζ⁻¹) ∈ Metric.ball x₀ r ×ˢ Metric.ball (0 : ℂ) (R) :=
      ⟨hx, by simpa using hinv ζ hζ1⟩
    have hkW : (x, ζ) ∈ W false hex.choose := hex.choose_spec
    have e1 := hAr false hex.choose j (x, ζ) ⟨⟨hkW, hj⟩, (inT _ hN false).1⟩
    have e2 := hAr true hex.choose j (x, ζ⁻¹)
      ⟨⟨(hcompat _ x ζ hζ0).1 hkW, (hcompat j x ζ hζ0).1 hj⟩, (inT _ hS true).1⟩
    have e3 := hcm hex.choose j x ζ hζ0 hkW hj
    show (if h : ∃ j, (x, ζ) ∈ W false j then
      A false h.choose (x, ζ) - ζ ^ m * A true h.choose (x, ζ⁻¹) else 0) = _
    split_ifs
    linear_combination e1 - ζ ^ m * e2 - e3
  refine ⟨r, F, A, hr, fun s x hx ζ hζ => ?_, ?_, fun s i => ?_,
    fun s i j p hp => ?_, fun i j x ζ hx hζ1 hζ2 hi hj => ?_⟩
  · exact (inT (x, ζ) ⟨hx, by simpa using hζ⟩ s).2
  · intro p hp
    obtain ⟨x, ζ⟩ := p
    obtain ⟨hx, hζ1, hζ2⟩ := hp
    have hζ0 : ζ ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hζ1
      exact absurd hζ1 (not_lt.2 (inv_nonneg.2 hR0.le))
    have hN : (x, ζ) ∈ Metric.ball x₀ r ×ˢ Metric.ball (0 : ℂ) (R) := ⟨hx, by simpa using hζ2⟩
    obtain ⟨j, hj⟩ := (inT _ hN false).2
    have hS : (x, ζ⁻¹) ∈ Metric.ball x₀ r ×ˢ Metric.ball (0 : ℂ) (R) :=
      ⟨hx, by simpa using hinv ζ hζ1⟩
    have hjS : (x, ζ⁻¹) ∈ W true j := (hcompat j x ζ hζ0).1 hj
    have hAnn : IsOpen (Metric.ball x₀ r ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}) :=
      Metric.isOpen_ball.prod ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    have hNo := (hW false j).inter hAnn
    have hev : F =ᶠ[𝓝 (x, ζ)] fun q => A false j q - q.2 ^ m * A true j (q.1, q.2⁻¹) :=
      Filter.eventually_of_mem (hNo.mem_nhds ⟨hj, hx, hζ1, hζ2⟩) (fun q hq => by
        obtain ⟨hqj, hqx, hq1, hq2⟩ := hq
        exact hFeq j q.1 q.2 hqx hq1 hq2 hqj)
    have dN : DifferentiableAt ℂ (A false j) (x, ζ) :=
      (hAd false j).differentiableAt (((hW false j).inter (hUo false)).mem_nhds
        ⟨hj, (inT _ hN false).1⟩)
    have dS : DifferentiableAt ℂ (A true j) (x, ζ⁻¹) :=
      (hAd true j).differentiableAt (((hW true j).inter (hUo true)).mem_nhds
        ⟨hjS, (inT _ hS true).1⟩)
    have dinv : DifferentiableAt ℂ (fun q : E × ℂ => (q.1, q.2⁻¹)) (x, ζ) :=
      differentiableAt_fst.prodMk (differentiableAt_snd.inv hζ0)
    have dpow : DifferentiableAt ℂ (fun q : E × ℂ => q.2 ^ m) (x, ζ) :=
      differentiableAt_snd.zpow (Or.inl hζ0)
    exact (dN.sub (dpow.mul (dS.comp (x, ζ) dinv))).congr_of_eventuallyEq hev
      |>.differentiableWithinAt
  · exact (hAd s i).mono (fun p hp => ⟨hp.1, (inT p hp.2 s).1⟩)
  · exact hAr s i j p ⟨hp.1, (inT p hp.2 s).1⟩
  · have hζ0 : ζ ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hζ1
      exact absurd hζ1 (not_lt.2 (inv_nonneg.2 hR0.le))
    have hjN : (x, ζ) ∈ W false j := (hcompat j x ζ hζ0).2 hj
    have hN : (x, ζ) ∈ Metric.ball x₀ r ×ˢ Metric.ball (0 : ℂ) (R) := ⟨hx, by simpa using hζ2⟩
    have e1 := hAr false i j (x, ζ) ⟨⟨hi, hjN⟩, (inT _ hN false).1⟩
    rw [hFeq j x ζ hx hζ1 hζ2 hjN]
    linear_combination e1

end ProjectiveTwistorEinsteinGerms.Cards
