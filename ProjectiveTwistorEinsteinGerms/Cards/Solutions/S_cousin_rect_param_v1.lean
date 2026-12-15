module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_vertical_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_horizontal_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_difference
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_rect_param
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set

theorem S_cousin_rect_param_v1.re_add (u v : ℝ) : ((u : ℂ) + (v : ℂ) * I).re = u := by simp

theorem S_cousin_rect_param_v1.im_add (u v : ℝ) : ((u : ℂ) + (v : ℂ) * I).im = v := by simp

/-- The solvability of the Cousin problem near a rectangle, for a fixed cover and cocycle. -/
abbrev S_cousin_rect_param_v1.Q {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} (W : ι → Set (E × ℂ))
    (c : ι → ι → E × ℂ → ℂ) (x₀ : E) (p₁ p₂ q₁ q₂ : ℝ) : Prop :=
  ∃ (U : Set (E × ℂ)) (A : ι → E × ℂ → ℂ), IsOpen U ∧
    (∀ z : ℂ, z.re ∈ Icc p₁ p₂ → z.im ∈ Icc q₁ q₂ → (x₀, z) ∈ U) ∧
    (∀ i, DifferentiableOn ℂ (A i) (W i ∩ U)) ∧
    ∀ i j, ∀ p ∈ W i ∩ W j ∩ U, c i j p = A j p - A i p

/-- Gluing across a vertical edge. -/
theorem S_cousin_rect_param_v1.stepV (hV : T_cousin_vertical_split) (hD : T_cousin_difference)
    (hG : T_cousin_glue) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type} (W : ι → Set (E × ℂ)) (c : ι → ι → E × ℂ → ℂ) (x₀ : E)
    (hW : ∀ i, IsOpen (W i)) (p₁ m p₂ q₁ q₂ : ℝ) (h1 : p₁ ≤ m) (h2 : m ≤ p₂) (hq : q₁ ≤ q₂)
    (hcov : ∀ y ∈ Icc q₁ q₂, ∃ i, (x₀, (m : ℂ) + (y : ℂ) * I) ∈ W i)
    (Q₁ : S_cousin_rect_param_v1.Q W c x₀ p₁ m q₁ q₂)
    (Q₂ : S_cousin_rect_param_v1.Q W c x₀ m p₂ q₁ q₂) :
    S_cousin_rect_param_v1.Q W c x₀ p₁ p₂ q₁ q₂ := by
  obtain ⟨U₁, A₁, hU₁, hK₁, hA₁, hr₁⟩ := Q₁
  obtain ⟨U₂, A₂, hU₂, hK₂, hA₂, hr₂⟩ := Q₂
  obtain ⟨g, hgd, hgeq⟩ := hD (E × ℂ) ι W c U₁ U₂ A₁ A₂ hW hU₁ hU₂ hA₁ hA₂ hr₁ hr₂
  have hO : IsOpen (U₁ ∩ U₂ ∩ ⋃ i, W i) := (hU₁.inter hU₂).inter (isOpen_iUnion hW)
  obtain ⟨V₁, V₂, B, h₁, h₂, hV₁, hV₂, hB, hK₁', hK₂', hKB, hd₁, hd₂, hsp⟩ :=
    hV E g _ x₀ m q₁ q₂ hO hgd hq (fun y hy => by
      refine ⟨⟨hK₁ _ ?_ ?_, hK₂ _ ?_ ?_⟩, mem_iUnion.2 (hcov y hy)⟩
      · rw [S_cousin_rect_param_v1.re_add]; exact ⟨h1, le_rfl⟩
      · rw [S_cousin_rect_param_v1.im_add]; exact hy
      · rw [S_cousin_rect_param_v1.re_add]; exact ⟨le_rfl, h2⟩
      · rw [S_cousin_rect_param_v1.im_add]; exact hy)
  obtain ⟨A, hAd, hAr⟩ := hG (E × ℂ) ι W c U₁ U₂ V₁ V₂ B A₁ A₂ h₁ h₂ hW hU₁ hU₂ hV₁ hV₂ hB
    hA₁ hA₂ hr₁ hr₂ hd₁ hd₂ (fun i p hp => by
      obtain ⟨⟨⟨⟨⟨hpi, hp1⟩, hp2⟩, hpv1⟩, hpv2⟩, hpb⟩ := hp
      rw [← hsp p ⟨⟨hpv1, hpv2⟩, hpb⟩, hgeq i p ⟨⟨hpi, hp1⟩, hp2⟩])
  refine ⟨B ∩ ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂)), A, hB.inter ((hU₁.inter hV₁).union (hU₂.inter hV₂)),
    fun z hzr hzi => ⟨hKB z hzi, ?_⟩, hAd, hAr⟩
  rcases le_total z.re m with hm | hm
  · exact Or.inl ⟨hK₁ z ⟨hzr.1, hm⟩ hzi, hK₁' z hm hzi⟩
  · exact Or.inr ⟨hK₂ z ⟨hm, hzr.2⟩ hzi, hK₂' z hm hzi⟩

/-- Gluing across a horizontal edge. -/
theorem S_cousin_rect_param_v1.stepH (hH : T_cousin_horizontal_split) (hD : T_cousin_difference)
    (hG : T_cousin_glue) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type} (W : ι → Set (E × ℂ)) (c : ι → ι → E × ℂ → ℂ) (x₀ : E)
    (hW : ∀ i, IsOpen (W i)) (p₁ p₂ q₁ m q₂ : ℝ) (h1 : q₁ ≤ m) (h2 : m ≤ q₂) (hp : p₁ ≤ p₂)
    (hcov : ∀ x ∈ Icc p₁ p₂, ∃ i, (x₀, (x : ℂ) + (m : ℂ) * I) ∈ W i)
    (Q₁ : S_cousin_rect_param_v1.Q W c x₀ p₁ p₂ q₁ m)
    (Q₂ : S_cousin_rect_param_v1.Q W c x₀ p₁ p₂ m q₂) :
    S_cousin_rect_param_v1.Q W c x₀ p₁ p₂ q₁ q₂ := by
  obtain ⟨U₁, A₁, hU₁, hK₁, hA₁, hr₁⟩ := Q₁
  obtain ⟨U₂, A₂, hU₂, hK₂, hA₂, hr₂⟩ := Q₂
  obtain ⟨g, hgd, hgeq⟩ := hD (E × ℂ) ι W c U₁ U₂ A₁ A₂ hW hU₁ hU₂ hA₁ hA₂ hr₁ hr₂
  have hO : IsOpen (U₁ ∩ U₂ ∩ ⋃ i, W i) := (hU₁.inter hU₂).inter (isOpen_iUnion hW)
  obtain ⟨V₁, V₂, B, h₁, h₂, hV₁, hV₂, hB, hK₁', hK₂', hKB, hd₁, hd₂, hsp⟩ :=
    hH E g _ x₀ m p₁ p₂ hO hgd hp (fun x hx => by
      refine ⟨⟨hK₁ _ ?_ ?_, hK₂ _ ?_ ?_⟩, mem_iUnion.2 (hcov x hx)⟩
      · rw [S_cousin_rect_param_v1.re_add]; exact hx
      · rw [S_cousin_rect_param_v1.im_add]; exact ⟨h1, le_rfl⟩
      · rw [S_cousin_rect_param_v1.re_add]; exact hx
      · rw [S_cousin_rect_param_v1.im_add]; exact ⟨le_rfl, h2⟩)
  obtain ⟨A, hAd, hAr⟩ := hG (E × ℂ) ι W c U₁ U₂ V₁ V₂ B A₁ A₂ h₁ h₂ hW hU₁ hU₂ hV₁ hV₂ hB
    hA₁ hA₂ hr₁ hr₂ hd₁ hd₂ (fun i p hp => by
      obtain ⟨⟨⟨⟨⟨hpi, hp1⟩, hp2⟩, hpv1⟩, hpv2⟩, hpb⟩ := hp
      rw [← hsp p ⟨⟨hpv1, hpv2⟩, hpb⟩, hgeq i p ⟨⟨hpi, hp1⟩, hp2⟩])
  refine ⟨B ∩ ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂)), A, hB.inter ((hU₁.inter hV₁).union (hU₂.inter hV₂)),
    fun z hzr hzi => ⟨hKB z hzr, ?_⟩, hAd, hAr⟩
  rcases le_total z.im m with hm | hm
  · exact Or.inl ⟨hK₁ z hzr ⟨hzi.1, hm⟩, hK₁' z hm hzr⟩
  · exact Or.inr ⟨hK₂ z hzr ⟨hm, hzi.2⟩, hK₂' z hm hzr⟩

theorem S_cousin_rect_param_v1 (hV : T_cousin_vertical_split) (hH : T_cousin_horizontal_split)
    (hD : T_cousin_difference) (hG : T_cousin_glue) : T_cousin_rect_param := by
  intro E _ _ _ ι W c x₀ a₁ a₂ b₁ b₂ hW hcov hc hcoc
  show S_cousin_rect_param_v1.Q W c x₀ a₁ a₂ b₁ b₂
  by_cases hab : a₁ ≤ a₂ ∧ b₁ ≤ b₂
  swap
  · refine ⟨∅, fun _ => 0, isOpen_empty, fun z hzr hzi => ?_,
      fun _ => by rw [inter_empty]; exact differentiableOn_empty,
      fun _ _ p hp => absurd hp.2 (notMem_empty p)⟩
    exact absurd ⟨le_trans hzr.1 hzr.2, le_trans hzi.1 hzi.2⟩ hab
  obtain ⟨ha, hb⟩ := hab
  -- Lebesgue number of the cover along {x₀} × K
  have hK : IsCompact ((fun q : ℝ × ℝ => (x₀, (q.1 : ℂ) + (q.2 : ℂ) * I)) ''
      (Icc a₁ a₂ ×ˢ Icc b₁ b₂)) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_const.prodMk
      ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const)))
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hW (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨i, hi⟩ := hcov ((q.1 : ℂ) + (q.2 : ℂ) * I)
      (by rw [S_cousin_rect_param_v1.re_add]; exact hq.1)
      (by rw [S_cousin_rect_param_v1.im_add]; exact hq.2)
    exact mem_iUnion.2 ⟨i, hi⟩)
  have base : ∀ p₁ p₂ q₁ q₂ : ℝ, a₁ ≤ p₁ → p₂ ≤ a₂ → b₁ ≤ q₁ → q₂ ≤ b₂ → p₁ ≤ p₂ →
      q₁ ≤ q₂ → p₂ - p₁ ≤ δ / 4 → q₂ - q₁ ≤ δ / 4 →
      S_cousin_rect_param_v1.Q W c x₀ p₁ p₂ q₁ q₂ := by
    intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂ hp hq hpd hqd
    obtain ⟨i, hi⟩ := hleb (x₀, (p₁ : ℂ) + (q₁ : ℂ) * I)
      ⟨(p₁, q₁), ⟨⟨hp₁, hp.trans hp₂⟩, ⟨hq₁, hq.trans hq₂⟩⟩, rfl⟩
    refine ⟨Metric.ball (x₀, (p₁ : ℂ) + (q₁ : ℂ) * I) δ, fun j => c i j, Metric.isOpen_ball,
      fun z hzr hzi => ?_, fun j => (hc i j).mono ?_, fun j k p hp => ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt (by simpa using hδ) ?_
      show dist z ((p₁ : ℂ) + (q₁ : ℂ) * I) < δ
      rw [Complex.dist_eq]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      have e1 : (z - ((p₁ : ℂ) + (q₁ : ℂ) * I)).re = z.re - p₁ := by simp
      have e2 : (z - ((p₁ : ℂ) + (q₁ : ℂ) * I)).im = z.im - q₁ := by simp
      rw [e1, e2, abs_of_nonneg (show (0 : ℝ) ≤ z.re - p₁ by linarith [hzr.1]),
        abs_of_nonneg (show (0 : ℝ) ≤ z.im - q₁ by linarith [hzi.1])]
      linarith [hzr.2, hzi.2]
    · exact fun p hp => ⟨hi hp.2, hp.1⟩
    · obtain ⟨⟨hpj, hpk⟩, hpU⟩ := hp
      have e := hcoc i j k p ⟨⟨hi hpU, hpj⟩, hpk⟩
      show c j k p = c i k p - c i j p
      linear_combination e
  have ind : ∀ n : ℕ, ∀ p₁ p₂ q₁ q₂ : ℝ, a₁ ≤ p₁ → p₂ ≤ a₂ → b₁ ≤ q₁ → q₂ ≤ b₂ → p₁ ≤ p₂ →
      q₁ ≤ q₂ → p₂ - p₁ ≤ 2 ^ n * (δ / 4) → q₂ - q₁ ≤ 2 ^ n * (δ / 4) →
      S_cousin_rect_param_v1.Q W c x₀ p₁ p₂ q₁ q₂ := by
    intro n
    induction n with
    | zero =>
      intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂ hp hq hpd hqd
      rw [pow_zero, one_mul] at hpd hqd
      exact base p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂ hp hq hpd hqd
    | succ n ih =>
      intro p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂ hp hq hpd hqd
      rw [pow_succ] at hpd hqd
      have hmp1 : p₁ ≤ (p₁ + p₂) / 2 := by linarith
      have hmp2 : (p₁ + p₂) / 2 ≤ p₂ := by linarith
      have hmq1 : q₁ ≤ (q₁ + q₂) / 2 := by linarith
      have hmq2 : (q₁ + q₂) / 2 ≤ q₂ := by linarith
      have hpd' : (p₁ + p₂) / 2 - p₁ ≤ 2 ^ n * (δ / 4) := by linarith
      have hpd'' : p₂ - (p₁ + p₂) / 2 ≤ 2 ^ n * (δ / 4) := by linarith
      have hqd' : (q₁ + q₂) / 2 - q₁ ≤ 2 ^ n * (δ / 4) := by linarith
      have hqd'' : q₂ - (q₁ + q₂) / 2 ≤ 2 ^ n * (δ / 4) := by linarith
      have covV : ∀ y ∈ Icc q₁ q₂, ∃ i, (x₀, (((p₁ + p₂) / 2 : ℝ) : ℂ) + (y : ℂ) * I) ∈ W i :=
        fun y hy => hcov ((((p₁ + p₂) / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          (by rw [S_cousin_rect_param_v1.re_add]; exact ⟨by linarith, by linarith⟩)
          (by rw [S_cousin_rect_param_v1.im_add]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have covH : ∀ x ∈ Icc p₁ p₂, ∃ i, (x₀, (x : ℂ) + (((q₁ + q₂) / 2 : ℝ) : ℂ) * I) ∈ W i :=
        fun x hx => hcov ((x : ℂ) + (((q₁ + q₂) / 2 : ℝ) : ℂ) * I)
          (by rw [S_cousin_rect_param_v1.re_add]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (by rw [S_cousin_rect_param_v1.im_add]; exact ⟨by linarith, by linarith⟩)
      have Qb := S_cousin_rect_param_v1.stepV hV hD hG W c x₀ hW p₁ ((p₁ + p₂) / 2) p₂ q₁
        ((q₁ + q₂) / 2) hmp1 hmp2 hmq1
        (fun y hy => covV y ⟨hy.1, hy.2.trans hmq2⟩)
        (ih p₁ _ q₁ _ hp₁ (hmp2.trans hp₂) hq₁ (hmq2.trans hq₂) hmp1 hmq1 hpd' hqd')
        (ih _ p₂ q₁ _ (hp₁.trans hmp1) hp₂ hq₁ (hmq2.trans hq₂) hmp2 hmq1 hpd'' hqd')
      have Qt := S_cousin_rect_param_v1.stepV hV hD hG W c x₀ hW p₁ ((p₁ + p₂) / 2) p₂
        ((q₁ + q₂) / 2) q₂ hmp1 hmp2 hmq2
        (fun y hy => covV y ⟨hmq1.trans hy.1, hy.2⟩)
        (ih p₁ _ _ q₂ hp₁ (hmp2.trans hp₂) (hq₁.trans hmq1) hq₂ hmp1 hmq2 hpd' hqd'')
        (ih _ p₂ _ q₂ (hp₁.trans hmp1) hp₂ (hq₁.trans hmq1) hq₂ hmp2 hmq2 hpd'' hqd'')
      exact S_cousin_rect_param_v1.stepH hH hD hG W c x₀ hW p₁ p₂ q₁ ((q₁ + q₂) / 2) q₂
        hmq1 hmq2 hp covH Qb Qt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (a₂ - a₁) (b₂ - b₁) / (δ / 4)) one_lt_two
  rw [div_lt_iff₀ (by positivity)] at hn
  exact ind n a₁ a₂ b₁ b₂ le_rfl le_rfl le_rfl le_rfl ha hb
    ((le_max_left _ _).trans hn.le) ((le_max_right _ _).trans hn.le)

end ProjectiveTwistorEinsteinGerms.Cards
