module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_rect_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_segment_cauchy_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_vertical_split
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set

/-- A closed box around the segment, with a parameter ball, lies in `O`. -/
theorem S_cousin_vertical_split_v1.box {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : Set (E × ℂ)) (x₀ : E) (m b₁ b₂ : ℝ) (hO : IsOpen O) (hb : b₁ ≤ b₂)
    (hseg : ∀ y ∈ Icc b₁ b₂, (x₀, (m : ℂ) + (y : ℂ) * I) ∈ O) :
    ∃ η > 0, ∀ x ∈ Metric.ball x₀ η, ∀ t : ℂ, t.re ∈ Icc (m - η) (m + η) →
      t.im ∈ Icc (b₁ - η) (b₂ + η) → (x, t) ∈ O := by
  have hK : IsCompact ((fun y : ℝ => (x₀, (m : ℂ) + (y : ℂ) * I)) '' Icc b₁ b₂) :=
    isCompact_Icc.image (continuous_const.prodMk
      (continuous_const.add (continuous_ofReal.mul continuous_const)))
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => O) hK
    (fun _ => hO) (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := hp
      exact mem_iUnion.2 ⟨(), hseg y hy⟩)
  refine ⟨δ / 4, by positivity, fun x hx t hre him => ?_⟩
  set y' : ℝ := max b₁ (min b₂ t.im) with hy'
  have hy'mem : y' ∈ Icc b₁ b₂ := ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  have hclose : |t.im - y'| ≤ δ / 4 := by
    rcases le_total t.im b₂ with h2 | h2
    · rw [hy', min_eq_right h2]
      rcases le_total b₁ t.im with h1 | h1
      · rw [max_eq_right h1, sub_self, abs_zero]
        positivity
      · rw [max_eq_left h1, abs_le]
        constructor <;> linarith [him.1]
    · rw [hy', min_eq_left h2, max_eq_right hb, abs_le]
      constructor <;> linarith [him.2]
  have hre' : |t.re - m| ≤ δ / 4 := abs_le.2 ⟨by linarith [hre.1], by linarith [hre.2]⟩
  obtain ⟨_, hsub⟩ := hball (x₀, (m : ℂ) + (y' : ℂ) * I) ⟨y', hy'mem, rfl⟩
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · show dist x x₀ < δ
    have := Metric.mem_ball.1 hx
    linarith
  · show dist t ((m : ℂ) + (y' : ℂ) * I) < δ
    rw [Complex.dist_eq]
    calc ‖t - ((m : ℂ) + (y' : ℂ) * I)‖
        ≤ |(t - ((m : ℂ) + (y' : ℂ) * I)).re| + |(t - ((m : ℂ) + (y' : ℂ) * I)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |t.re - m| + |t.im - y'| := by simp
      _ < δ := by linarith

/-- The integrand of a side is interval integrable. -/
theorem S_cousin_vertical_split_v1.integrable {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (g : E × ℂ → ℂ) (O : Set (E × ℂ)) (x : E) (γ : ℝ → ℂ) (t : ℂ)
    (a b : ℝ) (hγ : Continuous γ) (hg : ContinuousOn g O)
    (h : ∀ s ∈ uIcc a b, γ s ≠ t ∧ (x, γ s) ∈ O) :
    IntervalIntegrable (fun s => (γ s - t)⁻¹ * g (x, γ s)) MeasureTheory.volume a b :=
  (((hγ.sub continuous_const).continuousOn.inv₀ fun s hs => sub_ne_zero.2 (h s hs).1).mul
    (hg.comp (continuous_const.prodMk hγ).continuousOn fun s hs => (h s hs).2)).intervalIntegrable

/-- Horizontal path at height `c`. -/
def S_cousin_vertical_split_v1.hp (c s : ℝ) : ℂ := (s : ℂ) + (c : ℂ) * I

/-- Vertical path at abscissa `c`. -/
def S_cousin_vertical_split_v1.vp (c s : ℝ) : ℂ := (c : ℂ) + (s : ℂ) * I

/-- The Cauchy-type integral along a path. -/
def S_cousin_vertical_split_v1.K {E : Type} (g : E × ℂ → ℂ) (γ : ℝ → ℂ) (α β : ℝ)
    (p : E × ℂ) : ℂ :=
  ∫ s in α..β, (γ s - p.2)⁻¹ * g (p.1, γ s)

theorem S_cousin_vertical_split_v1.hp_re (c s : ℝ) :
    (S_cousin_vertical_split_v1.hp c s).re = s := by
  simp [S_cousin_vertical_split_v1.hp]

theorem S_cousin_vertical_split_v1.hp_im (c s : ℝ) :
    (S_cousin_vertical_split_v1.hp c s).im = c := by
  simp [S_cousin_vertical_split_v1.hp]

theorem S_cousin_vertical_split_v1.vp_re (c s : ℝ) :
    (S_cousin_vertical_split_v1.vp c s).re = c := by
  simp [S_cousin_vertical_split_v1.vp]

theorem S_cousin_vertical_split_v1.vp_im (c s : ℝ) :
    (S_cousin_vertical_split_v1.vp c s).im = s := by
  simp [S_cousin_vertical_split_v1.vp]

theorem S_cousin_vertical_split_v1.hp_cont (c : ℝ) :
    Continuous (S_cousin_vertical_split_v1.hp c) :=
  continuous_ofReal.add continuous_const

theorem S_cousin_vertical_split_v1.vp_cont (c : ℝ) :
    Continuous (S_cousin_vertical_split_v1.vp c) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

/-- The boundary identity at one point inside the box. -/
theorem S_cousin_vertical_split_v1.identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hC : T_cousin_rect_cauchy) (g : E × ℂ → ℂ) (O : Set (E × ℂ))
    (hg : DifferentiableOn ℂ g O) (m b₁ b₂ η : ℝ) (hη : 0 < η) (hb : b₁ ≤ b₂) (x : E)
    (hbox : ∀ t : ℂ, t.re ∈ Icc (m - η) (m + η) → t.im ∈ Icc (b₁ - η) (b₂ + η) → (x, t) ∈ O)
    (t : ℂ) (ht1 : m - η < t.re) (ht2 : t.re < m + η) (ht3 : b₁ - η < t.im)
    (ht4 : t.im < b₂ + η) :
    g (x, t) = (2 * (Real.pi : ℂ) * I)⁻¹ *
        (S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₁ - η)) m (m + η) (x, t) -
          S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₂ + η)) m (m + η) (x, t) +
          I * S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.vp (m + η))
            (b₁ - η) (b₂ + η) (x, t)) -
      -((2 * (Real.pi : ℂ) * I)⁻¹ *
        (S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₁ - η)) (m - η) m (x, t) -
          S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₂ + η)) (m - η) m (x, t) -
          I * S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.vp (m - η))
            (b₁ - η) (b₂ + η) (x, t))) := by
  have hzre : (((m - η : ℝ) : ℂ) + ((b₁ - η : ℝ) : ℂ) * I).re = m - η := by simp
  have hzim : (((m - η : ℝ) : ℂ) + ((b₁ - η : ℝ) : ℂ) * I).im = b₁ - η := by simp
  have hwre : (((m + η : ℝ) : ℂ) + ((b₂ + η : ℝ) : ℂ) * I).re = m + η := by simp
  have hwim : (((m + η : ℝ) : ℂ) + ((b₂ + η : ℝ) : ℂ) * I).im = b₂ + η := by simp
  have hfd : DifferentiableOn ℂ (fun u => g (x, u))
      {u : ℂ | u.re ∈ Icc (m - η) (m + η) ∧ u.im ∈ Icc (b₁ - η) (b₂ + η)} :=
    hg.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      (fun u hu => hbox u hu.1 hu.2)
  have hcau := hC (fun u => g (x, u)) (((m - η : ℝ) : ℂ) + ((b₁ - η : ℝ) : ℂ) * I)
    (((m + η : ℝ) : ℂ) + ((b₂ + η : ℝ) : ℂ) * I) t (by rw [hzre]; exact ht1)
    (by rw [hwre]; exact ht2) (by rw [hzim]; exact ht3) (by rw [hwim]; exact ht4)
    (by rw [hzre, hzim, hwre, hwim]; exact hfd)
  rw [hzre, hzim, hwre, hwim] at hcau
  have hcont : ContinuousOn g O := hg.continuousOn
  have ib : ∀ a b : ℝ, a ∈ Icc (m - η) (m + η) → b ∈ Icc (m - η) (m + η) →
      IntervalIntegrable (fun s : ℝ => ((s : ℂ) + ((b₁ - η : ℝ) : ℂ) * I - t)⁻¹ *
        g (x, (s : ℂ) + ((b₁ - η : ℝ) : ℂ) * I)) MeasureTheory.volume a b := by
    intro a b ha hb'
    refine S_cousin_vertical_split_v1.integrable g O x (S_cousin_vertical_split_v1.hp (b₁ - η)) t
      a b (S_cousin_vertical_split_v1.hp_cont _) hcont (fun s hs => ⟨fun h => ?_, ?_⟩)
    · have := congrArg Complex.im h
      rw [S_cousin_vertical_split_v1.hp_im] at this
      linarith
    · have hs' : s ∈ Icc (m - η) (m + η) := (uIcc_subset_Icc ha hb') hs
      exact hbox _ (by rw [S_cousin_vertical_split_v1.hp_re]; exact hs')
        (by rw [S_cousin_vertical_split_v1.hp_im]; exact ⟨le_rfl, by linarith⟩)
  have it : ∀ a b : ℝ, a ∈ Icc (m - η) (m + η) → b ∈ Icc (m - η) (m + η) →
      IntervalIntegrable (fun s : ℝ => ((s : ℂ) + ((b₂ + η : ℝ) : ℂ) * I - t)⁻¹ *
        g (x, (s : ℂ) + ((b₂ + η : ℝ) : ℂ) * I)) MeasureTheory.volume a b := by
    intro a b ha hb'
    refine S_cousin_vertical_split_v1.integrable g O x (S_cousin_vertical_split_v1.hp (b₂ + η)) t
      a b (S_cousin_vertical_split_v1.hp_cont _) hcont (fun s hs => ⟨fun h => ?_, ?_⟩)
    · have := congrArg Complex.im h
      rw [S_cousin_vertical_split_v1.hp_im] at this
      linarith
    · have hs' : s ∈ Icc (m - η) (m + η) := (uIcc_subset_Icc ha hb') hs
      exact hbox _ (by rw [S_cousin_vertical_split_v1.hp_re]; exact hs')
        (by rw [S_cousin_vertical_split_v1.hp_im]; exact ⟨by linarith, le_rfl⟩)
  have hm1 : m - η ∈ Icc (m - η) (m + η) := ⟨le_rfl, by linarith⟩
  have hm2 : m ∈ Icc (m - η) (m + η) := ⟨by linarith, by linarith⟩
  have hm3 : m + η ∈ Icc (m - η) (m + η) := ⟨by linarith, le_rfl⟩
  have eb := intervalIntegral.integral_add_adjacent_intervals (ib _ _ hm1 hm2) (ib _ _ hm2 hm3)
  have et := intervalIntegral.integral_add_adjacent_intervals (it _ _ hm1 hm2) (it _ _ hm2 hm3)
  simp only [S_cousin_vertical_split_v1.K, S_cousin_vertical_split_v1.hp,
    S_cousin_vertical_split_v1.vp]
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := two_pi_I_ne_zero
  linear_combination (-(2 * (Real.pi : ℂ) * I)⁻¹) * (hcau + eb - et) -
    g (x, t) * inv_mul_cancel₀ hc


theorem S_cousin_vertical_split_v1 (hC : T_cousin_rect_cauchy)
    (hS : T_cousin_segment_cauchy_differentiable) : T_cousin_vertical_split := by
  intro E _ _ _ g O x₀ m b₁ b₂ hO hg hb hseg
  obtain ⟨η, hη, hbox⟩ := S_cousin_vertical_split_v1.box O x₀ m b₁ b₂ hO hb hseg
  set S₁ : Set ℂ := {t : ℂ | t.re < m + η} ∩
    (({t : ℂ | b₁ - η < t.im} ∩ {t : ℂ | t.im < b₂ + η}) ∪ {t : ℂ | t.re < m})
  set S₂ : Set ℂ := {t : ℂ | m - η < t.re} ∩
    (({t : ℂ | b₁ - η < t.im} ∩ {t : ℂ | t.im < b₂ + η}) ∪ {t : ℂ | m < t.re})
  set S₃ : Set ℂ := {t : ℂ | b₁ - η < t.im} ∩ {t : ℂ | t.im < b₂ + η}
  have o1 : IsOpen {t : ℂ | b₁ - η < t.im} := isOpen_lt continuous_const continuous_im
  have o2 : IsOpen {t : ℂ | t.im < b₂ + η} := isOpen_lt continuous_im continuous_const
  have hS₃o : IsOpen S₃ := o1.inter o2
  have hS₁o : IsOpen S₁ := (isOpen_lt continuous_re continuous_const).inter
    (hS₃o.union (isOpen_lt continuous_re continuous_const))
  have hS₂o : IsOpen S₂ := (isOpen_lt continuous_const continuous_re).inter
    (hS₃o.union (isOpen_lt continuous_const continuous_re))
  have hball : IsOpen (Metric.ball x₀ η) := Metric.isOpen_ball
  have hx₀ : x₀ ∈ Metric.ball x₀ η := Metric.mem_ball_self hη
  have inO : ∀ x ∈ Metric.ball x₀ η, ∀ u : ℂ, u.re ∈ Icc (m - η) (m + η) →
      u.im ∈ Icc (b₁ - η) (b₂ + η) → (x, u) ∈ O := hbox
  have hb' : b₁ - η ≤ b₂ + η := by linarith
  -- the six side integrals are holomorphic where the free point avoids the side
  have dB1 := hS E g O (Metric.ball x₀ η ×ˢ S₁) (S_cousin_vertical_split_v1.hp (b₁ - η)) m (m + η)
    hO (hball.prod hS₁o) (by linarith) (S_cousin_vertical_split_v1.hp_cont _) hg
    (fun p hp s hs => ⟨fun h => by
      have e1 := congrArg Complex.im h
      have e2 := congrArg Complex.re h
      rw [S_cousin_vertical_split_v1.hp_im] at e1
      rw [S_cousin_vertical_split_v1.hp_re] at e2
      rcases hp.2.2 with h' | h'
      · have h3 : b₁ - η < p.2.im := h'.1
        rw [← e1] at h3
        exact lt_irrefl _ h3
      · have h3 : p.2.re < m := h'
        rw [← e2] at h3
        exact absurd h3 (not_lt.2 hs.1),
      inO _ hp.1 _ (by rw [S_cousin_vertical_split_v1.hp_re]; exact ⟨by linarith [hs.1], hs.2⟩)
        (by rw [S_cousin_vertical_split_v1.hp_im]; exact ⟨le_rfl, hb'⟩)⟩)
  have dT1 := hS E g O (Metric.ball x₀ η ×ˢ S₁) (S_cousin_vertical_split_v1.hp (b₂ + η)) m (m + η)
    hO (hball.prod hS₁o) (by linarith) (S_cousin_vertical_split_v1.hp_cont _) hg
    (fun p hp s hs => ⟨fun h => by
      have e1 := congrArg Complex.im h
      have e2 := congrArg Complex.re h
      rw [S_cousin_vertical_split_v1.hp_im] at e1
      rw [S_cousin_vertical_split_v1.hp_re] at e2
      rcases hp.2.2 with h' | h'
      · have h3 : p.2.im < b₂ + η := h'.2
        rw [← e1] at h3
        exact lt_irrefl _ h3
      · have h3 : p.2.re < m := h'
        rw [← e2] at h3
        exact absurd h3 (not_lt.2 hs.1),
      inO _ hp.1 _ (by rw [S_cousin_vertical_split_v1.hp_re]; exact ⟨by linarith [hs.1], hs.2⟩)
        (by rw [S_cousin_vertical_split_v1.hp_im]; exact ⟨hb', le_rfl⟩)⟩)
  have dR1 := hS E g O (Metric.ball x₀ η ×ˢ S₁) (S_cousin_vertical_split_v1.vp (m + η))
    (b₁ - η) (b₂ + η) hO (hball.prod hS₁o) hb' (S_cousin_vertical_split_v1.vp_cont _) hg
    (fun p hp s hs => ⟨fun h => by
      have e2 := congrArg Complex.re h
      rw [S_cousin_vertical_split_v1.vp_re] at e2
      have h3 : p.2.re < m + η := hp.2.1
      rw [← e2] at h3
      exact lt_irrefl _ h3,
      inO _ hp.1 _ (by rw [S_cousin_vertical_split_v1.vp_re]; exact ⟨by linarith, le_rfl⟩)
        (by rw [S_cousin_vertical_split_v1.vp_im]; exact hs)⟩)
  have dB2 := hS E g O (Metric.ball x₀ η ×ˢ S₂) (S_cousin_vertical_split_v1.hp (b₁ - η)) (m - η) m
    hO (hball.prod hS₂o) (by linarith) (S_cousin_vertical_split_v1.hp_cont _) hg
    (fun p hp s hs => ⟨fun h => by
      have e1 := congrArg Complex.im h
      have e2 := congrArg Complex.re h
      rw [S_cousin_vertical_split_v1.hp_im] at e1
      rw [S_cousin_vertical_split_v1.hp_re] at e2
      rcases hp.2.2 with h' | h'
      · have h3 : b₁ - η < p.2.im := h'.1
        rw [← e1] at h3
        exact lt_irrefl _ h3
      · have h3 : m < p.2.re := h'
        rw [← e2] at h3
        exact absurd h3 (not_lt.2 hs.2),
      inO _ hp.1 _ (by rw [S_cousin_vertical_split_v1.hp_re]; exact ⟨hs.1, by linarith [hs.2]⟩)
        (by rw [S_cousin_vertical_split_v1.hp_im]; exact ⟨le_rfl, hb'⟩)⟩)
  have dT2 := hS E g O (Metric.ball x₀ η ×ˢ S₂) (S_cousin_vertical_split_v1.hp (b₂ + η)) (m - η) m
    hO (hball.prod hS₂o) (by linarith) (S_cousin_vertical_split_v1.hp_cont _) hg
    (fun p hp s hs => ⟨fun h => by
      have e1 := congrArg Complex.im h
      have e2 := congrArg Complex.re h
      rw [S_cousin_vertical_split_v1.hp_im] at e1
      rw [S_cousin_vertical_split_v1.hp_re] at e2
      rcases hp.2.2 with h' | h'
      · have h3 : p.2.im < b₂ + η := h'.2
        rw [← e1] at h3
        exact lt_irrefl _ h3
      · have h3 : m < p.2.re := h'
        rw [← e2] at h3
        exact absurd h3 (not_lt.2 hs.2),
      inO _ hp.1 _ (by rw [S_cousin_vertical_split_v1.hp_re]; exact ⟨hs.1, by linarith [hs.2]⟩)
        (by rw [S_cousin_vertical_split_v1.hp_im]; exact ⟨hb', le_rfl⟩)⟩)
  have dL2 := hS E g O (Metric.ball x₀ η ×ˢ S₂) (S_cousin_vertical_split_v1.vp (m - η))
    (b₁ - η) (b₂ + η) hO (hball.prod hS₂o) hb' (S_cousin_vertical_split_v1.vp_cont _) hg
    (fun p hp s hs => ⟨fun h => by
      have e2 := congrArg Complex.re h
      rw [S_cousin_vertical_split_v1.vp_re] at e2
      have h3 : m - η < p.2.re := hp.2.1
      rw [← e2] at h3
      exact lt_irrefl _ h3,
      inO _ hp.1 _ (by rw [S_cousin_vertical_split_v1.vp_re]; exact ⟨le_rfl, by linarith⟩)
        (by rw [S_cousin_vertical_split_v1.vp_im]; exact hs)⟩)
  refine ⟨Metric.ball x₀ η ×ˢ S₁, Metric.ball x₀ η ×ˢ S₂, Metric.ball x₀ η ×ˢ S₃,
    fun p => (2 * (Real.pi : ℂ) * I)⁻¹ *
      (S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₁ - η)) m (m + η) p -
        S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₂ + η)) m (m + η) p +
        I * S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.vp (m + η))
          (b₁ - η) (b₂ + η) p),
    fun p => -((2 * (Real.pi : ℂ) * I)⁻¹ *
      (S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₁ - η)) (m - η) m p -
        S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.hp (b₂ + η)) (m - η) m p -
        I * S_cousin_vertical_split_v1.K g (S_cousin_vertical_split_v1.vp (m - η))
          (b₁ - η) (b₂ + η) p)),
    hball.prod hS₁o, hball.prod hS₂o, hball.prod hS₃o, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz him
    have h1 : z.re < m + η := by linarith
    have h2 : b₁ - η < z.im := by linarith [him.1]
    have h3 : z.im < b₂ + η := by linarith [him.2]
    exact ⟨hx₀, h1, Or.inl ⟨h2, h3⟩⟩
  · intro z hz him
    have h1 : m - η < z.re := by linarith
    have h2 : b₁ - η < z.im := by linarith [him.1]
    have h3 : z.im < b₂ + η := by linarith [him.2]
    exact ⟨hx₀, h1, Or.inl ⟨h2, h3⟩⟩
  · intro z him
    have h2 : b₁ - η < z.im := by linarith [him.1]
    have h3 : z.im < b₂ + η := by linarith [him.2]
    exact ⟨hx₀, h2, h3⟩
  · exact ((dB1.sub dT1).add (dR1.const_mul I)).const_mul _
  · exact (((dB2.sub dT2).sub (dL2.const_mul I)).const_mul _).neg
  · rintro ⟨x, t⟩ ⟨⟨⟨hx, ht1, -⟩, ⟨-, ht2, -⟩⟩, ⟨-, ht3, ht4⟩⟩
    exact S_cousin_vertical_split_v1.identity hC g O hg m b₁ b₂ η hη hb x
      (fun u h1 h2 => inO x hx u h1 h2) t ht2 ht1 ht3 ht4

end ProjectiveTwistorEinsteinGerms.Cards
