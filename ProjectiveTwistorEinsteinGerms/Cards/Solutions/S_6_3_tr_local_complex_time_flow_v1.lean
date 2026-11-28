module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_local_complex_time_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_analytic_flow
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Complex-time flow of a bounded analytic autonomous vector field, analytic in parameters,
initial values and time. -/
private theorem tr_complex_time_flow (C_4_1_uniform_analytic_flow : T_4_1_uniform_analytic_flow) {Q S : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [CompleteSpace Q] [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    {U : Set Q} {F : Q × S → S} {R M : ℝ} (hU : IsOpen U) (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : S) R))
    (hM : ∀ p ∈ U ×ˢ Metric.ball (0 : S) R, ‖F p‖ ≤ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ X : Q × S × ℂ → S,
      AnalyticOnNhd ℂ X (U ×ˢ (Metric.ball (0 : S) (R / 2) ×ˢ Metric.ball (0 : ℂ) ρ)) ∧
      ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : S) (R / 2), X (q, y, 0) = y ∧
        ∀ u ∈ Metric.ball (0 : ℂ) ρ,
          HasDerivAt (fun u' => X (q, y, u')) (F (q, X (q, y, u))) u ∧
            ‖X (q, y, u)‖ ≤ 3 * R / 4 := by
  obtain ⟨T, hT, hflow⟩ := C_4_1_uniform_analytic_flow R M hR
  have hGan : AnalyticOnNhd ℂ (fun p : (Q × ℂ) × S => p.1.2 • F (p.1.1, p.2))
      ((U ×ˢ Metric.ball (0 : ℂ) 1) ×ˢ Metric.ball (0 : S) R) := by
    intro p hp
    have hp' : (p.1.1, p.2) ∈ U ×ˢ Metric.ball (0 : S) R := ⟨hp.1.1, hp.2⟩
    have h1 : AnalyticAt ℂ (fun p : (Q × ℂ) × S => (p.1.1, p.2)) p :=
      (AnalyticAt.comp (g := fun a : Q × ℂ => a.1) (f := fun b : (Q × ℂ) × S => b.1)
        analyticAt_fst analyticAt_fst).prod analyticAt_snd
    have h2 : AnalyticAt ℂ (fun p : (Q × ℂ) × S => F (p.1.1, p.2)) p :=
      AnalyticAt.comp (g := F) (f := fun p : (Q × ℂ) × S => (p.1.1, p.2)) (hF _ hp') h1
    have h3 : AnalyticAt ℂ (fun p : (Q × ℂ) × S => p.1.2) p :=
      AnalyticAt.comp (g := fun a : Q × ℂ => a.2) (f := fun b : (Q × ℂ) × S => b.1)
        analyticAt_snd analyticAt_fst
    exact h3.smul h2
  have hGM : ∀ p ∈ (U ×ˢ Metric.ball (0 : ℂ) 1) ×ˢ Metric.ball (0 : S) R,
      ‖p.1.2 • F (p.1.1, p.2)‖ ≤ M := by
    intro p hp
    have hc : ‖p.1.2‖ < 1 := by simpa using hp.1.2
    have hFp := hM (p.1.1, p.2) ⟨hp.1.1, hp.2⟩
    calc ‖p.1.2 • F (p.1.1, p.2)‖ = ‖p.1.2‖ * ‖F (p.1.1, p.2)‖ := norm_smul _ _
      _ ≤ ‖F (p.1.1, p.2)‖ := mul_le_of_le_one_left (norm_nonneg _) hc.le
      _ ≤ M := hFp
  obtain ⟨Φ, hΦan, hΦ⟩ := hflow (Q × ℂ) S (U ×ˢ Metric.ball (0 : ℂ) 1)
    (fun p => p.1.2 • F (p.1.1, p.2)) (hU.prod Metric.isOpen_ball) hGan hGM
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  obtain ⟨X, hX⟩ : ∃ X : Q × S × ℂ → S,
      X = fun p => Φ (((p.1, p.2.2 * (T : ℂ)⁻¹), p.2.1), T) := ⟨_, rfl⟩
  have hXdef : ∀ (q : Q) (y : S) (u : ℂ), X (q, y, u) = Φ (((q, u * (T : ℂ)⁻¹), y), T) := by
    intro q y u
    rw [hX]
  have hcT : ∀ u : ℂ, ‖u‖ < T → ‖u * (T : ℂ)⁻¹‖ < 1 := by
    intro u hu
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, ← div_eq_mul_inv]
    exact (div_lt_one hT).mpr hu
  have hXan : AnalyticOnNhd ℂ X
      (U ×ˢ (Metric.ball (0 : S) (R / 2) ×ˢ Metric.ball (0 : ℂ) T)) := by
    intro p hp
    have hu : ‖p.2.2‖ < T := by simpa using hp.2.2
    have hmem : ((p.1, p.2.2 * (T : ℂ)⁻¹), p.2.1) ∈
        (U ×ˢ Metric.ball (0 : ℂ) 1) ×ˢ Metric.ball (0 : S) (R / 2) := by
      refine ⟨⟨hp.1, ?_⟩, hp.2.1⟩
      simpa using hcT _ hu
    have a1 : AnalyticAt ℂ (fun p : Q × S × ℂ => p.2.2) p :=
      AnalyticAt.comp (g := fun a : S × ℂ => a.2) (f := fun b : Q × S × ℂ => b.2)
        analyticAt_snd analyticAt_snd
    have a2 : AnalyticAt ℂ (fun p : Q × S × ℂ => p.2.1) p :=
      AnalyticAt.comp (g := fun a : S × ℂ => a.1) (f := fun b : Q × S × ℂ => b.2)
        analyticAt_fst analyticAt_snd
    have hι : AnalyticAt ℂ (fun p : Q × S × ℂ => ((p.1, p.2.2 * (T : ℂ)⁻¹), p.2.1)) p :=
      (analyticAt_fst.prod (a1.mul analyticAt_const)).prod a2
    rw [hX]
    exact AnalyticAt.comp (g := fun a : (Q × ℂ) × S => Φ (a, T))
      (f := fun p : Q × S × ℂ => ((p.1, p.2.2 * (T : ℂ)⁻¹), p.2.1))
      (hΦan T ⟨hT.le, le_rfl⟩ _ hmem) hι
  refine ⟨T, hT, X, hXan, ?_⟩
  intro q hq y hy
  have hpar : ∀ c : ℂ, ‖c‖ < 1 → (q, c) ∈ U ×ˢ Metric.ball (0 : ℂ) 1 :=
    fun c hc => ⟨hq, by simpa using hc⟩
  -- reparametrisation of the real-time flow
  have hrep : ∀ c : ℂ, ‖c‖ < 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Φ (((q, c), y), s * T) = Φ (((q, (s : ℂ) * c), y), T) := by
    intro c hc s hs
    have hsc : ‖(s : ℂ) * c‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg c) hs.2) hc
    have hmap : Set.MapsTo (fun t : ℝ => s * t) (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) T) :=
      fun t ht => ⟨mul_nonneg hs.1 ht.1, le_trans (mul_le_of_le_one_left ht.1 hs.2) ht.2⟩
    obtain ⟨-, -, huniq⟩ := hΦ (q, (s : ℂ) * c) (hpar _ hsc) y hy
    obtain ⟨hc0, hcsol, -⟩ := hΦ (q, c) (hpar c hc) y hy
    have hsol : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun t : ℝ => Φ (((q, c), y), s * t))
          (((s : ℂ) * c) • F (q, Φ (((q, c), y), s * t))) (Set.Icc (0 : ℝ) T) t ∧
          ‖Φ (((q, c), y), s * t)‖ ≤ 3 * R / 4 := by
      intro t ht
      obtain ⟨hd, hn⟩ := hcsol (s * t) (hmap ht)
      refine ⟨?_, hn⟩
      have hst : HasDerivWithinAt (fun t : ℝ => s * t) s (Set.Icc (0 : ℝ) T) t :=
        ((hasDerivAt_id' t).const_mul s).hasDerivWithinAt.congr_deriv (mul_one s)
      have hcomp := hd.scomp_of_eq t hst hmap rfl
      refine hcomp.congr_deriv ?_
      show s • (c • F (q, Φ (((q, c), y), s * t))) =
        ((s : ℂ) * c) • F (q, Φ (((q, c), y), s * t))
      rw [← Complex.coe_smul, smul_smul]
    have h0 : (fun t : ℝ => Φ (((q, c), y), s * t)) 0 = y := by
      simpa using hc0
    exact huniq T (fun t : ℝ => Φ (((q, c), y), s * t)) le_rfl h0 hsol T ⟨hT.le, le_rfl⟩
  have hXu : ∀ u ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ (fun u' => X (q, y, u')) u := by
    intro u hu
    have hin : (q, y, u) ∈ U ×ˢ (Metric.ball (0 : S) (R / 2) ×ˢ Metric.ball (0 : ℂ) T) :=
      ⟨hq, hy, hu⟩
    exact AnalyticAt.comp (g := X) (f := fun u' : ℂ => (q, y, u')) (hXan _ hin)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  -- the real derivative along a ray `s ↦ s w`
  have hcore : ∀ w : ℂ, ‖w‖ < T → ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
      w • deriv (fun u' => X (q, y, u')) ((s₀ : ℂ) * w) =
        w • F (q, X (q, y, (s₀ : ℂ) * w)) := by
    intro w hw s₀ hs₀
    have hc := hcT w hw
    have hagree : Set.EqOn (fun s : ℝ => X (q, y, (s : ℂ) * w))
        (fun s : ℝ => Φ (((q, w * (T : ℂ)⁻¹), y), s * T)) (Set.Icc (0 : ℝ) 1) := by
      intro s hs
      show X (q, y, (s : ℂ) * w) = Φ (((q, w * (T : ℂ)⁻¹), y), s * T)
      rw [hXdef, hrep _ hc s hs, mul_assoc]
    have hval : X (q, y, (s₀ : ℂ) * w) = Φ (((q, w * (T : ℂ)⁻¹), y), s₀ * T) := hagree hs₀
    have hs₀T : s₀ * T ∈ Set.Icc (0 : ℝ) T :=
      ⟨mul_nonneg hs₀.1 hT.le, mul_le_of_le_one_left hT.le hs₀.2⟩
    have hmapT : Set.MapsTo (fun s : ℝ => s * T) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) T) :=
      fun s hs => ⟨mul_nonneg hs.1 hT.le, mul_le_of_le_one_left hT.le hs.2⟩
    obtain ⟨-, hcsol, -⟩ := hΦ (q, w * (T : ℂ)⁻¹) (hpar _ hc) y hy
    have hR1 := ((hcsol (s₀ * T) hs₀T).1).scomp_of_eq s₀
      ((hasDerivAt_mul_const T).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)) hmapT rfl
    have hR2 := hR1.congr hagree hval
    have hsw : ‖(s₀ : ℂ) * w‖ < T := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) hs₀.2) hw
    have hD := (hXu ((s₀ : ℂ) * w) (mem_ball_zero_iff.mpr hsw)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun r : ℂ => r * w) w (s₀ : ℂ) := by
      simpa using (hasDerivAt_id (s₀ : ℂ)).mul_const w
    have h2 := hD.scomp_of_eq (s₀ : ℂ) h1 rfl
    have h3 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s₀ := by
      simpa using (hasDerivAt_id' s₀).ofReal_comp
    have h4 := h2.scomp_of_eq s₀ h3 rfl
    rw [one_smul] at h4
    have hL : HasDerivWithinAt (fun s : ℝ => X (q, y, (s : ℂ) * w))
        (w • deriv (fun u' => X (q, y, u')) ((s₀ : ℂ) * w)) (Set.Icc (0 : ℝ) 1) s₀ :=
      h4.hasDerivWithinAt
    have huniq : w • deriv (fun u' => X (q, y, u')) ((s₀ : ℂ) * w) =
        T • ((w * (T : ℂ)⁻¹) • F (q, Φ (((q, w * (T : ℂ)⁻¹), y), s₀ * T))) :=
      (uniqueDiffOn_Icc zero_lt_one s₀ hs₀).eq_deriv _ hL hR2
    rw [huniq, hval, ← Complex.coe_smul, smul_smul, mul_left_comm, mul_inv_cancel₀ hTc,
      mul_one]
  refine ⟨?_, fun u hu => ⟨?_, ?_⟩⟩
  · have h := hrep 0 (by simp) 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨h0, -, -⟩ := hΦ (q, 0) (hpar 0 (by simp)) y hy
    simp only [zero_mul, Complex.ofReal_zero, mul_zero] at h
    rw [hXdef, zero_mul, ← h, h0]
  · have hD := (hXu u hu).differentiableAt.hasDerivAt
    have hu' : ‖u‖ < T := by simpa using hu
    by_cases hu0 : u = 0
    · subst hu0
      have hw : ‖((T / 2 : ℝ) : ℂ)‖ < T := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have hc := hcore _ hw 0 ⟨le_rfl, zero_le_one⟩
      simp only [Complex.ofReal_zero, zero_mul] at hc
      have hne : ((T / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [smul_right_injective S hne hc] at hD
      exact hD
    · have hc := hcore u hu' 1 ⟨zero_le_one, le_rfl⟩
      simp only [Complex.ofReal_one, one_mul] at hc
      rw [smul_right_injective S hu0 hc] at hD
      exact hD
  · have hu' : ‖u‖ < T := by simpa using hu
    rw [hXdef]
    exact ((hΦ (q, u * (T : ℂ)⁻¹) (hpar _ (hcT u hu')) y hy).2.1 T ⟨hT.le, le_rfl⟩).2

/-- Local form of `tr_complex_time_flow`: a field analytic at `(q₀, y₀)` has, on a polydisc
around `(q₀, y₀)` where it is analytic, a complex-time flow analytic in parameters, initial
values and time, staying within `3R/4` of `y₀`. -/
private theorem tr_local_complex_time_flow (C_4_1_uniform_analytic_flow : T_4_1_uniform_analytic_flow) {Q S : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [CompleteSpace Q] [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    {F : Q × S → S} {q₀ : Q} {y₀ : S} (hF : AnalyticAt ℂ F (q₀, y₀)) :
    ∃ R : ℝ, 0 < R ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ X : Q × S × ℂ → S,
      AnalyticOnNhd ℂ F (Metric.ball q₀ R ×ˢ Metric.ball y₀ R) ∧
      AnalyticOnNhd ℂ X
        (Metric.ball q₀ R ×ˢ (Metric.ball y₀ (R / 2) ×ˢ Metric.ball (0 : ℂ) ρ)) ∧
      ∀ q ∈ Metric.ball q₀ R, ∀ y ∈ Metric.ball y₀ (R / 2), X (q, y, 0) = y ∧
        ∀ u ∈ Metric.ball (0 : ℂ) ρ,
          HasDerivAt (fun u' => X (q, y, u')) (F (q, X (q, y, u))) u ∧
            dist (X (q, y, u)) y₀ ≤ 3 * R / 4 := by
  have hev := hF.eventually_analyticAt.and
    (hF.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one ‖F (q₀, y₀)‖))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmem : ∀ q ∈ Metric.ball q₀ R, ∀ y ∈ Metric.ball (0 : S) R,
      (q, y + y₀) ∈ Metric.ball (q₀, y₀) R := by
    intro q hq y hy
    rw [← ball_prod_same]
    refine ⟨hq, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    simpa using hy
  have hFan : AnalyticOnNhd ℂ (fun p : Q × S => F (p.1, p.2 + y₀))
      (Metric.ball q₀ R ×ˢ Metric.ball (0 : S) R) := by
    intro p hp
    have hsh : AnalyticAt ℂ (fun p : Q × S => (p.1, p.2 + y₀)) p :=
      analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)
    exact AnalyticAt.comp (g := F) (f := fun p : Q × S => (p.1, p.2 + y₀))
      (hball _ (hmem _ hp.1 _ hp.2)).1 hsh
  obtain ⟨ρ, hρ, X', hX'an, hX'⟩ := tr_complex_time_flow C_4_1_uniform_analytic_flow (M := ‖F (q₀, y₀)‖ + 1)
    Metric.isOpen_ball hR hFan (fun p hp => (hball _ (hmem _ hp.1 _ hp.2)).2.le)
  refine ⟨R, hR, ρ, hρ, fun p => X' (p.1, p.2.1 - y₀, p.2.2) + y₀, ?_, ?_, ?_⟩
  · intro p hp
    exact (hball p (by rw [← ball_prod_same]; exact hp)).1
  · intro p hp
    have hin : (p.1, p.2.1 - y₀, p.2.2) ∈
        Metric.ball q₀ R ×ˢ (Metric.ball (0 : S) (R / 2) ×ˢ Metric.ball (0 : ℂ) ρ) := by
      refine ⟨hp.1, ?_, hp.2.2⟩
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact hp.2.1
    have a1 : AnalyticAt ℂ (fun p : Q × S × ℂ => p.2.1) p :=
      AnalyticAt.comp (g := fun a : S × ℂ => a.1) (f := fun b : Q × S × ℂ => b.2)
        analyticAt_fst analyticAt_snd
    have a2 : AnalyticAt ℂ (fun p : Q × S × ℂ => p.2.2) p :=
      AnalyticAt.comp (g := fun a : S × ℂ => a.2) (f := fun b : Q × S × ℂ => b.2)
        analyticAt_snd analyticAt_snd
    have hι : AnalyticAt ℂ (fun p : Q × S × ℂ => (p.1, p.2.1 - y₀, p.2.2)) p :=
      analyticAt_fst.prod ((a1.sub analyticAt_const).prod a2)
    exact (AnalyticAt.comp (g := X') (f := fun p : Q × S × ℂ => (p.1, p.2.1 - y₀, p.2.2))
      (hX'an _ hin) hι).add analyticAt_const
  · intro q hq y hy
    have hy' : y - y₀ ∈ Metric.ball (0 : S) (R / 2) := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact hy
    obtain ⟨h0, hder⟩ := hX' q hq (y - y₀) hy'
    refine ⟨?_, fun u hu => ?_⟩
    · show X' (q, y - y₀, 0) + y₀ = y
      rw [h0, sub_add_cancel]
    · obtain ⟨hd, hn⟩ := hder u hu
      refine ⟨?_, ?_⟩
      · show HasDerivAt (fun u' => X' (q, y - y₀, u') + y₀) (F (q, X' (q, y - y₀, u) + y₀)) u
        exact hd.add_const y₀
      · show dist (X' (q, y - y₀, u) + y₀) y₀ ≤ 3 * R / 4
        rw [dist_eq_norm, add_sub_cancel_right]
        exact hn

/-- The card `T_6_3_tr_local_complex_time_flow`. -/
theorem S_6_3_tr_local_complex_time_flow_v1
    (h1 : T_4_1_uniform_analytic_flow) :
    T_6_3_tr_local_complex_time_flow := by
  unfold T_6_3_tr_local_complex_time_flow
  intro Q S x_3 x_4 x_5 x_6 x_7 x_8 F q₀ y₀ hF
  exact @tr_local_complex_time_flow h1 Q S x_3 x_4 x_5 x_6 x_7 x_8 F q₀ y₀ hF

end ProjectiveTwistorEinsteinGerms.Cards
