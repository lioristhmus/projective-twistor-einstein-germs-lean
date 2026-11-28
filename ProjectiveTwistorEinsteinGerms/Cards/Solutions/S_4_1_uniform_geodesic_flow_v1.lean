module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_analytic_flow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter Set
open scoped Topology BigOperators

/-- The geodesic acceleration `-Γ(q, x)(p, p)` of an abstract Christoffel family. -/
def S_4_1_uniform_geodesic_flow_v1.acc {Q : Type} (Γ : Q × Point → Index → Index → Index → ℂ)
    (q : Q) (x p : Point) : Point :=
  fun m => -(∑ a : Index, ∑ b : Index, Γ (q, x) a b m * p a * p b)

/-- The first-order geodesic vector field on positions and velocities. -/
def S_4_1_uniform_geodesic_flow_v1.field {Q : Type}
    (Γ : Q × Point → Index → Index → Index → ℂ) (y : Q × (Point × Point)) : Point × Point :=
  (y.2.2, S_4_1_uniform_geodesic_flow_v1.acc Γ y.1 y.2.1 y.2.2)

theorem S_4_1_uniform_geodesic_flow_v1.ofReal_smul (t : ℝ) (v : Point) :
    (t : ℂ) • v = t • v := by
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]

theorem S_4_1_uniform_geodesic_flow_v1.acc_smul {Q : Type}
    (Γ : Q × Point → Index → Index → Index → ℂ) (q : Q) (x p : Point) (c : ℝ) :
    S_4_1_uniform_geodesic_flow_v1.acc Γ q x (c • p) =
      c • c • S_4_1_uniform_geodesic_flow_v1.acc Γ q x p := by
  funext m
  simp only [S_4_1_uniform_geodesic_flow_v1.acc, Pi.smul_apply, Complex.real_smul, mul_neg,
    neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem S_4_1_uniform_geodesic_flow_v1.card_index : Fintype.card Index = 4 := by
  simp

theorem S_4_1_uniform_geodesic_flow_v1.field_analytic {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (R R' : ℝ) (hR' : R' ≤ R) (U : Set Q)
    (Γ : Q × Point → Index → Index → Index → ℂ)
    (hΓ : ∀ a b m, AnalyticOnNhd ℂ (fun p => Γ p a b m) (U ×ˢ Metric.ball (0 : Point) R)) :
    AnalyticOnNhd ℂ (S_4_1_uniform_geodesic_flow_v1.field Γ)
      (U ×ˢ Metric.ball (0 : Point × Point) R') := by
  intro y hy
  have hx : (y.1, y.2.1) ∈ U ×ˢ Metric.ball (0 : Point) R := by
    refine ⟨hy.1, ?_⟩
    have h1 := mem_ball_zero_iff.mp hy.2
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (norm_fst_le y.2) (lt_of_lt_of_le h1 hR')
  have hv : AnalyticAt ℂ (fun z : Q × (Point × Point) => z.2.2) y :=
    analyticAt_snd.comp analyticAt_snd
  have hvc (a : Index) : AnalyticAt ℂ (fun z : Q × (Point × Point) => z.2.2 a) y :=
    ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt y.2.2).comp
      (f := fun z : Q × (Point × Point) => z.2.2) hv
  have hlift : AnalyticAt ℂ (fun z : Q × (Point × Point) => (z.1, z.2.1)) y :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  show AnalyticAt ℂ (fun z : Q × (Point × Point) =>
    (z.2.2, S_4_1_uniform_geodesic_flow_v1.acc Γ z.1 z.2.1 z.2.2)) y
  refine hv.prod ?_
  apply AnalyticAt.pi
  intro m
  show AnalyticAt ℂ (fun z : Q × (Point × Point) =>
    -(∑ a : Index, ∑ b : Index, Γ (z.1, z.2.1) a b m * z.2.2 a * z.2.2 b)) y
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (((hΓ a b m (y.1, y.2.1) hx).comp_of_eq hlift rfl).fun_mul (hvc a)).fun_mul (hvc b)

theorem S_4_1_uniform_geodesic_flow_v1.field_bound {Q : Type} (R R' C : ℝ) (hR' : R' ≤ R)
    (hR'1 : R' ≤ 1) (U : Set Q) (Γ : Q × Point → Index → Index → Index → ℂ)
    (hΓ : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) R, ∀ a b m, ‖Γ p a b m‖ ≤ C) :
    ∀ y ∈ U ×ˢ Metric.ball (0 : Point × Point) R',
      ‖S_4_1_uniform_geodesic_flow_v1.field Γ y‖ ≤ 1 + 16 * |C| := by
  intro y hy
  have hy2 : ‖y.2‖ < R' := mem_ball_zero_iff.mp hy.2
  have hp : ‖y.2.2‖ ≤ 1 := ((norm_snd_le y.2).trans hy2.le).trans hR'1
  have hx : (y.1, y.2.1) ∈ U ×ˢ Metric.ball (0 : Point) R :=
    ⟨hy.1, mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_fst_le y.2) (lt_of_lt_of_le hy2 hR'))⟩
  have hpa : ∀ a, ‖y.2.2 a‖ ≤ 1 := fun a => (norm_le_pi_norm y.2.2 a).trans hp
  have hC : ∀ a b m, ‖Γ (y.1, y.2.1) a b m‖ ≤ |C| := fun a b m =>
    (hΓ _ hx a b m).trans (le_abs_self C)
  have hcard := S_4_1_uniform_geodesic_flow_v1.card_index
  have hacc : ‖S_4_1_uniform_geodesic_flow_v1.acc Γ y.1 y.2.1 y.2.2‖ ≤ 16 * |C| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
    simp only [S_4_1_uniform_geodesic_flow_v1.acc, norm_neg]
    calc ‖∑ a : Index, ∑ b : Index, Γ (y.1, y.2.1) a b m * y.2.2 a * y.2.2 b‖
        ≤ ∑ a : Index, ‖∑ b : Index, Γ (y.1, y.2.1) a b m * y.2.2 a * y.2.2 b‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a : Index, ∑ _b : Index, |C| := Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
            rw [norm_mul, norm_mul]
            calc ‖Γ (y.1, y.2.1) a b m‖ * ‖y.2.2 a‖ * ‖y.2.2 b‖ ≤ |C| * 1 * 1 :=
                  mul_le_mul (mul_le_mul (hC a b m) (hpa a) (norm_nonneg _) (abs_nonneg C))
                    (hpa b) (norm_nonneg _) (by positivity)
              _ = |C| := by ring)
      _ = 16 * |C| := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
            nsmul_eq_mul]
          push_cast
          ring
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · change ‖y.2.2‖ ≤ 1 + 16 * |C|
    have : 0 ≤ 16 * |C| := by positivity
    linarith
  · change ‖S_4_1_uniform_geodesic_flow_v1.acc Γ y.1 y.2.1 y.2.2‖ ≤ 1 + 16 * |C|
    linarith

/-- Velocity rescaling of the flow, from the uniqueness clause. -/
theorem S_4_1_uniform_geodesic_flow_v1.scaling {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (T R' : ℝ) (U : Set Q) (Γ : Q × Point → Index → Index → Index → ℂ)
    (Φ : (Q × (Point × Point)) × ℝ → Point × Point)
    (hΦ : ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : Point × Point) (R' / 2),
      Φ ((q, y), 0) = y ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s => Φ ((q, y), s))
          (S_4_1_uniform_geodesic_flow_v1.field Γ (q, Φ ((q, y), t))) (Icc (0 : ℝ) T) t ∧
        ‖Φ ((q, y), t)‖ ≤ 3 * R' / 4) ∧
      ∀ (T' : ℝ) (γ : ℝ → Point × Point), T' ≤ T → γ 0 = y →
        (∀ t ∈ Icc (0 : ℝ) T',
          HasDerivWithinAt γ (S_4_1_uniform_geodesic_flow_v1.field Γ (q, γ t))
            (Icc (0 : ℝ) T') t ∧ ‖γ t‖ ≤ 3 * R' / 4) →
        ∀ t ∈ Icc (0 : ℝ) T', γ t = Φ ((q, y), t))
    (q : Q) (hq : q ∈ U) (w : Point)
    (hw : ((0 : Point), w) ∈ Metric.ball (0 : Point × Point) (R' / 2))
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, Φ ((q, ((0 : Point), c • w)), t) =
      ((Φ ((q, ((0 : Point), w)), c * t)).1, c • (Φ ((q, ((0 : Point), w)), c * t)).2) := by
  have hnorm : ‖((0 : Point), c • w)‖ ≤ ‖((0 : Point), w)‖ := by
    refine norm_prod_le_iff.mpr ⟨norm_fst_le ((0 : Point), w), ?_⟩
    change ‖c • w‖ ≤ ‖((0 : Point), w)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (norm_snd_le ((0 : Point), w))
  have hw' : ((0 : Point), c • w) ∈ Metric.ball (0 : Point × Point) (R' / 2) :=
    mem_ball_zero_iff.mpr (lt_of_le_of_lt hnorm (mem_ball_zero_iff.mp hw))
  have hmaps : MapsTo (fun s : ℝ => c * s) (Icc (0 : ℝ) T) (Icc (0 : ℝ) T) := fun s hs =>
    ⟨mul_nonneg hc0 hs.1, (mul_le_of_le_one_left hs.1 hc1).trans hs.2⟩
  let L : (Point × Point) →L[ℝ] (Point × Point) :=
    ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ Point)
      (c • ContinuousLinearMap.id ℝ Point)
  let γ : ℝ → Point × Point := fun s => L (Φ ((q, ((0 : Point), w)), c * s))
  have hγ0 : γ 0 = ((0 : Point), c • w) := by
    have h0 := (hΦ q hq _ hw).1
    change ((Φ ((q, ((0 : Point), w)), c * 0)).1, c • (Φ ((q, ((0 : Point), w)), c * 0)).2) =
      ((0 : Point), c • w)
    simp only [mul_zero, h0]
  have hγ : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt γ (S_4_1_uniform_geodesic_flow_v1.field Γ (q, γ t)) (Icc (0 : ℝ) T) t ∧
        ‖γ t‖ ≤ 3 * R' / 4 := by
    intro s hs
    have hΨ := (hΦ q hq _ hw).2.1 (c * s) (hmaps hs)
    have hh : HasDerivWithinAt (fun s : ℝ => c * s) c (Icc (0 : ℝ) T) s := by
      simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) T)).const_mul c
    have hcomp := hΨ.1.scomp s hh hmaps
    refine ⟨(L.hasFDerivAt.comp_hasDerivWithinAt s hcomp).congr_deriv ?_, ?_⟩
    · change (c • (Φ ((q, ((0 : Point), w)), c * s)).2,
          c • (c • S_4_1_uniform_geodesic_flow_v1.acc Γ q (Φ ((q, ((0 : Point), w)), c * s)).1
            (Φ ((q, ((0 : Point), w)), c * s)).2)) =
        (c • (Φ ((q, ((0 : Point), w)), c * s)).2,
          S_4_1_uniform_geodesic_flow_v1.acc Γ q (Φ ((q, ((0 : Point), w)), c * s)).1
            (c • (Φ ((q, ((0 : Point), w)), c * s)).2))
      rw [S_4_1_uniform_geodesic_flow_v1.acc_smul]
    · have hb := hΨ.2
      have hle : ‖γ s‖ ≤ ‖Φ ((q, ((0 : Point), w)), c * s)‖ := by
        refine norm_prod_le_iff.mpr ⟨norm_fst_le (Φ ((q, ((0 : Point), w)), c * s)), ?_⟩
        change ‖c • (Φ ((q, ((0 : Point), w)), c * s)).2‖ ≤ ‖Φ ((q, ((0 : Point), w)), c * s)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (norm_snd_le _)
      exact hle.trans hb
  intro t ht
  exact ((hΦ q hq _ hw').2.2 T γ le_rfl hγ0 hγ t ht).symm

theorem S_4_1_uniform_geodesic_flow_v1.launch_mem (T R' r : ℝ) (hT : 0 < T) (hr : r ≤ T * R' / 16)
    (v : Point) (hv : ‖v‖ < r) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 8 / T) :
    ((0 : Point), k • v) ∈ Metric.ball (0 : Point × Point) (R' / 2) := by
  rw [mem_ball_zero_iff]
  have h1 : ‖((0 : Point), k • v)‖ ≤ k * ‖v‖ := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · change ‖(0 : Point)‖ ≤ k * ‖v‖
      rw [norm_zero]
      exact mul_nonneg hk0 (norm_nonneg v)
    · change ‖k • v‖ ≤ k * ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
  have h2 : k * ‖v‖ ≤ 8 / T * ‖v‖ := mul_le_mul_of_nonneg_right hk1 (norm_nonneg v)
  have h3 : 8 / T * ‖v‖ < 8 / T * (T * R' / 16) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le hv hr) (by positivity)
  have h4 : 8 / T * (T * R' / 16) = R' / 2 := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  linarith

theorem S_4_1_uniform_geodesic_flow_v1 (h₁ : T_4_1_uniform_analytic_flow) :
    T_4_1_uniform_geodesic_flow := by
  have hE1 := h₁
  unfold T_4_1_uniform_analytic_flow at hE1
  unfold T_4_1_uniform_geodesic_flow
  intro R C hR
  have hR'pos : 0 < min R 1 := lt_min hR one_pos
  obtain ⟨T, hT, hflow⟩ := hE1 (min R 1) (1 + 16 * |C|) hR'pos
  have hr0 : 0 < min (T * min R 1 / 16) R := lt_min (by positivity) hR
  refine ⟨min (T * min R 1 / 16) R, hr0, min_le_right _ _, ?_⟩
  intro Q _ _ _ U Γ hU hΓa hΓb
  obtain ⟨Φ, hΦa, hΦ⟩ := hflow Q (Point × Point) U (S_4_1_uniform_geodesic_flow_v1.field Γ) hU
    (S_4_1_uniform_geodesic_flow_v1.field_analytic R (min R 1) (min_le_left _ _) U Γ hΓa)
    (S_4_1_uniform_geodesic_flow_v1.field_bound R (min R 1) C (min_le_left _ _)
      (min_le_right _ _) U Γ hΓb)
  have hrle : min (T * min R 1 / 16) R ≤ T * min R 1 / 16 := min_le_left _ _
  have hT4 : T / 4 ∈ Icc (0 : ℝ) T := ⟨by positivity, by linarith⟩
  have h48 : 4 / T ≤ 8 / T := div_le_div_of_nonneg_right (by norm_num) hT.le
  have hmemv : ∀ v ∈ Metric.ball (0 : Point) (min (T * min R 1 / 16) R), ∀ k : ℝ, 0 ≤ k →
      k ≤ 8 / T → ((0 : Point), k • v) ∈ Metric.ball (0 : Point × Point) (min R 1 / 2) :=
    fun v hv k hk0 hk1 => S_4_1_uniform_geodesic_flow_v1.launch_mem T (min R 1) _ hT hrle v
      (mem_ball_zero_iff.mp hv) k hk0 hk1
  obtain ⟨χ, hχdef⟩ : ∃ χ : Q × Point → Point,
      χ = fun p => (Φ ((p.1, ((0 : Point), ((4 / T : ℝ) : ℂ) • p.2)), T / 4)).1 := ⟨_, rfl⟩
  -- joint analyticity
  have hχa : AnalyticOnNhd ℂ χ (U ×ˢ Metric.ball (0 : Point) (min (T * min R 1 / 16) R)) := by
    intro p hp
    let L₀ : (Q × Point) →L[ℂ] (Q × (Point × Point)) :=
      (ContinuousLinearMap.fst ℂ Q Point).prod ((0 : (Q × Point) →L[ℂ] Point).prod
        (((4 / T : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ Q Point))
    have hmem : L₀ p ∈ U ×ˢ Metric.ball (0 : Point × Point) (min R 1 / 2) := by
      refine ⟨hp.1, ?_⟩
      have h := hmemv p.2 hp.2 (4 / T) (by positivity) h48
      rw [← S_4_1_uniform_geodesic_flow_v1.ofReal_smul] at h
      exact h
    rw [hχdef]
    exact analyticAt_fst.comp ((hΦa (T / 4) hT4 (L₀ p) hmem).comp_of_eq (L₀.analyticAt p) rfl)
  -- the radial curves
  have hχt : ∀ q ∈ U, ∀ v ∈ Metric.ball (0 : Point) (min (T * min R 1 / 16) R),
      ∀ t ∈ Icc (0 : ℝ) 2, χ (q, ((t : ℝ) : ℂ) • v) =
        (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).1 := by
    intro q hq v hv t ht
    have key : ((4 / T : ℝ) : ℂ) • (((t : ℝ) : ℂ) • v) = (t / 2) • ((8 / T) • v) := by
      rw [S_4_1_uniform_geodesic_flow_v1.ofReal_smul, S_4_1_uniform_geodesic_flow_v1.ofReal_smul,
        smul_smul, smul_smul]
      congr 1
      ring
    rw [hχdef]
    show (Φ ((q, ((0 : Point), ((4 / T : ℝ) : ℂ) • (((t : ℝ) : ℂ) • v))), T / 4)).1 = _
    rw [key, S_4_1_uniform_geodesic_flow_v1.scaling T (min R 1) U Γ Φ hΦ q hq ((8 / T) • v)
      (hmemv v hv (8 / T) (by positivity) le_rfl) (t / 2) (by linarith [ht.1])
      (by linarith [ht.2]) (T / 4) hT4]
  refine ⟨χ, hχa, fun q hq => ?_⟩
  have hχq : ∀ z ∈ Metric.ball (0 : Point) (min (T * min R 1 / 16) R),
      AnalyticAt ℂ (fun y => χ (q, y)) z := fun z hz =>
    (hχa (q, z) ⟨hq, hz⟩).comp_of_eq ((analyticAt_const (v := q)).prod analyticAt_id) rfl
  have h0mem : ((0 : Point), (0 : Point)) ∈ Metric.ball (0 : Point × Point) (min R 1 / 2) :=
    Metric.mem_ball_self (by positivity)
  -- χ_q(0) = 0
  have hzero : χ (q, 0) = 0 := by
    have h := S_4_1_uniform_geodesic_flow_v1.scaling T (min R 1) U Γ Φ hΦ q hq 0 h0mem 0 le_rfl
      zero_le_one (T / 4) hT4
    simp only [zero_smul, zero_mul] at h
    rw [hχdef]
    show (Φ ((q, ((0 : Point), ((4 / T : ℝ) : ℂ) • (0 : Point))), T / 4)).1 = 0
    rw [smul_zero, h, (hΦ q hq _ h0mem).1]
  -- Dχ_q(0) = id on small vectors
  have hsmall : ∀ u ∈ Metric.ball (0 : Point) (min (T * min R 1 / 16) R),
      fderiv ℂ (fun y => χ (q, y)) 0 u = u := by
    intro u hu
    have hw := hmemv u hu (8 / T) (by positivity) le_rfl
    have hs0 : (0 : ℝ) / 2 * (T / 4) ∈ Icc (0 : ℝ) T := by
      rw [zero_div, zero_mul]
      exact ⟨le_rfl, hT.le⟩
    have hΨ0 := ((hΦ q hq _ hw).2.1 _ hs0).1
    have hh : HasDerivWithinAt (fun t : ℝ => t / 2 * (T / 4)) (1 / 2 * (T / 4))
        (Icc (0 : ℝ) 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (T / 4)).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => t / 2 * (T / 4)) (Icc (0 : ℝ) 2) (Icc (0 : ℝ) T) :=
      fun t ht => ⟨by have := ht.1; positivity, by nlinarith [ht.1, ht.2]⟩
    have hcomp := hΨ0.scomp 0 hh hmaps
    have hX := (ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) hcomp
    have hk : 1 / 2 * (T / 4) * (8 / T) = 1 := by
      rw [show 1 / 2 * (T / 4) * (8 / T) = T * T⁻¹ by ring, mul_inv_cancel₀ hT.ne']
    have h2 : HasDerivWithinAt (fun t : ℝ => (Φ ((q, ((0 : Point), (8 / T) • u)),
        t / 2 * (T / 4))).1) u (Icc (0 : ℝ) 2) 0 := by
      refine hX.congr_deriv ?_
      change (1 / 2 * (T / 4)) • (Φ ((q, ((0 : Point), (8 / T) • u)), 0 / 2 * (T / 4))).2 = u
      rw [zero_div, zero_mul, (hΦ q hq _ hw).1]
      change (1 / 2 * (T / 4)) • ((8 / T) • u) = u
      rw [smul_smul, hk, one_smul]
    have h2' : HasDerivWithinAt (fun t : ℝ => χ (q, ((t : ℝ) : ℂ) • u)) u (Icc (0 : ℝ) 2) 0 :=
      h2.congr (fun t ht => hχt q hq u hu t ht) (hχt q hq u hu 0 ⟨le_rfl, zero_le_two⟩)
    have hD0 := (hχq 0 (Metric.mem_ball_self hr0)).differentiableAt.hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ) • u) u 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const u
      simp only [one_smul] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      exact S_4_1_uniform_geodesic_flow_v1.ofReal_smul t u
    have h1 : HasDerivWithinAt (fun t : ℝ => χ (q, ((t : ℝ) : ℂ) • u))
        (fderiv ℂ (fun y => χ (q, y)) 0 u) (Icc (0 : ℝ) 2) 0 :=
      ((hD0.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hpath (by simp)).hasDerivWithinAt
    exact (uniqueDiffOn_Icc two_pos 0 ⟨le_rfl, zero_le_two⟩).eq_deriv _ h1 h2'
  refine ⟨hzero, ?_, fun v hv => ?_⟩
  · have hD0 := (hχq 0 (Metric.mem_ball_self hr0)).differentiableAt.hasFDerivAt
    convert hD0 using 1
    refine (ContinuousLinearMap.ext fun v => ?_).symm
    set ε : ℝ := min (T * min R 1 / 16) R / (2 * (‖v‖ + 1)) with hεdef
    have hε : 0 < ε := div_pos hr0 (by positivity)
    have hεv : ((ε : ℝ) : ℂ) • v ∈ Metric.ball (0 : Point) (min (T * min R 1 / 16) R) := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le, hεdef,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have h := hsmall _ hεv
    rw [map_smul] at h
    have hne : ((ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have h' := congrArg (fun x : Point => (((ε : ℝ) : ℂ))⁻¹ • x) h
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h'
    exact h'
  · have hw := hmemv v hv (8 / T) (by positivity) le_rfl
    have hw4 := hmemv v hv (4 / T) (by positivity) h48
    refine ⟨?_, fun t => (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).1,
      fun t => (1 / 2 * (T / 4)) • (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).2,
      ?_, ?_⟩
    · have hb := ((hΦ q hq _ hw4).2.1 (T / 4) hT4).2
      rw [hχdef, mem_ball_zero_iff]
      change ‖(Φ ((q, ((0 : Point), ((4 / T : ℝ) : ℂ) • v)), T / 4)).1‖ < R
      rw [S_4_1_uniform_geodesic_flow_v1.ofReal_smul]
      have h1 := norm_fst_le (Φ ((q, ((0 : Point), (4 / T) • v)), T / 4))
      have h2 : min R 1 ≤ R := min_le_left _ _
      linarith
    · filter_upwards [Ioo_mem_nhds zero_lt_one one_lt_two] with t ht
      exact hχt q hq v hv t ⟨ht.1.le, ht.2.le⟩
    · filter_upwards [Ioo_mem_nhds zero_lt_one one_lt_two] with t ht
      have hs1 : 0 < t / 2 * (T / 4) := by have := ht.1; positivity
      have hs2 : t / 2 * (T / 4) < T := by nlinarith [ht.1, ht.2]
      have hΨ := ((hΦ q hq _ hw).2.1 _ ⟨hs1.le, hs2.le⟩).1.hasDerivAt (Icc_mem_nhds hs1 hs2)
      have hh : HasDerivAt (fun t : ℝ => t / 2 * (T / 4)) (1 / 2 * (T / 4)) t :=
        ((hasDerivAt_id t).div_const 2).mul_const (T / 4)
      have hcomp := hΨ.scomp t hh
      refine ⟨(ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt t hcomp, ?_⟩
      refine (((ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt t
        hcomp).const_smul (1 / 2 * (T / 4))).congr_deriv ?_
      change (1 / 2 * (T / 4)) • ((1 / 2 * (T / 4)) • S_4_1_uniform_geodesic_flow_v1.acc Γ q
          (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).1
          (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).2) =
        S_4_1_uniform_geodesic_flow_v1.acc Γ q
          (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).1
          ((1 / 2 * (T / 4)) • (Φ ((q, ((0 : Point), (8 / T) • v)), t / 2 * (T / 4))).2)
      rw [S_4_1_uniform_geodesic_flow_v1.acc_smul]

end ProjectiveTwistorEinsteinGerms.Cards
