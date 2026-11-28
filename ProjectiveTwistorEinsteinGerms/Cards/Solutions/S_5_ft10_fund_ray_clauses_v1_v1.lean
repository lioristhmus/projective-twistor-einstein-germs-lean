module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft10_fund_ray_clauses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft9_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_ray_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_ft10_fund_ray_clauses_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Filter Matrix
open scoped Topology

private theorem ft10f_prim_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ B : ℝ} {P h : ℂ → E} (hP0 : P 0 = 0)
    (hP : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt P (h t) t) (hB : ∀ t ∈ ball (0 : ℂ) ρ, ‖h t‖ ≤ B)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) : ‖P t‖ ≤ ρ * B := by
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_ball_self hρ))
  have hm := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hP x hx).hasDerivWithinAt) hB (mem_ball_self hρ) ht
  rw [hP0, sub_zero, sub_zero] at hm
  calc ‖P t‖ ≤ B * ‖t‖ := hm
    _ ≤ B * ρ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ht).le hB0
    _ = ρ * B := mul_comm _ _

private theorem ft10f_zero_of_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : ℝ} {P : ℂ → E} (hP0 : P 0 = 0) (hP : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt P 0 t)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) : P t = 0 := by
  have h := ft10f_prim_bound (B := 0) hP0 hP (fun _ _ => norm_zero.le) ht
  rw [mul_zero] at h
  exact norm_le_zero_iff.1 h

private theorem ft10f_hasDerivAt_pi {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {φ' : ι → ℂ}
    {x : ℂ} : HasDerivAt φ φ' x ↔ ∀ i, HasDerivAt (fun x => φ x i) (φ' i) x :=
  hasFDerivAtFilter_pi'

private theorem ft10_fund_unique_proof {κ : ℂ → ℂ} {ρ : ℝ} (hκ : ContinuousAt κ 0)
    {F G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ F)
    (hG : IsOpticalFundamentalOn (ball (0 : ℂ) ρ) κ G) :
    ∀ t ∈ ball (0 : ℂ) ρ, F t = G t := by
  obtain ⟨_, h0F, hF1, hdF⟩ := hF
  obtain ⟨_, _, hG1, hdG⟩ := hG
  have hρ : 0 < ρ := by
    have h := mem_ball.1 h0F
    rwa [dist_self] at h
  have hDc : ∀ i j : Fin 2, ContinuousAt (fun s => F s i j - G s i j) 0 := by
    intro i j
    fin_cases i
    · exact (hdF 0 h0F j).1.continuousAt.sub (hdG 0 h0F j).1.continuousAt
    · exact (hdF 0 h0F j).2.continuousAt.sub (hdG 0 h0F j).2.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ‖κ t‖ < ‖κ 0‖ + 1 ∧
      ∀ i : Fin 2, ∀ j : Fin 2, ‖F t i j - G t i j‖ < 1 := by
    refine (hκ.norm.eventually (gt_mem_nhds (lt_add_one ‖κ 0‖))).and ?_
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact (hDc i j).norm.eventually (gt_mem_nhds (by simp [hF1, hG1]))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set K : ℝ := ‖κ 0‖ + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have := norm_nonneg (κ 0)
    linarith
  have hK0 : 0 < K := by linarith
  set ρ1 : ℝ := min e (min ρ (1 / (2 * K))) with hρ1def
  have hρ1 : 0 < ρ1 := lt_min he (lt_min hρ (by positivity))
  have hρ1e : ρ1 ≤ e := min_le_left _ _
  have hρ1ρ : ρ1 ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1K : ρ1 * K ≤ 1 / 2 := by
    have h : ρ1 ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc ρ1 * K ≤ 1 / (2 * K) * K := mul_le_mul_of_nonneg_right h hK0.le
      _ = 1 / 2 := by field_simp
  have hq0 : 0 ≤ ρ1 * K := mul_nonneg hρ1.le hK0.le
  have hq1 : ρ1 * K < 1 := by linarith
  have hsub : ∀ t ∈ ball (0 : ℂ) ρ1, t ∈ ball (0 : ℂ) ρ := fun t ht => ball_subset_ball hρ1ρ ht
  have hsube : ∀ t ∈ ball (0 : ℂ) ρ1, t ∈ ball (0 : ℂ) e := fun t ht => ball_subset_ball hρ1e ht
  have hbound : ∀ n : ℕ, ∀ t ∈ ball (0 : ℂ) ρ1, ∀ i j : Fin 2,
      ‖F t i j - G t i j‖ ≤ (ρ1 * K) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht i j
      rw [pow_zero]
      exact ((hball t (hsube t ht)).2 i j).le
    | succ n ih =>
      intro t ht i j
      have hP0 : ∀ i j : Fin 2, F 0 i j - G 0 i j = 0 := fun i j => by
        rw [hF1, hG1, sub_self]
      fin_cases i
      · have h := ft10f_prim_bound (P := fun s => F s 0 j - G s 0 j)
          (h := fun s => F s 1 j - G s 1 j) (B := (ρ1 * K) ^ n) (hP0 0 j)
          (fun s hs => ((hdF s (hsub s hs) j).1).sub ((hdG s (hsub s hs) j).1))
          (fun s hs => ih s hs 1 j) ht
        calc ‖F t 0 j - G t 0 j‖ ≤ ρ1 * (ρ1 * K) ^ n := h
          _ ≤ ρ1 * K * (ρ1 * K) ^ n :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hρ1.le hK1) (by positivity)
          _ = (ρ1 * K) ^ (n + 1) := by ring
      · have h := ft10f_prim_bound (P := fun s => F s 1 j - G s 1 j)
          (h := fun s => -(κ s * F s 0 j) - -(κ s * G s 0 j)) (B := K * (ρ1 * K) ^ n) (hP0 1 j)
          (fun s hs => ((hdF s (hsub s hs) j).2).sub ((hdG s (hsub s hs) j).2))
          (fun s hs => by
            have e1 : -(κ s * F s 0 j) - -(κ s * G s 0 j) = -(κ s * (F s 0 j - G s 0 j)) := by
              ring
            rw [e1, norm_neg, norm_mul]
            exact mul_le_mul ((hball s (hsube s hs)).1.le) (ih s hs 0 j) (norm_nonneg _)
              hK0.le) ht
        calc ‖F t 1 j - G t 1 j‖ ≤ ρ1 * (K * (ρ1 * K) ^ n) := h
          _ = (ρ1 * K) ^ (n + 1) := by ring
  have hzero : ∀ t ∈ ball (0 : ℂ) ρ1, ∀ i j : Fin 2, F t i j = G t i j := by
    intro t ht i j
    have hlim : Tendsto (fun n : ℕ => (ρ1 * K) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h := ge_of_tendsto' hlim fun n => hbound n t ht i j
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  intro t ht
  ext i j
  have hFa : AnalyticOnNhd ℂ (fun s => F s i j) (ball (0 : ℂ) ρ) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_ball
    fin_cases i
    · exact (hdF s hs j).1.differentiableAt.differentiableWithinAt
    · exact (hdF s hs j).2.differentiableAt.differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ (fun s => G s i j) (ball (0 : ℂ) ρ) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_ball
    fin_cases i
    · exact (hdG s hs j).1.differentiableAt.differentiableWithinAt
    · exact (hdG s hs j).2.differentiableAt.differentiableWithinAt
  have hloc : (fun s => F s i j) =ᶠ[𝓝 0] fun s => G s i j := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ1] with s hs
    exact hzero s hs i j
  exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa (convex_ball (0 : ℂ) ρ).isPreconnected
    h0F hloc ht

private theorem ft10f_det_one {κ : ℂ → ℂ} {r : ℝ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IsOpticalFundamentalOn (ball (0 : ℂ) r) κ F) {t : ℂ} (ht : t ∈ ball (0 : ℂ) r) :
    F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0 = 1 := by
  obtain ⟨_, _, h1, hd⟩ := hF
  have hP : ∀ s ∈ ball (0 : ℂ) r, HasDerivAt
      (fun u => F u 0 0 * F u 1 1 - F u 0 1 * F u 1 0 - 1) 0 s := by
    intro s hs
    have h := ((((hd s hs 0).1).mul (hd s hs 1).2).sub
      (((hd s hs 1).1).mul (hd s hs 0).2)).sub_const 1
    exact h.congr_deriv (by ring)
  have h0 : (fun u => F u 0 0 * F u 1 1 - F u 0 1 * F u 1 0 - 1) 0 = 0 := by
    show F 0 0 0 * F 0 1 1 - F 0 0 1 * F 0 1 0 - 1 = 0
    rw [h1, Matrix.one_apply_eq, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  exact sub_eq_zero.1 (ft10f_zero_of_deriv h0 hP ht)

private def ft10fRow (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) (a : Fin 2) (y0 y1 : ℂ) : ℂ :=
  if a = 0 then F0 s 0 0 * F0 s 0 1 * y0 + F0 s 0 1 ^ 2 * y1
  else -(F0 s 0 0 ^ 2 * y0) - F0 s 0 0 * F0 s 0 1 * y1

private theorem ft10f_row0 (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s y0 y1 : ℂ) :
    ft10fRow F0 s 0 y0 y1 = F0 s 0 0 * F0 s 0 1 * y0 + F0 s 0 1 ^ 2 * y1 := by
  simp [ft10fRow]

private theorem ft10f_row1 (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (s y0 y1 : ℂ) :
    ft10fRow F0 s 1 y0 y1 = -(F0 s 0 0 ^ 2 * y0) - F0 s 0 0 * F0 s 0 1 * y1 := by
  simp [ft10fRow]

private def ft10fField (κ : ℂ → ℂ → ℂ) (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ε : ℂ)
    (Y : Option (Fin 2 × Fin 2) → ℂ) : Option (Fin 2 × Fin 2) → ℂ :=
  fun k => Option.elim k 1 fun p => (κ ε (Y none) - κ 0 (Y none)) *
    ft10fRow F0 (Y none) p.1 (Y (some (0, p.2))) (Y (some (1, p.2)))

private def ft10fY0 : Option (Fin 2 × Fin 2) → ℂ :=
  fun k => Option.elim k 0 fun p => if p.1 = p.2 then 1 else 0

private def ft10fV : Option (Fin 2 × Fin 2) → ℂ := fun k => Option.elim k 1 fun _ => 0

private theorem ft10f_row_diff {D : Set (ℂ × (Option (Fin 2 × Fin 2) → ℂ))}
    (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hF0 : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => F0 (q.2 none) a b) D)
    (a j : Fin 2) :
    DifferentiableOn ℂ (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) =>
      ft10fRow F0 (q.2 none) a (q.2 (some (0, j))) (q.2 (some (1, j)))) D := by
  have hy0 : DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => q.2 (some (0, j))) D :=
    differentiableOn_pi.1 differentiableOn_snd (some (0, j))
  have hy1 : DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => q.2 (some (1, j))) D :=
    differentiableOn_pi.1 differentiableOn_snd (some (1, j))
  fin_cases a
  · exact (((hF0 0 0).mul (hF0 0 1)).mul hy0).add (((hF0 0 1).pow 2).mul hy1)
  · exact (((hF0 0 0).pow 2).mul hy0).neg.sub (((hF0 0 0).mul (hF0 0 1)).mul hy1)

private theorem ft10_fund_param (h_ft9 : T_5_ft9_ode_v1)
    (κ : ℂ → ℂ → ℂ) (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {R0 r0 ρ : ℝ}
    (hR0 : 0 < R0) (hρ : 0 < ρ) (hρr : ρ < r0)
    (hκ : DifferentiableOn ℂ (fun p : ℂ × ℂ => κ p.1 p.2) (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) r0))
    (hF0 : IsOpticalFundamentalOn (ball (0 : ℂ) r0) (κ 0) F0) :
    ∃ R : ℝ, 0 < R ∧ R ≤ R0 ∧ ∃ Φ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ a b : Fin 2, AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Φ p.1 p.2 a b)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ)) ∧
      ∀ ε ∈ ball (0 : ℂ) R, IsOpticalFundamentalOn (ball (0 : ℂ) ρ) (κ ε) (Φ ε) := by
  obtain ⟨_, _, hF01, hdF0⟩ := hF0
  have hdet := fun t (ht : t ∈ ball (0 : ℂ) r0) =>
    ft10f_det_one (κ := κ 0) ⟨isOpen_ball, mem_ball_self (hρ.trans hρr), hF01, hdF0⟩ ht
  set D : Set (ℂ × (Option (Fin 2 × Fin 2) → ℂ)) := ball (0 : ℂ) R0 ×ˢ ball ft10fY0 r0 with hD
  have hs : DifferentiableOn ℂ (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => q.2 none) D :=
    differentiableOn_pi.1 differentiableOn_snd none
  have hsm : ∀ q ∈ D, q.2 none ∈ ball (0 : ℂ) r0 := by
    intro q hq
    have h1 := mem_ball.1 (Set.mem_prod.1 hq).2
    rw [dist_eq_norm] at h1
    rw [mem_ball_zero_iff]
    have h2 := norm_le_pi_norm (q.2 - ft10fY0) none
    have e : (q.2 - ft10fY0) none = q.2 none := by
      show q.2 none - 0 = q.2 none
      rw [sub_zero]
    rw [e] at h2
    exact lt_of_le_of_lt h2 h1
  have hmapε : Set.MapsTo (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => ((q.1, q.2 none) : ℂ × ℂ))
      D (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) r0) := fun q hq =>
    Set.mk_mem_prod (Set.mem_prod.1 hq).1 (hsm q hq)
  have hmap0 : Set.MapsTo (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => ((0, q.2 none) : ℂ × ℂ))
      D (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) r0) := fun q hq =>
    Set.mk_mem_prod (mem_ball_self hR0) (hsm q hq)
  have hκε : DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => κ q.1 (q.2 none)) D :=
    hκ.comp (differentiableOn_fst.prodMk hs) hmapε
  have hκ0 : DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => κ 0 (q.2 none)) D :=
    hκ.comp ((differentiableOn_const (0 : ℂ)).prodMk hs) hmap0
  have hF0d : ∀ a b : Fin 2, DifferentiableOn ℂ (fun s => F0 s a b) (ball (0 : ℂ) r0) := by
    intro a b s hs'
    fin_cases a
    · exact (hdF0 s hs' b).1.differentiableAt.differentiableWithinAt
    · exact (hdF0 s hs' b).2.differentiableAt.differentiableWithinAt
  have hF0q : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => F0 (q.2 none) a b) D :=
    fun a b => (hF0d a b).comp hs hsm
  have hfield : DifferentiableOn ℂ
      (fun q : ℂ × (Option (Fin 2 × Fin 2) → ℂ) => ft10fField κ F0 q.1 q.2) D := by
    refine differentiableOn_pi.2 fun k => ?_
    rcases k with _ | ⟨a, j⟩
    · exact differentiableOn_const (1 : ℂ)
    · exact (hκε.sub hκ0).mul (ft10f_row_diff F0 hF0q a j)
  have hflat : ∀ y ∈ ball ft10fY0 r0, ft10fField κ F0 0 y = ft10fV := by
    intro y _
    funext k
    rcases k with _ | ⟨a, j⟩
    · rfl
    · show (κ 0 (y none) - κ 0 (y none)) *
          ft10fRow F0 (y none) a (y (some (0, j))) (y (some (1, j))) = 0
      rw [sub_self, zero_mul]
  have hV : ‖ft10fV‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    rcases k with _ | ⟨a, j⟩
    · show ‖(1 : ℂ)‖ ≤ 1; rw [norm_one]
    · show ‖(0 : ℂ)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  have hr : (ρ + r0) / 2 < r0 := by linarith
  have hc : ‖(fun _ : ℂ => ft10fY0) 0 - ft10fY0‖ + ρ * ‖ft10fV‖ < (ρ + r0) / 2 := by
    rw [sub_self, norm_zero, zero_add]
    calc ρ * ‖ft10fV‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hV hρ.le
      _ < (ρ + r0) / 2 := by linarith
  obtain ⟨R, hR, x, hxA, hx⟩ := h_ft9.1 (ft10fField κ F0)
    (fun _ : ℂ => ft10fY0) ft10fV ft10fY0 hR0 hr hρ hfield hflat (differentiableOn_const ft10fY0) hc
  have htime : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρ, x ε t none = t := by
    intro ε hε t ht
    have h := ft10f_zero_of_deriv (P := fun s => x ε s none - s)
      (by show x ε 0 none - 0 = 0; rw [(hx ε hε).1, sub_zero]; rfl)
      (fun s hs => by
        have hd := ft10f_hasDerivAt_pi.1 ((hx ε hε).2 s hs).1 none
        have h1 : ft10fField κ F0 ε (x ε s) none = 1 := rfl
        rw [h1] at hd
        exact (hd.sub (hasDerivAt_id s)).congr_deriv (sub_self 1)) ht
    exact sub_eq_zero.1 h
  refine ⟨min R R0, lt_min hR hR0, min_le_right R R0,
    fun ε t a j => F0 t a 0 * x ε t (some (0, j)) + F0 t a 1 * x ε t (some (1, j)), ?_, ?_⟩
  · intro a j p hp
    have hpR : p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ :=
      Set.mk_mem_prod (ball_subset_ball (min_le_left R R0) (Set.mem_prod.1 hp).1)
        (Set.mem_prod.1 hp).2
    have hp2 : p.2 ∈ ball (0 : ℂ) r0 := ball_subset_ball hρr.le (Set.mem_prod.1 hp).2
    have hFa : ∀ b : Fin 2, AnalyticAt ℂ (fun q : ℂ × ℂ => F0 q.2 a b) p := fun b =>
      AnalyticAt.comp (g := fun s => F0 s a b) (f := fun q : ℂ × ℂ => q.2) (x := p)
        ((hF0d a b).analyticOnNhd isOpen_ball p.2 hp2) analyticAt_snd
    have hxk : ∀ k : Option (Fin 2 × Fin 2), AnalyticAt ℂ (fun q : ℂ × ℂ => x q.1 q.2 k) p :=
      fun k => AnalyticAt.comp (g := fun Y : Option (Fin 2 × Fin 2) → ℂ => Y k)
        (f := fun q : ℂ × ℂ => x q.1 q.2) (x := p)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option (Fin 2 × Fin 2) => ℂ) k).analyticAt _)
        (hxA p hpR)
    exact ((hFa 0).mul (hxk (some (0, j)))).add ((hFa 1).mul (hxk (some (1, j))))
  · intro ε hε
    have hεR : ε ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_left R R0) hε
    have hW : ∀ t ∈ ball (0 : ℂ) ρ, ∀ a j : Fin 2,
        HasDerivAt (fun s => x ε s (some (a, j)))
          ((κ ε t - κ 0 t) * ft10fRow F0 t a (x ε t (some (0, j))) (x ε t (some (1, j)))) t := by
      intro t ht a j
      have hd := ft10f_hasDerivAt_pi.1 ((hx ε hεR).2 t ht).1 (some (a, j))
      have h1 : ft10fField κ F0 ε (x ε t) (some (a, j)) = (κ ε (x ε t none) - κ 0 (x ε t none)) *
          ft10fRow F0 (x ε t none) a (x ε t (some (0, j))) (x ε t (some (1, j))) := rfl
      rw [h1, htime ε hεR t ht] at hd
      exact hd
    refine ⟨isOpen_ball, mem_ball_self hρ, ?_, fun t ht j => ⟨?_, ?_⟩⟩
    · have h0 := (hx ε hεR).1
      have key : ∀ a j : Fin 2, F0 0 a 0 * x ε 0 (some (0, j)) + F0 0 a 1 * x ε 0 (some (1, j)) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) a j := by
        rw [h0, hF01]
        simp only [Fin.forall_fin_two]
        simp [ft10fY0]
      ext a j
      exact key a j
    · have hd00 := (hdF0 t (ball_subset_ball hρr.le ht) 0).1
      have hd01 := (hdF0 t (ball_subset_ball hρr.le ht) 1).1
      have h := ((hd00.mul (hW t ht 0 j)).add (hd01.mul (hW t ht 1 j)))
      refine h.congr_deriv ?_
      rw [ft10f_row0, ft10f_row1]
      ring
    · have hd10 := (hdF0 t (ball_subset_ball hρr.le ht) 0).2
      have hd11 := (hdF0 t (ball_subset_ball hρr.le ht) 1).2
      have h := ((hd10.mul (hW t ht 0 j)).add (hd11.mul (hW t ht 1 j)))
      refine h.congr_deriv ?_
      have hdt := hdet t (ball_subset_ball hρr.le ht)
      rw [ft10f_row0, ft10f_row1]
      linear_combination (-(κ ε t - κ 0 t) *
        (F0 t 0 0 * x ε t (some (0, j)) + F0 t 0 1 * x ε t (some (1, j)))) * hdt

private theorem ft10_fund_analytic_proof (h_ft9 : T_5_ft9_ode_v1)
    (κ : ℂ → ℂ → ℂ) (F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) {R0 r0 ρ : ℝ}
    (hR0 : 0 < R0) (hρ : 0 < ρ) (hρr : ρ < r0)
    (hκ : DifferentiableOn ℂ (fun p : ℂ × ℂ => κ p.1 p.2) (ball (0 : ℂ) R0 ×ˢ ball (0 : ℂ) r0))
    (hF0 : IsOpticalFundamentalOn (ball (0 : ℂ) r0) (κ 0) F0)
    (Fch : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hch : ∀ᶠ ε in 𝓝 (0 : ℂ), IsOpticalFundamentalOn (ball (0 : ℂ) ρ) (κ ε) (Fch ε)) :
    ∀ t ∈ ball (0 : ℂ) ρ, ∀ a b : Fin 2,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Fch p.1 p.2 a b) (0, t) := by
  obtain ⟨R, hR, hRR0, Φ, hΦA, hΦ⟩ := ft10_fund_param h_ft9 κ F0 hR0 hρ hρr hκ hF0
  intro t ht a b
  have hmem : ((0, t) : ℂ × ℂ) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ :=
    Set.mk_mem_prod (mem_ball_self hR) ht
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r0 := mem_ball_self (hρ.trans hρr)
  have hev1 : ∀ᶠ p in 𝓝 ((0, t) : ℂ × ℂ),
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ) (κ p.1) (Fch p.1) ∧ p.1 ∈ ball (0 : ℂ) R :=
    (continuous_fst.tendsto ((0, t) : ℂ × ℂ)).eventually (hch.and (ball_mem_nhds (0 : ℂ) hR))
  have hev2 : ∀ᶠ p in 𝓝 ((0, t) : ℂ × ℂ), p.2 ∈ ball (0 : ℂ) ρ :=
    (continuous_snd.tendsto ((0, t) : ℂ × ℂ)).eventually (isOpen_ball.mem_nhds ht)
  have hev : (fun p : ℂ × ℂ => Φ p.1 p.2 a b) =ᶠ[𝓝 ((0, t) : ℂ × ℂ)]
      fun p : ℂ × ℂ => Fch p.1 p.2 a b := by
    filter_upwards [hev1, hev2] with p hp1 hp2
    have hεR0 : p.1 ∈ ball (0 : ℂ) R0 := ball_subset_ball hRR0 hp1.2
    have hcont : ContinuousAt (κ p.1) 0 := by
      have hd : DifferentiableAt ℂ (fun p' : ℂ × ℂ => κ p'.1 p'.2) (p.1, 0) :=
        hκ.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (Set.mk_mem_prod hεR0 h0r))
      exact (hd.comp (0 : ℂ) ((differentiableAt_const p.1).prodMk differentiableAt_id)).continuousAt
    rw [ft10_fund_unique_proof hcont (hΦ p.1 hp1.2) hp1.1 p.2 hp2]
  exact (hΦA a b (0, t) hmem).congr hev

section
open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

private theorem ft14o_raised_joint (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem ft14o_joint_riemann (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero => exact Finset.analyticAt_fun_sum Finset.univ (fun m _ => (reg _ m).fun_mul (ft14o_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem ft14o_joint_ricci (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : P × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
  exact ft14o_joint_riemann g u reg det 0 (Sum.elim Fin.elim0 ![i, a, b, j])

end

private def ft14Lift (z0 : P9Pt) (q : K5Dir) : P9Pt :=
  z0 + (q 0 - z0 2) • (Pi.single 2 1 : P9Pt) + (q 1 - z0 4) • (Pi.single 4 1 : P9Pt)

private theorem ft14_lift_base (z0 : P9Pt) : ft14Lift z0 ![z0 2, z0 4] = z0 := by
  show z0 + (z0 2 - z0 2) • (Pi.single 2 1 : P9Pt) + (z0 4 - z0 4) • (Pi.single 4 1 : P9Pt) = z0
  simp only [sub_self, zero_smul, add_zero]

private theorem ft14_lift_dir (z0 : P9Pt) (q : K5Dir) :
    (![ft14Lift z0 q 2, ft14Lift z0 q 4] : K5Dir) = q := by
  funext m
  fin_cases m <;> simp [ft14Lift]

private theorem ft14_lift_analytic (z0 : P9Pt) (q0 : K5Dir) : AnalyticAt ℂ (ft14Lift z0) q0 := by
  have h0 : AnalyticAt ℂ (fun q : K5Dir => q 0) q0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q0
  have h1 : AnalyticAt ℂ (fun q : K5Dir => q 1) q0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q0
  exact (analyticAt_const.add ((h0.sub analyticAt_const).smul analyticAt_const)).add
    ((h1.sub analyticAt_const).smul analyticAt_const)

set_option maxHeartbeats 800000 in
private theorem ft14_ray_clauses_proof
    (h_ft9 : T_5_ft9_ode_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_osg : T_holo_osgood)
    (L : RawSourceOpticalLift) (i : K5Chart) (x0 : ℂ × P9Pt → MPt)
    (ρ : P9Pt → ℝ) (z0 : P9Pt) (h : FT11RayStartHyp L i x0 ρ z0) (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ ε t, κ ε t = (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
      generationRicci (L.auxMetric ε)
        (ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0) t) a b *
        deriv (ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0)) t a *
        deriv (ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0)) t b)
    {ρ' : ℝ} (hρ' : 0 < ρ') (hρρ : ρ' < ρ z0)
    (hex : ∀ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (0 : ℂ) (ρ z0)) →
      ∃ F0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsOpticalFundamentalOn (ball (0 : ℂ) (ρ z0)) k F0)
    (Fch : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hch : ∀ ε, DifferentiableOn ℂ (κ ε) (ball (0 : ℂ) ρ') →
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ') (κ ε) (Fch ε)) :
    (∀ t ∈ ball (0 : ℂ) (ρ z0),
      AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => L.graph v.1 i v.2.1 v.2.2)
        (0, ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) t, ![z0 2, z0 4]) ∧
      ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.auxMetric v.1 v.2 a b)
        (0, ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) t)) ∧
    ∀ t ∈ ball (0 : ℂ) ρ', ∀ a b : Fin 2,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Fch p.1 p.2 a b) (0, t) := by
  obtain ⟨c, m0, R0, r0, r, ρbar, ρlow, hR0, hr, hlow0, hG, ha, hdet, haux0, hg0, hx0, hc, hρ⟩ :=
    h
  have hz0 : z0 ∈ ball z0 R0 := mem_ball_self hR0
  have hρbar : 0 < ρbar := lt_of_lt_of_le hlow0 ((hρ z0 hz0).1.trans (hρ z0 hz0).2)
  have hr0 : 0 < r0 := by
    have : 0 ≤ ‖x0 (0, z0) - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg hρbar.le (norm_nonneg _))
    linarith
  have hcc : c ∈ ball c r0 := mem_ball_self hr0
  have hD : IsOpen (ball (0 : ℂ) R0 ×ˢ ball c r0) := isOpen_ball.prod isOpen_ball
  have hF : DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ft11RayField L i q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) :=
    h_core.2.2.2.2.2 L i z0 c hG ha hdet
  have hflat : ∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0,
      ft11RayField L i (0, z) y = ft11RayField L i (0, z) c := by
    intro z hz y hy
    show (L.auxMetric 0 y)⁻¹ *ᵥ
        (fun j => fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) y (Pi.single j 1)) =
      (L.auxMetric 0 c)⁻¹ *ᵥ
        (fun j => fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) c (Pi.single j 1))
    rw [haux0 y hy, haux0 c hcc, hg0 z hz y hy]
  obtain ⟨R, hR, hRR0, X, hXA, hX⟩ := h_core.2.2.1 (ft11RayField L i) x0 ρ c z0
    hR0 hr hρbar hF hflat hx0 hc (fun z hz => (hρ z hz).2)
  have hzR : z0 ∈ ball z0 R := mem_ball_self hR
  have hρz : ρ z0 ≤ ρbar := (hρ z0 hz0).2
  have hqε : ∀ ε ∈ ball (0 : ℂ) R, ((ε, z0) : ℂ × P9Pt) ∈ ball (0 : ℂ) R ×ˢ ball z0 R :=
    fun ε hε => Set.mk_mem_prod hε hzR
  have hsel : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) (ρ z0),
      ft11Sel (ft11RayField L i (ε, z0)) (x0 (ε, z0)) (ρ z0) t = X (ε, z0) t :=
    fun ε hε t ht => ((hX (ε, z0) (hqε ε hε)).2 t (ball_subset_ball hρz ht)).2.2 ht
  have hXm : ∀ ε ∈ ball (0 : ℂ) R, ∀ t ∈ ball (0 : ℂ) ρbar, X (ε, z0) t ∈ ball c r0 :=
    fun ε hε t ht => ball_subset_ball hr.le ((hX (ε, z0) (hqε ε hε)).2 t ht).2.1
  have hR0' : ∀ ε ∈ ball (0 : ℂ) R, ε ∈ ball (0 : ℂ) R0 :=
    fun ε hε => ball_subset_ball hRR0 hε
  refine ⟨fun t ht => ?_, ?_⟩
  · have hy : ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) t ∈ ball c r0 := by
      rw [hsel 0 (mem_ball_self hR) t ht]
      exact hXm 0 (mem_ball_self hR) t (ball_subset_ball hρz ht)
    obtain ⟨y, hyeq⟩ : ∃ y : MPt,
        ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) t = y := ⟨_, rfl⟩
    rw [hyeq] at hy ⊢
    refine ⟨?_, fun a b => h_osg (ℂ × MPt) _ _ hD (ha a b) _
      (Set.mk_mem_prod (mem_ball_self hR0) hy)⟩
    have hGa : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
        (((0 : ℂ), ft14Lift z0 ![z0 2, z0 4]), y) := by
      rw [ft14_lift_base]
      exact h_osg ((ℂ × P9Pt) × MPt) _ _
        ((isOpen_ball.prod isOpen_ball).prod isOpen_ball) hG _
        (Set.mk_mem_prod (Set.mk_mem_prod (mem_ball_self hR0) hz0) hy)
    have hm : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
        (((v.1, ft14Lift z0 v.2.2) : ℂ × P9Pt), v.2.1)) ((0 : ℂ), y, ![z0 2, z0 4]) := by
      refine AnalyticAt.prod (AnalyticAt.prod analyticAt_fst ?_) ?_
      · exact AnalyticAt.comp (g := ft14Lift z0) (f := fun v : ℂ × MPt × K5Dir => v.2.2)
          (ft14_lift_analytic z0 _)
          (AnalyticAt.comp (g := fun w : MPt × K5Dir => w.2) (f := fun v : ℂ × MPt × K5Dir => v.2)
            analyticAt_snd analyticAt_snd)
      · exact AnalyticAt.comp (g := fun w : MPt × K5Dir => w.1)
          (f := fun v : ℂ × MPt × K5Dir => v.2) analyticAt_fst analyticAt_snd
    have hcomp := AnalyticAt.comp
      (g := fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      (f := fun v : ℂ × MPt × K5Dir => (((v.1, ft14Lift z0 v.2.2) : ℂ × P9Pt), v.2.1))
      (x := ((0 : ℂ), y, ![z0 2, z0 4])) hGa hm
    have e : (fun v : ℂ × MPt × K5Dir => L.graph v.1 i v.2.1 v.2.2) =
        (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4]) ∘
          (fun v : ℂ × MPt × K5Dir => (((v.1, ft14Lift z0 v.2.2) : ℂ × P9Pt), v.2.1)) := by
      funext v
      show L.graph v.1 i v.2.1 v.2.2 =
        L.graph v.1 i v.2.1 ![ft14Lift z0 v.2.2 2, ft14Lift z0 v.2.2 4]
      rw [ft14_lift_dir]
    rw [e]
    exact hcomp
  · have hXA' : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => X (p.1, z0) p.2)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρbar) := by
      intro p hp
      exact AnalyticAt.comp (g := fun w : (ℂ × P9Pt) × ℂ => X w.1 w.2)
        (f := fun p : ℂ × ℂ => (((p.1, z0) : ℂ × P9Pt), p.2))
        (hXA _ (Set.mk_mem_prod (hqε p.1 hp.1) hp.2))
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have hFz : DifferentiableOn ℂ (fun q : ℂ × MPt => ft11RayField L i (q.1, z0) q.2)
        (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
      DifferentiableOn.comp (g := fun q : (ℂ × P9Pt) × MPt => ft11RayField L i q.1 q.2)
        (f := fun q : ℂ × MPt => (((q.1, z0) : ℂ × P9Pt), q.2)) hF
        ((differentiable_fst.prodMk (differentiable_const z0)).prodMk
          differentiable_snd).differentiableOn
        (fun q hq => Set.mk_mem_prod (Set.mk_mem_prod hq.1 hz0) hq.2)
    have hRic : ∀ a b : Index, DifferentiableOn ℂ
        (fun q : ℂ × MPt => generationRicci (L.auxMetric q.1) q.2 a b)
        (ball (0 : ℂ) R0 ×ˢ ball c r0) := fun a b q hq =>
      (ft14o_joint_ricci L.auxMetric q
        (fun a' b' => h_osg (ℂ × MPt) _ _ hD (ha a' b') q hq) (hdet q hq) a b
        ).differentiableAt.differentiableWithinAt
    have hΦ : DifferentiableOn ℂ (fun q : ℂ × MPt => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (L.auxMetric q.1) q.2 a b * ft11RayField L i (q.1, z0) q.2 a *
          ft11RayField L i (q.1, z0) q.2 b) (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
      (DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun b _ =>
        ((hRic a b).mul (differentiableOn_pi.1 hFz a)).mul
          (differentiableOn_pi.1 hFz b)).const_mul (1 / 2 : ℂ)
    have hΨ : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
        (fun q : ℂ × MPt => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
          generationRicci (L.auxMetric q.1) q.2 a b * ft11RayField L i (q.1, z0) q.2 a *
            ft11RayField L i (q.1, z0) q.2 b) ((p.1, X (p.1, z0) p.2) : ℂ × MPt))
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρbar) :=
      DifferentiableOn.comp
        (g := fun q : ℂ × MPt => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
          generationRicci (L.auxMetric q.1) q.2 a b * ft11RayField L i (q.1, z0) q.2 a *
            ft11RayField L i (q.1, z0) q.2 b)
        (f := fun p : ℂ × ℂ => ((p.1, X (p.1, z0) p.2) : ℂ × MPt)) hΦ
        (differentiableOn_fst.prodMk hXA'.differentiableOn)
        (fun p hp => Set.mk_mem_prod (hR0' p.1 hp.1) (hXm p.1 hp.1 p.2 hp.2))
    have hκd : DifferentiableOn ℂ (fun p : ℂ × ℂ => κ p.1 p.2)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) (ρ z0)) := by
      refine (hΨ.mono (Set.prod_mono subset_rfl (ball_subset_ball hρz))).congr fun p hp => ?_
      have hε := hp.1
      have ht := hp.2
      have hev : ft11Sel (ft11RayField L i (p.1, z0)) (x0 (p.1, z0)) (ρ z0) =ᶠ[𝓝 p.2]
          X (p.1, z0) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => hsel p.1 hε s hs
      have hd : deriv (ft11Sel (ft11RayField L i (p.1, z0)) (x0 (p.1, z0)) (ρ z0)) p.2 =
          ft11RayField L i (p.1, z0) (X (p.1, z0) p.2) := by
        rw [hev.deriv_eq]
        exact ((hX (p.1, z0) (hqε p.1 hε)).2 p.2 (ball_subset_ball hρz ht)).1.deriv
      show κ p.1 p.2 = (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
          generationRicci (L.auxMetric p.1) (X (p.1, z0) p.2) a b *
            ft11RayField L i (p.1, z0) (X (p.1, z0) p.2) a *
            ft11RayField L i (p.1, z0) (X (p.1, z0) p.2) b
      rw [hκ, hd, hsel p.1 hε p.2 ht]
    have hκε : ∀ ε ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (κ ε) (ball (0 : ℂ) (ρ z0)) := by
      intro ε hε
      exact DifferentiableOn.comp (g := fun p : ℂ × ℂ => κ p.1 p.2)
        (f := fun t : ℂ => ((ε, t) : ℂ × ℂ)) hκd
        ((differentiable_const ε).prodMk differentiable_id).differentiableOn
        (fun t ht => Set.mk_mem_prod hε ht)
    obtain ⟨F0, hF0⟩ := hex (κ 0) (hκε 0 (mem_ball_self hR))
    have hch' : ∀ᶠ ε in 𝓝 (0 : ℂ),
        IsOpticalFundamentalOn (ball (0 : ℂ) ρ') (κ ε) (Fch ε) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ε hε
      exact hch ε ((hκε ε hε).mono (ball_subset_ball hρρ.le))
    exact ft10_fund_analytic_proof h_ft9 κ F0 hR hρ' hρρ hκd hF0 Fch hch'

private theorem ft14_jetLift_eq_sum (h_jcb : T_5_jet_coeff_basic)
    (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact (h_jcb M).2.2.1 a k hk

private theorem ft14_polyLift_analyticAt_proof
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => ft14_jetLift_eq_sum h_jcb M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    h_osg E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => jetCoeff M (f p.2) l) (0, z) :=
    AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := fun p : ℂ × E => p.2) hc
      analyticAt_snd
  have h2 : AnalyticAt ℂ (fun p : ℂ × E => p.1 ^ l) (0, z) := analyticAt_fst.pow l
  exact h1.mul h2

private theorem ft14_aux_analytic_proof
    (aux raw : ℂ → CoordinateFields.MetricField) (d : ℂ → MPt → ℂ)
    (x : MPt) (hraw : ∀ ε y, raw ε y = ((d ε y ^ 2)⁻¹ : ℂ) • aux ε y)
    (hd : AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, x)) (hd0 : d 0 x ≠ 0)
    (hr : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => raw p.1 p.2 a b) (0, x))
    (a b : Index) : AnalyticAt ℂ (fun p : ℂ × MPt => aux p.1 p.2 a b) (0, x) := by
  have hev : (fun p : ℂ × MPt => d p.1 p.2 ^ 2 * raw p.1 p.2 a b) =ᶠ[𝓝 ((0 : ℂ), x)]
      fun p : ℂ × MPt => aux p.1 p.2 a b := by
    filter_upwards [hd.continuousAt.eventually_ne hd0] with p hp
    rw [hraw p.1 p.2, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hp), one_mul]
  exact ((hd.pow 2).mul (hr a b)).congr hev

theorem S_5_ft10_fund_ray_clauses_v1_v1
    (h_ft9 : T_5_ft9_ode_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_osg : T_holo_osgood)
    (h_jcb : T_5_jet_coeff_basic) :
    T_5_ft10_fund_ray_clauses_v1 :=
  ⟨ft10_fund_unique_proof,
   ft10_fund_analytic_proof h_ft9,
   ft14_ray_clauses_proof h_ft9 h_core h_osg,
   ft14_polyLift_analyticAt_proof h_osg h_jcb,
   ft14_aux_analytic_proof⟩

end ProjectiveTwistorEinsteinGerms.Cards
