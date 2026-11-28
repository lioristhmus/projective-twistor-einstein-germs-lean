module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft9_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_ft9_ode_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Finset Metric Filter Matrix
open scoped Topology

private theorem ft9_prim_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem ft9_star {R ρ : ℝ} (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    (p.1, (σ : ℂ) * p.2) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ := by
  refine Set.mk_mem_prod (Set.mem_prod.1 hp).1 ?_
  have h2 : ‖p.2‖ < ρ := mem_ball_zero_iff.1 (Set.mem_prod.1 hp).2
  have hs : ‖(σ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hσ.1]
    exact hσ.2
  rw [mem_ball_zero_iff, norm_mul]
  calc ‖(σ : ℂ)‖ * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ < ρ := by rw [one_mul]; exact h2

private theorem ft9_hasDerivAt_pi {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {φ' : ι → ℂ} {x : ℂ} :
    HasDerivAt φ φ' x ↔ ∀ i, HasDerivAt (fun x => φ x i) (φ' i) x :=
  hasFDerivAtFilter_pi'

private def ft9TPrim {ι : Type} (h : ℂ × ℂ → ι → ℂ) (p : ℂ × ℂ) : ι → ℂ :=
  fun j => ∫ s in (0 : ℝ)..1, p.2 * h (p.1, (s : ℂ) * p.2) j

private theorem ft9_tprim_spec (h_star : T_holo_star_primitive)
    {ι : Type} [Fintype ι] {R ρ : ℝ} (h : ℂ × ℂ → ι → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ)) :
    DifferentiableOn ℂ (ft9TPrim h) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ,
        HasDerivAt (fun τ => ft9TPrim h (p.1, τ)) (h p) p.2 := by
  have hj := fun j : ι => h_star ℂ (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ)
    (fun p => h p j) (isOpen_ball.prod isOpen_ball) ft9_star (differentiableOn_pi.1 hh j)
  refine ⟨differentiableOn_pi.2 fun j => (hj j).1, fun p hp => ft9_hasDerivAt_pi.2 fun j => ?_⟩
  exact (hj j).2 p hp

private theorem ft9_tprim_zero {ι : Type} (h : ℂ × ℂ → ι → ℂ) (ε : ℂ) :
    ft9TPrim h (ε, 0) = 0 := by
  funext j
  simp [ft9TPrim]

private theorem ft9_tprim_bound (h_star : T_holo_star_primitive)
    {ι : Type} [Fintype ι] {R ρ B : ℝ} (h : ℂ × ℂ → ι → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ))
    (hB : ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ, ‖h p‖ ≤ B)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) : ‖ft9TPrim h p‖ ≤ ρ * B := by
  have hε : p.1 ∈ ball (0 : ℂ) R := (Set.mem_prod.1 hp).1
  have hmem : ∀ τ ∈ ball (0 : ℂ) ρ, ((p.1, τ) : ℂ × ℂ) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ :=
    fun τ hτ => Set.mk_mem_prod hε hτ
  exact ft9_prim_bound (P := fun τ => ft9TPrim h (p.1, τ)) (h := fun τ => h (p.1, τ))
    (ft9_tprim_zero h p.1) (fun τ hτ => (ft9_tprim_spec h_star h hh).2 _ (hmem τ hτ))
    (fun τ hτ => hB _ (hmem τ hτ)) (Set.mem_prod.1 hp).2

private def ft9Picard {ι : Type} (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ) (v : ι → ℂ) :
    ℕ → ℂ × ℂ → ι → ℂ
  | 0 => fun p => x0 p.1 + p.2 • v
  | n + 1 => fun p => x0 p.1 + p.2 • v + ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) p

private theorem ft9_picard_zero_eq {ι : Type} (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v : ι → ℂ) (p : ℂ × ℂ) : ft9Picard F x0 v 0 p = x0 p.1 + p.2 • v := rfl

private theorem ft9_picard_succ {ι : Type} (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v : ι → ℂ) (n : ℕ) (p : ℂ × ℂ) :
    ft9Picard F x0 v (n + 1) p =
      x0 p.1 + p.2 • v + ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) p := rfl

private theorem ft9_mem {ι : Type} [Fintype ι] {x0 : ℂ → ι → ℂ} {v c : ι → ℂ} {R ρ δ r : ℝ}
    (hc : ∀ ε ∈ ball (0 : ℂ) R, ‖x0 ε - c‖ + ρ * ‖v‖ + ρ * δ < r) {p : ℂ × ℂ}
    (hp : p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) {y : ι → ℂ}
    (hy : ‖y - (x0 p.1 + p.2 • v)‖ ≤ ρ * δ) : y ∈ ball c r := by
  rw [mem_ball, dist_eq_norm]
  have ht : ‖p.2‖ < ρ := mem_ball_zero_iff.1 (Set.mem_prod.1 hp).2
  have h1 : ‖p.2 • v‖ ≤ ρ * ‖v‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)
  have e : y - c = (y - (x0 p.1 + p.2 • v)) + (x0 p.1 - c) + p.2 • v := by abel
  have h2 := hc p.1 (Set.mem_prod.1 hp).1
  calc ‖y - c‖ = ‖(y - (x0 p.1 + p.2 • v)) + (x0 p.1 - c) + p.2 • v‖ := by rw [e]
    _ ≤ ‖(y - (x0 p.1 + p.2 • v)) + (x0 p.1 - c)‖ + ‖p.2 • v‖ := norm_add_le _ _
    _ ≤ ‖y - (x0 p.1 + p.2 • v)‖ + ‖x0 p.1 - c‖ + ‖p.2 • v‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < r := by linarith

private theorem ft9_inv (h_star : T_holo_star_primitive)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v c : ι → ℂ) {R ρ r δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R ×ˢ ball c r))
    (hδ : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ‖F ε y - v‖ ≤ δ)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R))
    (hc : ∀ ε ∈ ball (0 : ℂ) R, ‖x0 ε - c‖ + ρ * ‖v‖ + ρ * δ < r) (n : ℕ) :
    DifferentiableOn ℂ (ft9Picard F x0 v n) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ,
        ‖ft9Picard F x0 v n p - (x0 p.1 + p.2 • v)‖ ≤ ρ * δ := by
  have hbase : DifferentiableOn ℂ (fun p : ℂ × ℂ => x0 p.1 + p.2 • v)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) :=
    (hx0.comp differentiableOn_fst fun p hp => (Set.mem_prod.1 hp).1).add
      (differentiableOn_snd.smul_const v)
  induction n with
  | zero =>
    refine ⟨hbase, fun p _ => ?_⟩
    rw [ft9_picard_zero_eq, sub_self, norm_zero]
    exact mul_nonneg hρ.le hδ0
  | succ n ih =>
    obtain ⟨hd, hb⟩ := ih
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, ft9Picard F x0 v n p))
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) (ball (0 : ℂ) R ×ˢ ball c r) := fun p hp =>
      Set.mk_mem_prod (Set.mem_prod.1 hp).1 (ft9_mem hc hp (hb p hp))
    have hh : DifferentiableOn ℂ (fun q : ℂ × ℂ => F q.1 (ft9Picard F x0 v n q) - v)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) :=
      (hF.comp (differentiableOn_fst.prodMk hd) hmap).sub (differentiableOn_const v)
    have hδ' : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ,
        ‖F q.1 (ft9Picard F x0 v n q) - v‖ ≤ δ := fun q hq =>
      hδ q.1 (Set.mem_prod.1 hq).1 _ (ft9_mem hc hq (hb q hq))
    have hsucc : ft9Picard F x0 v (n + 1) = fun p => x0 p.1 + p.2 • v +
        ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) p :=
      funext fun p => ft9_picard_succ F x0 v n p
    refine ⟨?_, fun p hp => ?_⟩
    · rw [hsucc]
      exact hbase.add (ft9_tprim_spec h_star _ hh).1
    · rw [ft9_picard_succ, add_sub_cancel_left]
      exact ft9_tprim_bound h_star _ hh hδ' hp

private theorem ft9_field (h_star : T_holo_star_primitive)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v c : ι → ℂ) {R ρ r δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R ×ˢ ball c r))
    (hδ : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ‖F ε y - v‖ ≤ δ)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R))
    (hc : ∀ ε ∈ ball (0 : ℂ) R, ‖x0 ε - c‖ + ρ * ‖v‖ + ρ * δ < r) (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ × ℂ => F q.1 (ft9Picard F x0 v n q) - v)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ q ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ, ft9Picard F x0 v n q ∈ ball c r := by
  obtain ⟨hd, hb⟩ := ft9_inv h_star F x0 v c hρ hδ0 hF hδ hx0 hc n
  have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, ft9Picard F x0 v n p))
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) (ball (0 : ℂ) R ×ˢ ball c r) := fun p hp =>
    Set.mk_mem_prod (Set.mem_prod.1 hp).1 (ft9_mem hc hp (hb p hp))
  exact ⟨(hF.comp (differentiableOn_fst.prodMk hd) hmap).sub (differentiableOn_const v),
    fun q hq => ft9_mem hc hq (hb q hq)⟩

private theorem ft9_diff (h_star : T_holo_star_primitive)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v c : ι → ℂ) {R ρ r δ L : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hL0 : 0 ≤ L)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R ×ˢ ball c r))
    (hδ : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ‖F ε y - v‖ ≤ δ)
    (hL : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ∀ y' ∈ ball c r,
      ‖F ε y - F ε y'‖ ≤ L * ‖y - y'‖)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R))
    (hc : ∀ ε ∈ ball (0 : ℂ) R, ‖x0 ε - c‖ + ρ * ‖v‖ + ρ * δ < r) (n : ℕ) :
    ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ,
      ‖ft9Picard F x0 v (n + 1) p - ft9Picard F x0 v n p‖ ≤ ρ * δ * (ρ * L) ^ n := by
  have hfield := ft9_field h_star F x0 v c hρ hδ0 hF hδ hx0 hc
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, mul_one, ft9_picard_succ, ft9_picard_zero_eq, add_sub_cancel_left]
    exact ft9_tprim_bound h_star _ (hfield 0).1 (fun q hq => hδ q.1 (Set.mem_prod.1 hq).1 _
      ((hfield 0).2 q hq)) hp
  | succ n ih =>
    intro p hp
    rw [ft9_picard_succ F x0 v (n + 1) p, ft9_picard_succ F x0 v n p, add_sub_add_left_eq_sub]
    have hε : p.1 ∈ ball (0 : ℂ) R := (Set.mem_prod.1 hp).1
    have hmem : ∀ τ ∈ ball (0 : ℂ) ρ, ((p.1, τ) : ℂ × ℂ) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ :=
      fun τ hτ => Set.mk_mem_prod hε hτ
    have hQ0 : ft9TPrim (fun q => F q.1 (ft9Picard F x0 v (n + 1) q) - v) (p.1, 0) -
        ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) (p.1, 0) = 0 := by
      rw [ft9_tprim_zero, ft9_tprim_zero, sub_zero]
    have hQ : ∀ τ ∈ ball (0 : ℂ) ρ, HasDerivAt
        (fun τ => ft9TPrim (fun q => F q.1 (ft9Picard F x0 v (n + 1) q) - v) (p.1, τ) -
          ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) (p.1, τ))
        ((F p.1 (ft9Picard F x0 v (n + 1) (p.1, τ)) - v) -
          (F p.1 (ft9Picard F x0 v n (p.1, τ)) - v)) τ := fun τ hτ =>
      ((ft9_tprim_spec h_star _ (hfield (n + 1)).1).2 _ (hmem τ hτ)).sub
        ((ft9_tprim_spec h_star _ (hfield n).1).2 _ (hmem τ hτ))
    have hB : ∀ τ ∈ ball (0 : ℂ) ρ, ‖(F p.1 (ft9Picard F x0 v (n + 1) (p.1, τ)) - v) -
        (F p.1 (ft9Picard F x0 v n (p.1, τ)) - v)‖ ≤ L * (ρ * δ * (ρ * L) ^ n) := by
      intro τ hτ
      rw [sub_sub_sub_cancel_right]
      exact (hL p.1 hε _ ((hfield (n + 1)).2 _ (hmem τ hτ)) _ ((hfield n).2 _ (hmem τ hτ))).trans
        (mul_le_mul_of_nonneg_left (ih _ (hmem τ hτ)) hL0)
    have hb := ft9_prim_bound
      (P := fun τ => ft9TPrim (fun q => F q.1 (ft9Picard F x0 v (n + 1) q) - v) (p.1, τ) -
          ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) (p.1, τ))
      (h := fun τ => (F p.1 (ft9Picard F x0 v (n + 1) (p.1, τ)) - v) -
          (F p.1 (ft9Picard F x0 v n (p.1, τ)) - v))
      hQ0 hQ hB (Set.mem_prod.1 hp).2
    refine le_of_le_of_eq hb ?_
    ring

private theorem ft9_picard_at_zero {ι : Type} (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v : ι → ℂ) (ε : ℂ) (n : ℕ) : ft9Picard F x0 v n (ε, 0) = x0 ε := by
  cases n with
  | zero => rw [ft9_picard_zero_eq]; simp
  | succ n => rw [ft9_picard_succ, ft9_tprim_zero]; simp

private def ft9Lim {ι : Type} (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ) (v : ι → ℂ)
    (p : ℂ × ℂ) : ι → ℂ := fun j =>
  ft9Picard F x0 v 0 p j + ∑' n, (ft9Picard F x0 v (n + 1) p j - ft9Picard F x0 v n p j)

private theorem ft9_param_ode
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (x0 : ℂ → ι → ℂ)
    (v c : ι → ℂ) {R ρ r δ L : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hL0 : 0 ≤ L)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R ×ˢ ball c r))
    (hδ : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ‖F ε y - v‖ ≤ δ)
    (hL : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ∀ y' ∈ ball c r,
      ‖F ε y - F ε y'‖ ≤ L * ‖y - y'‖)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R))
    (hc : ∀ ε ∈ ball (0 : ℂ) R, ‖x0 ε - c‖ + ρ * ‖v‖ + ρ * δ < r) (hr : ρ * L < 1) :
    ∃ x : ℂ → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (F ε (x ε t)) t ∧ ‖x ε t - (x0 ε + t • v)‖ ≤ ρ * δ ∧
          x ε t ∈ ball c r := by
  have hΩ : IsOpen (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := isOpen_ball.prod isOpen_ball
  have inv := ft9_inv h_star F x0 v c hρ hδ0 hF hδ hx0 hc
  have hfield := ft9_field h_star F x0 v c hρ hδ0 hF hδ hx0 hc
  have hdiff := ft9_diff h_star F x0 v c hρ hδ0 hL0 hF hδ hL hx0 hc
  have hr0 : 0 ≤ ρ * L := mul_nonneg hρ.le hL0
  have hgeo : Summable fun n : ℕ => ρ * δ * (ρ * L) ^ n :=
    (summable_geometric_of_lt_one hr0 hr).mul_left (ρ * δ)
  have hcb : ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ, ∀ (n : ℕ) (j : ι),
      ‖ft9Picard F x0 v (n + 1) p j - ft9Picard F x0 v n p j‖ ≤ ρ * δ * (ρ * L) ^ n :=
    fun p hp n j =>
      (norm_le_pi_norm (ft9Picard F x0 v (n + 1) p - ft9Picard F x0 v n p) j).trans
        (hdiff n p hp)
  have hsum : ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ, ∀ j : ι,
      HasSum (fun n => ft9Picard F x0 v (n + 1) p j - ft9Picard F x0 v n p j)
        (∑' n, (ft9Picard F x0 v (n + 1) p j - ft9Picard F x0 v n p j)) := fun p hp j =>
    (Summable.of_norm_bounded hgeo fun n => hcb p hp n j).hasSum
  have hlim : ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ,
      Tendsto (fun n => ft9Picard F x0 v n p) atTop (𝓝 (ft9Lim F x0 v p)) := by
    intro p hp
    rw [tendsto_pi_nhds]
    intro j
    have h1 := ((hsum p hp j).tendsto_sum_nat).const_add (ft9Picard F x0 v 0 p j)
    refine h1.congr fun n => ?_
    have e := Finset.sum_range_sub (fun k => ft9Picard F x0 v k p j) n
    linear_combination e
  have hloc : ∀ j : ι, ∀ p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ, ∃ e : ℝ, 0 < e ∧
      ball p e ⊆ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ ∧ ∃ u : ℕ → ℝ, Summable u ∧
        ∀ n, ∀ y ∈ ball p e,
          ‖ft9Picard F x0 v (n + 1) y j - ft9Picard F x0 v n y j‖ ≤ u n := by
    intro j p hp
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hΩ p hp
    exact ⟨e, he, hsub, fun n => ρ * δ * (ρ * L) ^ n, hgeo, fun n y hy => hcb y (hsub hy) n j⟩
  have hcompDiff : ∀ j : ι,
      DifferentiableOn ℂ (fun p => ft9Lim F x0 v p j) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := by
    intro j
    have hs := h_ser (ℂ × ℂ) ℕ (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ)
      (fun n p => ft9Picard F x0 v (n + 1) p j - ft9Picard F x0 v n p j) hΩ
      (fun n => (differentiableOn_pi.1 (inv (n + 1)).1 j).sub
        (differentiableOn_pi.1 (inv n).1 j)) (hloc j)
    exact (differentiableOn_pi.1 (inv 0).1 j).add hs.1
  have hAn : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => ft9Lim F x0 v p)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) := fun p hp =>
    AnalyticAt.pi (f := fun j p => ft9Lim F x0 v p j) fun j =>
      h_osg (ℂ × ℂ) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) (fun p => ft9Lim F x0 v p j) hΩ
        (hcompDiff j) p hp
  refine ⟨fun ε t => ft9Lim F x0 v (ε, t), hAn, fun ε hε => ?_⟩
  have hm : ∀ t ∈ ball (0 : ℂ) ρ, ((ε, t) : ℂ × ℂ) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ :=
    fun t ht => Set.mk_mem_prod hε ht
  have hu : ∀ t ∈ ball (0 : ℂ) ρ, ∀ n, dist (ft9Picard F x0 v n (ε, t))
      (ft9Picard F x0 v (n + 1) (ε, t)) ≤ ρ * δ * (ρ * L) ^ n := fun t ht n => by
    rw [dist_comm, dist_eq_norm]
    exact hdiff n _ (hm t ht)
  have hclose : ∀ t ∈ ball (0 : ℂ) ρ, ∀ n, ‖ft9Picard F x0 v n (ε, t) - ft9Lim F x0 v (ε, t)‖ ≤
      ρ * δ * (ρ * L) ^ n / (1 - ρ * L) := fun t ht n => by
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto _ _ hr (hu t ht) (hlim _ (hm t ht)) n
  have hxb : ∀ t ∈ ball (0 : ℂ) ρ, ‖ft9Lim F x0 v (ε, t) - (x0 ε + t • v)‖ ≤ ρ * δ :=
    fun t ht => le_of_tendsto' (((hlim _ (hm t ht)).sub_const (x0 ε + t • v)).norm)
      fun n => (inv n).2 _ (hm t ht)
  have hxm : ∀ t ∈ ball (0 : ℂ) ρ, ft9Lim F x0 v (ε, t) ∈ ball c r := fun t ht =>
    ft9_mem hc (hm t ht) (hxb t ht)
  have hc0 : Tendsto (fun n : ℕ => L * (ρ * δ * (ρ * L) ^ n / (1 - ρ * L))) atTop (𝓝 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul (ρ * δ)).div_const
      (1 - ρ * L)).const_mul L
    rw [mul_zero, zero_div, mul_zero] at h
    exact h
  have hunif : TendstoUniformlyOn (fun n t => F ε (ft9Picard F x0 v n (ε, t)))
      (fun t => F ε (ft9Lim F x0 v (ε, t))) atTop (ball (0 : ℂ) ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [hc0.eventually (gt_mem_nhds he)] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ((hL ε hε _ ((hfield n).2 _ (hm t ht)) _ (hxm t ht)).trans
      (mul_le_mul_of_nonneg_left (hclose t ht n) hL0)) hn
  have hder : ∀ n, ∀ t ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun τ => ft9Picard F x0 v (n + 1) (ε, τ))
        (F ε (ft9Picard F x0 v n (ε, t))) t := by
    intro n t ht
    have hP := (ft9_tprim_spec h_star _ (hfield n).1).2 _ (hm t ht)
    have hD := ((hasDerivAt_const t (x0 ε)).add ((hasDerivAt_id' t).smul_const v)).add hP
    have e : (fun τ => ft9Picard F x0 v (n + 1) (ε, τ)) = fun τ => x0 ε + τ • v +
        ft9TPrim (fun q => F q.1 (ft9Picard F x0 v n q) - v) (ε, τ) :=
      funext fun τ => ft9_picard_succ F x0 v n (ε, τ)
    rw [e]
    exact hD.congr_deriv (by simp)
  refine ⟨?_, fun t ht => ⟨?_, hxb t ht, hxm t ht⟩⟩
  · have h0 := hlim _ (hm 0 (mem_ball_self hρ))
    have hc' : Tendsto (fun n => ft9Picard F x0 v n (ε, 0)) atTop (𝓝 (x0 ε)) := by
      have e : (fun n => ft9Picard F x0 v n (ε, 0)) = fun _ => x0 ε :=
        funext fun n => ft9_picard_at_zero F x0 v ε n
      rw [e]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h0 hc'
  · exact hasDerivAt_of_tendstoUniformlyOn (f := fun n τ => ft9Picard F x0 v (n + 1) (ε, τ))
      (g := fun τ => ft9Lim F x0 v (ε, τ)) isOpen_ball hunif
      (Eventually.of_forall fun n w hw => hder n w hw)
      (fun w hw => (hlim _ (hm w hw)).comp (tendsto_add_atTop_nat 1)) ht

private theorem ft9_comp_diff {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (v c : ι → ℂ)
    {R0 r0 : ℝ}
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (j : ι) :
    DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2 j - v j)
      (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
  (differentiableOn_pi.1 hF j).sub_const (v j)

private theorem ft9_eps_bound (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (v c : ι → ℂ)
    {R0 r0 M : ℝ} (hR0 : 0 < R0)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hflat : ∀ y ∈ ball c r0, F 0 y = v)
    (hM : ∀ ε ∈ ball (0 : ℂ) R0, ∀ y ∈ ball c r0, ‖F ε y - v‖ ≤ M)
    (j : ι) {y : ι → ℂ} (hy : y ∈ ball c r0) {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (R0 / 2)) :
    ‖F ε y j - v j‖ ≤ 2 * M / R0 * ‖ε‖ := by
  have hg : DifferentiableOn ℂ (fun e : ℂ => F e y j - v j) (ball (0 : ℂ) R0) :=
    (ft9_comp_diff F v c hF j).comp (differentiableOn_id.prodMk (differentiableOn_const y))
      fun e he => Set.mk_mem_prod he hy
  have hsub : ∀ e ∈ ball (0 : ℂ) (R0 / 2), ball e (R0 / 2) ⊆ ball (0 : ℂ) R0 := by
    intro e he w hw
    rw [mem_ball] at hw he ⊢
    calc dist w 0 ≤ dist w e + dist e 0 := dist_triangle _ _ _
      _ < R0 / 2 + R0 / 2 := add_lt_add hw he
      _ = R0 := by ring
  have hR2 : (0 : ℝ) < R0 / 2 := by linarith
  have hball : ∀ e ∈ ball (0 : ℂ) R0, ‖F e y j - v j‖ ≤ M := fun e he =>
    (norm_le_pi_norm (F e y - v) j).trans (hM e he y hy)
  have hd : ∀ e ∈ ball (0 : ℂ) (R0 / 2), ‖fderiv ℂ (fun e : ℂ => F e y j - v j) e‖ ≤
      2 * M / R0 := by
    intro e he
    have h := h_cb ℂ (fun e : ℂ => F e y j - v j) e (R0 / 2) M hR2
      (hg.mono (hsub e he)) fun w hw => hball w (hsub e he hw)
    have e2 : M / (R0 / 2) = 2 * M / R0 := by ring
    rw [e2] at h
    exact h
  have hda : ∀ e ∈ ball (0 : ℂ) (R0 / 2), DifferentiableAt ℂ (fun e : ℂ => F e y j - v j) e :=
    fun e he => (hg e (hsub e he (mem_ball_self hR2))).differentiableAt
      (isOpen_ball.mem_nhds (hsub e he (mem_ball_self hR2)))
  have hmv := (convex_ball (0 : ℂ) (R0 / 2)).norm_image_sub_le_of_norm_fderiv_le hda hd
    (mem_ball_self hR2) hε
  have h0 : F 0 y j - v j = 0 := by rw [hflat y hy, sub_self]
  rw [h0, sub_zero, sub_zero] at hmv
  exact hmv

private theorem ft9_field_small (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (v c : ι → ℂ)
    {R0 r0 r M : ℝ} (hR0 : 0 < R0) (hr : r < r0) (hM0 : 0 ≤ M)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hflat : ∀ y ∈ ball c r0, F 0 y = v)
    (hM : ∀ ε ∈ ball (0 : ℂ) R0, ∀ y ∈ ball c r0, ‖F ε y - v‖ ≤ M) :
    ∀ ε ∈ ball (0 : ℂ) (R0 / 2),
      (∀ y ∈ ball c r0, ‖F ε y - v‖ ≤ 2 * M / R0 * ‖ε‖) ∧
      ∀ y ∈ ball c r, ∀ y' ∈ ball c r,
        ‖F ε y - F ε y'‖ ≤ 2 * M / R0 * ‖ε‖ / (r0 - r) * ‖y - y'‖ := by
  intro ε hε
  have hK0 : 0 ≤ 2 * M / R0 * ‖ε‖ :=
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two hM0) hR0.le) (norm_nonneg ε)
  have hrr : 0 < r0 - r := by linarith
  have hεR : ε ∈ ball (0 : ℂ) R0 := by
    rw [mem_ball_zero_iff] at hε ⊢
    linarith
  refine ⟨fun y hy => (pi_norm_le_iff_of_nonneg hK0).2 fun j =>
    ft9_eps_bound h_cb F v c hR0 hF hflat hM j hy hε, fun y hy y' hy' => ?_⟩
  have hL0 : 0 ≤ 2 * M / R0 * ‖ε‖ / (r0 - r) * ‖y - y'‖ :=
    mul_nonneg (div_nonneg hK0 hrr.le) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hL0).2 fun j => ?_
  have hh : DifferentiableOn ℂ (fun w : ι → ℂ => F ε w j - v j) (ball c r0) :=
    (ft9_comp_diff F v c hF j).comp ((differentiableOn_const ε).prodMk differentiableOn_id)
      fun w hw => Set.mk_mem_prod hεR hw
  have hsub : ∀ w ∈ ball c r, ball w (r0 - r) ⊆ ball c r0 := by
    intro w hw u hu
    rw [mem_ball] at hw hu ⊢
    calc dist u c ≤ dist u w + dist w c := dist_triangle _ _ _
      _ < (r0 - r) + r := add_lt_add hu hw
      _ = r0 := by ring
  have hd : ∀ w ∈ ball c r, ‖fderiv ℂ (fun w : ι → ℂ => F ε w j - v j) w‖ ≤
      2 * M / R0 * ‖ε‖ / (r0 - r) := fun w hw =>
    h_cb (ι → ℂ) (fun w : ι → ℂ => F ε w j - v j) w (r0 - r)
      (2 * M / R0 * ‖ε‖) hrr (hh.mono (hsub w hw)) fun u hu =>
        ft9_eps_bound h_cb F v c hR0 hF hflat hM j (hsub w hw hu) hε
  have hda : ∀ w ∈ ball c r, DifferentiableAt ℂ (fun w : ι → ℂ => F ε w j - v j) w :=
    fun w hw => (hh w (hsub w hw (mem_ball_self hrr))).differentiableAt
      (isOpen_ball.mem_nhds (hsub w hw (mem_ball_self hrr)))
  have hmv := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hda hd hy' hy
  rw [sub_sub_sub_cancel_right] at hmv
  exact hmv

private theorem ft9_param_ode_near_flat
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ)
    (x0 : ℂ → ι → ℂ) (v c : ι → ℂ) {R0 r0 r M ρ : ℝ} (hR0 : 0 < R0) (hr : r < r0)
    (hM0 : 0 ≤ M) (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hflat : ∀ y ∈ ball c r0, F 0 y = v)
    (hM : ∀ ε ∈ ball (0 : ℂ) R0, ∀ y ∈ ball c r0, ‖F ε y - v‖ ≤ M)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R0)) (hc : ‖x0 0 - c‖ + ρ * ‖v‖ < r) :
    ∃ R : ℝ, 0 < R ∧ ∃ x : ℂ → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (F ε (x ε t)) t ∧ x ε t ∈ ball c r := by
  have hrr : 0 < r0 - r := by linarith
  have hK0 : 0 ≤ 2 * M / R0 := div_nonneg (mul_nonneg zero_le_two hM0) hR0.le
  have hgap : 0 < r - (‖x0 0 - c‖ + ρ * ‖v‖) := by linarith
  have hcont : ContinuousAt x0 0 :=
    ((hx0 0 (mem_ball_self hR0)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR0))).continuousAt
  obtain ⟨R1, hR1, hR1x⟩ := Metric.continuousAt_iff.1 hcont
    ((r - (‖x0 0 - c‖ + ρ * ‖v‖)) / 2) (by linarith)
  have t1 : Tendsto (fun R : ℝ => ρ * (2 * M / R0 * R)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun R : ℝ => ρ * (2 * M / R0 * R)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    have h0 := h.tendsto 0
    simp only [mul_zero] at h0
    exact h0
  have t2 : Tendsto (fun R : ℝ => ρ * (2 * M / R0 * R / (r0 - r))) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun R : ℝ => ρ * (2 * M / R0 * R / (r0 - r))) :=
      continuous_const.mul ((continuous_const.mul continuous_id).div_const (r0 - r))
    have h0 := h.tendsto 0
    simp only [mul_zero, zero_div] at h0
    exact h0
  have e1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R := self_mem_nhdsWithin
  have e2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), R < R0 / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by linarith : (0 : ℝ) < R0 / 2))
  have e3 : ∀ᶠ R in 𝓝[>] (0 : ℝ), R < R1 := nhdsWithin_le_nhds (gt_mem_nhds hR1)
  have e4 : ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ρ * (2 * M / R0 * R) < (r - (‖x0 0 - c‖ + ρ * ‖v‖)) / 2 :=
    nhdsWithin_le_nhds (t1.eventually (gt_mem_nhds (by linarith)))
  have e5 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ρ * (2 * M / R0 * R / (r0 - r)) < 1 :=
    nhdsWithin_le_nhds (t2.eventually (gt_mem_nhds one_pos))
  obtain ⟨R, hRpos, hRR0, hRR1, hRgap, hRL⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  have hsmall := ft9_field_small h_cb F v c hR0 hr hM0 hF hflat hM
  have hεR : ∀ ε ∈ ball (0 : ℂ) R, ε ∈ ball (0 : ℂ) (R0 / 2) := fun ε hε =>
    ball_subset_ball hRR0.le hε
  have hεn : ∀ ε ∈ ball (0 : ℂ) R, ‖ε‖ ≤ R := fun ε hε => (mem_ball_zero_iff.1 hε).le
  have hδ : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ‖F ε y - v‖ ≤ 2 * M / R0 * R :=
    fun ε hε y hy => ((hsmall ε (hεR ε hε)).1 y (ball_subset_ball hr.le hy)).trans
      (mul_le_mul_of_nonneg_left (hεn ε hε) hK0)
  have hL : ∀ ε ∈ ball (0 : ℂ) R, ∀ y ∈ ball c r, ∀ y' ∈ ball c r,
      ‖F ε y - F ε y'‖ ≤ 2 * M / R0 * R / (r0 - r) * ‖y - y'‖ := by
    intro ε hε y hy y' hy'
    refine ((hsmall ε (hεR ε hε)).2 y hy y' hy').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hεn ε hε) hK0) hrr.le
  have hc' : ∀ ε ∈ ball (0 : ℂ) R, ‖x0 ε - c‖ + ρ * ‖v‖ + ρ * (2 * M / R0 * R) < r := by
    intro ε hε
    have h1 : dist ε 0 < R1 := lt_of_lt_of_le (mem_ball.1 hε) hRR1.le
    have h2 := hR1x h1
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (x0 ε) (x0 0) c
    linarith
  have hR0' : R ≤ R0 := by linarith
  obtain ⟨x, hxA, hx⟩ := ft9_param_ode h_star h_ser h_osg F x0 v c (R := R) (ρ := ρ) (r := r)
    (δ := 2 * M / R0 * R) (L := 2 * M / R0 * R / (r0 - r)) hρ
    (mul_nonneg hK0 hRpos.le) (div_nonneg (mul_nonneg hK0 hRpos.le) hrr.le)
    (hF.mono (Set.prod_mono (ball_subset_ball hR0') (ball_subset_ball hr.le))) hδ hL
    (hx0.mono (ball_subset_ball hR0')) hc' hRL
  exact ⟨R, hRpos, x, hxA, fun ε hε => ⟨(hx ε hε).1, fun t ht =>
    ⟨((hx ε hε).2 t ht).1, ((hx ε hε).2 t ht).2.2⟩⟩⟩

private theorem ft9_param_ode_near_flat_cpt_proof
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ)
    (x0 : ℂ → ι → ℂ) (v c : ι → ℂ) {R0 r0 r ρ : ℝ} (hR0 : 0 < R0) (hr : r < r0) (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hflat : ∀ y ∈ ball c r0, F 0 y = v)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R0)) (hc : ‖x0 0 - c‖ + ρ * ‖v‖ < r) :
    ∃ R : ℝ, 0 < R ∧ ∃ x : ℂ → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (F ε (x ε t)) t ∧ x ε t ∈ ball c r := by
  have hR2 : (0 : ℝ) < R0 / 2 := by linarith
  have hr1 : r < (r + r0) / 2 := by linarith
  have hr1' : (r + r0) / 2 < r0 := by linarith
  have hsub : closedBall (0 : ℂ) (R0 / 2) ×ˢ closedBall c ((r + r0) / 2) ⊆
      ball (0 : ℂ) R0 ×ˢ ball c r0 :=
    Set.prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball hr1')
  have hK : IsCompact (closedBall (0 : ℂ) (R0 / 2) ×ˢ closedBall c ((r + r0) / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun q : ℂ × (ι → ℂ) => F q.1 q.2 - v)
      (closedBall (0 : ℂ) (R0 / 2) ×ˢ closedBall c ((r + r0) / 2)) :=
    ((hF.mono hsub).sub_const v).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hM : ∀ ε ∈ ball (0 : ℂ) (R0 / 2), ∀ y ∈ ball c ((r + r0) / 2),
      ‖F ε y - v‖ ≤ max C 0 := fun ε hε y hy =>
    (hC (ε, y) (Set.mk_mem_prod (ball_subset_closedBall hε) (ball_subset_closedBall hy))).trans
      (le_max_left _ _)
  exact ft9_param_ode_near_flat h_star h_ser h_osg h_cb F x0 v c hR2 hr1 (le_max_right _ _) hρ
    (hF.mono (Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball hr1'.le)))
    (fun y hy => hflat y (ball_subset_ball hr1'.le hy)) hM
    (hx0.mono (ball_subset_ball (by linarith))) hc

private theorem ft9_prod_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type}
    (s : Finset κ) (f : κ → E → ℂ) {D : Set E} (h : ∀ i ∈ s, DifferentiableOn ℂ (f i) D) :
    DifferentiableOn ℂ (fun q => ∏ i ∈ s, f i q) D := by
  have h1 : DifferentiableOn ℂ (∏ i ∈ s, f i) D :=
    Finset.prod_induction f (fun φ : E → ℂ => DifferentiableOn ℂ φ D)
      (fun a b ha hb => ha.mul hb) (differentiableOn_const 1) h
  have e : (fun q => ∏ i ∈ s, f i q) = ∏ i ∈ s, f i := funext fun q => by simp
  rw [e]
  exact h1

private theorem ft9_det_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : E → Matrix κ κ ℂ) {D : Set E}
    (h : ∀ a b, DifferentiableOn ℂ (fun q => A q a b) D) :
    DifferentiableOn ℂ (fun q => (A q).det) D := by
  have e : (fun q => (A q).det) = fun q => ∑ σ : Equiv.Perm κ,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A q (σ i) i :=
    funext fun q => Matrix.det_apply' (A q)
  rw [e]
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
      (ft9_prod_diff Finset.univ (fun i q => A q (σ i) i) fun i _ => h (σ i) i)

private theorem ft9_inv_entry_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : Type} [Fintype κ] [DecidableEq κ] (A : E → Matrix κ κ ℂ) {D : Set E}
    (h : ∀ a b, DifferentiableOn ℂ (fun q => A q a b) D) (hdet : ∀ q ∈ D, (A q).det ≠ 0)
    (k j : κ) : DifferentiableOn ℂ (fun q => (A q)⁻¹ k j) D := by
  have e : (fun q => (A q)⁻¹ k j) =
      fun q => ((A q).det)⁻¹ * ((A q).updateRow j (Pi.single k 1)).det := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_apply]
  have hU : ∀ a b, DifferentiableOn ℂ (fun q => (A q).updateRow j (Pi.single k 1) a b) D := by
    intro a b
    by_cases hab : a = j
    · have e2 : (fun q => (A q).updateRow j (Pi.single k 1) a b) =
          fun _ => (Pi.single k (1 : ℂ) : κ → ℂ) b := by
        funext q
        rw [hab, Matrix.updateRow_self]
      rw [e2]
      exact differentiableOn_const _
    · have e2 : (fun q => (A q).updateRow j (Pi.single k 1) a b) = fun q => A q a b := by
        funext q
        rw [Matrix.updateRow_ne hab]
      rw [e2]
      exact h a b
  rw [e]
  exact ((ft9_det_diff A h).inv hdet).mul
    (ft9_det_diff (fun q => (A q).updateRow j (Pi.single k 1)) hU)

private theorem ft9_partial_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : ℂ × E → ℂ) (q : ℂ × E) (hG : DifferentiableAt ℂ G q) (w : E) :
    fderiv ℂ (fun y => G (q.1, y)) q.2 w = fderiv ℂ G q (0, w) := by
  have h : HasFDerivAt (fun y => G (q.1, y))
      ((fderiv ℂ G q).comp (ContinuousLinearMap.inr ℂ ℂ E)) q.2 :=
    hG.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private theorem ft9_cov_diff (h_part : T_holo_partial_differentiable)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (G : ℂ × E → ℂ) {D : Set (ℂ × E)} (hD : IsOpen D)
    (hG : DifferentiableOn ℂ G D) (w : E) :
    DifferentiableOn ℂ (fun q : ℂ × E => fderiv ℂ (fun y => G (q.1, y)) q.2 w) D :=
  (h_part (ℂ × E) D G ((0 : ℂ), w) hD hG).congr fun q hq =>
    ft9_partial_eq G q (hG.differentiableAt (hD.mem_nhds hq)) w

private theorem ft9_clm_expand (Lf : MPt →L[ℂ] ℂ) (v : MPt) :
    Lf v = v ⬝ᵥ fun j => Lf (Pi.single j 1) := by
  have hv : v = ∑ j : FixedTangent.Index, v j • (Pi.single j (1 : ℂ) : MPt) := by
    funext b
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]

private theorem ft9_velocity_of_inverse (m : Matrix FixedTangent.Index FixedTangent.Index ℂ)
    (hm : mᵀ = m) (hdet : m.det ≠ 0) (Lf : MPt →L[ℂ] ℂ) (w : MPt) :
    metricPair m (m⁻¹ *ᵥ fun j => Lf (Pi.single j 1)) w = Lf w := by
  rw [metricPair, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hm, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec, dotProduct_comm]
  exact (ft9_clm_expand Lf w).symm

private theorem ft9_rayField_diff (h_part : T_holo_partial_differentiable)
    (aux : ℂ → CoordinateFields.MetricField)
    (g : ℂ → MPt → K5Dir → ℂ) (θ : K5Dir) {D : Set (ℂ × MPt)} (hD : IsOpen D)
    (hg : DifferentiableOn ℂ (fun q : ℂ × MPt => g q.1 q.2 θ) D)
    (ha : ∀ a b : FixedTangent.Index, DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) D)
    (hdet : ∀ q ∈ D, (aux q.1 q.2).det ≠ 0) :
    DifferentiableOn ℂ (fun q : ℂ × MPt => ft9RayFieldOf (aux q.1) (g q.1) θ q.2) D := by
  refine differentiableOn_pi.2 fun k => ?_
  have e : (fun q : ℂ × MPt => ft9RayFieldOf (aux q.1) (g q.1) θ q.2 k) = fun q =>
      ∑ j : FixedTangent.Index, (aux q.1 q.2)⁻¹ k j *
        fderiv ℂ (fun y' => g q.1 y' θ) q.2 (Pi.single j 1) := rfl
  rw [e]
  exact DifferentiableOn.fun_sum fun j _ =>
    (ft9_inv_entry_diff (fun q : ℂ × MPt => aux q.1 q.2) ha hdet k j).mul
      (ft9_cov_diff h_part (fun p : ℂ × MPt => g p.1 p.2 θ) hD hg (Pi.single j 1))

private theorem ft9_ray_analytic_proof
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    (h_part : T_holo_partial_differentiable)
    (aux : ℂ → CoordinateFields.MetricField) (g : ℂ → MPt → K5Dir → ℂ)
    (θ : K5Dir) (x0 : ℂ → MPt) (c : MPt) (m0 : Matrix FixedTangent.Index FixedTangent.Index ℂ)
    (ℓ : MPt →L[ℂ] ℂ) {R0 r0 r ρ : ℝ} (hR0 : 0 < R0) (hr : r < r0) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ (fun q : ℂ × MPt => g q.1 q.2 θ) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (ha : ∀ a b : FixedTangent.Index,
      DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hdet : ∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0)
    (hsym : ∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2)
    (haux0 : ∀ y ∈ ball c r0, aux 0 y = m0)
    (hg0 : ∀ y ∈ ball c r0, fderiv ℂ (fun y' => g 0 y' θ) y = ℓ)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R0))
    (hc : ‖x0 0 - c‖ + ρ * ‖m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)‖ < r) :
    ∃ R : ℝ, 0 < R ∧ ∃ x : ℂ → ℂ → MPt,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => x p.1 p.2) (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (ft9RayFieldOf (aux ε) (g ε) θ (x ε t)) t ∧ x ε t ∈ ball c r ∧
        ∀ w : MPt, metricPair (aux ε (x ε t)) (deriv (x ε) t) w =
          fderiv ℂ (fun y => g ε y θ) (x ε t) w := by
  have hD : IsOpen (ball (0 : ℂ) R0 ×ˢ ball c r0) := isOpen_ball.prod isOpen_ball
  have hF := ft9_rayField_diff h_part aux g θ hD hg ha hdet
  have hflat : ∀ y ∈ ball c r0, ft9RayFieldOf (aux 0) (g 0) θ y =
      m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1) := by
    intro y hy
    show (aux 0 y)⁻¹ *ᵥ (fun j => fderiv ℂ (fun y' => g 0 y' θ) y (Pi.single j 1)) = _
    rw [haux0 y hy, hg0 y hy]
  obtain ⟨R, hR, x, hxA, hx⟩ := ft9_param_ode_near_flat_cpt_proof h_star h_ser h_osg h_cb
    (fun ε y => ft9RayFieldOf (aux ε) (g ε) θ y) x0 (m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)) c
    hR0 hr hρ hF hflat hx0 hc
  have hR' : 0 < min R R0 := lt_min hR hR0
  refine ⟨min R R0, hR', x, hxA.mono (Set.prod_mono (ball_subset_ball (min_le_left _ _))
    subset_rfl), fun ε hε => ?_⟩
  have hεR : ε ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_left _ _) hε
  have hεR0 : ε ∈ ball (0 : ℂ) R0 := ball_subset_ball (min_le_right _ _) hε
  refine ⟨(hx ε hεR).1, fun t ht => ?_⟩
  obtain ⟨hD', hm⟩ := (hx ε hεR).2 t ht
  have hq : ((ε, x ε t) : ℂ × MPt) ∈ ball (0 : ℂ) R0 ×ˢ ball c r0 :=
    Set.mk_mem_prod hεR0 (ball_subset_ball hr.le hm)
  refine ⟨hD', hm, fun w => ?_⟩
  rw [hD'.deriv]
  exact ft9_velocity_of_inverse (aux ε (x ε t)) (hsym _ hq) (hdet _ hq)
    (fderiv ℂ (fun y => g ε y θ) (x ε t)) w

theorem S_5_ft9_ode_v1_v3
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    (h_part : T_holo_partial_differentiable) :
    T_5_ft9_ode_v1 :=
  ⟨ft9_param_ode_near_flat_cpt_proof h_star h_ser h_osg h_cb,
   ft9_ray_analytic_proof h_star h_ser h_osg h_cb h_part⟩

end ProjectiveTwistorEinsteinGerms.Cards
