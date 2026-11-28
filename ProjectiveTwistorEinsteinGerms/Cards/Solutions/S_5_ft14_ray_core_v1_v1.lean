module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_ray_core_v1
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
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_ft14_ray_core_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Finset Metric Filter FixedTangent Matrix
open scoped Topology

private theorem ft10p_prim_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem ft10p_star {Q : Type} {U : Set Q} {ρ : ℝ} (p : Q × ℂ) (hp : p ∈ U ×ˢ ball (0 : ℂ) ρ)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    (p.1, (σ : ℂ) * p.2) ∈ U ×ˢ ball (0 : ℂ) ρ := by
  refine Set.mk_mem_prod (Set.mem_prod.1 hp).1 ?_
  have h2 : ‖p.2‖ < ρ := mem_ball_zero_iff.1 (Set.mem_prod.1 hp).2
  have hs : ‖(σ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hσ.1]
    exact hσ.2
  rw [mem_ball_zero_iff, norm_mul]
  calc ‖(σ : ℂ)‖ * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ < ρ := by rw [one_mul]; exact h2

private theorem ft10p_hasDerivAt_pi {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {φ' : ι → ℂ}
    {x : ℂ} : HasDerivAt φ φ' x ↔ ∀ i, HasDerivAt (fun x => φ x i) (φ' i) x :=
  hasFDerivAtFilter_pi'

private def ft10pTPrim {Q : Type} {ι : Type} (h : Q × ℂ → ι → ℂ) (p : Q × ℂ) : ι → ℂ :=
  fun j => ∫ s in (0 : ℝ)..1, p.2 * h (p.1, (s : ℂ) * p.2) j

private theorem ft10p_tprim_spec (h_star : T_holo_star_primitive)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {ι : Type} [Fintype ι] {U : Set Q} (hU : IsOpen U) {ρ : ℝ}
    (h : Q × ℂ → ι → ℂ) (hh : DifferentiableOn ℂ h (U ×ˢ ball (0 : ℂ) ρ)) :
    DifferentiableOn ℂ (ft10pTPrim h) (U ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ,
        HasDerivAt (fun τ => ft10pTPrim h (p.1, τ)) (h p) p.2 := by
  have hj := fun j : ι => h_star Q (U ×ˢ ball (0 : ℂ) ρ)
    (fun p => h p j) (hU.prod isOpen_ball) ft10p_star (differentiableOn_pi.1 hh j)
  refine ⟨differentiableOn_pi.2 fun j => (hj j).1, fun p hp => ft10p_hasDerivAt_pi.2 fun j => ?_⟩
  exact (hj j).2 p hp

private theorem ft10p_tprim_zero {Q : Type} {ι : Type} (h : Q × ℂ → ι → ℂ) (ε : Q) :
    ft10pTPrim h (ε, 0) = 0 := by
  funext j
  simp [ft10pTPrim]

private theorem ft10p_tprim_bound (h_star : T_holo_star_primitive)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {ι : Type} [Fintype ι] {U : Set Q} (hU : IsOpen U)
    {ρ B : ℝ} (h : Q × ℂ → ι → ℂ)
    (hh : DifferentiableOn ℂ h (U ×ˢ ball (0 : ℂ) ρ))
    (hB : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ‖h p‖ ≤ B)
    {p : Q × ℂ} (hp : p ∈ U ×ˢ ball (0 : ℂ) ρ) : ‖ft10pTPrim h p‖ ≤ ρ * B := by
  have hε : p.1 ∈ U := (Set.mem_prod.1 hp).1
  have hmem : ∀ τ ∈ ball (0 : ℂ) ρ, ((p.1, τ) : Q × ℂ) ∈ U ×ˢ ball (0 : ℂ) ρ :=
    fun τ hτ => Set.mk_mem_prod hε hτ
  exact ft10p_prim_bound (P := fun τ => ft10pTPrim h (p.1, τ)) (h := fun τ => h (p.1, τ))
    (ft10p_tprim_zero h p.1) (fun τ hτ => (ft10p_tprim_spec h_star hU h hh).2 _ (hmem τ hτ))
    (fun τ hτ => hB _ (hmem τ hτ)) (Set.mem_prod.1 hp).2

private def ft10pPicard {Q : Type} {ι : Type} (F : Q → (ι → ℂ) → ι → ℂ) (x0 v : Q → ι → ℂ) :
    ℕ → Q × ℂ → ι → ℂ
  | 0 => fun p => x0 p.1 + p.2 • v p.1
  | n + 1 => fun p => x0 p.1 + p.2 • v p.1 +
      ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) p

private theorem ft10p_picard_zero_eq {Q : Type} {ι : Type} (F : Q → (ι → ℂ) → ι → ℂ)
    (x0 v : Q → ι → ℂ) (p : Q × ℂ) : ft10pPicard F x0 v 0 p = x0 p.1 + p.2 • v p.1 := rfl

private theorem ft10p_picard_succ {Q : Type} {ι : Type} (F : Q → (ι → ℂ) → ι → ℂ)
    (x0 v : Q → ι → ℂ) (n : ℕ) (p : Q × ℂ) :
    ft10pPicard F x0 v (n + 1) p =
      x0 p.1 + p.2 • v p.1 + ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) p :=
  rfl

private theorem ft10p_mem {Q : Type} {ι : Type} [Fintype ι] {x0 v : Q → ι → ℂ} {c : ι → ℂ}
    {U : Set Q} {ρ δ r : ℝ}
    (hc : ∀ ε ∈ U, ‖x0 ε - c‖ + ρ * ‖v ε‖ + ρ * δ < r) {p : Q × ℂ}
    (hp : p ∈ U ×ˢ ball (0 : ℂ) ρ) {y : ι → ℂ}
    (hy : ‖y - (x0 p.1 + p.2 • v p.1)‖ ≤ ρ * δ) : y ∈ ball c r := by
  rw [mem_ball, dist_eq_norm]
  have ht : ‖p.2‖ < ρ := mem_ball_zero_iff.1 (Set.mem_prod.1 hp).2
  have h1 : ‖p.2 • v p.1‖ ≤ ρ * ‖v p.1‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  have e : y - c = (y - (x0 p.1 + p.2 • v p.1)) + (x0 p.1 - c) + p.2 • v p.1 := by abel
  have h2 := hc p.1 (Set.mem_prod.1 hp).1
  calc ‖y - c‖ = ‖(y - (x0 p.1 + p.2 • v p.1)) + (x0 p.1 - c) + p.2 • v p.1‖ := by rw [e]
    _ ≤ ‖(y - (x0 p.1 + p.2 • v p.1)) + (x0 p.1 - c)‖ + ‖p.2 • v p.1‖ := norm_add_le _ _
    _ ≤ ‖y - (x0 p.1 + p.2 • v p.1)‖ + ‖x0 p.1 - c‖ + ‖p.2 • v p.1‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < r := by linarith

private theorem ft10p_inv (h_star : T_holo_star_primitive)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {ι : Type} [Fintype ι] (F : Q → (ι → ℂ) → ι → ℂ) (x0 v : Q → ι → ℂ)
    (c : ι → ℂ) {U : Set Q} (hU : IsOpen U) {ρ r δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hF : DifferentiableOn ℂ (fun q : Q × (ι → ℂ) => F q.1 q.2) (U ×ˢ ball c r))
    (hv : DifferentiableOn ℂ v U)
    (hδ : ∀ ε ∈ U, ∀ y ∈ ball c r, ‖F ε y - v ε‖ ≤ δ)
    (hx0 : DifferentiableOn ℂ x0 U)
    (hc : ∀ ε ∈ U, ‖x0 ε - c‖ + ρ * ‖v ε‖ + ρ * δ < r) (n : ℕ) :
    DifferentiableOn ℂ (ft10pPicard F x0 v n) (U ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ,
        ‖ft10pPicard F x0 v n p - (x0 p.1 + p.2 • v p.1)‖ ≤ ρ * δ := by
  have hfst : Set.MapsTo (fun p : Q × ℂ => p.1) (U ×ˢ ball (0 : ℂ) ρ) U :=
    fun p hp => (Set.mem_prod.1 hp).1
  have hvf : DifferentiableOn ℂ (fun p : Q × ℂ => v p.1) (U ×ˢ ball (0 : ℂ) ρ) :=
    hv.comp differentiableOn_fst hfst
  have hbase : DifferentiableOn ℂ (fun p : Q × ℂ => x0 p.1 + p.2 • v p.1)
      (U ×ˢ ball (0 : ℂ) ρ) :=
    (hx0.comp differentiableOn_fst hfst).add (differentiableOn_snd.smul hvf)
  induction n with
  | zero =>
    refine ⟨hbase, fun p _ => ?_⟩
    rw [ft10p_picard_zero_eq, sub_self, norm_zero]
    exact mul_nonneg hρ.le hδ0
  | succ n ih =>
    obtain ⟨hd, hb⟩ := ih
    have hmap : Set.MapsTo (fun p : Q × ℂ => (p.1, ft10pPicard F x0 v n p))
        (U ×ˢ ball (0 : ℂ) ρ) (U ×ˢ ball c r) := fun p hp =>
      Set.mk_mem_prod (Set.mem_prod.1 hp).1 (ft10p_mem hc hp (hb p hp))
    have hh : DifferentiableOn ℂ (fun q : Q × ℂ => F q.1 (ft10pPicard F x0 v n q) - v q.1)
        (U ×ˢ ball (0 : ℂ) ρ) :=
      (hF.comp (differentiableOn_fst.prodMk hd) hmap).sub hvf
    have hδ' : ∀ q ∈ U ×ˢ ball (0 : ℂ) ρ,
        ‖F q.1 (ft10pPicard F x0 v n q) - v q.1‖ ≤ δ := fun q hq =>
      hδ q.1 (Set.mem_prod.1 hq).1 _ (ft10p_mem hc hq (hb q hq))
    have hsucc : ft10pPicard F x0 v (n + 1) = fun p => x0 p.1 + p.2 • v p.1 +
        ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) p :=
      funext fun p => ft10p_picard_succ F x0 v n p
    refine ⟨?_, fun p hp => ?_⟩
    · rw [hsucc]
      exact hbase.add (ft10p_tprim_spec h_star hU _ hh).1
    · rw [ft10p_picard_succ, add_sub_cancel_left]
      exact ft10p_tprim_bound h_star hU _ hh hδ' hp

private theorem ft10p_field (h_star : T_holo_star_primitive)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {ι : Type} [Fintype ι] (F : Q → (ι → ℂ) → ι → ℂ) (x0 v : Q → ι → ℂ)
    (c : ι → ℂ) {U : Set Q} (hU : IsOpen U) {ρ r δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hF : DifferentiableOn ℂ (fun q : Q × (ι → ℂ) => F q.1 q.2) (U ×ˢ ball c r))
    (hv : DifferentiableOn ℂ v U)
    (hδ : ∀ ε ∈ U, ∀ y ∈ ball c r, ‖F ε y - v ε‖ ≤ δ)
    (hx0 : DifferentiableOn ℂ x0 U)
    (hc : ∀ ε ∈ U, ‖x0 ε - c‖ + ρ * ‖v ε‖ + ρ * δ < r) (n : ℕ) :
    DifferentiableOn ℂ (fun q : Q × ℂ => F q.1 (ft10pPicard F x0 v n q) - v q.1)
        (U ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ q ∈ U ×ˢ ball (0 : ℂ) ρ, ft10pPicard F x0 v n q ∈ ball c r := by
  obtain ⟨hd, hb⟩ := ft10p_inv h_star F x0 v c hU hρ hδ0 hF hv hδ hx0 hc n
  have hfst : Set.MapsTo (fun p : Q × ℂ => p.1) (U ×ˢ ball (0 : ℂ) ρ) U :=
    fun p hp => (Set.mem_prod.1 hp).1
  have hmap : Set.MapsTo (fun p : Q × ℂ => (p.1, ft10pPicard F x0 v n p))
      (U ×ˢ ball (0 : ℂ) ρ) (U ×ˢ ball c r) := fun p hp =>
    Set.mk_mem_prod (Set.mem_prod.1 hp).1 (ft10p_mem hc hp (hb p hp))
  exact ⟨(hF.comp (differentiableOn_fst.prodMk hd) hmap).sub (hv.comp differentiableOn_fst hfst),
    fun q hq => ft10p_mem hc hq (hb q hq)⟩

private theorem ft10p_diff (h_star : T_holo_star_primitive)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {ι : Type} [Fintype ι] (F : Q → (ι → ℂ) → ι → ℂ) (x0 v : Q → ι → ℂ)
    (c : ι → ℂ) {U : Set Q} (hU : IsOpen U) {ρ r δ L : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hL0 : 0 ≤ L)
    (hF : DifferentiableOn ℂ (fun q : Q × (ι → ℂ) => F q.1 q.2) (U ×ˢ ball c r))
    (hv : DifferentiableOn ℂ v U)
    (hδ : ∀ ε ∈ U, ∀ y ∈ ball c r, ‖F ε y - v ε‖ ≤ δ)
    (hL : ∀ ε ∈ U, ∀ y ∈ ball c r, ∀ y' ∈ ball c r, ‖F ε y - F ε y'‖ ≤ L * ‖y - y'‖)
    (hx0 : DifferentiableOn ℂ x0 U)
    (hc : ∀ ε ∈ U, ‖x0 ε - c‖ + ρ * ‖v ε‖ + ρ * δ < r) (n : ℕ) :
    ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ,
      ‖ft10pPicard F x0 v (n + 1) p - ft10pPicard F x0 v n p‖ ≤ ρ * δ * (ρ * L) ^ n := by
  have hfield := ft10p_field h_star F x0 v c hU hρ hδ0 hF hv hδ hx0 hc
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, mul_one, ft10p_picard_succ, ft10p_picard_zero_eq, add_sub_cancel_left]
    exact ft10p_tprim_bound h_star hU _ (hfield 0).1 (fun q hq => hδ q.1 (Set.mem_prod.1 hq).1 _
      ((hfield 0).2 q hq)) hp
  | succ n ih =>
    intro p hp
    rw [ft10p_picard_succ F x0 v (n + 1) p, ft10p_picard_succ F x0 v n p,
      add_sub_add_left_eq_sub]
    have hε : p.1 ∈ U := (Set.mem_prod.1 hp).1
    have hmem : ∀ τ ∈ ball (0 : ℂ) ρ, ((p.1, τ) : Q × ℂ) ∈ U ×ˢ ball (0 : ℂ) ρ :=
      fun τ hτ => Set.mk_mem_prod hε hτ
    have hQ0 : ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v (n + 1) q) - v q.1) (p.1, 0) -
        ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) (p.1, 0) = 0 := by
      rw [ft10p_tprim_zero, ft10p_tprim_zero, sub_zero]
    have hQ : ∀ τ ∈ ball (0 : ℂ) ρ, HasDerivAt
        (fun τ => ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v (n + 1) q) - v q.1) (p.1, τ) -
          ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) (p.1, τ))
        ((F p.1 (ft10pPicard F x0 v (n + 1) (p.1, τ)) - v p.1) -
          (F p.1 (ft10pPicard F x0 v n (p.1, τ)) - v p.1)) τ := fun τ hτ =>
      ((ft10p_tprim_spec h_star hU _ (hfield (n + 1)).1).2 _ (hmem τ hτ)).sub
        ((ft10p_tprim_spec h_star hU _ (hfield n).1).2 _ (hmem τ hτ))
    have hB : ∀ τ ∈ ball (0 : ℂ) ρ, ‖(F p.1 (ft10pPicard F x0 v (n + 1) (p.1, τ)) - v p.1) -
        (F p.1 (ft10pPicard F x0 v n (p.1, τ)) - v p.1)‖ ≤ L * (ρ * δ * (ρ * L) ^ n) := by
      intro τ hτ
      rw [sub_sub_sub_cancel_right]
      exact (hL p.1 hε _ ((hfield (n + 1)).2 _ (hmem τ hτ)) _
        ((hfield n).2 _ (hmem τ hτ))).trans (mul_le_mul_of_nonneg_left (ih _ (hmem τ hτ)) hL0)
    have hb := ft10p_prim_bound
      (P := fun τ => ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v (n + 1) q) - v q.1) (p.1, τ) -
          ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) (p.1, τ))
      (h := fun τ => (F p.1 (ft10pPicard F x0 v (n + 1) (p.1, τ)) - v p.1) -
          (F p.1 (ft10pPicard F x0 v n (p.1, τ)) - v p.1))
      hQ0 hQ hB (Set.mem_prod.1 hp).2
    refine le_of_le_of_eq hb ?_
    ring

private theorem ft10p_picard_at_zero {Q : Type} {ι : Type} (F : Q → (ι → ℂ) → ι → ℂ)
    (x0 v : Q → ι → ℂ) (ε : Q) (n : ℕ) : ft10pPicard F x0 v n (ε, 0) = x0 ε := by
  cases n with
  | zero => rw [ft10p_picard_zero_eq]; simp
  | succ n => rw [ft10p_picard_succ, ft10p_tprim_zero]; simp

private def ft10pLim {Q : Type} {ι : Type} (F : Q → (ι → ℂ) → ι → ℂ) (x0 v : Q → ι → ℂ)
    (p : Q × ℂ) : ι → ℂ := fun j =>
  ft10pPicard F x0 v 0 p j + ∑' n, (ft10pPicard F x0 v (n + 1) p j - ft10pPicard F x0 v n p j)

private theorem ft10_param_ode
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    {ι : Type} [Fintype ι] (F : Q → (ι → ℂ) → ι → ℂ) (x0 v : Q → ι → ℂ)
    (c : ι → ℂ) {U : Set Q} (hU : IsOpen U) {ρ r δ L : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hL0 : 0 ≤ L)
    (hF : DifferentiableOn ℂ (fun q : Q × (ι → ℂ) => F q.1 q.2) (U ×ˢ ball c r))
    (hv : DifferentiableOn ℂ v U)
    (hδ : ∀ ε ∈ U, ∀ y ∈ ball c r, ‖F ε y - v ε‖ ≤ δ)
    (hL : ∀ ε ∈ U, ∀ y ∈ ball c r, ∀ y' ∈ ball c r, ‖F ε y - F ε y'‖ ≤ L * ‖y - y'‖)
    (hx0 : DifferentiableOn ℂ x0 U)
    (hc : ∀ ε ∈ U, ‖x0 ε - c‖ + ρ * ‖v ε‖ + ρ * δ < r) (hr : ρ * L < 1) :
    ∃ x : Q → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : Q × ℂ => x p.1 p.2) (U ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ U, x ε 0 = x0 ε ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x ε) (F ε (x ε t)) t ∧ ‖x ε t - (x0 ε + t • v ε)‖ ≤ ρ * δ ∧
          x ε t ∈ ball c r := by
  have hΩ : IsOpen (U ×ˢ ball (0 : ℂ) ρ) := hU.prod isOpen_ball
  have inv := ft10p_inv h_star F x0 v c hU hρ hδ0 hF hv hδ hx0 hc
  have hfield := ft10p_field h_star F x0 v c hU hρ hδ0 hF hv hδ hx0 hc
  have hdiff := ft10p_diff h_star F x0 v c hU hρ hδ0 hL0 hF hv hδ hL hx0 hc
  have hr0 : 0 ≤ ρ * L := mul_nonneg hρ.le hL0
  have hgeo : Summable fun n : ℕ => ρ * δ * (ρ * L) ^ n :=
    (summable_geometric_of_lt_one hr0 hr).mul_left (ρ * δ)
  have hcb : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ∀ (n : ℕ) (j : ι),
      ‖ft10pPicard F x0 v (n + 1) p j - ft10pPicard F x0 v n p j‖ ≤ ρ * δ * (ρ * L) ^ n :=
    fun p hp n j =>
      (norm_le_pi_norm (ft10pPicard F x0 v (n + 1) p - ft10pPicard F x0 v n p) j).trans
        (hdiff n p hp)
  have hsum : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ∀ j : ι,
      HasSum (fun n => ft10pPicard F x0 v (n + 1) p j - ft10pPicard F x0 v n p j)
        (∑' n, (ft10pPicard F x0 v (n + 1) p j - ft10pPicard F x0 v n p j)) := fun p hp j =>
    (Summable.of_norm_bounded hgeo fun n => hcb p hp n j).hasSum
  have hlim : ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ,
      Tendsto (fun n => ft10pPicard F x0 v n p) atTop (𝓝 (ft10pLim F x0 v p)) := by
    intro p hp
    rw [tendsto_pi_nhds]
    intro j
    have h1 := ((hsum p hp j).tendsto_sum_nat).const_add (ft10pPicard F x0 v 0 p j)
    refine h1.congr fun n => ?_
    have e := Finset.sum_range_sub (fun k => ft10pPicard F x0 v k p j) n
    linear_combination e
  have hloc : ∀ j : ι, ∀ p ∈ U ×ˢ ball (0 : ℂ) ρ, ∃ e : ℝ, 0 < e ∧
      ball p e ⊆ U ×ˢ ball (0 : ℂ) ρ ∧ ∃ u : ℕ → ℝ, Summable u ∧
        ∀ n, ∀ y ∈ ball p e,
          ‖ft10pPicard F x0 v (n + 1) y j - ft10pPicard F x0 v n y j‖ ≤ u n := by
    intro j p hp
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hΩ p hp
    exact ⟨e, he, hsub, fun n => ρ * δ * (ρ * L) ^ n, hgeo, fun n y hy => hcb y (hsub hy) n j⟩
  have hcompDiff : ∀ j : ι,
      DifferentiableOn ℂ (fun p => ft10pLim F x0 v p j) (U ×ˢ ball (0 : ℂ) ρ) := by
    intro j
    have hs := h_ser (Q × ℂ) ℕ (U ×ˢ ball (0 : ℂ) ρ)
      (fun n p => ft10pPicard F x0 v (n + 1) p j - ft10pPicard F x0 v n p j) hΩ
      (fun n => (differentiableOn_pi.1 (inv (n + 1)).1 j).sub
        (differentiableOn_pi.1 (inv n).1 j)) (hloc j)
    exact (differentiableOn_pi.1 (inv 0).1 j).add hs.1
  have hAn : AnalyticOnNhd ℂ (fun p : Q × ℂ => ft10pLim F x0 v p)
      (U ×ˢ ball (0 : ℂ) ρ) := fun p hp =>
    AnalyticAt.pi (f := fun j p => ft10pLim F x0 v p j) fun j =>
      h_osg (Q × ℂ) (U ×ˢ ball (0 : ℂ) ρ) (fun p => ft10pLim F x0 v p j) hΩ
        (hcompDiff j) p hp
  refine ⟨fun ε t => ft10pLim F x0 v (ε, t), hAn, fun ε hε => ?_⟩
  have hm : ∀ t ∈ ball (0 : ℂ) ρ, ((ε, t) : Q × ℂ) ∈ U ×ˢ ball (0 : ℂ) ρ :=
    fun t ht => Set.mk_mem_prod hε ht
  have hu : ∀ t ∈ ball (0 : ℂ) ρ, ∀ n, dist (ft10pPicard F x0 v n (ε, t))
      (ft10pPicard F x0 v (n + 1) (ε, t)) ≤ ρ * δ * (ρ * L) ^ n := fun t ht n => by
    rw [dist_comm, dist_eq_norm]
    exact hdiff n _ (hm t ht)
  have hclose : ∀ t ∈ ball (0 : ℂ) ρ, ∀ n,
      ‖ft10pPicard F x0 v n (ε, t) - ft10pLim F x0 v (ε, t)‖ ≤
        ρ * δ * (ρ * L) ^ n / (1 - ρ * L) := fun t ht n => by
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto _ _ hr (hu t ht) (hlim _ (hm t ht)) n
  have hxb : ∀ t ∈ ball (0 : ℂ) ρ, ‖ft10pLim F x0 v (ε, t) - (x0 ε + t • v ε)‖ ≤ ρ * δ :=
    fun t ht => le_of_tendsto' (((hlim _ (hm t ht)).sub_const (x0 ε + t • v ε)).norm)
      fun n => (inv n).2 _ (hm t ht)
  have hxm : ∀ t ∈ ball (0 : ℂ) ρ, ft10pLim F x0 v (ε, t) ∈ ball c r := fun t ht =>
    ft10p_mem hc (hm t ht) (hxb t ht)
  have hc0 : Tendsto (fun n : ℕ => L * (ρ * δ * (ρ * L) ^ n / (1 - ρ * L))) atTop (𝓝 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul (ρ * δ)).div_const
      (1 - ρ * L)).const_mul L
    rw [mul_zero, zero_div, mul_zero] at h
    exact h
  have hunif : TendstoUniformlyOn (fun n t => F ε (ft10pPicard F x0 v n (ε, t)))
      (fun t => F ε (ft10pLim F x0 v (ε, t))) atTop (ball (0 : ℂ) ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [hc0.eventually (gt_mem_nhds he)] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ((hL ε hε _ ((hfield n).2 _ (hm t ht)) _ (hxm t ht)).trans
      (mul_le_mul_of_nonneg_left (hclose t ht n) hL0)) hn
  have hder : ∀ n, ∀ t ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun τ => ft10pPicard F x0 v (n + 1) (ε, τ))
        (F ε (ft10pPicard F x0 v n (ε, t))) t := by
    intro n t ht
    have hP := (ft10p_tprim_spec h_star hU _ (hfield n).1).2 _ (hm t ht)
    have hD := ((hasDerivAt_const t (x0 ε)).add ((hasDerivAt_id' t).smul_const (v ε))).add hP
    have e : (fun τ => ft10pPicard F x0 v (n + 1) (ε, τ)) = fun τ => x0 ε + τ • v ε +
        ft10pTPrim (fun q => F q.1 (ft10pPicard F x0 v n q) - v q.1) (ε, τ) :=
      funext fun τ => ft10p_picard_succ F x0 v n (ε, τ)
    rw [e]
    exact hD.congr_deriv (by simp)
  refine ⟨?_, fun t ht => ⟨?_, hxb t ht, hxm t ht⟩⟩
  · have h0 := hlim _ (hm 0 (mem_ball_self hρ))
    have hc' : Tendsto (fun n => ft10pPicard F x0 v n (ε, 0)) atTop (𝓝 (x0 ε)) := by
      have e : (fun n => ft10pPicard F x0 v n (ε, 0)) = fun _ => x0 ε :=
        funext fun n => ft10p_picard_at_zero F x0 v ε n
      rw [e]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h0 hc'
  · exact hasDerivAt_of_tendstoUniformlyOn (f := fun n τ => ft10pPicard F x0 v (n + 1) (ε, τ))
      (g := fun τ => ft10pLim F x0 v (ε, τ)) isOpen_ball hunif
      (Eventually.of_forall fun n w hw => hder n w hw)
      (fun w hw => (hlim _ (hm w hw)).comp (tendsto_add_atTop_nat 1)) ht

private theorem ft10s_comp_diff {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (v c : ι → ℂ)
    {R0 r0 : ℝ}
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (j : ι) :
    DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2 j - v j)
      (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
  (differentiableOn_pi.1 hF j).sub_const (v j)

private theorem ft10s_eps_bound (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ) (v c : ι → ℂ)
    {R0 r0 M : ℝ} (hR0 : 0 < R0)
    (hF : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F q.1 q.2) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hflat : ∀ y ∈ ball c r0, F 0 y = v)
    (hM : ∀ ε ∈ ball (0 : ℂ) R0, ∀ y ∈ ball c r0, ‖F ε y - v‖ ≤ M)
    (j : ι) {y : ι → ℂ} (hy : y ∈ ball c r0) {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (R0 / 2)) :
    ‖F ε y j - v j‖ ≤ 2 * M / R0 * ‖ε‖ := by
  have hg : DifferentiableOn ℂ (fun e : ℂ => F e y j - v j) (ball (0 : ℂ) R0) :=
    (ft10s_comp_diff F v c hF j).comp (differentiableOn_id.prodMk (differentiableOn_const y))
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

private theorem ft10s_field_small (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (F : ℂ → (ι → ℂ) → ι → ℂ)
    (v c : ι → ℂ) {R0 r0 r M : ℝ} (hR0 : 0 < R0) (hr : r < r0) (hM0 : 0 ≤ M)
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
    ft10s_eps_bound h_cb F v c hR0 hF hflat hM j hy hε, fun y hy y' hy' => ?_⟩
  have hL0 : 0 ≤ 2 * M / R0 * ‖ε‖ / (r0 - r) * ‖y - y'‖ :=
    mul_nonneg (div_nonneg hK0 hrr.le) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hL0).2 fun j => ?_
  have hh : DifferentiableOn ℂ (fun w : ι → ℂ => F ε w j - v j) (ball c r0) :=
    (ft10s_comp_diff F v c hF j).comp ((differentiableOn_const ε).prodMk differentiableOn_id)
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
        ft10s_eps_bound h_cb F v c hR0 hF hflat hM j (hsub w hw hu) hε
  have hda : ∀ w ∈ ball c r, DifferentiableAt ℂ (fun w : ι → ℂ => F ε w j - v j) w :=
    fun w hw => (hh w (hsub w hw (mem_ball_self hrr))).differentiableAt
      (isOpen_ball.mem_nhds (hsub w hw (mem_ball_self hrr)))
  have hmv := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hda hd hy' hy
  rw [sub_sub_sub_cancel_right] at hmv
  exact hmv

private theorem ft10_param_ode_near_flat
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    (F : ℂ × Q → (ι → ℂ) → ι → ℂ) (x0 : ℂ × Q → ι → ℂ) (v : Q → ι → ℂ) (c : ι → ℂ) (z0 : Q)
    {R0 r0 r ρ : ℝ} (hR0 : 0 < R0) (hr : r < r0) (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ (fun q : (ℂ × Q) × (ι → ℂ) => F q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0))
    (hflat : ∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0, F (0, z) y = v z)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R0 ×ˢ ball z0 R0))
    (hc : ‖x0 (0, z0) - c‖ + ρ * ‖v z0‖ < r) :
    ∃ R : ℝ, 0 < R ∧ ∃ x : ℂ × Q → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : (ℂ × Q) × ℂ => x p.1 p.2)
        ((ball (0 : ℂ) R ×ˢ ball z0 R) ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, x q 0 = x0 q ∧ ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (x q) (F q (x q t)) t ∧ x q t ∈ ball c r := by
  have : ProperSpace Q := FiniteDimensional.proper_rclike ℂ Q
  have hr0 : 0 < r :=
    lt_of_le_of_lt (add_nonneg (norm_nonneg _) (mul_nonneg hρ.le (norm_nonneg _))) hc
  have hcc : c ∈ ball c r0 := mem_ball_self (hr0.trans hr)
  set R1 : ℝ := R0 / 2 with hR1def
  set r1 : ℝ := (r + r0) / 2 with hr1def
  have hR1 : 0 < R1 := by linarith
  have hR1R0 : R1 < R0 := by linarith
  have hrr1 : r < r1 := by linarith
  have hr1r0 : r1 < r0 := by linarith
  have hvd : DifferentiableOn ℂ v (ball z0 R0) := by
    have h : DifferentiableOn ℂ (fun z : Q => F (0, z) c) (ball z0 R0) :=
      hF.comp (f := fun z : Q => (((0 : ℂ), z), c))
        (((differentiableOn_const (0 : ℂ)).prodMk differentiableOn_id).prodMk
          (differentiableOn_const c))
        fun z hz => Set.mk_mem_prod (Set.mk_mem_prod (mem_ball_self hR0) hz) hcc
    exact h.congr fun z hz => (hflat z hz c hcc).symm
  have hsubK : (closedBall (0 : ℂ) R1 ×ˢ closedBall z0 R1) ×ˢ closedBall c r1 ⊆
      (ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0 :=
    Set.prod_mono (Set.prod_mono (closedBall_subset_ball hR1R0) (closedBall_subset_ball hR1R0))
      (closedBall_subset_ball hr1r0)
  have hK : IsCompact ((closedBall (0 : ℂ) R1 ×ˢ closedBall z0 R1) ×ˢ closedBall c r1) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hvc : ContinuousOn (fun q : (ℂ × Q) × (ι → ℂ) => v q.1.2)
      ((closedBall (0 : ℂ) R1 ×ˢ closedBall z0 R1) ×ˢ closedBall c r1) :=
    hvd.continuousOn.comp (continuous_snd.comp continuous_fst).continuousOn fun q hq =>
      (Set.mem_prod.1 (hsubK hq)).1 |> fun h => (Set.mem_prod.1 h).2
  have hcont : ContinuousOn (fun q : (ℂ × Q) × (ι → ℂ) => F q.1 q.2 - v q.1.2)
      ((closedBall (0 : ℂ) R1 ×ˢ closedBall z0 R1) ×ˢ closedBall c r1) :=
    (hF.mono hsubK).continuousOn.sub hvc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  set M : ℝ := max C 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hsmall : ∀ z ∈ ball z0 R1, ∀ ε ∈ ball (0 : ℂ) (R1 / 2),
      (∀ y ∈ ball c r1, ‖F (ε, z) y - v z‖ ≤ 2 * M / R1 * ‖ε‖) ∧
      ∀ y ∈ ball c r, ∀ y' ∈ ball c r,
        ‖F (ε, z) y - F (ε, z) y'‖ ≤ 2 * M / R1 * ‖ε‖ / (r1 - r) * ‖y - y'‖ := by
    intro z hz
    have hzR0 : z ∈ ball z0 R0 := ball_subset_ball hR1R0.le hz
    have hFz : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => F (q.1, z) q.2)
        (ball (0 : ℂ) R1 ×ˢ ball c r1) :=
      hF.comp (f := fun q : ℂ × (ι → ℂ) => ((q.1, z), q.2))
        ((differentiableOn_fst.prodMk (differentiableOn_const z)).prodMk differentiableOn_snd)
        fun q hq => Set.mk_mem_prod
          (Set.mk_mem_prod (ball_subset_ball hR1R0.le (Set.mem_prod.1 hq).1) hzR0)
          (ball_subset_ball hr1r0.le (Set.mem_prod.1 hq).2)
    exact ft10s_field_small h_cb (fun ε y => F (ε, z) y) (v z) c hR1 hrr1 hM0 hFz
      (fun y hy => hflat z hzR0 y (ball_subset_ball hr1r0.le hy))
      (fun ε hε y hy => (hC ((ε, z), y) (Set.mk_mem_prod
        (Set.mk_mem_prod (ball_subset_closedBall hε) (ball_subset_closedBall hz))
        (ball_subset_closedBall hy))).trans (le_max_left _ _))
  have hφ : ContinuousAt (fun q : ℂ × Q => ‖x0 q - c‖ + ρ * ‖v q.2‖) (0, z0) := by
    have h1 : ContinuousAt x0 (0, z0) :=
      ((hx0 (0, z0) (Set.mk_mem_prod (mem_ball_self hR0) (mem_ball_self hR0))).differentiableAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds
          (Set.mk_mem_prod (mem_ball_self hR0) (mem_ball_self hR0)))).continuousAt
    have h2 : ContinuousAt v z0 :=
      ((hvd z0 (mem_ball_self hR0)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hR0))).continuousAt
    have h3 : ContinuousAt (fun q : ℂ × Q => v q.2) ((0 : ℂ), z0) :=
      ContinuousAt.comp (g := v) (f := fun q : ℂ × Q => q.2) (x := ((0 : ℂ), z0)) h2
        continuousAt_snd
    exact (h1.sub continuousAt_const).norm.add (continuousAt_const.mul h3.norm)
  set gap : ℝ := r - (‖x0 (0, z0) - c‖ + ρ * ‖v z0‖) with hgapdef
  have hgap : 0 < gap := by linarith
  obtain ⟨R2, hR2, hR2x⟩ := Metric.continuousAt_iff.1 hφ (gap / 2) (by linarith)
  have hK0 : 0 ≤ 2 * M / R1 := div_nonneg (mul_nonneg zero_le_two hM0) hR1.le
  have hrr : 0 < r1 - r := by linarith
  have t1 : Tendsto (fun R : ℝ => ρ * (2 * M / R1 * R)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun R : ℝ => ρ * (2 * M / R1 * R)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    have h0 := h.tendsto 0
    simp only [mul_zero] at h0
    exact h0
  have t2 : Tendsto (fun R : ℝ => ρ * (2 * M / R1 * R / (r1 - r))) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun R : ℝ => ρ * (2 * M / R1 * R / (r1 - r))) :=
      continuous_const.mul ((continuous_const.mul continuous_id).div_const (r1 - r))
    have h0 := h.tendsto 0
    simp only [mul_zero, zero_div] at h0
    exact h0
  have e1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R := self_mem_nhdsWithin
  have e2 : ∀ᶠ R in 𝓝[>] (0 : ℝ), R < R1 / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by linarith : (0 : ℝ) < R1 / 2))
  have e3 : ∀ᶠ R in 𝓝[>] (0 : ℝ), R < R2 := nhdsWithin_le_nhds (gt_mem_nhds hR2)
  have e4 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ρ * (2 * M / R1 * R) < gap / 2 :=
    nhdsWithin_le_nhds (t1.eventually (gt_mem_nhds (by linarith)))
  have e5 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ρ * (2 * M / R1 * R / (r1 - r)) < 1 :=
    nhdsWithin_le_nhds (t2.eventually (gt_mem_nhds one_pos))
  obtain ⟨R, hRpos, hRR1, hRR2, hRgap, hRL⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  have hRR1' : R ≤ R1 := by linarith
  have hU : IsOpen (ball (0 : ℂ) R ×ˢ ball z0 R) := isOpen_ball.prod isOpen_ball
  have hqε : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, q.1 ∈ ball (0 : ℂ) (R1 / 2) := fun q hq =>
    ball_subset_ball hRR1.le (Set.mem_prod.1 hq).1
  have hqz : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, q.2 ∈ ball z0 R1 := fun q hq =>
    ball_subset_ball hRR1' (Set.mem_prod.1 hq).2
  have hqn : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, ‖q.1‖ ≤ R := fun q hq =>
    (mem_ball_zero_iff.1 (Set.mem_prod.1 hq).1).le
  have hδ : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, ∀ y ∈ ball c r,
      ‖F q y - v q.2‖ ≤ 2 * M / R1 * R := fun q hq y hy =>
    ((hsmall q.2 (hqz q hq) q.1 (hqε q hq)).1 y (ball_subset_ball hrr1.le hy)).trans
      (mul_le_mul_of_nonneg_left (hqn q hq) hK0)
  have hL : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, ∀ y ∈ ball c r, ∀ y' ∈ ball c r,
      ‖F q y - F q y'‖ ≤ 2 * M / R1 * R / (r1 - r) * ‖y - y'‖ := by
    intro q hq y hy y' hy'
    refine ((hsmall q.2 (hqz q hq) q.1 (hqε q hq)).2 y hy y' hy').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hqn q hq) hK0) hrr.le
  have hc' : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R,
      ‖x0 q - c‖ + ρ * ‖v q.2‖ + ρ * (2 * M / R1 * R) < r := by
    intro q hq
    have hd : dist q (0, z0) < R2 := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (mem_ball.1 (Set.mem_prod.1 hq).1) hRR2.le)
        (lt_of_lt_of_le (mem_ball.1 (Set.mem_prod.1 hq).2) hRR2.le)
    have h2 := hR2x hd
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.1 h2).2
    have h4 : ‖x0 q - c‖ + ρ * ‖v q.2‖ - (‖x0 (0, z0) - c‖ + ρ * ‖v z0‖) < gap / 2 := h3
    linarith
  have hRR0 : R ≤ R0 := by linarith
  have hsubU : ball (0 : ℂ) R ×ˢ ball z0 R ⊆ ball (0 : ℂ) R0 ×ˢ ball z0 R0 :=
    Set.prod_mono (ball_subset_ball hRR0) (ball_subset_ball hRR0)
  have hv' : DifferentiableOn ℂ (fun q : ℂ × Q => v q.2) (ball (0 : ℂ) R ×ˢ ball z0 R) :=
    hvd.comp differentiableOn_snd fun q hq => (Set.mem_prod.1 (hsubU hq)).2
  obtain ⟨x, hxA, hx⟩ := ft10_param_ode h_star h_ser h_osg F x0 (fun q => v q.2) c hU
    (ρ := ρ) (r := r) (δ := 2 * M / R1 * R) (L := 2 * M / R1 * R / (r1 - r)) hρ
    (mul_nonneg hK0 hRpos.le) (div_nonneg (mul_nonneg hK0 hRpos.le) hrr.le)
    (hF.mono (Set.prod_mono hsubU (ball_subset_ball hr.le))) hv' hδ hL
    (hx0.mono hsubU) hc' hRL
  exact ⟨R, hRpos, x, hxA, fun q hq => ⟨(hx q hq).1, fun t ht =>
    ⟨((hx q hq).2 t ht).1, ((hx q hq).2 t ht).2.2⟩⟩⟩

private theorem ft10_ode_unique_proof (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) {V : Set (ι → ℂ)}
    (hV : IsOpen V) (hG : DifferentiableOn ℂ G V) {ρ : ℝ} (x y : ℂ → ι → ℂ)
    (hx : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt x (G (x t)) t ∧ x t ∈ V)
    (hy : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt y (G (y t)) t ∧ y t ∈ V) (h0 : x 0 = y 0) :
    ∀ t ∈ ball (0 : ℂ) ρ, x t = y t := by
  intro t ht
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg t) (mem_ball_zero_iff.1 ht)
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  set p : ι → ℂ := x 0
  obtain ⟨e, he, heV⟩ := Metric.isOpen_iff.1 hV p (hx 0 h0ρ).2
  set r1 : ℝ := e / 3 with hr1def
  have hr1 : 0 < r1 := by linarith
  have hcl : closedBall p (2 * r1) ⊆ V :=
    (closedBall_subset_ball (by linarith)).trans heV
  obtain ⟨C, hC⟩ := (isCompact_closedBall p (2 * r1)).exists_bound_of_continuousOn
    (hG.mono hcl).continuousOn
  set K : ℝ := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set L : ℝ := K / r1 with hL
  have hL0 : 0 ≤ L := div_nonneg hK0 hr1.le
  have hsub : ∀ w ∈ ball p r1, ball w r1 ⊆ closedBall p (2 * r1) := by
    intro w hw u hu
    rw [mem_ball] at hw hu
    rw [mem_closedBall]
    calc dist u p ≤ dist u w + dist w p := dist_triangle _ _ _
      _ ≤ r1 + r1 := add_le_add hu.le hw.le
      _ = 2 * r1 := by ring
  have hLip : ∀ a ∈ ball p r1, ∀ b ∈ ball p r1, ‖G a - G b‖ ≤ L * ‖a - b‖ := by
    intro a ha b hb
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL0 (norm_nonneg _))).2 fun j => ?_
    have hGj : DifferentiableOn ℂ (fun w => G w j) V := differentiableOn_pi.1 hG j
    have hd : ∀ w ∈ ball p r1, ‖fderiv ℂ (fun w => G w j) w‖ ≤ L := fun w hw =>
      h_cb (ι → ℂ) (fun w => G w j) w r1 K hr1
        (hGj.mono ((hsub w hw).trans hcl)) fun u hu =>
          ((norm_le_pi_norm (G u) j).trans (hC u (hsub w hw hu))).trans (le_max_left _ _)
    have hda : ∀ w ∈ ball p r1, DifferentiableAt ℂ (fun w => G w j) w := fun w hw =>
      (hGj w (hcl (ball_subset_closedBall (ball_subset_ball (by linarith) hw)))).differentiableAt
        (hV.mem_nhds (hcl (ball_subset_closedBall (ball_subset_ball (by linarith) hw))))
    have hmv := (convex_ball p r1).norm_image_sub_le_of_norm_fderiv_le hda hd hb ha
    rw [Pi.sub_apply]
    exact hmv
  have hxc : ContinuousAt x 0 := (hx 0 h0ρ).1.continuousAt
  have hyc : ContinuousAt y 0 := (hy 0 h0ρ).1.continuousAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), x s ∈ ball p r1 ∧ y s ∈ ball p r1 := by
    refine (hxc.eventually (isOpen_ball.mem_nhds (mem_ball_self hr1))).and ?_
    have hy0 : y 0 = p := h0.symm
    have hyb : ball p r1 ∈ 𝓝 (y 0) := by
      rw [hy0]
      exact isOpen_ball.mem_nhds (mem_ball_self hr1)
    exact hyc.eventually hyb
  obtain ⟨e2, he2, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ3 : ℝ := min e2 (min ρ (1 / (2 * (L + 1)))) with hρ3
  have hρ3 : 0 < ρ3 := lt_min he2 (lt_min hρ (div_pos one_pos (by linarith)))
  have hρ3e : ρ3 ≤ e2 := min_le_left _ _
  have hρ3ρ : ρ3 ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hq1 : ρ3 * L < 1 := by
    have h : ρ3 ≤ 1 / (2 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hL1 : 0 < L + 1 := by linarith
    calc ρ3 * L ≤ 1 / (2 * (L + 1)) * L := mul_le_mul_of_nonneg_right h hL0
      _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
        linarith
  have hq0 : 0 ≤ ρ3 * L := mul_nonneg hρ3.le hL0
  have hbound : ∀ n : ℕ, ∀ s ∈ ball (0 : ℂ) ρ3, ‖x s - y s‖ ≤ 2 * r1 * (ρ3 * L) ^ n := by
    intro n
    induction n with
    | zero =>
      intro s hs
      obtain ⟨h1, h2⟩ := hball s (ball_subset_ball hρ3e hs)
      rw [pow_zero, mul_one]
      rw [mem_ball, dist_eq_norm] at h1 h2
      have e : x s - y s = (x s - p) - (y s - p) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    | succ n ih =>
      intro s hs
      have hP := ft10p_prim_bound (P := fun τ => x τ - y τ) (h := fun τ => G (x τ) - G (y τ))
        (B := L * (2 * r1 * (ρ3 * L) ^ n)) (by show x 0 - y 0 = 0; rw [sub_eq_zero]; exact h0)
        (fun τ hτ => ((hx τ (ball_subset_ball hρ3ρ hτ)).1).sub
          ((hy τ (ball_subset_ball hρ3ρ hτ)).1))
        (fun τ hτ => by
          obtain ⟨h1, h2⟩ := hball τ (ball_subset_ball hρ3e hτ)
          exact (hLip _ h1 _ h2).trans (mul_le_mul_of_nonneg_left (ih τ hτ) hL0)) hs
      refine hP.trans (le_of_eq ?_)
      ring
  have hzero : ∀ s ∈ ball (0 : ℂ) ρ3, x s = y s := by
    intro s hs
    have hlim : Tendsto (fun n : ℕ => 2 * r1 * (ρ3 * L) ^ n) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * r1)
      rw [mul_zero] at h
      exact h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim fun n => hbound n s hs))
  have hxa : AnalyticOnNhd ℂ x (ball (0 : ℂ) ρ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hx s hs).1.differentiableAt.differentiableWithinAt)
      isOpen_ball
  have hya : AnalyticOnNhd ℂ y (ball (0 : ℂ) ρ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hy s hs).1.differentiableAt.differentiableWithinAt)
      isOpen_ball
  have hloc : x =ᶠ[𝓝 0] y := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ3] with s hs
    exact hzero s hs
  exact hxa.eqOn_of_preconnected_of_eventuallyEq hya (convex_ball (0 : ℂ) ρ).isPreconnected
    h0ρ hloc ht

private theorem ft11_reg_open {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) : IsOpen (ft11Reg G) :=
  isOpen_setOfPred_eventually_nhds

private theorem ft11_reg_diff {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) :
    DifferentiableOn ℂ G (ft11Reg G) := by
  intro y hy
  have h : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ G y' := hy
  exact h.self_of_nhds.differentiableWithinAt

private theorem ft11_subset_reg {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) {V : Set (ι → ℂ)}
    (hV : IsOpen V) (hG : DifferentiableOn ℂ G V) : V ⊆ ft11Reg G := by
  intro y hy
  have h : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ G y' :=
    Filter.eventually_of_mem (hV.mem_nhds hy) fun y' hy' => hG.differentiableAt (hV.mem_nhds hy')
  exact h

private theorem ft11_sel_eq_proof (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) (x0 : ι → ℂ) {ρ : ℝ}
    {V : Set (ι → ℂ)} (hV : IsOpen V) (hG : DifferentiableOn ℂ G V) (x : ℂ → ι → ℂ)
    (hx0 : x 0 = x0) (hx : ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt x (G (x t)) t ∧ x t ∈ V) :
    ∀ t ∈ ball (0 : ℂ) ρ, ft11Sel G x0 ρ t = x t := by
  have hsol : FT11IsSol G x0 ρ x :=
    ⟨hx0, fun t ht => ⟨(hx t ht).1, ft11_subset_reg G hV hG (hx t ht).2⟩⟩
  have hs : FT11IsSol G x0 ρ (ft11Sel G x0 ρ) :=
    Classical.epsilon_spec (p := FT11IsSol G x0 ρ) ⟨x, hsol⟩
  exact ft10_ode_unique_proof h_cb G (ft11_reg_open G) (ft11_reg_diff G) (ft11Sel G x0 ρ) x
    hs.2 hsol.2 (hs.1.trans hsol.1.symm)

private theorem ft11_sel_param_proof
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    {ι : Type} [Fintype ι] {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    (F : ℂ × Q → (ι → ℂ) → ι → ℂ) (x0 : ℂ × Q → ι → ℂ) (ρ : Q → ℝ) (c : ι → ℂ) (z0 : Q)
    {R0 r0 r ρbar : ℝ} (hR0 : 0 < R0) (hr : r < r0) (hρ : 0 < ρbar)
    (hF : DifferentiableOn ℂ (fun q : (ℂ × Q) × (ι → ℂ) => F q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0))
    (hflat : ∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0, F (0, z) y = F (0, z) c)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R0 ×ˢ ball z0 R0))
    (hc : ‖x0 (0, z0) - c‖ + ρbar * ‖F (0, z0) c‖ < r)
    (hρle : ∀ z ∈ ball z0 R0, ρ z ≤ ρbar) :
    ∃ R : ℝ, 0 < R ∧ R ≤ R0 ∧ ∃ X : ℂ × Q → ℂ → ι → ℂ,
      AnalyticOnNhd ℂ (fun p : (ℂ × Q) × ℂ => X p.1 p.2)
        ((ball (0 : ℂ) R ×ˢ ball z0 R) ×ˢ ball (0 : ℂ) ρbar) ∧
      ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, X q 0 = x0 q ∧ ∀ t ∈ ball (0 : ℂ) ρbar,
        HasDerivAt (X q) (F q (X q t)) t ∧ X q t ∈ ball c r ∧
        (t ∈ ball (0 : ℂ) (ρ q.2) → ft11Sel (F q) (x0 q) (ρ q.2) t = X q t) := by
  obtain ⟨R, hR, X, hXA, hX⟩ := ft10_param_ode_near_flat h_star h_ser h_osg h_cb F x0
    (fun z => F (0, z) c) c z0 hR0 hr hρ hF hflat hx0 hc
  have hsub : ball (0 : ℂ) (min R R0) ×ˢ ball z0 (min R R0) ⊆ ball (0 : ℂ) R ×ˢ ball z0 R :=
    Set.prod_mono (ball_subset_ball (min_le_left R R0)) (ball_subset_ball (min_le_left R R0))
  have hsub0 : ball (0 : ℂ) (min R R0) ×ˢ ball z0 (min R R0) ⊆
      ball (0 : ℂ) R0 ×ˢ ball z0 R0 :=
    Set.prod_mono (ball_subset_ball (min_le_right R R0)) (ball_subset_ball (min_le_right R R0))
  refine ⟨min R R0, lt_min hR hR0, min_le_right R R0, X,
    hXA.mono (Set.prod_mono hsub (Set.Subset.refl _)), fun q hq => ?_⟩
  obtain ⟨hX0, hXt⟩ := hX q (hsub hq)
  have hq0 : q ∈ ball (0 : ℂ) R0 ×ˢ ball z0 R0 := hsub0 hq
  have hm : DifferentiableOn ℂ (fun y : ι → ℂ => ((q, y) : (ℂ × Q) × (ι → ℂ))) (ball c r0) :=
    ((differentiable_const q).prodMk differentiable_id).differentiableOn
  have hFq : DifferentiableOn ℂ (F q) (ball c r0) :=
    hF.comp hm fun y hy => Set.mk_mem_prod hq0 hy
  refine ⟨hX0, fun t ht => ⟨(hXt t ht).1, (hXt t ht).2, fun ht' => ?_⟩⟩
  have hρq : ρ q.2 ≤ ρbar := hρle q.2 hq0.2
  refine ft11_sel_eq_proof h_cb (ρ := ρ q.2) (F q) (x0 q) isOpen_ball hFq (X q) hX0
    (fun s hs => ?_) t ht'
  have hs' : s ∈ ball (0 : ℂ) ρbar := ball_subset_ball hρq hs
  exact ⟨(hXt s hs').1, ball_subset_ball hr.le (hXt s hs').2⟩

private theorem ft11_sel_analyticAt_time {ι : Type} [Fintype ι] {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (F : ℂ × Q → (ι → ℂ) → ι → ℂ) (x0 : ℂ × Q → ι → ℂ) (ρ : Q → ℝ)
    (z0 : Q) {R ρbar : ℝ} (hR : 0 < R) (X : ℂ × Q → ℂ → ι → ℂ)
    (hXA : AnalyticOnNhd ℂ (fun p : (ℂ × Q) × ℂ => X p.1 p.2)
      ((ball (0 : ℂ) R ×ˢ ball z0 R) ×ˢ ball (0 : ℂ) ρbar))
    (hX : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, ∀ t ∈ ball (0 : ℂ) ρbar,
      t ∈ ball (0 : ℂ) (ρ q.2) → ft11Sel (F q) (x0 q) (ρ q.2) t = X q t)
    (hρ : ρ z0 ≤ ρbar) {t0 : ℂ} (ht0 : t0 ∈ ball (0 : ℂ) (ρ z0)) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => ft11Sel (F (v.1, z0)) (x0 (v.1, z0)) (ρ z0) v.2) (0, t0) := by
  have hz0 : z0 ∈ ball z0 R := mem_ball_self hR
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have ht0' : t0 ∈ ball (0 : ℂ) ρbar := ball_subset_ball hρ ht0
  have hA : AnalyticAt ℂ (fun p : (ℂ × Q) × ℂ => X p.1 p.2) (((0 : ℂ), z0), t0) :=
    hXA _ (Set.mk_mem_prod (Set.mk_mem_prod h0 hz0) ht0')
  have hL : AnalyticAt ℂ (fun v : ℂ × ℂ => (((v.1, z0), v.2) : (ℂ × Q) × ℂ)) ((0 : ℂ), t0) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hc : AnalyticAt ℂ (fun v : ℂ × ℂ => X (v.1, z0) v.2) ((0 : ℂ), t0) :=
    AnalyticAt.comp_of_eq (g := fun p : (ℂ × Q) × ℂ => X p.1 p.2)
      (f := fun v : ℂ × ℂ => (((v.1, z0), v.2) : (ℂ × Q) × ℂ)) hA hL rfl
  refine hc.congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod h0 ht0)] with v hv
  exact (hX (v.1, z0) (Set.mk_mem_prod hv.1 hz0) v.2 (ball_subset_ball hρ hv.2) hv.2).symm

private theorem ft11_sel_analyticAt_start {ι : Type} [Fintype ι] {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] (F : ℂ × Q → (ι → ℂ) → ι → ℂ) (x0 : ℂ × Q → ι → ℂ) (ρ : Q → ℝ)
    (z0 : Q) {R ρbar ρlow : ℝ} (hR : 0 < R) (hlow0 : 0 < ρlow) (X : ℂ × Q → ℂ → ι → ℂ)
    (hXA : AnalyticOnNhd ℂ (fun p : (ℂ × Q) × ℂ => X p.1 p.2)
      ((ball (0 : ℂ) R ×ˢ ball z0 R) ×ˢ ball (0 : ℂ) ρbar))
    (hX : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, ∀ t ∈ ball (0 : ℂ) ρbar,
      t ∈ ball (0 : ℂ) (ρ q.2) → ft11Sel (F q) (x0 q) (ρ q.2) t = X q t)
    (hlow : ∀ z ∈ ball z0 R, ρlow ≤ ρ z) (hρ : ∀ z ∈ ball z0 R, ρ z ≤ ρbar) :
    AnalyticAt ℂ (fun v : ℂ × Q × ℂ =>
      ft11Sel (F (v.1, v.2.1)) (x0 (v.1, v.2.1)) (ρ v.2.1) v.2.2) ((0 : ℂ), z0, (0 : ℂ)) := by
  have hz0 : z0 ∈ ball z0 R := mem_ball_self hR
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) ρbar :=
    mem_ball_self (lt_of_lt_of_le hlow0 ((hlow z0 hz0).trans (hρ z0 hz0)))
  have hA : AnalyticAt ℂ (fun p : (ℂ × Q) × ℂ => X p.1 p.2) (((0 : ℂ), z0), (0 : ℂ)) :=
    hXA _ (Set.mk_mem_prod (Set.mk_mem_prod h0 hz0) hb)
  have h1 : AnalyticAt ℂ (fun v : ℂ × Q × ℂ => v.1) ((0 : ℂ), z0, (0 : ℂ)) := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun v : ℂ × Q × ℂ => v.2.1) ((0 : ℂ), z0, (0 : ℂ)) :=
    AnalyticAt.comp (g := fun p : Q × ℂ => p.1) (f := fun v : ℂ × Q × ℂ => v.2)
      analyticAt_fst analyticAt_snd
  have h3 : AnalyticAt ℂ (fun v : ℂ × Q × ℂ => v.2.2) ((0 : ℂ), z0, (0 : ℂ)) :=
    AnalyticAt.comp (g := fun p : Q × ℂ => p.2) (f := fun v : ℂ × Q × ℂ => v.2)
      analyticAt_snd analyticAt_snd
  have hL : AnalyticAt ℂ (fun v : ℂ × Q × ℂ => (((v.1, v.2.1), v.2.2) : (ℂ × Q) × ℂ))
      ((0 : ℂ), z0, (0 : ℂ)) :=
    (h1.prod h2).prod h3
  have hc : AnalyticAt ℂ (fun v : ℂ × Q × ℂ => X (v.1, v.2.1) v.2.2) ((0 : ℂ), z0, (0 : ℂ)) :=
    AnalyticAt.comp_of_eq (g := fun p : (ℂ × Q) × ℂ => X p.1 p.2)
      (f := fun v : ℂ × Q × ℂ => (((v.1, v.2.1), v.2.2) : (ℂ × Q) × ℂ)) hA hL rfl
  refine hc.congr ?_
  filter_upwards [(isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).mem_nhds
    (Set.mk_mem_prod h0 (Set.mk_mem_prod hz0 (mem_ball_self hlow0)))] with v hv
  have hz : v.2.1 ∈ ball z0 R := hv.2.1
  exact (hX (v.1, v.2.1) (Set.mk_mem_prod hv.1 hz) v.2.2
    (ball_subset_ball ((hlow _ hz).trans (hρ _ hz)) hv.2.2)
    (ball_subset_ball (hlow _ hz) hv.2.2)).symm

private theorem ft11h_prod_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type}
    (s : Finset κ) (f : κ → E → ℂ) {D : Set E} (h : ∀ i ∈ s, DifferentiableOn ℂ (f i) D) :
    DifferentiableOn ℂ (fun q => ∏ i ∈ s, f i q) D := by
  have h1 : DifferentiableOn ℂ (∏ i ∈ s, f i) D :=
    Finset.prod_induction f (fun φ : E → ℂ => DifferentiableOn ℂ φ D)
      (fun a b ha hb => ha.mul hb) (differentiableOn_const 1) h
  have e : (fun q => ∏ i ∈ s, f i q) = ∏ i ∈ s, f i := funext fun q => by simp
  rw [e]
  exact h1

private theorem ft11h_det_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : E → Matrix κ κ ℂ) {D : Set E}
    (h : ∀ a b, DifferentiableOn ℂ (fun q => A q a b) D) :
    DifferentiableOn ℂ (fun q => (A q).det) D := by
  have e : (fun q => (A q).det) = fun q => ∑ σ : Equiv.Perm κ,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A q (σ i) i :=
    funext fun q => Matrix.det_apply' (A q)
  rw [e]
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
      (ft11h_prod_diff Finset.univ (fun i q => A q (σ i) i) fun i _ => h (σ i) i)

private theorem ft11h_inv_entry_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
  exact ((ft11h_det_diff A h).inv hdet).mul
    (ft11h_det_diff (fun q => (A q).updateRow j (Pi.single k 1)) hU)

private theorem ft11h_partial_eq {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : P × E → ℂ) (q : P × E) (hG : DifferentiableAt ℂ G q) (w : E) :
    fderiv ℂ (fun y => G (q.1, y)) q.2 w = fderiv ℂ G q (0, w) := by
  have h : HasFDerivAt (fun y => G (q.1, y))
      ((fderiv ℂ G q).comp (ContinuousLinearMap.inr ℂ P E)) q.2 :=
    hG.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private theorem ft11h_cov_diff (h_part : T_holo_partial_differentiable)
    {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (G : P × E → ℂ) {D : Set (P × E)} (hD : IsOpen D) (hG : DifferentiableOn ℂ G D) (w : E) :
    DifferentiableOn ℂ (fun q : P × E => fderiv ℂ (fun y => G (q.1, y)) q.2 w) D :=
  (h_part (P × E) D G ((0 : P), w) hD hG).congr fun q hq =>
    ft11h_partial_eq G q (hG.differentiableAt (hD.mem_nhds hq)) w

private theorem ft11h_field_diff (h_part : T_holo_partial_differentiable)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (aux : P → CoordinateFields.MetricField) (G : P → MPt → ℂ)
    {D : Set (P × MPt)} (hD : IsOpen D)
    (hg : DifferentiableOn ℂ (fun q : P × MPt => G q.1 q.2) D)
    (ha : ∀ a b : Index, DifferentiableOn ℂ (fun q : P × MPt => aux q.1 q.2 a b) D)
    (hdet : ∀ q ∈ D, (aux q.1 q.2).det ≠ 0) :
    DifferentiableOn ℂ (fun q : P × MPt =>
      (aux q.1 q.2)⁻¹ *ᵥ fun j => fderiv ℂ (G q.1) q.2 (Pi.single j 1)) D := by
  refine differentiableOn_pi.2 fun k => ?_
  have e : (fun q : P × MPt =>
      ((aux q.1 q.2)⁻¹ *ᵥ fun j => fderiv ℂ (G q.1) q.2 (Pi.single j 1)) k) =
      fun q => ∑ j : Index, (aux q.1 q.2)⁻¹ k j *
        fderiv ℂ (fun y => (fun p : P × MPt => G p.1 p.2) (q.1, y)) q.2 (Pi.single j 1) := rfl
  rw [e]
  exact DifferentiableOn.fun_sum fun j _ =>
    (ft11h_inv_entry_diff (fun q : P × MPt => aux q.1 q.2) ha hdet k j).mul
      (ft11h_cov_diff h_part (fun p : P × MPt => G p.1 p.2) hD hg (Pi.single j 1))

private theorem ft11h_rayField_diff (h_part : T_holo_partial_differentiable)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (aux : P → CoordinateFields.MetricField) (G : P → MPt → K5Dir → ℂ)
    (θ : P → K5Dir) {D : Set (P × MPt)} (hD : IsOpen D)
    (hg : DifferentiableOn ℂ (fun q : P × MPt => G q.1 q.2 (θ q.1)) D)
    (ha : ∀ a b : Index, DifferentiableOn ℂ (fun q : P × MPt => aux q.1 q.2 a b) D)
    (hdet : ∀ q ∈ D, (aux q.1 q.2).det ≠ 0) :
    DifferentiableOn ℂ (fun q : P × MPt => ft9RayFieldOf (aux q.1) (G q.1) (θ q.1) q.2) D := by
  refine differentiableOn_pi.2 fun k => ?_
  have e : (fun q : P × MPt => ft9RayFieldOf (aux q.1) (G q.1) (θ q.1) q.2 k) = fun q =>
      ∑ j : Index, (aux q.1 q.2)⁻¹ k j *
        fderiv ℂ (fun y' => G q.1 y' (θ q.1)) q.2 (Pi.single j 1) := rfl
  rw [e]
  exact DifferentiableOn.fun_sum fun j _ =>
    (ft11h_inv_entry_diff (fun q : P × MPt => aux q.1 q.2) ha hdet k j).mul
      (ft11h_cov_diff h_part (fun p : P × MPt => G p.1 p.2 (θ p.1)) hD hg (Pi.single j 1))

private theorem ft11_ray_start_analytic_proof
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    (h_part : T_holo_partial_differentiable)
    (L : RawSourceOpticalLift) (i : K5Chart) (x0 : ℂ × P9Pt → MPt)
    (ρ : P9Pt → ℝ) (z0 : P9Pt) (h : FT11RayStartHyp L i x0 ρ z0) :
    0 < ρ z0 ∧ ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) 0 = x0 (0, z0) ∧
    (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
      ft11Sel (ft11RayField L i (v.1, v.2.1)) (x0 (v.1, v.2.1)) (ρ v.2.1) v.2.2 b)
      ((0 : ℂ), z0, (0 : ℂ))) ∧
    ∀ t ∈ ball (0 : ℂ) (ρ z0), ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      ft11Sel (ft11RayField L i (v.1, z0)) (x0 (v.1, z0)) (ρ z0) v.2 b) ((0 : ℂ), t) := by
  obtain ⟨c, m0, R0, r0, r, ρbar, ρlow, hR0, hr, hlow0, hG, ha, hdet, haux0, hg0, hx0, hc, hρ⟩ :=
    h
  have hz0 : z0 ∈ ball z0 R0 := mem_ball_self hR0
  have hρbar : 0 < ρbar := lt_of_lt_of_le hlow0 ((hρ z0 hz0).1.trans (hρ z0 hz0).2)
  have hr0 : 0 < r0 := by
    have : 0 ≤ ‖x0 (0, z0) - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg hρbar.le (norm_nonneg _))
    linarith
  have hcc : c ∈ ball c r0 := mem_ball_self hr0
  have hmA : DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ((q.1.1, q.2) : ℂ × MPt))
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) :=
    (differentiable_fst.fst.prodMk differentiable_snd).differentiableOn
  have hmapsA : Set.MapsTo (fun q : (ℂ × P9Pt) × MPt => ((q.1.1, q.2) : ℂ × MPt))
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    fun q hq => Set.mk_mem_prod hq.1.1 hq.2
  have hF : DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ft11RayField L i q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) :=
    ft11h_field_diff h_part (fun q : ℂ × P9Pt => L.auxMetric q.1)
      (fun (q : ℂ × P9Pt) (y : MPt) => L.graph q.1 i y ![q.2 2, q.2 4])
      ((isOpen_ball.prod isOpen_ball).prod isOpen_ball) hG
      (fun a b => (ha a b).comp hmA hmapsA) (fun q hq => hdet _ (hmapsA hq))
  have hflat : ∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0,
      ft11RayField L i (0, z) y = ft11RayField L i (0, z) c := by
    intro z hz y hy
    show (L.auxMetric 0 y)⁻¹ *ᵥ
        (fun j => fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) y (Pi.single j 1)) =
      (L.auxMetric 0 c)⁻¹ *ᵥ
        (fun j => fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) c (Pi.single j 1))
    rw [haux0 y hy, haux0 c hcc, hg0 z hz y hy]
  obtain ⟨R, hR, hRR0, X, hXA, hX⟩ := ft11_sel_param_proof h_star h_ser h_osg h_cb
    (ft11RayField L i) x0 ρ c z0 hR0 hr hρbar hF hflat hx0 hc (fun z hz => (hρ z hz).2)
  have hX' : ∀ q ∈ ball (0 : ℂ) R ×ˢ ball z0 R, ∀ t ∈ ball (0 : ℂ) ρbar,
      t ∈ ball (0 : ℂ) (ρ q.2) → ft11Sel (ft11RayField L i q) (x0 q) (ρ q.2) t = X q t :=
    fun q hq t ht ht' => ((hX q hq).2 t ht).2.2 ht'
  have hsub : ball z0 R ⊆ ball z0 R0 := ball_subset_ball hRR0
  have hS := ft11_sel_analyticAt_start (ft11RayField L i) x0 ρ z0 hR hlow0 X hXA hX'
    (fun z hz => (hρ z (hsub hz)).1) (fun z hz => (hρ z (hsub hz)).2)
  have hpos : 0 < ρ z0 := lt_of_lt_of_le hlow0 (hρ z0 hz0).1
  have hq0 : ((0 : ℂ), z0) ∈ ball (0 : ℂ) R ×ˢ ball z0 R :=
    Set.mk_mem_prod (mem_ball_self hR) (mem_ball_self hR)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ρbar := mem_ball_self hρbar
  have hsel0 : ft11Sel (ft11RayField L i (0, z0)) (x0 (0, z0)) (ρ z0) 0 = x0 (0, z0) :=
    ((((hX ((0 : ℂ), z0) hq0).2 0 h0b).2.2 (mem_ball_self hpos))).trans (hX ((0 : ℂ), z0) hq0).1
  refine ⟨hpos, hsel0, fun b => analyticAt_pi_iff.1 hS b, fun t ht b => ?_⟩
  exact analyticAt_pi_iff.1 (ft11_sel_analyticAt_time (ft11RayField L i) x0 ρ z0 hR X hXA hX'
    (hρ z0 hz0).2 ht) b

set_option maxHeartbeats 400000 in
private theorem ft11_sel_ray_of_build_proof
    (h_cb : T_holo_fderiv_cauchy_bound)
    (h_part : T_holo_partial_differentiable)
    (h_ft9 : T_5_ft9_ode_v1)
    (aux : ℂ → CoordinateFields.MetricField)
    (g : ℂ → MPt → K5Dir → ℂ) (θ : K5Dir) (x0 : ℂ → MPt) (c : MPt)
    (m0 : Matrix Index Index ℂ) (ℓ : MPt →L[ℂ] ℂ) {R0 r0 r ρ : ℝ} (hR0 : 0 < R0) (hr : r < r0)
    (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ (fun q : ℂ × MPt => g q.1 q.2 θ) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (ha : ∀ a b : Index,
      DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hdet : ∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0)
    (hsym : ∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2)
    (haux0 : ∀ y ∈ ball c r0, aux 0 y = m0)
    (hg0 : ∀ y ∈ ball c r0, fderiv ℂ (fun y' => g 0 y' θ) y = ℓ)
    (hx0 : DifferentiableOn ℂ x0 (ball (0 : ℂ) R0))
    (hc : ‖x0 0 - c‖ + 2 * ρ * ‖m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)‖ < r) :
    ∃ R : ℝ, 0 < R ∧ R ≤ R0 ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
        ft11Sel (ft9RayFieldOf (aux p.1) (g p.1) θ) (x0 p.1) (2 * ρ) p.2)
        (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) ρ) ∧
      ∀ ε ∈ ball (0 : ℂ) R, ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) 0 = x0 ε ∧
        ∀ t ∈ ball (0 : ℂ) ρ,
          ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t ∈ ball c r0 ∧
          ∀ w : MPt,
            metricPair (aux ε (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t))
              (deriv (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ)) t) w =
            fderiv ℂ (fun y => g ε y θ)
              (ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t) w := by
  have hρ2 : 0 < 2 * ρ := by linarith
  obtain ⟨R, hR, x, hxA, hx⟩ := h_ft9.2 aux g θ x0 c m0 ℓ hR0 hr hρ2 hg ha hdet hsym
    haux0 hg0 hx0 hc
  have hD : IsOpen (ball (0 : ℂ) R0 ×ˢ ball c r0) := isOpen_ball.prod isOpen_ball
  have hFall : DifferentiableOn ℂ (fun q : ℂ × MPt => ft9RayFieldOf (aux q.1) (g q.1) θ q.2)
      (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    ft11h_rayField_diff h_part aux g (fun _ => θ) hD hg ha hdet
  have hFe : ∀ ε ∈ ball (0 : ℂ) R0,
      DifferentiableOn ℂ (ft9RayFieldOf (aux ε) (g ε) θ) (ball c r0) := by
    intro ε hε
    have hm : DifferentiableOn ℂ (fun y : MPt => ((ε, y) : ℂ × MPt)) (ball c r0) :=
      ((differentiable_const ε).prodMk differentiable_id).differentiableOn
    exact DifferentiableOn.comp (g := fun q : ℂ × MPt => ft9RayFieldOf (aux q.1) (g q.1) θ q.2)
      (f := fun y : MPt => ((ε, y) : ℂ × MPt)) hFall hm fun y hy => Set.mk_mem_prod hε hy
  have hsel : ∀ ε ∈ ball (0 : ℂ) (min R R0), ∀ t ∈ ball (0 : ℂ) (2 * ρ),
      ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) t = x ε t := by
    intro ε hε
    have hεR : ε ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_left R R0) hε
    have hεR0 : ε ∈ ball (0 : ℂ) R0 := ball_subset_ball (min_le_right R R0) hε
    exact ft11_sel_eq_proof h_cb _ (x0 ε) isOpen_ball (hFe ε hεR0) (x ε) (hx ε hεR).1
      (fun t ht => ⟨((hx ε hεR).2 t ht).1, ball_subset_ball hr.le ((hx ε hεR).2 t ht).2.1⟩)
  have hρρ : ball (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) := ball_subset_ball (by linarith)
  refine ⟨min R R0, lt_min hR hR0, min_le_right R R0, ?_, fun ε hε => ?_⟩
  · intro p hp
    have hp2 : p ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) (2 * ρ) :=
      ⟨ball_subset_ball (min_le_left R R0) hp.1, hρρ hp.2⟩
    have hp3 : p ∈ ball (0 : ℂ) (min R R0) ×ˢ ball (0 : ℂ) (2 * ρ) := ⟨hp.1, hρρ hp.2⟩
    refine (hxA p hp2).congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp3] with q hq
    exact (hsel q.1 hq.1 q.2 hq.2).symm
  · have hεR : ε ∈ ball (0 : ℂ) R := ball_subset_ball (min_le_left R R0) hε
    refine ⟨(hsel ε hε 0 (mem_ball_self hρ2)).trans (hx ε hεR).1, fun t ht => ?_⟩
    have ht2 : t ∈ ball (0 : ℂ) (2 * ρ) := hρρ ht
    have heq : ft11Sel (ft9RayFieldOf (aux ε) (g ε) θ) (x0 ε) (2 * ρ) =ᶠ[𝓝 t] x ε :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht2) fun s hs => hsel ε hε s hs
    rw [heq.deriv_eq, hsel ε hε t ht2]
    exact ⟨ball_subset_ball hr.le ((hx ε hεR).2 t ht2).2.1, ((hx ε hεR).2 t ht2).2.2⟩

private theorem ft14_rayField_diff_proof (h_part : T_holo_partial_differentiable)
    (L : RawSourceOpticalLift) (i : K5Chart) (z0 : P9Pt) (c : MPt)
    {R0 r0 : ℝ}
    (hG : DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0))
    (ha : ∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => L.auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0))
    (hdet : ∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2).det ≠ 0) :
    DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ft11RayField L i q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) := by
  have hmA : DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ((q.1.1, q.2) : ℂ × MPt))
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) :=
    (differentiable_fst.fst.prodMk differentiable_snd).differentiableOn
  have hmapsA : Set.MapsTo (fun q : (ℂ × P9Pt) × MPt => ((q.1.1, q.2) : ℂ × MPt))
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
    fun q hq => Set.mk_mem_prod hq.1.1 hq.2
  exact ft11h_field_diff h_part (fun q : ℂ × P9Pt => L.auxMetric q.1)
    (fun (q : ℂ × P9Pt) (y : MPt) => L.graph q.1 i y ![q.2 2, q.2 4])
    ((isOpen_ball.prod isOpen_ball).prod isOpen_ball) hG
    (fun a b => (ha a b).comp hmA hmapsA) (fun q hq => hdet _ (hmapsA hq))

theorem S_5_ft14_ray_core_v1_v1
    (h_star : T_holo_star_primitive)
    (h_ser : T_holo_series_differentiable)
    (h_osg : T_holo_osgood)
    (h_cb : T_holo_fderiv_cauchy_bound)
    (h_part : T_holo_partial_differentiable)
    (h_ft9 : T_5_ft9_ode_v1) :
    T_5_ft14_ray_core_v1 :=
  ⟨ft10_ode_unique_proof h_cb,
   ft11_sel_eq_proof h_cb,
   ft11_sel_param_proof h_star h_ser h_osg h_cb,
   ft11_ray_start_analytic_proof h_star h_ser h_osg h_cb h_part,
   ft11_sel_ray_of_build_proof h_cb h_part h_ft9,
   ft14_rayField_diff_proof h_part⟩

end ProjectiveTwistorEinsteinGerms.Cards
