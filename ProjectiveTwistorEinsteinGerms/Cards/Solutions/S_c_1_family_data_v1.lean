module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_ops
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_bounds
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_family_data_v1.sect {k : ℕ} {U : Set (Fin k → ℂ)} {ρ : ℝ}
    {g : (Fin k → ℂ) → C1Pt → ℂ}
    (hg : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc ρ))
    (p : Fin k → ℂ) (hp : p ∈ U) : DifferentiableOn ℂ (g p) (c1Polydisc ρ) :=
  hg.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
    fun _ hx => ⟨hp, hx⟩

theorem S_c_1_family_data_v1.at_mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) :
    c1AtTime 0 x ∈ c1Polydisc ρ := by
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x 0 0 ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [Function.update_self, norm_zero]
    exact hρ
  · rw [Function.update_of_ne hj]
    exact (norm_le_pi_norm x j).trans_lt hx'

theorem S_c_1_family_data_v1 (h₁ : T_c_1_family_ops) (h₂ : T_holo_series_differentiable)
    (h₃ : T_c_1_poisson_bounds) : T_c_1_family_data := by
  have hops := h₁
  unfold T_c_1_family_ops at hops
  have hser := h₂
  unfold T_holo_series_differentiable at hser
  have hpb := h₃
  unfold T_c_1_poisson_bounds at hpb
  unfold T_c_1_family_data
  intro ε k U R M T hU hR hT hM
  have hW : IsOpen (U ×ˢ c1Polydisc (R / 16)) := hU.prod Metric.isOpen_ball
  have h16 : U ×ˢ c1Polydisc (R / 16) ⊆ U ×ˢ c1Polydisc R :=
    Set.prod_mono subset_rfl (Metric.ball_subset_ball (by linarith))
  have hTc : ∀ a b, DifferentiableOn ℂ
      (fun q : (Fin k → ℂ) × C1Pt => c1Comp (T q.1) a b q.2) (U ×ˢ c1Polydisc R) :=
    fun a b => differentiableOn_pi.1 (differentiableOn_pi.1 hT a) b
  have hLap : ∀ g : (Fin k → ℂ) → C1Pt → ℂ,
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc R) →
      ∀ j : ℕ, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1LapTan^[j] (g q.1) q.2)
        (U ×ˢ c1Polydisc R) := by
    intro g hg j
    induction j with
    | zero => exact hg
    | succ j ih =>
      have he : (fun q : (Fin k → ℂ) × C1Pt => c1LapTan^[j + 1] (g q.1) q.2) =
          fun q => c1D 2 (c1D 2 (c1LapTan^[j] (g q.1))) q.2 +
            c1D 3 (c1D 3 (c1LapTan^[j] (g q.1))) q.2 := by
        funext q
        rw [Function.iterate_succ_apply']
        rfl
      rw [he]
      have h2 := (hops k U R (fun p => c1D 2 (c1LapTan^[j] (g p))) hU
        ((hops k U R (fun p => c1LapTan^[j] (g p)) hU ih).1 2)).1 2
      have h3 := (hops k U R (fun p => c1D 3 (c1LapTan^[j] (g p))) hU
        ((hops k U R (fun p => c1LapTan^[j] (g p)) hU ih).1 3)).1 3
      exact h2.fun_add h3
  have hI : ∀ g : (Fin k → ℂ) → C1Pt → ℂ,
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => g q.1 q.2) (U ×ˢ c1Polydisc R) →
      ∀ n : ℕ, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1I1^[n] (g q.1) q.2)
        (U ×ˢ c1Polydisc R) := by
    intro g hg n
    induction n with
    | zero => exact hg
    | succ n ih =>
      have he : (fun q : (Fin k → ℂ) × C1Pt => c1I1^[n + 1] (g q.1) q.2) =
          fun q => c1I1 (c1I1^[n] (g q.1)) q.2 := by
        funext q
        rw [Function.iterate_succ_apply']
      rw [he]
      exact (hops k U R (fun p => c1I1^[n] (g p)) hU ih).2.1
  have hS00 : DifferentiableOn ℂ
      (fun q : (Fin k → ℂ) × C1Pt => c1Slice (c1Comp (T q.1) 0 0) q.2) (U ×ˢ c1Polydisc R) :=
    (hops k U R (fun p => c1Comp (T p) 0 0) hU (hTc 0 0)).2.2
  -- the terms of the Poisson series
  have hF : ∀ j : ℕ, DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => (-1 : ℂ) ^ j *
      (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp (T q.1) 0 0)))) q.2)
      (U ×ˢ c1Polydisc (R / 16)) := fun j =>
    ((hI (fun p => c1LapTan^[j] (c1Slice (c1Comp (T p) 0 0)))
      (hLap (fun p => c1Slice (c1Comp (T p) 0 0)) hS00 j) (2 * j + 2)).const_mul _).mono h16
  have hFb : ∀ j : ℕ, ∀ q ∈ U ×ˢ c1Polydisc (R / 16), ‖(-1 : ℂ) ^ j *
      (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp (T q.1) 0 0)))) q.2‖ ≤
        4 * M * (R / 16) ^ 2 * (1 / 2) ^ j := by
    intro j q hq
    have hgd : DifferentiableOn ℂ (c1Slice (c1Comp (T q.1) 0 0)) (c1Polydisc R) :=
      S_c_1_family_data_v1.sect (g := fun p => c1Slice (c1Comp (T p) 0 0)) hS00 q.1 hq.1
    have hgb : ∀ x ∈ c1Polydisc R, ‖c1Slice (c1Comp (T q.1) 0 0) x‖ ≤ M := fun x hx =>
      ((norm_le_pi_norm (T q.1 (c1AtTime 0 x) 0) 0).trans
        (norm_le_pi_norm (T q.1 (c1AtTime 0 x)) 0)).trans
        (hM q.1 hq.1 _ (S_c_1_family_data_v1.at_mem R x hx))
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (hpb R M _ hR hgd hgb j q.2 hq.2).2
  have hsum : Summable (fun j : ℕ => 4 * M * (R / 16) ^ 2 * ((1 : ℝ) / 2) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hf : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1PoissonF ε (T q.1) q.2)
      (U ×ˢ c1Polydisc (R / 16)) := by
    have h := (hser ((Fin k → ℂ) × C1Pt) ℕ _ (fun j q => (-1 : ℂ) ^ j *
      (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp (T q.1) 0 0)))) q.2) hW hF
      (fun q hq => by
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW q hq
        exact ⟨r, hr, hball, _, hsum, fun j y hy => hFb j y (hball hy)⟩)).1
    exact h.const_mul (-2 * ε)
  -- the data `B_12`, `B_13`, `B_11`
  have hB12 : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataB12 (T q.1) q.2)
      (U ×ˢ c1Polydisc R) :=
    (hops k U R (fun p => c1Slice (c1Comp (T p) 0 2)) hU
      (hops k U R (fun p => c1Comp (T p) 0 2) hU (hTc 0 2)).2.2).2.1.const_mul 2
  have hB13 : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataB13 (T q.1) q.2)
      (U ×ˢ c1Polydisc R) :=
    (hops k U R (fun p => c1Slice (c1Comp (T p) 0 3)) hU
      (hops k U R (fun p => c1Comp (T p) 0 3) hU (hTc 0 3)).2.2).2.1.const_mul 2
  have hB11 : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => c1DataB11 (T q.1) q.2)
      (U ×ˢ c1Polydisc R) := by
    have hin : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt =>
        2 * c1Slice (c1Comp (T q.1) 0 1) q.2 - c1D 2 (c1DataB12 (T q.1)) q.2
          - c1D 3 (c1DataB13 (T q.1)) q.2) (U ×ˢ c1Polydisc R) :=
      ((((hops k U R (fun p => c1Comp (T p) 0 1) hU (hTc 0 1)).2.2).const_mul 2).fun_sub
        ((hops k U R (fun p => c1DataB12 (T p)) hU hB12).1 2)).fun_sub
        ((hops k U R (fun p => c1DataB13 (T p)) hU hB13).1 3)
    exact (hops k U R (fun p x => 2 * c1Slice (c1Comp (T p) 0 1) x
      - c1D 2 (c1DataB12 (T p)) x - c1D 3 (c1DataB13 (T p)) x) hU hin).2.1
  refine ⟨differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_,
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => ?_⟩
  · have he : (fun q : (Fin k → ℂ) × C1Pt => c1DataA ε (T q.1) q.2 a b) =
        if a = b ∧ a ≠ 0 then (fun q : (Fin k → ℂ) × C1Pt => c1PoissonF ε (T q.1) q.2)
        else fun _ => 0 := by
      funext q
      simp only [c1DataA]
      split_ifs <;> rfl
    rw [he]
    split_ifs
    · exact hf
    · exact differentiableOn_const 0
  · have he : (fun q : (Fin k → ℂ) × C1Pt => c1DataB ε (T q.1) q.2 a b) =
        if a = 0 ∧ b = 0 then (fun _ => 0)
        else if a = 0 then (fun q : (Fin k → ℂ) × C1Pt => -ε * c1D b (c1PoissonF ε (T q.1)) q.2)
        else if b = 0 then (fun q : (Fin k → ℂ) × C1Pt => -ε * c1D a (c1PoissonF ε (T q.1)) q.2)
        else if a = 1 ∧ b = 1 then (fun q : (Fin k → ℂ) × C1Pt => c1DataB11 (T q.1) q.2)
        else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then
          (fun q : (Fin k → ℂ) × C1Pt => c1DataB12 (T q.1) q.2)
        else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then
          (fun q : (Fin k → ℂ) × C1Pt => c1DataB13 (T q.1) q.2)
        else (fun _ => 0) := by
      funext q
      simp only [c1DataB]
      split_ifs <;> rfl
    rw [he]
    split_ifs
    · exact differentiableOn_const 0
    · exact ((hops k U (R / 16) (fun p => c1PoissonF ε (T p)) hU hf).1 b).const_mul _
    · exact ((hops k U (R / 16) (fun p => c1PoissonF ε (T p)) hU hf).1 a).const_mul _
    · exact hB11.mono h16
    · exact hB12.mono h16
    · exact hB13.mono h16
    · exact differentiableOn_const 0

end ProjectiveTwistorEinsteinGerms.Cards
