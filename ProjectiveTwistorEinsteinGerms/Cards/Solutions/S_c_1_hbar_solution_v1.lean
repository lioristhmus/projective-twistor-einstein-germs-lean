module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_hbar_solution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_gauge_propagation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_constraint_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_gauge_initial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_hbar_solution_v1.shrink {c r : ℝ} (hr : 0 ≤ r) (hc : c ≤ 1) :
    c1Polydisc (c * r) ⊆ c1Polydisc r :=
  Metric.ball_subset_ball (mul_le_of_le_one_left hr hc)

theorem S_c_1_hbar_solution_v1.slice (x : C1Pt) (hx0 : x 0 = 0) : c1AtTime 0 x = x := by
  unfold c1AtTime
  rw [← hx0]
  exact Function.update_eq_self 0 x

theorem S_c_1_hbar_solution_v1 (h₁ : T_c_1_partial_calculus) (h₂ : T_c_1_gauge_propagation)
    (h₃ : T_c_1_wave_uniqueness) (h₄ : T_c_1_constraint_data) (h₅ : T_c_1_wave_series)
    (h₆ : T_c_1_gauge_initial) : T_c_1_hbar_solution := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  have hGP := h₂
  unfold T_c_1_gauge_propagation at hGP
  have hWU := h₃
  unfold T_c_1_wave_uniqueness at hWU
  have hCD := h₄
  unfold T_c_1_constraint_data at hCD
  have hWS := h₅
  unfold T_c_1_wave_series at hWS
  have hGI := h₆
  unfold T_c_1_gauge_initial at hGI
  unfold T_c_1_hbar_solution
  intro ε hε
  obtain ⟨c₁, C₁, hc₁, hc₁1, hC₁, hCDε⟩ := hCD ε hε
  obtain ⟨c₂, C₂, hc₂, hc₂1, hC₂, hWSε⟩ := hWS ε hε
  refine ⟨c₂ * c₁, C₂ * (C₁ + c₁ * C₁ + c₁ ^ 2), mul_pos hc₂ hc₁,
    (mul_le_of_le_one_left hc₁.le hc₂1).trans hc₁1, by positivity, ?_⟩
  intro R M T hR hTd hTsym hTdiv hTb
  have hR' : 0 < c₁ * R := mul_pos hc₁ hR
  have hsub1 : c1Polydisc (c₁ * R) ⊆ c1Polydisc R := S_c_1_hbar_solution_v1.shrink hR.le hc₁1
  have hsub2 : c1Polydisc (c₂ * (c₁ * R)) ⊆ c1Polydisc (c₁ * R) :=
    S_c_1_hbar_solution_v1.shrink hR'.le hc₂1
  obtain ⟨hAd, hBd, hAb, hBb, hg0, hg1⟩ := hCDε R M T hR hTd hTb
  obtain ⟨hhd, hhsym, hbox, hbd, hinit⟩ := hWSε (c₁ * R) M (C₁ * R ^ 2 * M) (C₁ * R * M) T hR'
    (hTd.mono hsub1) (fun x hx => hTsym x (hsub1 hx)) hAd hBd (fun x hx => hTb x (hsub1 hx))
    hAb hBb
  rw [mul_assoc c₂ c₁ R]
  set U := c1Polydisc (c₂ * (c₁ * R))
  have hUo : IsOpen U := Metric.isOpen_ball
  have hg1' : ∀ x ∈ U, x 0 = 0 → ∀ b, -c1LapSpace (c1Comp (c1DataA ε T) 0 b) x -
      2 * T x 0 b + ∑ i : Fin 3, c1D i.succ (c1Comp (c1DataB ε T) i.succ b) x = 0 := by
    intro x hx hx0 b
    have h := hg1 x (hsub2 hx) b
    rwa [S_c_1_hbar_solution_v1.slice x hx0] at h
  have hgi := hGI ε hε U (c1HBar ε T) (c1DataA ε T) (c1DataB ε T) T hUo hhd
    (hAd.mono hsub2) (hBd.mono hsub2) hbox hinit (fun x hx _ b => hg0 x (hsub2 hx) b) hg1'
  have hprop := hGP ε hε U (c1HBar ε T) T hUo hhd hbox
    (fun x hx b => hTdiv x (hsub1 (hsub2 hx)) b)
  have hβd : ∀ b, DifferentiableOn ℂ (c1Div ε (c1HBar ε T) b) U := by
    intro b
    show DifferentiableOn ℂ
      (fun x => ∑ a, c1EtaInv ε a * c1D a (c1Comp (c1HBar ε T) a b) x) U
    exact DifferentiableOn.fun_sum fun a _ =>
      ((hpc U _ hUo (differentiableOn_pi.1 (differentiableOn_pi.1 hhd a) b)).1 a).const_mul _
  have hgauge : ∀ x ∈ U, ∀ b, c1Div ε (c1HBar ε T) b x = 0 := fun x hx b =>
    hWU ε hε (c₂ * (c₁ * R)) (c1Div ε (c1HBar ε T) b) (mul_pos hc₂ hR') (hβd b)
      (fun y hy => hprop y hy b) (fun y hy hy0 => hgi y hy hy0 b) x hx
  refine ⟨hhd, hhsym, hgauge, hbox, fun x hx => (hbd x hx).trans (le_of_eq ?_)⟩
  ring

end ProjectiveTwistorEinsteinGerms.Cards
