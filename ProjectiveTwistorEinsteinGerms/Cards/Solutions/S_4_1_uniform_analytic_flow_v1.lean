module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_analytic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_1_uniform_analytic_flow_v1 (h₁ : T_4_1_flow_exists) (h₂ : T_4_1_flow_uniqueness)
    (h₃ : T_4_1_flow_analytic) : T_4_1_uniform_analytic_flow := by
  have hex := h₁
  unfold T_4_1_flow_exists at hex
  have huniq := h₂
  unfold T_4_1_flow_uniqueness at huniq
  have han := h₃
  unfold T_4_1_flow_analytic at han
  unfold T_4_1_uniform_analytic_flow
  intro R M hR
  obtain ⟨T, hT, hsol⟩ := hex R M hR
  refine ⟨T, hT, ?_⟩
  intro Q S _ _ _ _ _ _ U F hU hFa hFb
  have hall : ∀ p : Q × S, ∃ γ : ℝ → S, p.1 ∈ U → p.2 ∈ Metric.ball (0 : S) (R / 2) →
      γ 0 = p.2 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt γ (F (p.1, γ t)) (Set.Icc (0 : ℝ) T) t ∧ ‖γ t‖ ≤ 3 * R / 4 := by
    intro p
    by_cases hp : p.1 ∈ U ∧ p.2 ∈ Metric.ball (0 : S) (R / 2)
    · obtain ⟨γ, hγ⟩ := hsol Q S U F hFa hFb p.1 hp.1 p.2 hp.2
      exact ⟨γ, fun _ _ => hγ⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose γ hγ using hall
  have hΦ : ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : S) (R / 2),
      (fun z : (Q × S) × ℝ => γ z.1 z.2) ((q, y), 0) = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s => (fun z : (Q × S) × ℝ => γ z.1 z.2) ((q, y), s))
          (F (q, (fun z : (Q × S) × ℝ => γ z.1 z.2) ((q, y), t))) (Set.Icc (0 : ℝ) T) t ∧
        ‖(fun z : (Q × S) × ℝ => γ z.1 z.2) ((q, y), t)‖ ≤ 3 * R / 4 :=
    fun q hq y hy => hγ (q, y) hq hy
  refine ⟨fun z => γ z.1 z.2, han Q S U F R M T (fun z => γ z.1 z.2) hU hR hFa hFb hΦ, ?_⟩
  intro q hq y hy
  refine ⟨(hΦ q hq y hy).1, (hΦ q hq y hy).2, ?_⟩
  intro T' γ' hT' h0 hγ' t ht
  have hρ : 3 * R / 4 < R := by linarith
  refine huniq Q S U F R M (3 * R / 4) T' hρ hFa hFb q hq γ' (fun s => γ (q, y) s) ?_ hγ' ?_ t ht
  · rw [h0]
    exact ((hΦ q hq y hy).1).symm
  · intro s hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hT'⟩
    have hd := (hΦ q hq y hy).2 s hsT
    exact ⟨hd.1.mono (Set.Icc_subset_Icc le_rfl hT'), hd.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
