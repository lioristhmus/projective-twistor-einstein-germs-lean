module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_e_5_einstein_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_convex_quotient_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_inner_quotient_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Restrict the very same hit and graph to the parent required by E.5.
The two independent transverse bounds and the closed angular bound ensure that
joint analyticity is available even at the edge of the incidence test. -/
theorem S_e_2_e_5_einstein_family_v1_v1
    (hParent : T_e_2_convex_quotient_family_v1)
    (hInner : T_e_2_inner_quotient_family_v1)
    (hOperators : T_e_5_filtration_families) :
    T_e_2_e_5_einstein_family_v1 := by
  intro P _ _ _ W K Λ g ρ E hW hK hKn hKW hData hg hE
  obtain ⟨V, R, s, t, r, M, Ψ, H, Γ, hV, hKV, hVW, ht, hts, hsR, hRρ,
    hHdef, hΓdef, hF, hΨ, hH, hΓ, hr, hM, hrt, hMt, hMr,
    hQ, hG0, hU, hO, hSat, hClosed⟩ :=
    hParent P W K Λ g ρ E hW hK hKn hKW hData hg hE
  let U := fun b => e2BufferedUV1 r M (Γ b)
  let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
  let φ := fun b => e2BufferedPhiV1 (H b)
  have hrs : r ≤ s := by linarith
  have h2rs : 2 * r ≤ s := by linarith
  have hMs : (M+1)*r ≤ s := by linarith
  have hs : 0 < s := by linarith
  have hDataV := fun b hb => And.intro (hData b (hVW hb)).1
    (And.intro (hData b (hVW hb)).2.1 (hQ b hb))
  have hHa : ∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
      (V ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2)) := by
    intro a q hq
    exact hH a q ⟨hq.1, ball_subset_ball hrs hq.2.1,
      ball_subset_ball (by norm_num : (2 : ℝ) ≤ 7 / 2) hq.2.2⟩
  have hGa : ∀ a, AnalyticOnNhd ℂ
      (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
      {q | q.1 ∈ V ∧ q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧ q.2.2 ∈ U q.1 a} := by
    intro a q hq
    have hz := hq.2.2
    exact hΓ a q ⟨hq.1, ball_subset_ball h2rs hq.2.1, hz.1.trans_le hMs,
      hz.2.1.trans_le hMs, hz.2.2.1.trans (by norm_num)⟩
  have hGa0 : ∀ b ∈ V, ∀ a, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ),
      Γ b a 0 ![0, 0, ζ] = (0, ζ) ∧ ContinuousAt
        (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
        (b, 0, ![0, 0, ζ]) := by
    intro b hb a ζ hζ
    have hζ' : ‖ζ‖ ≤ 4 / 3 := by simpa [mem_closedBall, dist_zero_right] using hζ
    have hz : ‖(0 : ℂ)‖ < s := by simpa using hs
    exact ⟨hG0 b hb a ζ hζ, (hΓ a (b, 0, ![0,0,ζ])
      ⟨hb, mem_ball_self hs, hz, hz, hζ'.trans_lt (by norm_num)⟩).continuousAt⟩
  have hSub : V ×ˢ ball (0 : Point) ρ ⊆ W ×ˢ ball (0 : Point) ρ :=
    Set.prod_mono hVW Set.Subset.rfl
  obtain ⟨I, ε, U_in, O_in, hKI, hIV, hε, hεr, hFam⟩ :=
    hInner P V K Λ g ρ E R r U O φ Ψ H Γ hV hK hKn hKV hRρ hDataV
      (fun i j => (hg i j).mono hSub) (fun i j => (hE i j).mono hSub) hU
      (hO false true).1 (hO false true).2 hHa hGa hGa0
  exact ⟨V, R, s, t, r, M, Ψ, H, Γ, hV, hKV, hVW, ht, hts, hsR, hRρ,
    hHdef, hΓdef, hF, hΨ, hH, hΓ, hr, hM, hrt, hMt, hMr, hQ, hG0, hU, hO, hSat, hClosed,
    I, ε, U_in, O_in, hKI, hIV, hε, hεr, hFam,
    hOperators.2.1 P I Λ g ρ E R (r / 2) ε _ _ U_in O_in φ H Γ hFam⟩

end ProjectiveTwistorEinsteinGerms.Cards
