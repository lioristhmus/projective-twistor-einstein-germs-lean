module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_path_buffer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_compact_phase_paths_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Topology Matrix

set_option maxHeartbeats 750000 in
theorem S_9_7_stored_f4_path_buffer_v1_v1
    (hPaths : T_9_7_stored_compact_phase_paths_v1) : T_9_7_stored_f4_path_buffer_v1 := by
  intro n P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT A A₀ tube
  let R := (Rs * Re + B.Tc) / 2
  have hProduct : Rs * Re < R := by dsimp [R]; linarith
  have hRT' : R < B.Tc := by dsimp [R]; linarith
  have h1Prod : 1 < Rs * Re := by nlinarith
  have h1R : 1 < R := h1Prod.trans hProduct
  obtain ⟨Ω, O, hΩ, hRet, hΩB, hO, hZero, hPaths⟩ := hPaths P a W B ℓ ℓMax K Cc ha hP hW hB R h1R hRT'
  refine ⟨Ω, O, hΩ, hRet, hΩB, hO, hZero, ?_⟩
  intro i j k l V J C₀ hV
  let I : J := ⟨i, by simp [J]⟩
  let J' : J := ⟨j, by simp [J]⟩
  let K' : J := ⟨k, by simp [J]⟩
  let L' : J := ⟨l, by simp [J]⟩
  let E := GenerationParam n × ℂ × ℂ × ℝ
  let p : E → GenerationParam n := Prod.fst
  let T := closedBall (0 : ℂ) Rs ×ˢ closedBall (0 : ℂ) Re ×ˢ Icc (0 : ℝ) 1
  let C := a.retained ×ˢ T
  have hT : IsCompact T := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hC : IsCompact C := ha.2.1.prod hT
  let τ : Fin 3 → E → ℂ :=
    ![fun _ => 0, fun x => x.2.1 * x.2.2.1, fun x => ((1 - x.2.2.2 : ℝ) : ℂ) * x.2.1 * x.2.2.1]
  have hτ (b : Fin 3) : Continuous (τ b) := by
    have hs : Continuous (fun x : E => x.2.1) := continuous_fst.comp continuous_snd
    have hε : Continuous (fun x : E => x.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hσ : Continuous (fun x : E => x.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
    fin_cases b
    · exact continuous_const
    · exact hs.mul hε
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub hσ)).mul hs).mul hε
  have hτC (b : Fin 3) : Set.MapsTo (τ b) C (ball 0 R) := by
    rintro ⟨p, s, ε, σ⟩ ⟨_, hs, hε, hσ⟩
    have hs' : ‖s‖ ≤ Rs := by simpa only [mem_closedBall, dist_zero_right] using hs
    have hε' : ‖ε‖ ≤ Re := by simpa only [mem_closedBall, dist_zero_right] using hε
    have hBnd : ‖s‖ * ‖ε‖ ≤ Rs * Re :=
      mul_le_mul hs' hε' (norm_nonneg ε) (zero_le_one.trans hRs.le)
    have hσ' : ‖((1 - σ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ.2)]
      linarith [hσ.1]
    fin_cases b
    · exact mem_ball_self (zero_lt_one.trans h1R)
    · change s * ε ∈ ball (0 : ℂ) R
      exact mem_ball_zero_iff.mpr (by rw [norm_mul]; exact hBnd.trans_lt hProduct)
    · change ((1 - σ : ℝ) : ℂ) * s * ε ∈ ball (0 : ℂ) R
      apply mem_ball_zero_iff.mpr
      rw [mul_assoc, norm_mul, norm_mul]
      exact ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg s) (norm_nonneg ε)) hσ').trans hBnd).trans_lt hProduct
  let path : Fin 4 → List (J × Fin 3) :=
    ![[(J', 1)], [(J', 1), (K', 1)], [(J', 1), (K', 1), (L', 1)], [(J', 2), (I, 0), (J', 0), (I, 1)]]
  obtain ⟨G, δ, hG, hCG, _, hδ, hPaths⟩ :=
    hPaths E (Fin 4) (Fin 3) C p τ hC continuous_fst hτ (fun _ hx => hx.1) hτC J I path
      (fun _ u => V u.1) (fun _ u => hV u.1 u.2)
  obtain ⟨G₀, T', hG₀, _, hCG₀, hTT', hGT'⟩ := generalized_tube_lemma ha.2.1 hT hG hCG
  let Ω₀ := G₀ ∩ Ω
  refine ⟨Ω₀, δ, hG₀.inter hΩ, fun _ hp => ⟨hCG₀ hp, hRet hp⟩, inter_subset_right, hδ, ?_⟩
  intro p hp s hs ε hε σ hσ q hq t t' In qj qk q₁ q₂ q₃
  let x : E := (p, s, ε, σ)
  have hxG : x ∈ G := hGT' ⟨hp.1, hTT' ⟨hs, hε, hσ⟩⟩
  have hxq : (x, q) ∈ G ×ˢ tube (Metric.cthickening δ C₀) := ⟨hxG, hq⟩
  have hA1 := (hPaths 0).2 hxq
  have hA2 := (hPaths 1).2 hxq
  have hA3 := (hPaths 2).2 hxq
  have hMix := (hPaths 3).2 hxq
  have hPath1 : In i j t q := ⟨hA1.1.1.2, hA1.1.2⟩
  have hPath2 : In j k t qj := ⟨hA2.2.1.1.2, hA2.2.1.2⟩
  have hPath3 : In k l t qk := ⟨hA3.2.2.1.1.2, hA3.2.2.1.2⟩
  have hEnd1 : qj ∈ tube (V j) := hA1.2.2
  have hEnd2 : qk ∈ tube (V k) := hA2.2.2.2
  have hEnd3 : A k l p t qk ∈ tube (V l) := hA3.2.2.2.2
  have hMix1 : In i j t' q := ⟨hMix.1.1.2, hMix.1.2⟩
  have hMix2 : In j i 0 q₁ := ⟨hMix.2.1.1.2, hMix.2.1.2⟩
  have hZ1 : A j i p 0 q₁ = q₂ := hZero j i p hp.2 hMix2.1
  have hMix3 : In i j 0 (A j i p 0 q₁) := ⟨hMix.2.2.1.1.2, hMix.2.2.1.2⟩
  rw [hZ1] at hMix3
  have hZ2 : A i j p 0 q₂ = q₃ := hZero i j p hp.2 hMix3.1
  have hMix4 : In j i t (A i j p 0 (A j i p 0 q₁)) := ⟨hMix.2.2.2.1.1.2, hMix.2.2.2.1.2⟩
  rw [hZ1, hZ2] at hMix4
  have hMixEnd : A j i p t (A i j p 0 (A j i p 0 q₁)) ∈ tube (V i) := hMix.2.2.2.2.2
  rw [hZ1, hZ2] at hMixEnd
  exact ⟨hPath1, hPath2, hPath3, hEnd1, hEnd2, hEnd3, hMix1, hMix2, hMix3, hMix4, hMixEnd⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
