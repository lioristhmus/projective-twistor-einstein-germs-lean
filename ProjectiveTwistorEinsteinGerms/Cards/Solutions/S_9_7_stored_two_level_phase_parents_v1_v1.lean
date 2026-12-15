module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_two_level_contact_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_hamiltonian_on_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_two_level_phase_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

theorem S_9_7_stored_two_level_phase_parents_v1_v1
    (hContact : T_9_7_stored_two_level_contact_parents_v1)
    (hPhase : T_9_7_stored_hamiltonian_on_parents_v1) :
    T_9_7_stored_two_level_phase_parents_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hR A ref tube E T
  let R := Rs * Re
  have h1R : 1 < R := by dsimp [R]; nlinarith
  obtain ⟨Ω, hΩ, hRet, hΩB, hAll⟩ := hContact P a W B ℓ ℓMax K Cc ha hP hW hB R h1R hR
  obtain ⟨p₀, hp₀⟩ := ha.2.2.1
  have hpΩ := hRet hp₀
  refine ⟨Ω, hΩ, hRet, hΩB, ?_⟩
  intro i j Φ Ψ ψ H M
  obtain ⟨U_big, U_mid, U_tgt, V_big, V_mid, V_src, hU, hV, hTM, hMB, hSM, hVB,
    hA, hG, hc, hd, hZero, hRead⟩ := hAll i j
  have hB₀ := hU U_big (by simp)
  have hM₀ := hU U_mid (by simp)
  have hT₀ := hU U_tgt (by simp)
  have hV₀ := hV V_big (by simp)
  have hVM := hV V_mid (by simp)
  have hVS := hV V_src (by simp)
  let D := Ω ×ˢ Metric.ball (0 : ℂ) R
  have hInc : D ⊆ Ω ×ˢ Metric.closedBall (0 : ℂ) R := prod_mono Subset.rfl ball_subset_closedBall
  have hFixed : EqOn (A i j p₀ 0) (ref i j) (tube U_big) := by
    intro q hq
    let z := f1PhaseToContact q
    have hPoint : storedPoint (B.Y p₀ 0) i j z = k5Transition i j z :=
      (hZero p₀ hpΩ).1 hq.2
    have hMultiplier : B.Y p₀ 0 (.multiplier i j false) z = k5Multiplier i j z :=
      (hZero p₀ hpΩ).2.1 hq.2
    exact congrArg₂ f1ContactToPhase hPoint (congrArg (fun c : ℂ => c⁻¹ * q.2 0) hMultiplier)
  have hSrcEq (V : Set P9Pt) :
      tube U_big ∩ (A i j p₀ 0) ⁻¹' tube V = tube U_big ∩ (ref i j) ⁻¹' tube V := by
    ext q
    exact and_congr_right fun hq => by
      change (A i j p₀ 0 q ∈ tube V) ↔ (ref i j q ∈ tube V)
      rw [hFixed hq]
  obtain ⟨hFlowBig, _, _⟩ :=
    hPhase P a W B ℓ ℓMax K Cc hB Ω p₀ hΩ hpΩ hΩB Rs Re hRs hRe hR i j
      U_big U_mid V_big V_mid hB₀.1 hM₀.1 hV₀.1 hVM.1 hMB hVB
      (hA.mono (prod_mono hInc Subset.rfl)) (hG.mono (prod_mono hInc Subset.rfl))
      (hc.mono (prod_mono hInc Subset.rfl)) (hd.mono (prod_mono hInc Subset.rfl)) hZero
      (fun p hp t ht => by
        obtain ⟨hRay, hReadF, hReadG, hF, hInv, hInner, _, _⟩ := hRead p hp t ht
        exact ⟨hRay, hReadF, hReadG, hF, hInner, hInv⟩)
  obtain ⟨hFlowSmall, _, hActual⟩ :=
    hPhase P a W B ℓ ℓMax K Cc hB Ω p₀ hΩ hpΩ hΩB Rs Re hRs hRe hR i j
      U_big U_tgt V_big V_src hB₀.1 hT₀.1 hV₀.1 hVS.1 (hTM.trans hMB) (hSM.trans hVB)
      (hA.mono (prod_mono hInc Subset.rfl)) (hG.mono (prod_mono hInc Subset.rfl))
      (hc.mono (prod_mono hInc Subset.rfl)) (hd.mono (prod_mono hInc Subset.rfl)) hZero
      (fun p hp t ht => by
        obtain ⟨hRay, hReadF, hReadG, hF, _, _, hInner, hT⟩ := hRead p hp t ht
        exact ⟨hRay, hReadF, hReadG, hF, hT, hInner.mono_right hMB⟩)
  change f4IsClassicalTubeFlow T M (tube U_big ∩ (A i j p₀ 0) ⁻¹' tube V_mid)
    (tube U_mid) (tube U_big) H Φ Ψ at hFlowBig
  change f4IsClassicalTubeFlow T M (tube U_big ∩ (A i j p₀ 0) ⁻¹' tube V_src)
    (tube U_tgt) (tube U_big) H Φ Ψ at hFlowSmall
  rw [hSrcEq V_mid] at hFlowBig
  rw [hSrcEq V_src] at hFlowSmall
  refine ⟨U_big, U_mid, U_tgt, V_mid, V_src, hU, ?_, hTM, hMB, hSM, ?_, ?_,
    hFlowBig, hFlowSmall, ?_⟩
  · intro V h
    apply hV V
    simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
    exact Or.inr h
  · intro q hq
    exact ⟨hq.1, hq.2.1, hSM hq.2.2⟩
  · intro q hq
    have ht : (0 : ℂ) ∈ T := mem_ball_self (zero_lt_one.trans hRs)
    have hm : (0, p₀) ∈ M := ⟨mem_ball_self (zero_lt_one.trans hRe), hpΩ⟩
    have hqt : q ∈ tube U_tgt := ⟨hq.1, hT₀.2 hq.2⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hF, _, hZeroPhase, _⟩ := hFlowSmall
    have h := (hF 0 ht (0, p₀) hm q hqt).1
    rwa [hZeroPhase (0, p₀) hm q ⟨hq.1, hB₀.2 hq.2⟩] at h
  · intro s hs μ hμ
    obtain ⟨hRay, hActualBig, hActualF, hActualR, hInside⟩ := hActual s hs μ hμ
    have ht : s * μ.1 ∈ Metric.closedBall (0 : ℂ) R := by
      apply ball_subset_closedBall
      apply mem_ball_zero_iff.mpr
      rw [norm_mul]
      exact mul_lt_mul' (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp hμ.1)
        (norm_nonneg _) (zero_lt_one.trans hRs)
    have hM := hInside U_mid (hRead μ.2 hμ.2 (s * μ.1) ht).2.2.2.2.2.2.1
    change MapsTo (Ψ s μ) (tube U_big ∩ (A i j p₀ 0) ⁻¹' tube V_src) (tube U_mid) at hM
    rw [hSrcEq V_src] at hM
    refine ⟨hRay, hM, hActualBig, hActualF, ?_⟩
    intro q hq
    obtain ⟨hQ, hMember, hEq⟩ := hActualR q hq
    change ref j i q ∈ tube U_big ∩ (A i j p₀ 0) ⁻¹' tube V_src at hMember
    rw [hSrcEq V_src] at hMember
    exact ⟨hQ, hMember, hEq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
