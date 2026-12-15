module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f4_edge_domains_from_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

theorem S_9_7_f4_edge_domains_from_phase_v1_v1 :
    T_9_7_f4_edge_domains_from_phase_v1 := by
  intro ι E _ _ _ R Ω isFwd O_src O_tgt φ₀ A₀ Φ Ψ A i j V W E₀ hVo hVc hWo hWc
    hSo hSc hTo hTc hVs hWs hSs hTs hCf hCr hScale hLocal hDiag hWt hWrev hActual hRefInv
  unfold f4EdgeDomainCompat
  by_cases h : i = j
  · rw [ite_eq_left h]
    exact hLocal V W hVs hWs hVo hVc hWo hWc (hDiag h)
  rw [ite_eq_right h]
  by_cases hF : isFwd i j = true
  · rw [ite_eq_left hF]
    let Y := O_src i j ∩ A₀ i j ⁻¹' V
    have hYo : IsOpen Y := hCf.isOpen_inter_preimage hSo hVo
    have hYc : f1IsConic Y := by
      intro q hq c hc
      refine ⟨hSc q hq.1 c hc, ?_⟩
      change A₀ i j (q.1, c • q.2) ∈ V
      rw [hScale i j q c (hSs hq.1) hc]
      exact hVc (A₀ i j q) hq.2 c hc
    refine ⟨Y, hYo, hYc, inter_subset_left, hWt, hLocal V Y hVs (inter_subset_left.trans hSs) hVo hVc hYo hYc fun _ hq => hq.2, ?_⟩
    intro s hs μ hμ q hq
    obtain ⟨hAV, hSrc, hAct, _⟩ := hActual s hs μ hμ q hq
    refine ⟨hSrc, ?_⟩
    change A₀ i j (Φ i j s μ q) ∈ V
    rw [hAct]
    exact hAV.1
  · rw [ite_eq_right hF]
    let X := O_tgt j i ∩ A₀ j i ⁻¹' W
    have hXo : IsOpen X := hCr.isOpen_inter_preimage hTo hWo
    have hXc : f1IsConic X := by
      intro q hq c hc
      refine ⟨hTc q hq.1 c hc, ?_⟩
      change A₀ j i (q.1, c • q.2) ∈ W
      rw [hScale j i q c (hTs hq.1) hc]
      exact hWc (A₀ j i q) hq.2 c hc
    refine ⟨X, hXo, hXc, inter_subset_left, hLocal X W (inter_subset_left.trans hTs) hWs hXo hXc hWo hWc hWrev, ?_⟩
    intro s hs μ hμ w hw
    have hInv := hRefInv w hw.1 hw.2
    have h := hActual s hs μ hμ (A₀ j i w) hw.2
    rw [hInv] at h
    rw [h.2.2.2]
    exact h.1

end ProjectiveTwistorEinsteinGerms.Cards

end
