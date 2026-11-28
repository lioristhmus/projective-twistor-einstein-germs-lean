module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_original_analytic_formal_realization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalHorizontalNormalCoordinates OriginalHorizontalNormalRealization
open scoped Topology BigOperators

theorem S_4_1_record_realization_v1 (h₁ : T_4_1_original_analytic_formal_realization) :
    T_4_1_record_realization := by
  unfold T_4_1_record_realization
  intro R hR X
  have h := h₁
  unfold T_4_1_original_analytic_formal_realization at h
  have h2 := h R ‖X‖ hR (norm_nonneg X) X le_rfl
  dsimp only at h2
  obtain ⟨C, _hC, _hco, N, ρ, _hρ, _hρC, _hD, r, _s, hr, _hs, hDom, _hInv, hmark, hfd, hev,
    _hNL, _hRec, _hJet, _hTay, _hPres, _hGauss, _hInvT, _hLow, _hConn, _hRaised, _hCurv,
    _hJetT, _hpm, _hpi, _hpj, _hNat, hSrc, _hUniq, _hψ, _hiso⟩ := h2
  refine ⟨normalMetric N, r, ⟨N.metric_analytic,
    Eventually.of_forall (fun x i j => normal_metric_symmetric N x i j), N.metric_mark,
    OriginalAnalyticFormalRealization.normal_einstein_germ_of_domain N hr hDom⟩,
    ⟨hr, N.metric_mark, ?_⟩, hfd, ?_⟩
  · intro x hx
    obtain ⟨_hχ, hA, hdet, _hIA, _hmem, _hψχ, hRic, hRad⟩ := hDom x hx
    refine ⟨hA, hdet, fun i j => normal_metric_symmetric N x i j, ?_, hRad⟩
    intro b c
    have hb := hRic b c
    rw [hev] at hb
    exact hb
  · intro n
    have hs := hSrc n
    exact ⟨congrArg Prod.fst hs, congrArg Prod.snd hs⟩

end ProjectiveTwistorEinsteinGerms.Cards
