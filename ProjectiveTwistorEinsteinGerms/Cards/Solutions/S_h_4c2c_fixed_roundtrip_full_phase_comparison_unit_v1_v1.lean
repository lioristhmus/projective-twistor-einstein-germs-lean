module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_full_phase_comparison_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_nondiagonal_operator_unit_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

private lemma h4c2_f1ContactToPhase_phaseToContact_overlap {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma phase_transition_diagonal {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    ∀ q ∈ O.OOp i i, f1ContactSymplect (O.phiY i i) (O.cY i i) q = q := by
  intro q hq
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hqU := (hO.1.2.1 i i).2.2 hq
  have hy := (hO.2.2.2.2.1 i).2 hqU
  unfold f1ContactSymplect
  rw [(hAt.2.2.1 i).2 _ hy, hCon.1.2.1 i _ hy, inv_one, one_mul]
  exact h4c2_f1ContactToPhase_phaseToContact_overlap ((hO.2.2.2.2.1 i).1 hqU)

theorem S_h_4c2c_fixed_roundtrip_full_phase_comparison_unit_v1_v1
    (hGeo : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    (hND : T_h_4c2c_fixed_roundtrip_nondiagonal_operator_unit_v1) :
    T_h_4c2c_fixed_roundtrip_full_phase_comparison_unit_v1 := by
  intro Lam ι κ ν O I R outer mid rho E phi psi h g k l T A B P hO hI hR hh hg hT Φ Ψ
    hPair hU hRestrict hGuard U a b
  let cb := mid b
  let ob := outer b
  let oa := outer a
  have hKb := hh.2.2.2.2.2
  have hLb := hg.2.2.2.2.2
  obtain ⟨hSingle,hDouble⟩ := hGeo hO hI hh
  obtain ⟨hAo,hAc,hAd,hBo,hBc,hBd,hAB,hBA,hLeft,hRight,hInner⟩ := hPair ob cb
  have run : ∀ D W, IsOpen D → f1IsConic D → D ⊆ R.UOp a →
      IsOpen W → f1IsConic W → W ⊆ R.OOp b a →
      MapsTo (f1ContactSymplect (R.phiY b a) (R.cY b a)) W D →
      g5IsNormalizedUnitary W (U a b) ∧
        ∀ m X, f1ZIsAnalytic m D X →
        f1ZEqOn W (l cb ob (k oa cb X)) (g5Ad (U a b) m (R.phiOp b a X)) := by
    intro D W hDo hDc hDs hWo hWc hWs hMaps
    let V := B ob cb ∩ (Φ ob cb ⁻¹' W)
    have hVbo : V ⊆ B ob cb := Set.inter_subset_left
    have hVo : IsOpen V :=
      ((hSingle ob cb).2.2.1.mono hBd).isOpen_inter_preimage hBo hWo
    have hVc : f1IsConic V := by
      intro q hq c hc
      refine ⟨hBc q hq.1 c hc,?_⟩
      change opCompPhaseMap O h ob cb (q.1,c • q.2) ∈ W
      rw [(hSingle ob cb).2.2.2.1 q (hBd hq.1) c hc]
      exact hWc _ hq.2 c hc
    have hVto : MapsTo (Φ ob cb) V W := fun _ hq => hq.2
    have hVfrom : MapsTo (Ψ cb ob) W V := by
      intro q hq
      have hA := (hGuard a b q (hWs hq)).1
      refine ⟨hAB hA,?_⟩
      change Φ ob cb (Ψ cb ob q) ∈ W
      rw [hLeft q hA]
      exact hq
    have hDom : ∀ q ∈ V, q ∈ I.O3Op cb cb cb ∩ opCompDov O I h ob oa cb cb := by
      intro q hq
      have hA := hGuard a b (Φ ob cb q) (hWs (hVto hq))
      have hRet := hA.2
      rw [hRight q (hVbo hq)] at hRet
      exact hRet
    have hSquare : ∀ q ∈ V, Φ oa cb q =
        f1ContactSymplect (R.phiY b a) (R.cY b a) (Φ ob cb q) := by
      intro q hq
      have hDom' := (hDom q hq).2
      have hD := hDom'
      rw [(hDouble ob oa cb cb).1] at hD
      have he := (hDouble ob oa cb cb).2.2.2.2 hDom'
      change f1ContactSymplect (O.phiY ob oa) (O.cY ob oa) (Φ ob cb q) =
        Φ oa cb (f1ContactSymplect (I.phiY cb cb) (I.cY cb cb) q) at he
      rw [phase_transition_diagonal I hI cb q hD.1.1.1] at he
      rw [(hRestrict b a).1,(hRestrict b a).2.1]
      exact he.symm
    have hSingleA : V ⊆ opCompDtgt O I h oa cb := by
      intro q hq
      have hD := (hDom q hq).2
      rw [(hDouble ob oa cb cb).1] at hD
      have heq : f1ContactSymplect (I.phiY cb cb) (I.cY cb cb) q ∈ opCompDtgt O I h oa cb := hD.1.2
      rw [phase_transition_diagonal I hI cb q hD.1.1.1] at heq
      exact heq
    have hWto : MapsTo (f1ContactSymplect (O.phiY ob oa) (O.cY ob oa)) W D := by
      rw [← (hRestrict b a).1,← (hRestrict b a).2.1]
      exact hMaps
    have he := hND O I h g k l T hO hI hKb hLb hT oa ob cb D V W (A ob cb) (P ob cb)
      hDo hDc (hDs.trans (hU a)) hVo hVc (fun q hq => (hDom q hq).1)
      (fun q hq => (hDom q hq).2) hSingleA (hVbo.trans hBd) hWo hWc
      (hWs.trans (hRestrict b a).2.2.2) (fun q hq => hAd (hGuard a b q (hWs hq)).1)
      (fun q hq => (hGuard a b q (hWs hq)).1) hInner (fun q hq => by
        change Φ oa cb q ∈ D
        rw [hSquare q hq]
        exact hMaps (hVto hq)) hVto hVfrom hWto
    refine ⟨he.1,?_⟩
    intro m X hX
    rw [(hRestrict b a).2.2.1]
    exact he.2 m X hX
  have hW := hR.1.2.1 b a
  have hD := hR.1.1 a
  refine ⟨(run (R.UOp a) (R.OOp b a) hD.1 hD.2 Subset.rfl hW.1 hW.2.1 Subset.rfl ?_).1,
    fun D W hDo hDc hDs hWo hWc hWs hMaps => (run D W hDo hDc hDs hWo hWc hWs hMaps).2⟩
  exact fun _ hq => (hR.1.2.1 a b).2.2 ((hR.2.2.2.2.2.1 b a).2 hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
