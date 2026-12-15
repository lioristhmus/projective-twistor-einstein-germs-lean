module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_full_domain_operator_map_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_saturated_identity_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2c_pair_symbol_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hPQ : f1ZEqOn U P Q) (hQR : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (hPQ d q hq).trans (hQR d q hq)

private lemma h4c2c_pair_local_comp {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4c2c_pair_symbol_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4c2c_pair_symbol_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4c2c_pair_symbol_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by
      rw [h2P.2 q hq]; dsimp only; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4c2c_pair_symbol_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4c2c_pair_symbol_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)

private lemma h4c2c_pair_sheaf_comp {D1 D2 D3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2 : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (h1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (h2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) := by
  intro V1 V3 hV1o hV1c hV1s hV3o hV3c hV3s hmaps
  let V2 : Set F1PhasePt := D2 ∩ Φ1 ⁻¹' V1
  have hV2o : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hD2 hV1o
  have hV2c : f1IsConic V2 := fun q ⟨hq2, hq1⟩ c hc =>
    ⟨hD2c q hq2 c hc, by change Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_hom q hq2 c hc]; exact hV1c _ hq1 c hc⟩
  have hV2s : V2 ⊆ D2 := Set.inter_subset_left
  have hm1 : Set.MapsTo Φ1 V2 V1 := fun _ h => h.2
  have hm2 : Set.MapsTo Φ2 V3 V2 := fun q hq => ⟨hΦ2_maps (hV3s hq), hmaps hq⟩
  exact h4c2c_pair_local_comp (h1 V1 V2 hV1o hV1c hV1s hV2o hV2c hV2s hm1)
    (h2 V2 V3 hV2o hV2c hV2s hV3o hV3c hV3s hm2) hm2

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

theorem S_h_4c2c_fixed_roundtrip_full_domain_operator_map_v1_v1
    (hGeom : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    (hId : T_h_4c2c_saturated_identity_phase_parents_v1)
    (hUnits : T_h_4c2c_independent_actual_overlap_units_v1) :
    T_h_4c2c_fixed_roundtrip_full_domain_operator_map_v1 := by
  intro Lam ι κ ν O I R outer mid rho E phi psi h g k l C e Φ Ψ hO hI hR hh hg he hU hPhi
    h2 h3 h4 hGuard K
  obtain ⟨hHsingle,hHdouble⟩ := hGeom hO hI hh
  have hK := hh.2.2.2.2.2
  have hL := hg.2.2.2.2.2
  obtain ⟨hDtgt,_,_,_,_⟩ := hId R hR h2 h3 h4
  have hCal : IsCalibratedAffineObject Lam C := hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 R.UY R.OY R.phiY := hCal.1.1
  have hCompPhase : ∀ a b, EqOn (fun q => Φ (outer a) (mid b) (Ψ (mid b) (outer b) q))
      (opCompPhaseMap R e a b) (opCompDtgt R R e a b) := by
    intro a b q hq
    have hqB : q ∈ R.OOp b a := (hDtgt a b).1 ▸ hq
    obtain ⟨_,hD,heq⟩ := hGuard a b q hqB
    have ⟨hEq,_,_,_,hs⟩ := hHdouble (outer b) (outer a) (mid b) (mid b)
    have hD' := hD
    rw [hEq] at hD'
    have ht := hs hD
    change f1ContactSymplect (O.phiY (outer b) (outer a)) (O.cY (outer b) (outer a))
        (Φ (outer b) (mid b) (Ψ (mid b) (outer b) q)) =
      Φ (outer a) (mid b) (f1ContactSymplect (I.phiY (mid b) (mid b)) (I.cY (mid b) (mid b))
        (Ψ (mid b) (outer b) q)) at ht
    rw [heq,phase_transition_diagonal I hI (mid b) _ hD'.1.1.1] at ht
    have hOld := (hDtgt a b).2 hqB
    change opCompPhaseMap R e a b q =
      f1ContactSymplect (R.phiY b a) (R.cY b a) q at hOld
    rw [(hPhi b a).1,(hPhi b a).2] at hOld
    exact ht.symm.trans hOld.symm
  have hRT : h4c2cIsQuantizedOperatorArrow R R rho E phi psi e 1 K := by
    refine ⟨he,?_,?_,?_,?_,?_⟩
    · intro s t z a ha
      exact (hAt.2.1 a _).2 (hAt.2.2.2.2.1 _ _ ha)
    · intro s t z b hb
      exact (hAt.2.1 b _).2 (hAt.2.2.2.2.1 _ _ hb)
    · intro a a' y y' _ hy
      have ht := hAt.2.2.2.2.1 a a' hy.1
      rw [hy.2] at ht
      exact (hAt.2.1 a' a).2 ht
    · intro a b q hq
      have ht := hAt.2.2.2.2.1 b a hq.2.2.1
      exact (hAt.2.1 a b).2 ht
    · intro a b
      let D := opCompDtgt R R e a b
      let M := opCompDtgt O I h (outer a) (mid b)
      have hQ : ∀ q ∈ D, q ∈ opCompDtgt I O g (mid b) (outer b) ∧ Ψ (mid b) (outer b) q ∈ M := by
        intro q hq
        have hqB : q ∈ R.OOp b a := (hDtgt a b).1 ▸ hq
        have hg' := hGuard a b q hqB
        have hd := hg'.2.1
        rw [(hHdouble (outer b) (outer a) (mid b) (mid b)).1] at hd
        have hIn : f1ContactSymplect (I.phiY (mid b) (mid b)) (I.cY (mid b) (mid b))
            (Ψ (mid b) (outer b) q) ∈ M := hd.1.2
        rw [phase_transition_diagonal I hI (mid b) _ hd.1.1.1] at hIn
        exact ⟨hg'.1,hIn⟩
      have hl : f1IsSheafLocalOpMap M D (l (mid b) (outer b)) (Ψ (mid b) (outer b)) := by
        intro U V hUo hUc hUs hVo hVc hVs hMaps
        exact hL (mid b) (outer b) U V hUo hUc (hUs.trans (fun _ hq => hq.1)) hVo hVc
          (fun q hq => (hQ q (hVs hq)).1) hMaps
      obtain ⟨hMo,hMc,hCont,hScale,_⟩ := hHsingle (outer a) (mid b)
      have hComp := h4c2c_pair_sheaf_comp hMo hMc hCont hScale
        (fun q hq => (hQ q hq).2) (hK (outer a) (mid b)) hl
      intro U V hUo hUc hUs hVo hVc hVs hMaps
      have hMaps' : MapsTo (fun q => Φ (outer a) (mid b) (Ψ (mid b) (outer b) q)) V U := by
        intro q hq
        rw [hCompPhase a b (hVs hq)]
        exact hMaps hq
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hComp U V hUo hUc (hUs.trans (hU a)) hVo hVc hVs hMaps'
      refine ⟨h1,h2,h3,h4,?_,h6,h7⟩
      intro m P hP
      obtain ⟨hAn,hPr⟩ := h5 m P hP
      exact ⟨hAn,fun q hq => (hPr q hq).trans (congrArg (f1Principal m P) (hCompPhase a b (hVs hq)))⟩
  exact ⟨hRT,hCompPhase,hUnits Lam ν ν R R rho E phi psi e 1 K hR hR hRT⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
