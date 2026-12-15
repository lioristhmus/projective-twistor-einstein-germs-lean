module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c_flat_ops_and_flattener_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c1_flat_phi_ops_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c2_flat_straight_spec_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c3_flat_straight_group_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

/-!
# Proof of Appendix H.4 Block B2c (`S_h_4b2c_flat_ops_and_flattener_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

private lemma h4b2c_sheafLocal_comp (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D1 D2 D3 : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2o : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (hφ1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (hφ2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) :=
  hA.2.2.2.2.1 D1 D2 D3 φ1 φ2 Φ1 Φ2 hD2o hD2c hΦ1_cont hΦ1_hom hΦ2_maps hφ1 hφ2

private lemma h4b2c_sheafLocal_id_of_fix_Y (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hUsub : U ⊆ f1ConicSector)
    (hψ : f1IsSheafLocalOpMap U U ψ id)
    (hFixY : ∀ i : Fin 3, f1ZEqOn U (ψ (f1ZCoordY i)) (f1ZCoordY i))
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (ψ P) P :=
  hA.2.2.2.2.2.1 U ψ hUo hUc hUsub hψ hFixY m P hP

private lemma h4b2c_f1ZIsAnalytic_mono_set (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  hA.2.2.2.2.2.2.2.2.2.2.1 m U V P hVo hVc hVU hP

private lemma h4b2c_f1ZIsAnalytic_coordY (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (i : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY i) :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc).2.1 i

private def flatPhi1 (y : P9Pt) : P9Pt :=
  ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]

private def flatPhi2 (y : P9Pt) : P9Pt :=
  ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]

private def flatPhiY (σ τ : P1P1Chart) (y : P9Pt) : P9Pt :=
  (if σ.2 = τ.2 then id else flatPhi2) ((if σ.1 = τ.1 then id else flatPhi1) y)

private def flatCY (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)

private def flatPhiPhase (σ τ : P1P1Chart) : F1PhasePt → F1PhasePt :=
  f1ContactSymplect (flatPhiY σ τ) (flatCY σ τ)

private def flatPhaseDom (σ τ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector |
    (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
    (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}

private def flatSpin (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  if a then ![z, 1] else ![1, z]

private def flatSpinDeriv (a : Bool) : Fin 2 → ℂ :=
  if a then ![1, 0] else ![0, 1]

private def flatSkyF (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpin σ.2 q.2) x

private def flatSkyD1 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpinDeriv σ.1) (flatSpin σ.2 q.2) x

private def flatSkyD2 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpinDeriv σ.2) x

private def flatStraightPhase (x : MPt) (σ : P1P1Chart) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])

private abbrev flatCommInv (x : MPt) (σ τ : P1P1Chart) (q : F1PhasePt) : F1PhasePt :=
  flatPhiPhase τ σ (flatStraightPhase (-x) τ q)

private def flatCommImg (x : MPt) (σ τ : P1P1Chart) (V_tgt : Set F1PhasePt) : Set F1PhasePt :=
  flatPhaseDom σ τ ∩ flatCommInv x σ τ ⁻¹' V_tgt

private def flatCommMid (σ τ : P1P1Chart) (V_tgt : Set F1PhasePt) : Set F1PhasePt :=
  flatPhaseDom σ τ ∩ flatPhiPhase σ τ ⁻¹' V_tgt

private lemma flatCommMid_mem {σ τ : P1P1Chart} {V : Set F1PhasePt} {q : F1PhasePt} :
    q ∈ flatCommMid σ τ V ↔ q ∈ flatPhaseDom σ τ ∧ flatPhiPhase σ τ q ∈ V := Iff.rfl

private lemma flatCommImg_mem {x : MPt} {σ τ : P1P1Chart} {V : Set F1PhasePt} {q : F1PhasePt} :
    q ∈ flatCommImg x σ τ V ↔
      q ∈ flatPhaseDom σ τ ∧ flatPhiPhase τ σ (flatStraightPhase (-x) τ q) ∈ V := Iff.rfl

private lemma flatPhiOp_diag_apply (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (hPhiDiag : ∀ σ : P1P1Chart, flatPhiOp σ σ = id) (σ : P1P1Chart) (Q : F1ZSym)
    (d : ℤ) (y : F1Coord) (p : F1Coord) : flatPhiOp σ σ Q d y p = Q d y p := by
  rw [hPhiDiag σ]; rfl

private lemma flatStraightOp_comm_flatPhiOp
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC3 : T_h_4b2c3_flat_straight_group_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i)))
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (hPhiShAll : ∀ σ τ : P1P1Chart,
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ) (flatPhiOp σ τ) (flatPhiPhase σ τ))
    (hPhiDiag : ∀ σ : P1P1Chart, flatPhiOp σ σ = id)
    (hCoc : ∀ (σ τ υ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ ∩ flatPhaseDom σ υ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt (flatPhaseDom τ υ) →
      Set.MapsTo (flatPhiPhase σ υ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (flatPhiOp τ υ P)) (flatPhiOp σ υ P))
    (hPhiYAll : ∀ (σ τ : P1P1Chart) (i : Fin 3),
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 i))) :
    ∀ (x : MPt) (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (fun q => flatPhiPhase σ τ (flatStraightPhase x σ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatPhiOp σ τ P))
        (flatPhiOp σ τ (flatStraightOp x τ P)) := by
  have hCS_oc : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := hC3.1
  have hDomOC : ∀ σ τ : P1P1Chart, IsOpen (flatPhaseDom σ τ) ∧ f1IsConic (flatPhaseDom σ τ) := hC3.2.1
  have hDomProps : ∀ σ τ : P1P1Chart,
      flatPhaseDom τ σ = flatPhaseDom σ τ ∧
      ContinuousOn (flatPhiPhase σ τ) (flatPhaseDom σ τ) ∧
      (∀ q ∈ flatPhaseDom σ τ, ∀ c : ℂ, c ≠ 0 →
        flatPhiPhase σ τ (q.1, c • q.2) = ((flatPhiPhase σ τ q).1, c • (flatPhiPhase σ τ q).2)) ∧
      Set.MapsTo (flatPhiPhase σ τ) (flatPhaseDom σ τ) (flatPhaseDom σ τ) ∧
      (∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ q = flatPhiPhase σ τ q) ∧
      (∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ (flatPhiPhase σ τ q) = q) ∧
      (∀ q ∈ f1ConicSector, flatPhiPhase σ σ q = q) := hC3.2.2.1
  have hStProps : ∀ (x y : MPt) (σ : P1P1Chart),
      Continuous (flatStraightPhase x σ) ∧
      (∀ (q : F1PhasePt) (c : ℂ),
        flatStraightPhase x σ (q.1, c • q.2) =
          ((flatStraightPhase x σ q).1, c • (flatStraightPhase x σ q).2)) ∧
      (∀ q : F1PhasePt, flatStraightPhase 0 σ q = q) ∧
      (∀ q : F1PhasePt,
        flatStraightPhase x σ (flatStraightPhase y σ q) = flatStraightPhase (x + y) σ q) ∧
      (∀ q : F1PhasePt, flatStraightPhase (-x) σ (flatStraightPhase x σ q) = q) ∧
      (∀ q : F1PhasePt, flatStraightPhase x σ q ∈ f1ConicSector ↔ q ∈ f1ConicSector) ∧
      (∀ (τ υ : P1P1Chart) (q : F1PhasePt),
        q ∈ flatPhaseDom τ υ → flatStraightPhase x σ q ∈ flatPhaseDom τ υ) := hC3.2.2.2.1
  have hPhCommAll : ∀ (x : MPt) (σ τ : P1P1Chart) (q : F1PhasePt),
      q ∈ flatPhaseDom σ τ →
      flatPhiPhase σ τ (flatStraightPhase x σ q) = flatStraightPhase x τ (flatPhiPhase σ τ q) := hC3.2.2.2.2.1
  have hNegCanc : ∀ (z : MPt) (σ : P1P1Chart) (W : Set F1PhasePt) (m' : ℤ) (Q : F1ZSym),
      IsOpen W → f1IsConic W → W ⊆ f1ConicSector → f1ZIsAnalytic m' W Q →
      f1ZEqOn W (flatStraightOp (-z) σ (flatStraightOp z σ Q)) Q :=
    (hC3.2.2.2.2.2.1 flatStraightOp hStSh hStY).2.1
  intro x σ τ V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
  have hPhiDom_oc := hDomOC σ τ
  rcases hDomProps σ τ with
    ⟨hPhiDom_sym, hPhiPhase_cont, hPhiPhase_hom, hPhiPhase_maps, hPhiPhase_sym, hPhiPhase_invol, hPhiPhase_self⟩
  have hPhiPhase_self_t : ∀ q ∈ f1ConicSector, flatPhiPhase τ τ q = q := (hDomProps τ τ).2.2.2.2.2.2
  rcases hStProps x (-x) σ with ⟨hSt_s_cont, hSt_s_hom, _, _, _, _, hSt_s_dom⟩
  rcases hStProps x (-x) τ with ⟨_, _, hSt_t_zero, hSt_t_add, hSt_t_inv, hSt_t_conic, hSt_t_dom⟩
  rcases hStProps (-x) x τ with ⟨hSt_mt_cont, hSt_mt_hom, _, _, _, _, hSt_mt_dom⟩
  have hCommY : ∀ i : Fin 3, f1ZEqOn (flatPhaseDom σ τ)
      (flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY i)))
      (flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY i))) :=
    hC3.2.2.2.2.2.2 flatStraightOp hStSh hStY flatPhiOp hPhiShAll hPhiYAll x σ τ
  have hPhiSh := hPhiShAll σ τ
  have hPhiSh_ts := hPhiShAll τ σ
  have hΦinv_cont : ContinuousOn (flatCommInv x σ τ) (flatPhaseDom σ τ) :=
    (hPhiPhase_cont.congr fun q hq => hPhiPhase_sym q hq).comp hSt_mt_cont.continuousOn
      (fun q hq => hSt_mt_dom σ τ q hq)
  have hΦinv_hom : ∀ q ∈ flatPhaseDom σ τ, ∀ c : ℂ, c ≠ 0 →
      flatCommInv x σ τ (q.1, c • q.2) = ((flatCommInv x σ τ q).1, c • (flatCommInv x σ τ q).2) := fun q hq c hc => by
    have hst : flatStraightPhase (-x) τ q ∈ flatPhaseDom σ τ := hSt_mt_dom σ τ q hq
    dsimp only [flatCommInv]; rw [hSt_mt_hom, hPhiPhase_sym _ (hPhiDom_oc.2 _ hst c hc),
      hPhiPhase_hom _ hst c hc, ← hPhiPhase_sym _ hst]
  have hΦ_lr : ∀ q ∈ flatPhaseDom σ τ,
      flatPhiPhase σ τ (flatStraightPhase x σ (flatCommInv x σ τ q)) = q := fun q hq => by
    have hst : flatStraightPhase (-x) τ q ∈ flatPhaseDom σ τ := hSt_mt_dom σ τ q hq
    have hphi : flatCommInv x σ τ q ∈ flatPhaseDom σ τ := by
      dsimp only [flatCommInv]; rw [hPhiPhase_sym _ hst]; exact hPhiPhase_maps hst
    rw [hPhCommAll x σ τ _ hphi]
    dsimp only [flatCommInv]
    rw [hPhiPhase_sym _ hst, ← hPhiPhase_sym _ (hPhiPhase_maps hst), hPhiPhase_invol _ hst]
    rw [hSt_t_add, add_neg_cancel, hSt_t_zero]
  have hImgo : IsOpen (flatCommImg x σ τ V_tgt) := hΦinv_cont.isOpen_inter_preimage hPhiDom_oc.1 h2o
  have hImgc : f1IsConic (flatCommImg x σ τ V_tgt) := fun q hq c hc =>
    ⟨hPhiDom_oc.2 q hq.1 c hc, by
      change flatCommInv x σ τ (q.1, c • q.2) ∈ V_tgt; rw [hΦinv_hom q hq.1 c hc]; exact h2c _ hq.2 c hc⟩
  have hImg_sub_src : flatCommImg x σ τ V_tgt ⊆ V_src := fun q hq => by
    have h1' := hMaps hq.2; dsimp only at h1'; rwa [hΦ_lr q hq.1] at h1'
  have hCompLHS : f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ)
      (fun Q => flatStraightOp x σ (flatPhiOp σ τ Q))
      (fun q => flatPhiPhase σ τ (flatStraightPhase x σ q)) :=
    h4b2c_sheafLocal_comp hA hPhiDom_oc.1 hPhiDom_oc.2 hPhiPhase_cont hPhiPhase_hom
      (fun q hq => hSt_s_dom σ τ q hq) hPhiSh
      (fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        hStSh x σ U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1) hU2o hU2c (hU2s.trans fun _ h => h.1) hM)
  have hCompInv : f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ)
      (fun Q => flatStraightOp (-x) τ (flatPhiOp τ σ Q)) (flatCommInv x σ τ) :=
    h4b2c_sheafLocal_comp hA
      (φ1 := flatPhiOp τ σ) (φ2 := flatStraightOp (-x) τ)
      (Φ1 := flatPhiPhase τ σ) (Φ2 := flatStraightPhase (-x) τ)
      hPhiDom_oc.1 hPhiDom_oc.2
      (hPhiPhase_cont.congr fun q hq => hPhiPhase_sym q hq)
      (fun q hq c hc => by rw [hPhiPhase_sym _ (hPhiDom_oc.2 q hq c hc), hPhiPhase_hom q hq c hc, ← hPhiPhase_sym q hq])
      (fun q hq => hSt_mt_dom σ τ q hq)
      (by rwa [hPhiDom_sym] at hPhiSh_ts)
      (fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        hStSh (-x) τ U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1) hU2o hU2c (hU2s.trans fun _ h => h.1) hM)
  have hComp4 : f1IsSheafLocalOpMap (flatCommImg x σ τ V_tgt) (flatCommImg x σ τ V_tgt)
      (fun Q => flatStraightOp (-x) τ (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ Q))))
      (fun q => flatPhiPhase σ τ (flatStraightPhase x σ (flatCommInv x σ τ q))) :=
    h4b2c_sheafLocal_comp hA
      (φ1 := fun Q => flatStraightOp x σ (flatPhiOp σ τ Q))
      (φ2 := fun Q => flatStraightOp (-x) τ (flatPhiOp τ σ Q))
      (Φ1 := fun q => flatPhiPhase σ τ (flatStraightPhase x σ q))
      (Φ2 := flatCommInv x σ τ)
      h2o h2c
      (hPhiPhase_cont.comp hSt_s_cont.continuousOn (fun q hq => hSt_s_dom σ τ q (h2s hq)))
      (fun q hq c hc => by
        rw [hSt_s_hom, hPhiPhase_hom _ (hSt_s_dom σ τ q (h2s hq)) c hc])
      (fun _ hq => hq.2)
      (fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        hCompLHS U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1.1)
          hU2o hU2c (hU2s.trans h2s) hM)
      (fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
        hCompInv U1 U2 hU1o hU1c (hU1s.trans (h2s.trans fun _ h => h.1))
          hU2o hU2c (hU2s.trans fun _ h => h.1) hM)
  have hCompId : f1IsSheafLocalOpMap (flatCommImg x σ τ V_tgt) (flatCommImg x σ τ V_tgt)
      (fun Q => flatStraightOp (-x) τ (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ Q)))) id := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (fun q => flatPhiPhase σ τ (flatStraightPhase x σ (flatCommInv x σ τ q))) U2 U1 :=
      fun q hq => by dsimp only; rw [hΦ_lr q (hU2s hq).1]; exact hM hq
    have hL := hComp4 U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by
        have h := (hL.2.2.2.2.1 m' Q hQ).2 q hq
        dsimp only [Function.comp_apply] at h
        rwa [hΦ_lr q (hU2s hq).1] at h⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hStep : f1ZEqOn (flatCommImg x σ τ V_tgt)
      (flatStraightOp (-x) τ (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P)))) P := by
    refine h4b2c_sheafLocal_id_of_fix_Y hA hImgo hImgc (fun _ h => h.1.1)
      hCompId (fun i => ?_) (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)
    have hLocInv := hCompInv V_tgt (flatCommImg x σ τ V_tgt) h2o h2c (h2s.trans fun _ h => h.1) hImgo hImgc
      (fun _ h => h.1) (fun _ hq => hq.2)
    have hStYi_ana : f1ZIsAnalytic 0 f1ConicSector (flatStraightOp x τ (f1ZCoordY i)) :=
      ((hStSh x τ f1ConicSector f1ConicSector hCS_oc.1 hCS_oc.2
        Set.Subset.rfl hCS_oc.1 hCS_oc.2 Set.Subset.rfl
        (fun q hq => (hSt_t_conic q).mpr hq)).2.2.2.2.1 0 _
        (h4b2c_f1ZIsAnalytic_coordY hA hCS_oc.1 hCS_oc.2 i)).1
    have hPhiCanc : f1ZEqOn (flatPhaseDom σ τ)
        (flatPhiOp τ σ (flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY i))))
        (flatStraightOp x τ (f1ZCoordY i)) := by
      have h0 := hCoc τ σ τ f1ConicSector (flatPhaseDom σ τ) 0 (flatStraightOp x τ (f1ZCoordY i))
        hCS_oc.1 hCS_oc.2 Set.Subset.rfl
        hPhiDom_oc.1 hPhiDom_oc.2
        (fun q hq => ⟨hPhiDom_sym.symm ▸ hq, ⟨hq.1, Or.inl rfl, Or.inl rfl⟩⟩)
        (fun q hq => by rw [hPhiPhase_sym q hq]; exact hPhiPhase_maps hq)
        (fun q hq => by rw [hPhiPhase_self_t q hq.1]; exact hq.1)
        hStYi_ana
      intro d q hq
      exact (h0 d q hq).trans (flatPhiOp_diag_apply flatPhiOp hPhiDiag τ _ d q.1 q.2)
    have hLocMt := hStSh (-x) τ (flatPhaseDom σ τ) (flatCommImg x σ τ V_tgt) hPhiDom_oc.1 hPhiDom_oc.2 (fun _ h => h.1)
      hImgo hImgc (fun _ h => h.1.1)
      (fun q hq => hSt_mt_dom σ τ q hq.1)
    have hStCanc := hNegCanc x τ (flatCommImg x σ τ V_tgt) 0 (f1ZCoordY i)
      hImgo hImgc (fun _ h => h.1.1) (h4b2c_f1ZIsAnalytic_coordY hA hImgo hImgc i)
    intro d q hq
    exact (hLocInv.1 _ _ (fun deg w hw => hCommY i deg w (h2s hw)) d q hq).trans
      ((hLocMt.1 _ _ hPhiCanc d q hq).trans (hStCanc d q hq))
  have hSto : IsOpen (flatCommMid σ τ V_src) := hPhiPhase_cont.isOpen_inter_preimage hPhiDom_oc.1 h1o
  have hStc : f1IsConic (flatCommMid σ τ V_src) := fun q hq c hc =>
    ⟨hPhiDom_oc.2 q hq.1 c hc, by
      change flatPhiPhase σ τ (q.1, c • q.2) ∈ V_src
      rw [hPhiPhase_hom q hq.1 c hc]; exact h1c _ hq.2 c hc⟩
  have hPhi_ana : f1ZIsAnalytic m (flatCommMid σ τ V_src) (flatPhiOp σ τ P) :=
    ((hPhiSh V_src (flatCommMid σ τ V_src) h1o h1c h1s hSto hStc (fun _ h => h.1) (fun _ hq => hq.2)).2.2.2.2.1 m P hP).1
  have hLHS_ana : f1ZIsAnalytic m V_tgt (flatStraightOp x σ (flatPhiOp σ τ P)) :=
    ((hStSh x σ (flatCommMid σ τ V_src) V_tgt hSto hStc (fun _ h => h.1.1)
      h2o h2c (h2s.trans fun _ h => h.1)
      (fun q hq => ⟨hSt_s_dom σ τ q (h2s hq), hMaps hq⟩)).2.2.2.2.1 m _ hPhi_ana).1
  have hMo : IsOpen (flatCommMid σ τ V_tgt) := hPhiPhase_cont.isOpen_inter_preimage hPhiDom_oc.1 h2o
  have hMc : f1IsConic (flatCommMid σ τ V_tgt) := by
    intro q hq c hc
    rw [flatCommMid_mem] at hq ⊢
    have hq1 : (q.1, c • q.2) ∈ flatPhaseDom σ τ := hPhiDom_oc.2 q hq.1 c hc
    have hEq : flatPhiPhase σ τ (q.1, c • q.2) =
        ((flatPhiPhase σ τ q).1, c • (flatPhiPhase σ τ q).2) := hPhiPhase_hom q hq.1 c hc
    have hq2 : ((flatPhiPhase σ τ q).1, c • (flatPhiPhase σ τ q).2) ∈ V_tgt := h2c _ hq.2 c hc
    rw [← hEq] at hq2
    exact ⟨hq1, hq2⟩
  have hMaps_t2m : Set.MapsTo (flatPhiPhase σ τ) V_tgt (flatCommMid σ τ V_tgt) := by
    intro q hq
    rw [flatCommMid_mem]
    have hd : flatPhiPhase σ τ q ∈ flatPhaseDom σ τ := hPhiPhase_maps (h2s hq)
    have hs : flatPhiPhase τ σ (flatPhiPhase σ τ q) = flatPhiPhase σ τ (flatPhiPhase σ τ q) :=
      hPhiPhase_sym (flatPhiPhase σ τ q) hd
    have hi : flatPhiPhase τ σ (flatPhiPhase σ τ q) = q := hPhiPhase_invol q (h2s hq)
    have hEq : flatPhiPhase σ τ (flatPhiPhase σ τ q) = q := hs.symm.trans hi
    rw [hEq]
    exact ⟨hd, hq⟩
  have hMaps_m2i : Set.MapsTo (flatStraightPhase x τ) (flatCommMid σ τ V_tgt) (flatCommImg x σ τ V_tgt) := by
    intro q hq
    rw [flatCommMid_mem] at hq
    rw [flatCommImg_mem]
    have hd : flatStraightPhase x τ q ∈ flatPhaseDom σ τ := hSt_t_dom σ τ q hq.1
    have hi : flatStraightPhase (-x) τ (flatStraightPhase x τ q) = q := hSt_t_inv q
    have hs : flatPhiPhase τ σ q = flatPhiPhase σ τ q := hPhiPhase_sym q hq.1
    rw [hi, hs]
    exact ⟨hd, hq.2⟩
  have hMid_ana : f1ZIsAnalytic m (flatCommMid σ τ V_tgt) (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P))) :=
    ((hPhiSh_ts V_tgt (flatCommMid σ τ V_tgt) h2o h2c (h2s.trans fun _ h => h.1) hMo hMc
      (fun _ h => hPhiDom_sym.symm ▸ h.1)
      (fun q hq => by rw [hPhiPhase_sym q hq.1]; exact hq.2)).2.2.2.2.1 m _ hLHS_ana).1
  have hCancelSt_mid : f1ZEqOn (flatCommMid σ τ V_tgt)
      (flatStraightOp x τ (flatStraightOp (-x) τ (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P)))))
      (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P))) := by
    have h0 := hNegCanc (-x) τ (flatCommMid σ τ V_tgt) m
      (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P)))
      hMo hMc (fun _ h => h.1.1) hMid_ana
    have hnn : -(-x) = x := neg_neg x
    rw [hnn] at h0; exact h0
  have hCancelPhi_tgt : f1ZEqOn V_tgt
      (flatPhiOp σ τ (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P))))
      (flatStraightOp x σ (flatPhiOp σ τ P)) := by
    have h0 := hCoc σ τ σ V_tgt V_tgt m (flatStraightOp x σ (flatPhiOp σ τ P))
      h2o h2c (h2s.trans fun _ h => h.1)
      h2o h2c (fun q hq => ⟨h2s hq, ⟨(h2s hq).1, Or.inl rfl, Or.inl rfl⟩⟩)
      (fun q hq => hPhiDom_sym.symm ▸ hPhiPhase_maps (h2s hq))
      (fun q hq => by rw [hPhiPhase_self q (h2s hq).1]; exact hq)
      hLHS_ana
    intro d q hq
    exact (h0 d q hq).trans (flatPhiOp_diag_apply flatPhiOp hPhiDiag σ _ d q.1 q.2)
  have hLocSt_t := hStSh x τ (flatCommImg x σ τ V_tgt) (flatCommMid σ τ V_tgt) hImgo hImgc (fun _ h => h.1.1)
    hMo hMc (fun _ h => h.1.1) hMaps_m2i
  have hLocPhi_out := hPhiSh (flatCommMid σ τ V_tgt) V_tgt hMo hMc (fun _ h => h.1.1)
    h2o h2c h2s hMaps_t2m
  have hEqMid : f1ZEqOn (flatCommMid σ τ V_tgt) (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P)))
      (flatStraightOp x τ P) := fun deg w hw =>
    (hCancelSt_mid deg w hw).symm.trans
      (hLocSt_t.1 (flatStraightOp (-x) τ (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P)))) P hStep deg w hw)
  intro d q hq
  exact (hCancelPhi_tgt d q hq).symm.trans
    (hLocPhi_out.1 (flatPhiOp τ σ (flatStraightOp x σ (flatPhiOp σ τ P))) (flatStraightOp x τ P) hEqMid d q hq)

/-- Proof of Appendix H.4 Block B2c (`T_h_4b2c_flat_ops_and_flattener_v1`). -/
theorem S_h_4b2c_flat_ops_and_flattener_v1_v1
    (hC1 : T_h_4b2c1_flat_phi_ops_v1)
    (hC2 : T_h_4b2c2_flat_straight_spec_v1)
    (hC3 : T_h_4b2c3_flat_straight_group_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4b2c_flat_ops_and_flattener_v1 := by
  obtain ⟨flatPhiOp, hPhiSh, hPhiDiag, hPhiCoc, hPhiSwap, hPhiConj, hPhiGens, hPhiY⟩ := hC1
  obtain ⟨flatStraightOp, hStSh, hStY⟩ := hC2
  have hGrp := hC3.2.2.2.2.2.1 flatStraightOp hStSh hStY
  exact ⟨flatPhiOp, flatStraightOp,
    hPhiSh, hPhiDiag, hPhiCoc, hPhiSwap, hPhiConj, hPhiGens,
    hStSh, hGrp.1, hGrp.2.2,
    flatStraightOp_comm_flatPhiOp hA hC3 flatStraightOp hStSh hStY flatPhiOp hPhiSh hPhiDiag hPhiCoc hPhiY⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
