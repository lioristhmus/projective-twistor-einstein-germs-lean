module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_oriented_f7_exact_triple_with_inverse_windows_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_analytic_triple_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_oriented_triple_with_inverse_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_old_edge_normalized_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_triple_change_by_edge_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_triple_change_normalization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_jet_from_fundamental_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_inverse_affine_translation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_affine_first_unit_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem selectedTriple_local_restrict
    {U₀ U V₀ V : Set F1PhasePt} {r : F1ZSym → F1ZSym}
    {E₀ E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hU : U ⊆ U₀) (hV : V₀ ⊆ V)
    (hoU : IsOpen U) (hcU : f1IsConic U) (hoV₀ : IsOpen V₀) (hcV₀ : f1IsConic V₀)
    (hE : ∀ f, EqOn (E₀ f) (E f) U)
    (hLocal : f1IsLocalOpMap V₀ U₀ r E₀) : f1IsLocalOpMap V U r E := by
  obtain ⟨hEq,hOne,hAdd,hScale,hSym,hProd,hAdj⟩ := hLocal
  let restrictAnalytic := fun {m : ℤ} {F : F1ZSym} =>
    selectedTriple_analytic_mono (m := m) (P := F) hoV₀ hcV₀ hV
  exact ⟨fun P Q he d q hq => hEq P Q (fun e w hw => he e w (hV hw)) d q (hU hq),
    fun d q hq => hOne d q (hU hq),
    fun P Q d q hq => hAdd P Q d q (hU hq),
    fun c P d q hq => hScale c P d q (hU hq),
    fun m P hP => let h := hSym m P (restrictAnalytic hP)
      ⟨selectedTriple_analytic_mono hoU hcU hU h.1, fun q hq => (h.2 q (hU hq)).trans (hE _ hq)⟩,
    fun m n P Q hP hQ d q hq => hProd m n P Q (restrictAnalytic hP) (restrictAnalytic hQ) d q (hU hq),
    fun m P hP d q hq => hAdj m P (restrictAnalytic hP) d q (hU hq)⟩

private theorem clockCoeffOfCoeffs (hBasic : T_5_jet_coeff_basic)
    (N r : ℕ) (hr : r ≤ N) (b : ℕ → F1ZSym) :
    f1JetCoeff N r (f1JetOfCoeffs N b) = b r := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial N)
  change c (∑ k ∈ Finset.range (N+1), b k d y p • parameter N ^ k) = _
  rw [map_sum c]
  rw [Finset.sum_eq_single r]
  · change jetCoeff N (b r d y p • parameter N ^ r) r = b r d y p
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 r r hr, ite_eq_left rfl]
    simp
  · intro k hk hkr
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    change jetCoeff N (b k d y p • parameter N ^ k) r = 0
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 k r hkN,
      ite_eq_right (Ne.symm hkr), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem s7CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
  refine ⟨fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)],
    hU, hUc, fun r => ⟨fun q _ => by
      unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      have hEq : (fun z : F1PhasePt => if 0 - (r : ℤ) ≤ 0 then if (0 - (0 - (r : ℤ))).toNat = 0 then z.1 s else 0 else 0) =
          fun z => if r = 0 then z.1 s else 0 := by
        ext z; rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; by_cases hr : r = 0
      · simp only [hr, ↓reduceIte]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
      · simp only [hr, ↓reduceIte]; exact analyticAt_const,
    fun q _ c _ => by
      unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      cases r <;> simp⟩,
    fun K hK _ => by
      by_cases hne : K.Nonempty
      · have hc : ContinuousOn (fun q : F1PhasePt => ‖q.1 s‖) K :=
          (((continuous_apply s).comp continuous_fst).norm).continuousOn
        obtain ⟨q0, _, hq0⟩ := hK.exists_isMaxOn hne hc
        refine ⟨‖q0.1 s‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
        unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
        cases r with
        | zero => simpa using isMaxOn_iff.mp hq0 q hq
        | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
      · refine ⟨0, 1, le_rfl, one_pos, fun r q hq => absurd ⟨q, hq⟩ hne⟩⟩

/-- Helper: `f1ZProd m n f1ZZero Q = 0` and `f1ZProd m n P f1ZZero = 0`. -/
private theorem s6Family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

/-- Helper: pullback a `f4FamilyIsAnalytic` family along an analytic parameter map `g : Ω' → Ω`. -/
private theorem s6Family_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {m : ℤ} {Ω : Set E} {Ω' : Set E'} {U : Set F1PhasePt} {F : E → F1ZSym} {g : E' → E}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω')
    (hg_ana : AnalyticOnNhd ℂ g Ω') (hg_map : ∀ x ∈ Ω', g x ∈ Ω) :
    f4FamilyIsAnalytic m Ω' U (fun x => F (g x)) := by
  refine ⟨⟨hΩ', hF.1.2.1, hF.1.2.2.1, fun x hx d hd q hq => hF.1.2.2.2.1 (g x) (hg_map x hx) d hd q hq,
    fun r => ⟨fun x hx => ((hF.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hg_map x.1 hx.1, hx.2⟩).comp
        (f := fun y : E' × F1PhasePt => (g y.1, y.2))
        (((hg_ana x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ E' F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ E' F1PhasePt).analyticAt x)),
      fun x hx => (hF.1.2.2.2.2 r).2 (g x) (hg_map x hx)⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcont : ContinuousOn g S := fun x hx => (hg_ana x (hSsub hx)).continuousAt.continuousWithinAt
  obtain ⟨M, A, hG⟩ := hF.2 (g '' S) K (hS.image_of_continuousOn hcont)
    (Set.image_subset_iff.mpr fun x hx => hg_map x (hSsub hx)) hK hKsub
  exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 (g x) ⟨x, hx, rfl⟩⟩

private theorem restrictTransportTarget {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R_a : ℝ} {Ω : Set E} {V U U' : Set F1PhasePt} {r : F1ZSym → F1ZSym}
    {φ : ℂ → E → ℤ → F1ZSym → F1ZSym} {B : ℂ → E → F1ZSym}
    {E_cl : ℂ → E → (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (h : f4IsEdgeTransportMap R_a Ω V U r φ B E_cl)
    (ho : IsOpen U') (hc : f1IsConic U') (hSub : U' ⊆ U) :
    f4IsEdgeTransportMap R_a Ω V U' r φ B E_cl := by
  refine ⟨?_,?_,?_⟩
  · intro m P hP
    have ha := h.1 m P hP
    exact s6Family_restrict ha ha.1.1 Subset.rfl ho hc hSub
  · intro m μ P hμ hP
    obtain ⟨ha,hi,hd⟩ := h.2.1 m μ P hμ hP
    exact ⟨s6Family_restrict ha ha.1.1 Subset.rfl ho hc hSub,
      fun d v hv => hi d v (hSub hv),
      fun a ha d hd' q hq => hd a ha d hd' q (hSub hq)⟩
  · intro a μ ha hμ
    obtain ⟨hC,hOrder,hOne,hLinear,hMul,hAdj,hPrin,hAna⟩ := h.2.2 a μ ha hμ
    exact ⟨fun m P Q he d q hq => hC m P Q he d q (hSub hq),
      fun m m' P hm hP d q hq => hOrder m m' P hm hP d q (hSub hq),
      fun d q hq => hOne d q (hSub hq),
      fun m c P Q hP hQ =>
        ⟨fun d q hq => (hLinear m c P Q hP hQ).1 d q (hSub hq),
          fun d q hq => (hLinear m c P Q hP hQ).2 d q (hSub hq)⟩,
      fun m n P Q hP hQ d q hq => hMul m n P Q hP hQ d q (hSub hq),
      fun m P hP d q hq => hAdj m P hP d q (hSub hq),
      fun m P hP q hq => hPrin m P hP q (hSub hq),
      fun m P hP => selectedTriple_analytic_mono ho hc hSub (hAna m P hP)⟩

private theorem fixedOppositeRay (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {z : P9Pt} {q : F1PhasePt} (hz : CompactModelSkyOverlap i j z)
    (hq : q ∈ f1ConicSector) (hqz : f1PhaseToContact q = z) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    let z' := k5Transition i j z
    CompactModelSkyOverlap j i z' ∧ R q ∈ f1ConicSector ∧ f1PhaseToContact (R q) = z' ∧ S (R q) = q := by
  intro R S z'
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz.2.1
  have hMult := (hFlat.2.2.1 i j i z hz.2.1 hOv).2.2
  rw [(hFlat.1 i z).2.2] at hMult
  change k5Multiplier j i z' * k5Multiplier i j z = 1 at hMult
  have hn : k5Multiplier i j z ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hMult
    exact zero_ne_one hMult
  let t := (k5Multiplier i j z)⁻¹ * q.2 0
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hn) hq
  have hR : R q = f1ContactToPhase z' t := by
    change f1ContactToPhase (k5Transition i j (f1PhaseToContact q))
      ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) = _
    rw [hqz]
  have hY : f1PhaseToContact (R q) = z' := by
    rw [hR]
    funext l
    fin_cases l
    · rfl
    · rfl
    · exact mul_div_cancel_left₀ _ ht
    · exact mul_div_cancel_left₀ _ ht
    · rfl
  have hT : (R q).2 0 = t := by simp [hR,f1ContactToPhase]
  have hC : (k5Multiplier j i z')⁻¹ * t = q.2 0 := by
    change (k5Multiplier j i z')⁻¹ * ((k5Multiplier i j z)⁻¹ * q.2 0) = q.2 0
    rw [← mul_assoc,← mul_inv]
    rw [hMult,inv_one,one_mul]
  have hId : f1ContactToPhase z (q.2 0) = q := by
    rw [← hqz]
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  refine ⟨⟨hz.2.2,hOv,?_⟩,?_,hY,?_⟩
  · rw [hPt]
    exact hz.1
  · change (R q).2 0 ≠ 0
    rwa [hT]
  · change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
      ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
    rw [hY,hT,hC,hPt,hId]

set_option maxHeartbeats 2800000 in
theorem S_9_7_actual_oriented_f7_exact_triple_with_inverse_windows_v2_v1
    (hData : T_9_7_stored_oriented_analytic_triple_parents_v1)
    (hOld : T_9_7_selected_oriented_triple_with_inverse_windows_v1)
    (hEquiv : T_9_7_analytic_old_edge_normalized_equivalence_v1)
    (hTriple : T_9_7_finite_triple_change_by_edge_units_v1)
    (hNorm : T_9_7_finite_triple_change_normalization_v1)
    (hCjet : T_9_7_analytic_triple_jet_from_fundamental_action_v1)
    (hJE : T_f_7_jet_equiv_v1) (hBCH : T_f_1_jet_bch_v1)
    (hInvAffine : T_9_7_stored_inverse_affine_translation_v1)
    (hRepAffine : T_9_7_affine_first_unit_analytic_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1) (hReference : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hFlat : T_5_flat_charts_cocycle) (hCore : T_9_7_compact_model_chart_core_v1)
    (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic) (hFU : T_f_7_fund_unit_v1) :
    T_9_7_actual_oriented_f7_exact_triple_with_inverse_windows_v2 := by
  intro k P a E F W J Bn ℓ ℓMax K Cc N p L Aphys S Y C D Z c ha hP hW hJ hFR hFull hp hBn hSame hWit hH
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd φ_an B_an μ
  obtain ⟨Ω,O_par,O,O3_par,O3,O4,hΩ,hRet,hΩB,hO,h3,h4,hActual,
    hDom,hZero,hMapPar,hMapO,hBA,hDescent,hAtlas,h3ParD,hRefsOpp,hRefsPar,hRefs3,hRefsCocycle⟩ :=
    hData P a W Bn ℓ ℓMax K Cc ha hP hW hBn Rs Re hRs hRe hRT isFwd hOrient hDiag
  have hpΩ := hRet hp
  let M := ball (0 : ℂ) Re ×ˢ Ω
  have hμ : μ ∈ M := by
    refine ⟨?_,hpΩ⟩
    change (1 : ℂ) ∈ ball 0 Re
    simpa [mem_ball_zero_iff] using hRe
  let E_cl := fun i j a (μ : Eμ) =>
    f4OrientedClassicalAction isFwd (fun u v f q => f (A₀ u v q))
      (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j a
  obtain ⟨I,hI⟩ := hOld P a E F W J Bn ℓ ℓMax K Cc N p L Aphys S Y ha hP hW hJ
    hFR hFull hp hBn hSame hWit hH
  refine ⟨I,?_⟩
  intro Φ Ψ H V i j l z hij hjl hil hzj hzl q hq hqz Old Unit Admits Windows ComesFrom C_an b U_an
  let qj := A₀ i j q
  let ql := A₀ i l q
  let zj := k5Transition i j z
  let zl := k5Transition i l z
  obtain ⟨_,hqjS,hqjz,_⟩ := fixedOppositeRay hFlat i j hzj hq hqz
  obtain ⟨_,hqlS,hqlz,_⟩ := fixedOppositeRay hFlat i l hzl hq hqz
  let chart := fun b : Bool => if b then l else j
  have hCore' := (hCore.2 Bool i chart).2 z ⟨hzj.1,fun b => by cases b <;> assumption⟩
  have hJLS : CompactModelSkyOverlap j l zj := (hCore' false true).1
  have hLJS : CompactModelSkyOverlap l j zl := (hCore' true false).1
  have hqij : q ∈ O i j := hO i j ⟨hq,hqz.symm ▸ hzj⟩
  have hqil : q ∈ O i l := hO i l ⟨hq,hqz.symm ▸ hzl⟩
  have hqjl : qj ∈ O j l := hO j l ⟨hqjS,hqjz.symm ▸ hJLS⟩
  have hqlj : ql ∈ O l j := hO l j ⟨hqlS,hqlz.symm ▸ hLJS⟩
  let V₁ := O_par j i
  let V₂ := O_par l j
  let V₃ := O_par l i
  let U₁ := (O i j ∩ O i l) ∩ O3 i j l
  let U₂ := O j l ∩ V₁
  let U₃ := V₂ ∩ V₃
  have hV₁ : IsOpen V₁ ∧ f1IsConic V₁ ∧ V₁ ⊆ f1ConicSector := ⟨(hDom j i).1,(hDom j i).2.1,(hDom j i).2.2.1⟩
  have hV₂ : IsOpen V₂ ∧ f1IsConic V₂ ∧ V₂ ⊆ f1ConicSector := ⟨(hDom l j).1,(hDom l j).2.1,(hDom l j).2.2.1⟩
  have hV₃ : IsOpen V₃ ∧ f1IsConic V₃ ∧ V₃ ⊆ f1ConicSector := ⟨(hDom l i).1,(hDom l i).2.1,(hDom l i).2.2.1⟩
  have h3A := (hDescent.2.2.2.2.2.2.2.2.2.1 i j l).1
  have hU₁ : IsOpen U₁ ∧ f1IsConic U₁ :=
    ⟨((hDom i j).2.2.2.1.inter (hDom i l).2.2.2.1).inter h3A.1.2.1,
      fun v hv t ht => ⟨⟨(hDom i j).2.2.2.2.1 v hv.1.1 t ht,(hDom i l).2.2.2.2.1 v hv.1.2 t ht⟩,
        h3A.1.2.2.1 v hv.2 t ht⟩⟩
  have hU₂ : IsOpen U₂ ∧ f1IsConic U₂ :=
    ⟨(hDom j l).2.2.2.1.inter hV₁.1,
      fun v hv t ht => ⟨(hDom j l).2.2.2.2.1 v hv.1 t ht,hV₁.2.1 v hv.2 t ht⟩⟩
  have hU₃ : IsOpen U₃ ∧ f1IsConic U₃ :=
    ⟨hV₂.1.inter hV₃.1,fun v hv t ht => ⟨hV₂.2.1 v hv.1 t ht,hV₃.2.1 v hv.2 t ht⟩⟩
  obtain ⟨U,M',T,X₁,X₂,X₃,hoU,hcU,hqU,hoM',hcM',hqM',hoT,hcT,hqT,
    hUU₁,hMU₂,hTU₃,hUS,hMS,hTS,hRef₁,hRef₂,hRef₃,hPath,hOrig₁,hOrig₂,hOrig₃,
    hXA₁,hXA₂,hXA₃,hXI₁,hXI₂,hXI₃,hXS₁,hXS₂,hXS₃,hRead₁,hRead₂,hRead₃,hCold⟩ :=
    hI i j l z hij hjl hil hzj hzl q hq hqz U₁ U₂ U₃
      hU₁.1 hU₁.2 ⟨⟨hqij,hqil⟩, h3 i j l ⟨hq,hqz.symm ▸ ⟨hzj,hzl⟩⟩⟩ hU₂.1 hU₂.2 ⟨hqjl,hMapO i j hqij⟩
      hU₃.1 hU₃.2 ⟨(hDom l j).2.2.2.2.2 hqlj,hMapO i l hqil⟩
  have hInV₁ : M' ⊆ V₁ := fun _ hv => (hMU₂ hv).2
  have hInV₂ : T ⊆ V₂ := fun _ hv => (hTU₃ hv).1
  have hInV₃ : T ⊆ V₃ := fun _ hv => (hTU₃ hv).2
  have hμA : AnalyticOnNhd ℂ (fun a : ℂ => (a,μ)) (ball (0 : ℂ) Rs) :=
    fun a _ => analyticAt_id.prod analyticAt_const
  have hSector : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := by
    have h := hGood.1 Set.univ isOpen_univ
    have he : {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} = f1ConicSector := by
      ext q
      simp
    change IsOpen {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} ∧
      f1IsConic {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} at h
    rwa [he] at h
  have compareEdge (i j : K5Chart) (U₀ W₀ : Set F1PhasePt) (X : F1JetSym N)
      (hoU : IsOpen U₀) (hcU : f1IsConic U₀) (hUO : U₀ ⊆ O i j)
      (hoW : IsOpen W₀) (hcW : f1IsConic W₀) (hWV : W₀ ⊆ O_par j i)
      (hLoc0 : f1IsLocalOpMap W₀ U₀ (r i j) (fun f v => f (h5TrialRefPhase i j v)))
      (hXA : ∀ n ≤ N, f1ZIsAnalytic 1 U₀ (f1JetCoeff N n X)) (hXI : f1JetInIdeal N U₀ X)
      (hXS : f1JetEqOn N U₀ (f1JetAdjoint N 1 X) (f1JetNeg N X))
      (hRead : ∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 W₀ (f1JetCoeff N n Q)) →
        ∀ v ∈ U₀, f1JetPrincipal N 0 (f1FiniteOverlapMap N (r i j) X 0 Q) v =
          jetTrunc N (fun a => ∑ n ∈ Finset.range (N + 1), a ^ n *
            f1Principal 0 (f1JetCoeff N n Q) (A i j p a v))) :
      let W := f4FiniteEquivUnit N (U_an i j) X
      (∀ n, f1ZIsAnalytic 1 U₀ (b i j n)) ∧
      (∀ n ≤ N, f1ZIsAnalytic 0 U₀ (f1JetCoeff N n W)) ∧
      f1JetIsNormalizedUnit N U₀ W ∧ f1JetIsUnitary N 0 U₀ W ∧
      f1JetEqOn N U₀ (f1JetProd N 0 N W (f1JetExp N X)) (U_an i j) ∧
      f1JetEqOn N U₀ (f1JetProd N N 0 (f1JetExp N (f1JetNeg N X)) (f1JetAdjoint N 0 W))
        (f1JetAdjoint N N (U_an i j)) ∧
      (∀ m Q, f1ZIsAnalytic m (O_par j i) Q →
        f1JetEqOn N U₀ (f4ParamJet N 0 (fun a => φ_an i j a μ m Q))
          (f1JetAd N 0 m W (f1JetAdjoint N 0 W) (f1FiniteOverlapMap N (r i j) X m
            (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero)))) ∧
      ∀ Q, f1ZIsAnalytic 0 (O_par j i) Q →
        let Q₀ := f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero
        ∀ n ≤ N, f1ModFNeg2 U₀ (f1JetCoeff N n (f4ParamJet N 0 (fun a => φ_an i j a μ 0 Q)))
          (f1JetCoeff N n (f1FiniteOverlapMap N (r i j) X 0 Q₀)) := by
    intro W
    let r' := r i j
    let W' := O_par j i
    let R := fun (f : F1PhasePt → ℂ) v => f (A₀ i j v)
    have hoW' := (hDom j i).1
    have hcW' := (hDom j i).2.1
    have hsW' := (hDom j i).2.2.1
    have hUPar := hUO.trans (hDom i j).2.2.2.2.2
    have hUS := hUPar.trans (hDom i j).2.2.1
    have heR : EqOn (h5TrialRefPhase i j) (A₀ i j) U₀ :=
      fun v hv => hReference i j v (hUS hv)
        (hGood.2.2 i j v (hUS hv) (hsW' (hMapO i j (hUO hv)))).1
    have hLoc : f1IsLocalOpMap W' U₀ r' R :=
      selectedTriple_local_restrict (Subset.rfl : U₀ ⊆ U₀) hWV hoU hcU hoW hcW
        (fun f v hv => congrArg f (heR hv)) hLoc0
    have hEdge0 : f4IsEdgeTransportMap Rs M W' (O i j) r' (φ_an i j) (B_an i j) (E_cl i j) :=
      hDescent.2.2.2.2.1 i j
    have hEdge := restrictTransportTarget hEdge0 hoU hcU hUO
    have hGenPre := s6Family_comp (hBA i j).1 isOpen_ball hμA (fun _ ha => ⟨ha,hμ⟩)
    have hGen : f4FamilyIsAnalytic 1 (ball (0 : ℂ) Rs) U₀ (fun a => B_an i j a μ) :=
      s6Family_restrict hGenPre isOpen_ball Subset.rfl hoU hcU hUPar
    have hSkew (a : ℂ) (ha : a ∈ ball (0 : ℂ) Rs) :
      f1ZEqOn U₀ (f1ZAdjoint 1 (B_an i j a μ)) (f1ZSmul (-1) (B_an i j a μ)) :=
      fun d w hw => (hBA i j).2 a ha μ hμ d w (hUPar hw)
    have hRefBack : f1IsLocalOpMap f1ConicSector W' (h5K5RefOp j i)
        (fun f v => f (h5TrialRefPhase j i v)) := by
      have hDst (v : F1PhasePt) (hv : v ∈ W') : A₀ j i v ∈ f1ConicSector := (hMapPar j i hv).1
      have hGood' (v : F1PhasePt) (hv : v ∈ W') : f1PhaseToContact v ∈ k5Overlap j i :=
        (hGood.2.2 j i v (hsW' hv) (hDst v hv)).1
      exact (hRef.2.1 j i f1ConicSector W' hSector.1 hoW' hSector.2 hcW' Subset.rfl
        (fun v hv => by rw [hReference j i v (hsW' hv) (hGood' v hv)]; exact hDst v hv)
        (fun v hv hv' => (hGood' v hv).1 hv')).1
    have hQCoord (l : Fin 3) : f1ZIsAnalytic 0 W' (h5K5RefOp j i (f1ZCoordY l)) :=
      (hRefBack.2.2.2.2.1 0 _ (s7CoordY_isAnalytic hSector.1 hSector.2 l)).1
    have hTestRound (l : Fin 3) : f1ZEqOn U₀ (r' (h5K5RefOp j i (f1ZCoordY l))) (f1ZCoordY l) := by
      intro d v hv
      have hY := s7CoordY_isAnalytic hSector.1 hSector.2 l
      have hFormal : f1ZIsFormalAnalytic 0 f1ConicSector (f1ZCoordY l) :=
        ⟨hY.2.1,hY.2.2.1,hY.1,hY.2.2.2.1⟩
      have hOv := (hGood.2.2 i j v (hUS hv) (hsW' (hMapO i j (hUO hv)))).1
      have he := hRef.2.2 i j i f1ConicSector 0 _ hFormal d v
        ⟨by simpa [h5TrialRefPhase] using hUS hv,fun h => hOv.1 (h.elim id Ne.symm)⟩
      exact he.trans (congrArg (fun P : F1ZSym => P d v.1 v.2) (congrFun (hRef.1 i) (f1ZCoordY l)))
    have hPhase (a : ℂ) (ha : a ∈ ball (0 : ℂ) Rs) (v : F1PhasePt) (hv : v ∈ U₀) (f : F1PhasePt → ℂ) :
        E_cl i j a μ f v = f (A i j p a v) := by
      have h := (hActual i j a ha μ hμ v (hUPar hv)).2 f
      change E_cl i j a μ f v = f (A i j p (a * 1) v) at h
      simpa only [mul_one] using h
    have hTest (Q : F1ZSym) (hQ : f1ZIsAnalytic 0 W' Q) (v : F1PhasePt) (hv : v ∈ U₀) :
        f1JetPrincipal N 0 (f1FiniteOverlapMap N r' X 0
          (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero)) v =
          jetTrunc N (fun a => f1Principal 0 Q (A i j p a v)) := by
      let qconst := f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero
      have hQconst (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 W' (f1JetCoeff N n qconst) := by
        unfold qconst
        rw [clockCoeffOfCoeffs hBasic N n hn]
        split_ifs
        · exact hQ
        · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 W' hoW' hcW' 0
      have h := hRead qconst (fun n hn => selectedTriple_analytic_mono hoW hcW hWV (hQconst n hn)) v hv
      refine h.trans (congrArg (jetTrunc N) (funext fun a => ?_))
      rw [Finset.sum_eq_single 0]
      · unfold qconst
        rw [clockCoeffOfCoeffs hBasic N 0 (Nat.zero_le _)]
        simp [A]
      · intro n hn hne
        unfold qconst
        rw [clockCoeffOfCoeffs hBasic N n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),ite_eq_right hne]
        simp [f1ZZero,f1Principal]
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim
    have hUse := hEquiv N Rs M μ U₀ W' r' (h5K5RefOp j i) R (φ_an i j) (B_an i j) (E_cl i j) (A i j p) X
      (zero_lt_one.trans hRs) hμ hoU hcU hUS hLoc hQCoord hTestRound hEdge hGen hSkew hPhase hXA hXI hXS hTest
    have hb := (hFU.1 N Rs U₀ (fun a => B_an i j a μ) (zero_lt_one.trans hRs) hUS hGen hSkew).1
    refine ⟨fun n => (hb n).1,hUse.1,hUse.2.1,hUse.2.2.1,hUse.2.2.2.1,hUse.2.2.2.2.1,hUse.2.2.2.2.2,?_⟩
    intro Q hQ Q₀ n hn
    let Qr := f1JetExtend N r' Q₀
    have hQr (k : ℕ) (hk : k ≤ N) : f1ZIsAnalytic 0 U₀ (f1JetCoeff N k Qr) := by
      unfold Qr f1JetExtend
      rw [clockCoeffOfCoeffs hBasic N k hk]
      apply (hLoc.2.2.2.2.1 0 (f1JetCoeff N k Q₀) ?_).1
      unfold Q₀
      rw [clockCoeffOfCoeffs hBasic N k hk]
      split_ifs
      · exact hQ
      · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 W' hoW' hcW' 0
    let ad := fun P => f1JetSub N (f1JetProd N 1 0 X P) (f1JetProd N 0 1 P X)
    let Sum : F1JetSym N := fun d y p => ∑ k ∈ Finset.range (N+1), ((k.factorial : ℂ))⁻¹ • (ad^[k] Qr) d y p
    have hAd := hBCH.2.2.1.1 N 0 U₀ hoU hcU X Qr hXA hXI hQr
    have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
    have hSum : ∀ k ≤ N, f1ZIsAnalytic 0 U₀ (f1JetCoeff N k Sum) := by
      apply hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N+1)) N 0 U₀ hoU hcU
        (fun j d y p => ((j.factorial : ℂ))⁻¹ • (ad^[j] Qr) d y p)
      intro j hj k hk
      have he : f1JetCoeff N k (fun d y p => ((j.factorial : ℂ))⁻¹ • (ad^[j] Qr) d y p) =
          f1ZSmul ((j.factorial : ℂ))⁻¹ (f1JetCoeff N k (ad^[j] Qr)) := by
        ext d y p
        unfold f1JetCoeff f1ZSmul
        rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
      rw [he]
      exact hZA.2.2.2.2.1 U₀ 0 _ _ ((hAd.1 j).1 k hk)
    have hOut : ∀ k ≤ N, f1ZIsAnalytic 0 U₀ (f1JetCoeff N k (f1FiniteOverlapMap N r' X 0 Q₀)) :=
      fun k hk => hZA.2.2.2.2.2.2.2.2.2.1 U₀ 0 _ _ (hSum k hk) (fun d v hv => by
        exact congrArg (fun x : JetAlgebra N => (coefficientPolynomial N x).coeff k)
          (hAd.2 d v hv).symm)
    have hM := (hJE.2.1 N U₀ W hoU hcU hUse.1 hUse.2.1 hUse.2.2.1).2 _ hOut n hn
    have hEq := hUse.2.2.2.2.2 0 Q hQ
    refine ⟨fun q hq => ?_,fun q hq => ?_⟩
    · unfold f1JetCoeff at hM ⊢
      rw [hEq 0 q hq]; exact hM.1 q hq
    · unfold f1JetCoeff at hM ⊢
      rw [hEq (-1) q hq]; exact hM.2 q hq
  have hEdge₁ := compareEdge i j U M' X₁ hoU hcU (fun _ hz => (hUU₁ hz).1.1)
    hoM' hcM' hInV₁ hRef₁ hXA₁ hXI₁ hXS₁ hRead₁
  have hEdge₂ := compareEdge j l M' T X₂ hoM' hcM' (fun _ hz => (hMU₂ hz).1)
    hoT hcT hInV₂ hRef₂ hXA₂ hXI₂ hXS₂ hRead₂
  have hEdge₃ := compareEdge i l U T X₃ hoU hcU (fun _ hz => (hUU₁ hz).1.2)
    hoT hcT hInV₃ hRef₃ hXA₃ hXI₃ hXS₃ hRead₃
  have hRef' : f1IsLocalOpMap M' U (r i j) (fun f v => f (A₀ i j v)) :=
    selectedTriple_local_restrict (Subset.rfl : U ⊆ U) (Subset.rfl : M' ⊆ M') hoU hcU hoM' hcM'
      (fun f v hv =>
        have hq' := (hUU₁ hv).1.1
        congrArg f (hReference i j v (hUS hv)
          (hGood.2.2 i j v (hUS hv) (hV₁.2.2 (hMapO i j hq'))).1)) hRef₁
  have hLaw := hTriple N U M' (r i j) (fun f v => f (A₀ i j v)) X₁ X₂ X₃
    (b i j) (b j l) (b i l) hoU hcU hoM' hcM' hRef'
    hXA₁ hXI₁ hXA₂ hXI₂ hXA₃ hXI₃ hEdge₁.1 hEdge₂.1 hEdge₃.1 hCold.1
    hEdge₁.2.1 hEdge₂.2.1 hEdge₃.2.1 hEdge₁.2.2.2.2.1 hEdge₂.2.2.2.2.1 hEdge₃.2.2.2.2.2.1
  let W₁ := f4FiniteEquivUnit N (U_an i j) X₁
  let W₂ := f4FiniteEquivUnit N (U_an j l) X₂
  let W₃ := f4FiniteEquivUnit N (U_an i l) X₃
  let C_old := f1FiniteTripleUnit N (r i j) X₁ X₂ X₃
  let R_N := f4FiniteTripleChange N (f1FiniteOverlapMap N (r i j) X₁ 0) W₁ W₂ W₃ C_old
  have hAtM : MapsTo (A₀ i j) U M' := by
    intro v hv
    have he : A i j p 0 v = A₀ i j v := hZero i j p hpΩ ((hDom i j).2.2.2.2.2 ((hUU₁ hv).1.1))
    rw [← he]
    exact (hPath v hv).1
  have hRnorm := hNorm N U M' (r i j) (A₀ i j) X₁ W₁ W₂ W₃ C_old hoU hcU hAtM hRef' hXA₁ hXI₁
    hEdge₁.2.1 hEdge₂.2.1 hEdge₃.2.1 hCold.1
    hEdge₁.2.2.1 hEdge₂.2.2.1 hEdge₃.2.2.1 hCold.2.1
  let chartDom := fun i : K5Chart => {q ∈ f1ConicSector | f1PhaseToContact q ∈ Bn.D.chart i}
  let E₀ := fun i j (f : F1PhasePt → ℂ) q => f (A₀ i j q)
  let C' := fun i j l a μ => f4NegUnitZ (fun τ =>
    f4TripleGen (φ_an i j τ μ 1) (φ_an j l τ μ 1) (φ_an l i τ μ 1)
      (B_an i j τ μ) (B_an j l τ μ) (B_an i l τ μ)) a
  have hUO₃ : U ⊆ O3 i j l := fun _ hv => (hUU₁ hv).2
  have hUO_il : U ⊆ O i l := fun _ hv => (hUU₁ hv).1.2
  have hUPar_ij := (show U ⊆ O i j from fun _ hv => (hUU₁ hv).1.1).trans (hDom i j).2.2.2.2.2
  have hUPar_il := hUO_il.trans (hDom i l).2.2.2.2.2
  have hMPar_jl := (h3ParD j l i).2.2.1
  have hAnalytic' (i j : K5Chart) :
      f4FamilyIsAnalytic 1 (ball (0 : ℂ) Rs) (O_par i j) (fun a => B_an i j a μ) ∧
        ∀ a ∈ ball (0 : ℂ) Rs,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_an i j a μ)) (f1ZSmul (-1) (B_an i j a μ)) := by
    have hA := s6Family_comp (hBA i j).1 isOpen_ball hμA (fun _ ha => ⟨ha,hμ⟩)
    exact ⟨hA, fun a ha => (hBA i j).2 a ha μ hμ⟩
  have hRefI : f1IsLocalOpMap (O3_par j l i) U (r i j) (E₀ i j) :=
    selectedTriple_local_restrict hUO₃ Subset.rfl hoU hcU (h3ParD j l i).1 (h3ParD j l i).2.1
      (fun _ _ _ => rfl) (hRefs3 i j l)
  have hRefD : f1IsLocalOpMap (O_par l i) U (r i l) (E₀ i l) :=
    selectedTriple_local_restrict hUO_il Subset.rfl hoU hcU hV₃.1 hV₃.2.1
      (fun _ _ _ => rfl) (hRefsOpp i l)
  have hExact := hCjet K5Chart Eμ N Rs M μ chartDom O_par O O3_par O3 O4 r φ_an B_an C' E_cl hμ
    hAtlas.1 (fun i j l => (hAtlas.2.2.1 i j l).2.2.2) hDescent i j l U
    hoU hcU (h3ParD j l i).1 (h3ParD j l i).2.1 (hDom l i).2.2.2.1 (hDom l i).2.2.2.2.1 hV₃.1 hV₃.2.1
    hUS (hMPar_jl.trans (hDom j l).2.2.1) hUO₃ hUPar_ij hUPar_il hMPar_jl (hDom l i).2.2.2.2.2
    hAnalytic' (E₀ i j) (E₀ j l) (E₀ i l) hRefI (hRefsPar j l i) hRefD
    (fun Q hQ d v hv => hRefsCocycle i j l 0 Q hQ d v (hUO₃ hv))
    R_N hRnorm.1 hRnorm.2 (fun d v hv => (hLaw d v hv).symm)
  have hAff (i j : K5Chart) (D : Set F1PhasePt) (ho : IsOpen D) (hc : f1IsConic D)
      (hS : D ⊆ f1ConicSector) (hD : D ⊆ O_par i j) :
      ∀ s ∈ ball (0 : ℂ) Rs,
        let Y := Bn.Y p s
        let c := Y (.multiplier i j false)
        let b := fun z => -c z * (storedAffine Y i j (z,0)).2
        let Hg := f1UnitOfNeg1 (f1InvHomLift b)
        f1ZIsAnalytic 0 D Hg ∧ f1FirstUnitClass D Hg ∧ EqOn (f1UnitLog Hg) (f1InvHomLift b) D ∧
        ∀ w ∈ D,
          let z := f1PhaseToContact w
          (∀ t ∈ ball (0 : ℂ) Bn.D.affineRadius, c z * (storedAffine Y i j (z,t)).2 + b z = t) ∧
          ∃ (si sj : P9Pt → P57State ℂ),
            p57Column (si z) = (fun a => Y (.cauchy i a) z) ∧
            p57Column (sj (storedPoint Y i j z)) = (fun a => Y (.cauchy j a) (storedPoint Y i j z)) ∧
            b z = (p57Adapt ((Bn.ray p s).2.2.1 i j) sj si (storedOptical Y i j false) z) 0 1 := by
    intro s hs Y c b Hg
    have hRR : Rs < Rs * Re := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hRe (zero_lt_one.trans hRs)
    have hRsTc := hRR.trans hRT
    have hsTc : s ∈ closedBall (0 : ℂ) Bn.Tc :=
      closedBall_subset_closedBall hRsTc.le (ball_subset_closedBall hs)
    have hAt (q : F1PhasePt) (hq : q ∈ D) : f1PhaseToContact q ∈ (Bn.ray p s).2.1 i j := by
      simpa only [μ,mul_one] using (hActual i j s hs μ hμ q (hD hq)).1
    have hRead (q : F1PhasePt) (hq : q ∈ D) :=
      hInvAffine P a W Bn ℓ ℓMax K Cc hBn p (hΩB hpΩ) s hsTc i j (f1PhaseToContact q) (hAt q hq)
    have hAn (q : F1PhasePt) (hq : q ∈ D) : AnalyticAt ℂ (fun z : P9Pt => b z) (f1PhaseToContact q) := by
      have hIns : AnalyticAt ℂ (fun w : P9Pt => (p,s,w)) (f1PhaseToContact q) :=
        analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
      exact (hRead q hq).1.comp_of_eq hIns rfl
    obtain ⟨hA,hClass,hLog⟩ := hRepAffine D b ho hc hS hAn
    exact ⟨hA,hClass,hLog,fun q hq => ⟨fun t ht => ((hRead q hq).2.2.1 t ht).2,(hRead q hq).2.2.2⟩⟩
  have hUJ := (hJE.2.1 N U W₁ hoU hcU hEdge₁.2.1 hEdge₁.2.2.1 hEdge₁.2.2.2.1).2
  have hMJ := (hJE.2.1 N M' W₂ hoM' hcM' hEdge₂.2.1 hEdge₂.2.2.1 hEdge₂.2.2.2.1).2
  have hUL := (hJE.2.1 N U W₃ hoU hcU hEdge₃.2.1 hEdge₃.2.2.1 hEdge₃.2.2.2.1).2
  have hVV : ∀ F ∈ ({V₁,V₂,V₃} : Set (Set F1PhasePt)), IsOpen F ∧ f1IsConic F ∧ F ⊆ f1ConicSector := by
    intro V hV
    simp only [mem_insert_iff,mem_singleton_iff] at hV
    rcases hV with rfl | rfl | rfl
    · exact hV₁
    · exact hV₂
    · exact hV₃
  have hqM₀ : A₀ i j q ∈ M' := by
    rwa [hReference i j q hq (hGood.2.2 i j q hq hqjS).1] at hqM'
  have hqT₀ : A₀ i l q ∈ T := by
    rwa [hReference i l q hq (hGood.2.2 i l q hq hqlS).1] at hqT
  exact ⟨U,M',T,V₁,V₂,V₃,X₁,X₂,X₃,hoU,hcU,hqU,hoM',hcM',hqM₀,hoT,hcT,hqT₀,
    hInV₁,hInV₂,hInV₃,hVV,hOrig₁,hOrig₂,hOrig₃,hXA₁,hXI₁,hXA₂,hXI₂,hXA₃,hXI₃,hRef',
    (fun v hv => ⟨(hPath v hv).1,(hPath v hv).2.2.2.1,(hPath v hv).2.2.2.2⟩),
    hCold.2.1,hCold.2.2,hEdge₁.2.2.1,hEdge₁.2.2.2.1,
    hEdge₂.2.2.1,hEdge₂.2.2.2.1,hEdge₃.2.2.1,hEdge₃.2.2.2.1,
    hEdge₁.2.1,hEdge₂.2.1,hEdge₃.2.1,⟨hUJ,hMJ,hUL⟩,
    ⟨hEdge₁.2.2.2.2.2.2.2,hEdge₂.2.2.2.2.2.2.2,hEdge₃.2.2.2.2.2.2.2⟩,
    ⟨hAff i j U hoU hcU hUS hUPar_ij,
      hAff j l M' hoM' hcM' hMS (fun _ hv => (hDom j l).2.2.2.2.2 ((hMU₂ hv).1)),
      hAff i l U hoU hcU hUS hUPar_il⟩,
    (fun d v hv => (hLaw d v hv).symm),hExact,hEdge₁.2.2.2.2.2.2.1,hEdge₂.2.2.2.2.2.2.1,hEdge₃.2.2.2.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
