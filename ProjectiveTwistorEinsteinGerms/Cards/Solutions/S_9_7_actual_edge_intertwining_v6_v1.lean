module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_edge_intertwining_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_opposite_with_inverse_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_analytic_edge_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_old_edge_normalized_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle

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

private theorem fixedRoundTrip (hFlat : T_5_flat_charts_cocycle) (i j : K5Chart)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    (hz : f1PhaseToContact q ∈ k5Overlap i j) :
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    S (R q) = q := by
  intro R S
  let z := f1PhaseToContact q
  let z' := k5Transition i j z
  obtain ⟨hOv,hPt⟩ := hFlat.2.1 i j z hz
  have hMult := (hFlat.2.2.1 i j i z hz hOv).2.2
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
    rfl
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
    change f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q
    apply Prod.ext
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
    · funext l
      fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq]
  change f1ContactToPhase (k5Transition j i (f1PhaseToContact (R q)))
    ((k5Multiplier j i (f1PhaseToContact (R q)))⁻¹ * (R q).2 0) = q
  rw [hY,hT,hC,hPt,hId]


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

private theorem oppositePreimage (hGood : T_9_7_flat_phase_good_sector_v1) (a b : K5Chart) (P Q : Set F1PhasePt)
    (hoP : IsOpen P) (hoQ : IsOpen Q) (hcP : f1IsConic P) (hcQ : f1IsConic Q)
    (hP : P ⊆ f1ConicSector) (hQ : Q ⊆ f1ConicSector) :
    let F := f1ContactSymplect (k5Transition a b) (k5Multiplier a b)
    IsOpen (P ∩ F ⁻¹' Q) ∧ f1IsConic (P ∩ F ⁻¹' Q) := by
  intro F
  refine ⟨?_,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    have hC := (hGood.2.2 a b v (hP hv.1) (hQ hv.2)).2
    have hHere : ∀ᶠ w in 𝓝 v, w ∈ P := hoP.mem_nhds hv.1
    exact hHere.and (hC.eventually (hoQ.mem_nhds hv.2))
  · intro v hv c hc
    refine ⟨hcP _ hv.1 c hc,?_⟩
    change F (v.1,c • v.2) ∈ Q
    rw [show F (v.1,c • v.2) = ((F v).1,c • (F v).2) from hGood.2.1 a b v c hc]
    exact hcQ _ hv.2 c hc

private theorem adjointOnCone (hF1 : T_f_1_local_model_v1)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {m : ℤ}
    {P Q : F1JetSym N} (h : f1JetEqOn N U P Q) :
    f1JetEqOn N U (f1JetAdjoint N m P) (f1JetAdjoint N m Q) := by
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc m
  intro d q hq
  unfold f1JetAdjoint f1JetOfCoeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
    intro e v hv
    unfold f1JetCoeff
    rw [h e v hv]
  dsimp only
  rw [hAdj _ _ hk d q hq]

/- Obtain opposite logarithms in the original vertex frames. Test both
principal actions on constant jets, invoke the normalized comparison on
each cone, and restrict to matching cones where the chosen tower agrees.
Locality of the adjoint and both products transfers the entire action. -/
set_option maxHeartbeats 2600000 in
theorem S_9_7_actual_edge_intertwining_v6_v1
    (hOld : T_9_7_actual_opposite_with_inverse_windows_v1)
    (hData : T_9_7_stored_oriented_analytic_edge_families_v1)
    (hEquiv : T_9_7_analytic_old_edge_normalized_equivalence_v1)
    (hBCH : T_f_1_jet_bch_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1) (hReference : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hFlat : T_5_flat_charts_cocycle)
    (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic) :
    T_9_7_actual_edge_intertwining_v6 := by
  intro k P a E₀ E Ucan δ Rcan F W J Bn ℓ ℓMax K Cc p L Aphys S Y Z c
    ha hP hW hJ hRep hOn hFR₀ hFR hShrink hNear hFull hBn hSame hpRet hWit hLift hGraph hDensity
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd φ_an B_an μ b
    Comp Φ Here Vtx WithWindow From Wtab hGlue
  obtain ⟨Ω,O_par,O,O3_par,O3,O4,hΩ,hRet,hΩB,hO,h3,h4,hActual,
    hDom,hZero,hMapPar,hMapO,hBA,hDescent⟩ :=
    hData P a W Bn ℓ ℓMax K Cc ha hP hW hBn Rs Re hRs hRe hRT isFwd hOrient hDiag
  have hpΩ := hRet hpRet
  let M := ball (0 : ℂ) Re ×ˢ Ω
  have hμ : μ ∈ M := by
    refine ⟨?_,hpΩ⟩
    change (1 : ℂ) ∈ ball 0 Re
    simpa [mem_ball_zero_iff] using hRe
  let E_cl := fun i j a (μ : Eμ) =>
    f4OrientedClassicalAction isFwd (fun u v f q => f (A₀ u v q))
      (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j a
  refine ⟨O_par,?_,?_⟩
  · intro i j
    obtain ⟨ho,hc,hs,_,_,hsub⟩ := hDom i j
    exact ⟨ho,hc,hs,fun q hq hz => hsub (hO i j ⟨hq,hz⟩)⟩
  intro Action N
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
            f1Principal 0 (f1JetCoeff N n Q) (A i j p a v)))
      (z : P9Pt) (q : F1PhasePt)
      (hFrom : From N i j q U₀ X)
      (hEq : f1JetEqOn N U₀ (Wtab N i j z q) (Comp N i j X)) :
      Action N i j z q U₀ X := by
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
    let W₀' := Comp N i j X
    let W₁ := Wtab N i j z q
    obtain ⟨hA,hN,hU,_,_,hAction⟩ := hUse
    have hAna (k : ℕ) (hk : k ≤ N) : f1ZIsAnalytic 0 U₀ (f1JetCoeff N k W₁) :=
      hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U₀ 0 _ _
        (hA k hk)
        (fun d q hq => congrArg (fun v : JetAlgebra N => (coefficientPolynomial N v).coeff k)
          ((hEq d q hq).symm))
    have hNorm : f1JetIsNormalizedUnit N U₀ W₁ :=
      ⟨fun d hd q hq => (hEq d q hq).trans (hN.1 d hd q hq),
        fun q hq => (hEq 0 q hq).trans (hN.2 q hq)⟩
    have hAd := adjointOnCone hF1 hoU hcU (m := 0) hEq
    have hMul := hBCH.1.1 N U₀ hoU
    have hUni : f1JetIsUnitary N 0 U₀ W₁ :=
      ⟨fun d q hq => (hMul 0 0 _ _ _ _ hAd hEq d q hq).trans (hU.1 d q hq),
        fun d q hq => (hMul 0 0 _ _ _ _ hEq hAd d q hq).trans (hU.2 d q hq)⟩
    refine ⟨hFrom,hEq,hNorm,hUni,hAna,?_⟩
    intro m Q hQ d v hv
    let Q₀ := f1FiniteOverlapMap N (r i j) X m
      (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero)
    have hLeft := hMul 0 m W₁ W₀' Q₀ Q₀ hEq (fun _ _ _ => rfl)
    have hBoth := hMul (0 + m) 0 _ _ _ _ hLeft hAd
    exact (hAction m Q hQ d v hv).trans ((hBoth d v hv).symm)
  let Ψ := fun n (I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt) i z ε =>
    f1ContactSymplect (fun w => I i z (ε,w)) (fun w => (c n i ε (I i z (ε,w)))⁻¹)
  let Admits := fun n (I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt) i z (D : Set F1PhasePt) (s : ℝ) =>
    IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
      (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
        Ψ n I i z a (Φ n i a v) = v ∧ Φ n i a (Ψ n I i z a v) = v) ∧
      (∀ v ∈ D, Φ n i 0 v = v ∧ Ψ n I i z 0 v = v) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ n i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ n I i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D)
  have toHere {n I i z D s} (h : Admits n I i z D s) : Here (Φ n i) (Ψ n I i z) D s := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro v hv
    refine ⟨(h.2.2.2.2.1 v hv).2,?_⟩
    have hA := h.2.2.2.2.2.2 (0,v) ⟨mem_ball_self h.2.2.1,hv⟩
    have hB : AnalyticAt ℂ (fun a : ℂ => (a,v)) 0 := analyticAt_id.prod analyticAt_const
    exact (hA.comp (f := fun a : ℂ => (a,v)) hB).continuousAt
  have restrictFrom {n i j q U U' B} (ho : IsOpen U') (hc : f1IsConic U')
      (hU : U' ⊆ U) (h : From n i j q U B) : From n i j q U' B := by
    rcases h with ⟨hd,hA,hI,Di,Dj,ti,tj,Ψi,Ψj,hDi,hDj,hAi,hAj,hExp⟩ | h
    · exact Or.inl ⟨hd,fun k hk => selectedTriple_analytic_mono ho hc hU (hA k hk),
        (fun d q hq => hI d q (hU hq)),Di,Dj,ti,tj,Ψi,Ψj,hU.trans hDi,
        (fun _ hq => hDj (hU hq)),hAi,hAj,fun d q hq => hExp d q (hU hq)⟩
    · exact Or.inr h
  intro i j z hij hInd hz q hq hqz qj zj
  obtain ⟨I,hI⟩ := hOld P a E F W J Bn ℓ ℓMax K Cc N p (L N) (Aphys N) (S N) (Y N)
    ha hP hW hJ hFR hFull hpRet hBn hSame (hWit N) (hLift N)
  obtain ⟨hzj,hqj,hqjz,hqRound⟩ := fixedOppositeRay hFlat i j hz hq hqz
  have hqR : A₀ j i qj = q := hqRound
  have hqO : q ∈ O i j := hO i j ⟨hq,hqz.symm ▸ hz⟩
  have hqjO : qj ∈ O j i := hO j i ⟨hqj,hqjz.symm ▸ hzj⟩
  obtain ⟨_,_,hOS,hoO,hcO,hOP⟩ := hDom i j
  obtain ⟨_,_,hMS,hoM,hcM,hMP⟩ := hDom j i
  obtain ⟨Uold,Mold,Utest,Mtest,X,hoUold,hcUold,hUold,hoMold,hcMold,hMold,
    hoUt,hcUt,hqUt,hUt,hoMt,hcMt,hqMt,hMt,hOldMap,_,hLocOld,hLocBack,_,_,
    hXA,hXI,hXS,hXrA,hXrI,hXrS,hExp,_,hInvWin,_,_,hRead,hRead'⟩ :=
    hI i j z hInd hz q hq hqz (O i j) (O j i) hoO hcO (hOP.trans hOS) hoM hcM
      (hMP.trans hMS) hqO hqjO
  obtain ⟨Di,Dj,ti,tj,hDi,hDj,hAi,hAj⟩ := hInvWin
  have hWin : WithWindow N i j Uold X := by
    refine ⟨Di,Dj,ti,tj,Ψ N I i z,Ψ N I j zj,hDi,fun _ hv => hDj (hOldMap hv),?_,?_,hExp⟩
    · exact toHere (n := N) (I := I) (i := i) (z := z)
        ⟨hAi.1,hAi.2.1,hAi.2.2.1,hAi.2.2.2.1,hAi.2.2.2.2.1,hAi.2.2.2.2.2.1,hAi.2.2.2.2.2.2.1⟩
    · exact toHere (n := N) (I := I) (i := j) (z := zj)
        ⟨hAj.1,hAj.2.1,hAj.2.2.1,hAj.2.2.2.1,hAj.2.2.2.2.1,hAj.2.2.2.2.2.1,hAj.2.2.2.2.2.2.1⟩
  let Xr := f1JetNeg N (f1JetExtend N (r j i) X)
  have hF₁ : From N i j q Utest X :=
    restrictFrom hoUt hcUt hUt (Or.inl ⟨hInd,hXA,hXI,hWin⟩)
  have hqUrev : A₀ j i qj ∈ Uold := by rw [hqR]; exact hUt hqUt
  have hF₂ : From N j i qj Mtest Xr :=
    Or.inr ⟨hInd,Uold,X,hoUold,hcUold,hqUrev,rfl,hXA,hXI,hWin⟩
  obtain ⟨D₁,hoD₁,hcD₁,hqD₁,hD₁,hE₁⟩ :=
    hGlue N i j z q hij hz hq hqz Utest X hoUt hcUt hqUt hF₁
  obtain ⟨D₂,hoD₂,hcD₂,hqD₂,hD₂,hE₂⟩ :=
    hGlue N j i zj qj hij.symm hzj hqj hqjz Mtest Xr hoMt hcMt hqMt hF₂
  have hs₁ := hD₁.trans (hUt.trans (hUold.trans (hOP.trans hOS)))
  have hs₂ := hD₂.trans (hMt.trans (hMold.trans (hMP.trans hMS)))
  let U := D₁ ∩ (A₀ i j) ⁻¹' D₂
  let T := D₂ ∩ (A₀ j i) ⁻¹' D₁
  obtain ⟨hoU,hcU⟩ := oppositePreimage hGood i j D₁ D₂ hoD₁ hoD₂ hcD₁ hcD₂ hs₁ hs₂
  obtain ⟨hoT,hcT⟩ := oppositePreimage hGood j i D₂ D₁ hoD₂ hoD₁ hcD₂ hcD₁ hs₂ hs₁
  have hqU : q ∈ U := ⟨hqD₁,hqD₂⟩
  have hqT : qj ∈ T := ⟨hqD₂,show A₀ j i qj ∈ D₁ by rwa [hqR]⟩
  have hMap : MapsTo (A₀ i j) U T := by
    intro v hv
    refine ⟨hv.2,?_⟩
    change A₀ j i (A₀ i j v) ∈ D₁
    have he := fixedRoundTrip hFlat i j (hs₁ hv.1) (hGood.2.2 i j v (hs₁ hv.1) (hs₂ hv.2)).1
    rw [show A₀ j i (A₀ i j v) = v from he]
    exact hv.1
  have hBack : MapsTo (A₀ j i) T U := by
    intro v hv
    refine ⟨hv.2,?_⟩
    change A₀ i j (A₀ j i v) ∈ D₂
    have he := fixedRoundTrip hFlat j i (hs₂ hv.1) (hGood.2.2 j i v (hs₂ hv.1) (hs₁ hv.2)).1
    rw [show A₀ i j (A₀ j i v) = v from he]
    exact hv.1
  have hUD : U ⊆ Utest := fun _ hv => hD₁ hv.1
  have hTD : T ⊆ Mtest := fun _ hv => hD₂ hv.1
  have hUU := hUD.trans hUt
  have hTT := hTD.trans hMt
  have hUO := hUU.trans hUold
  have hTO := hTT.trans hMold
  have hRefU := selectedTriple_local_restrict hUU Subset.rfl hoU hcU hoMold hcMold
    (fun _ _ _ => rfl) hLocOld
  have hRefT := selectedTriple_local_restrict hTT Subset.rfl hoT hcT hoUold hcUold
    (fun _ _ _ => rfl) hLocBack
  refine ⟨U,T,X,hoU,hcU,hqU,hUO.trans hOP,hoT,hcT,hqT,hTO.trans hMP,hMap,hBack,?_,?_⟩
  · exact compareEdge i j U Mold X hoU hcU hUO hoMold hcMold (hMold.trans hMP) hRefU
      (fun n hn => selectedTriple_analytic_mono hoU hcU hUU (hXA n hn))
      (fun d v hv => hXI d v (hUU hv)) (fun d v hv => hXS d v (hUU hv))
      (fun Q hQ v hv => hRead Q hQ v (hUD hv)) z q (restrictFrom hoU hcU hUD hF₁)
      (fun d v hv => hE₁ d v hv.1)
  · exact compareEdge j i T Uold Xr hoT hcT hTO hoUold hcUold (hUold.trans hOP) hRefT
      (fun n hn => selectedTriple_analytic_mono hoT hcT hTT (hXrA n hn))
      (fun d v hv => hXrI d v (hTT hv)) (fun d v hv => hXrS d v (hTT hv))
      (fun Q hQ v hv => hRead' Q hQ v (hTD hv)) zj qj (restrictFrom hoT hcT hTD hF₂)
      (fun d v hv => hE₂ d v hv.1)

end ProjectiveTwistorEinsteinGerms.Cards

end
