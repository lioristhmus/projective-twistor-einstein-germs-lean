module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_repeated_f7_exact_triple_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_opposite_with_inverse_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_triple_repeated_index_identities_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_actual_diagonal_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_analytic_repeated_triple_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_amplitude_local_symbol_monoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_oriented_analytic_triple_parents_v1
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
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_inverse_affine_translation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_affine_first_unit_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1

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

private theorem tripleExpZero (hBCH : T_f_1_jet_bch_v1) (N : ℕ)
    (U : Set F1PhasePt) (ho : IsOpen U) (hc : f1IsConic U) :
    f1JetEqOn N U (f1JetExp N (fun _ _ _ => 0)) (f1JetOne N) := by
  intro d q hq
  unfold f1JetExp
  rw [Finset.sum_eq_single 0]
  · simp [f1JetPow]
  · intro k _ hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hZero := hBCH.1.2.2.2.2.2.1 N U ho hc 1 (k * 1)
      (f1JetPow N 1 (fun _ _ _ => 0) k) d q hq
    change _ • f1JetProd N 1 (k * 1) (fun _ _ _ => 0)
      (f1JetPow N 1 (fun _ _ _ => 0) k) d q.1 q.2 = 0
    rw [hZero,smul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim


private theorem s7CoeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
    coefficientPolynomial N (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k := by
  have hmk : (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      AdjoinRoot.mk (vanishingPolynomial N)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    change c k • parameter N ^ k = AdjoinRoot.of (vanishingPolynomial N) (c k) * parameter N ^ k
    rw [Algebra.smul_def]; rfl
  rw [hmk]
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k hk => ?_
  have hkn : k < N + 1 := Finset.mem_range.mp hk
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k)) (WithBot.coe_lt_coe.mpr hkn)

private theorem s7JetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem s7JetEqOn_iff_coeff (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N) :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq; unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    have hpoly : coefficientPolynomial N (P d q.1 q.2) = coefficientPolynomial N (Q d q.1 q.2) := by
      ext k
      by_cases hk : k ≤ N
      · exact h k hk d q hq
      · have hdegP : (coefficientPolynomial N (P d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (P d q.1 q.2)
          by_cases hz : coefficientPolynomial N (P d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        have hdegQ : (coefficientPolynomial N (Q d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (Q d q.1 q.2)
          by_cases hz : coefficientPolynomial N (Q d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← coefficientPolynomial_represents N (P d q.1 q.2),
      ← coefficientPolynomial_represents N (Q d q.1 q.2), hpoly]

private theorem diagonalZProd_zero (m n : ℤ) (P : F1ZSym) : f1ZProd m n f1ZZero P = f1ZZero := by
  have hDP (i : Fin 3) : f1DP i (fun _ => (0 : ℂ)) = fun _ => 0 := by
    funext q
    simp [f1DP]
  have hIter (a : Fin 3 → ℕ) : f1IterP a (fun _ => (0 : ℂ)) = fun _ => 0 := by
    simp [f1IterP, Function.iterate_fixed (hDP _)]
  ext d y p
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    dsimp only
    rw [show f1Piece (f1ToDrop m f1ZZero) r = (fun _ : F1PhasePt => (0 : ℂ)) from rfl, hIter, mul_zero, zero_mul]
  · rfl

private theorem vertexExp_congr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U)
    {A B : F1JetSym N} (hAB : f1JetEqOn N U A B) :
    f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) := by
  have hPow : ∀ j : ℕ, f1JetEqOn N U (f1JetPow N 1 A j) (f1JetPow N 1 B j) := by
    intro j; induction j with
    | zero => intro _ _ _; rfl
    | succ j ih => exact hBCH.1.1 N U hU 1 (j * 1) A B _ _ hAB ih
  intro d q hq
  unfold f1JetExp
  refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow j d q hq]

private theorem negative_order (hF1 : T_f_1_local_model_v1) {N : ℕ} {D : Set F1PhasePt} {B : F1JetSym N}
    (hB : ∀ n ≤ N, f1ZIsAnalytic 1 D (f1JetCoeff N n B)) (hI : f1JetInIdeal N D B) :
    (∀ n ≤ N, f1ZIsAnalytic 1 D (f1JetCoeff N n (f1JetNeg N B))) ∧ f1JetInIdeal N D (f1JetNeg N B) := by
  have hCoeff (n : ℕ) : f1JetCoeff N n (f1JetNeg N B) = f1ZSmul (-1) (f1JetCoeff N n B) := by
    ext d y p
    unfold f1JetCoeff f1JetNeg f1ZSmul
    rw [map_neg, Polynomial.coeff_neg, neg_one_mul]
  refine ⟨fun n hn => ?_,fun d q hq => ?_⟩
  · rw [hCoeff]
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 D 1 _ _ (hB n hn)
  · rw [hCoeff]
    change (-1 : ℂ) * f1JetCoeff N 0 B d q.1 q.2 = 0
    rw [hI d q hq,mul_zero]

set_option maxHeartbeats 3500000 in
theorem S_9_7_actual_repeated_f7_exact_triple_v2_v1
    (hOld : T_9_7_actual_opposite_with_inverse_windows_v1)
    (hData : T_9_7_stored_oriented_analytic_triple_parents_v1)
    (hEquiv : T_9_7_analytic_old_edge_normalized_equivalence_v1)
    (hOldRep : T_9_7_old_triple_repeated_index_identities_v1)
    (hDiagonal : T_9_7_f7_actual_diagonal_comparison_v1)
    (hTriple : T_9_7_finite_triple_change_by_edge_units_v1)
    (hNorm : T_9_7_finite_triple_change_normalization_v1)
    (hCjet : T_9_7_analytic_triple_jet_from_fundamental_action_v1)
    (hRepeat : T_9_7_f7_analytic_repeated_triple_jets_v1)
    (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hMon : T_9_7_finite_amplitude_local_symbol_monoid_v1)
    (hInvAffine : T_9_7_stored_inverse_affine_translation_v1)
    (hRepAffine : T_9_7_affine_first_unit_analytic_v1)
    (hJE : T_f_7_jet_equiv_v1)
    (hBCH : T_f_1_jet_bch_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1) (hReference : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hFlat : T_5_flat_charts_cocycle)
    (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic) (hFU : T_f_7_fund_unit_v1) :
    T_9_7_actual_repeated_f7_exact_triple_v2 := by
  intro k P a E F Wmetric J Bn ℓ ℓMax K Cc N p L Aphys S Y C D Z c ha hP hW hJ hFR hFull hp hBn hSame hWit hH
    Rs Re hRs hRe hRT isFwd hOrient hDiag Eμ r A₀ A Φ_rel Ψ_rel H_rel B_fwd φ_an B_an μ
  obtain ⟨Ω,O_par,O,O3_par,O3,O4,hΩ,hRet,hΩB,hO,h3,h4,hActual,
    hDom,hZero,hMapPar,hMapO,hBA,hDescent,hAtlas,h3ParD,hRefsOpp,hRefsPar,hRefs3,hRefsCocycle⟩ :=
    hData P a Wmetric Bn ℓ ℓMax K Cc ha hP hW hBn Rs Re hRs hRe hRT isFwd hOrient hDiag
  have hpΩ := hRet hp
  let M := ball (0 : ℂ) Re ×ˢ Ω
  have hμ : μ ∈ M := by
    refine ⟨?_,hpΩ⟩
    change (1 : ℂ) ∈ ball 0 Re
    simpa [mem_ball_zero_iff] using hRe
  let E_cl := fun i j a (μ : Eμ) =>
    f4OrientedClassicalAction isFwd (fun u v f q => f (A₀ u v q))
      (fun u v b => Φ_rel u v b μ) (fun u v b => Ψ_rel u v b μ) i j a
  obtain ⟨I,hI⟩ := hOld P a E F Wmetric J Bn ℓ ℓMax K Cc N p L Aphys S Y ha hP hW hJ
    hFR hFull hp hBn hSame hWit hH
  refine ⟨I,?_⟩
  intro Φ Ψ H V Admits i j z hInd hz q hq hqz Old C_an b U_an
  let qj := A₀ i j q
  let zj := k5Transition i j z
  obtain ⟨hzj,hqjS,hqjz,hqRound⟩ := fixedOppositeRay hFlat i j hz hq hqz
  have diagSky (u : K5Chart) (w : P9Pt) (hw : CompactModelSky w) :
      CompactModelSkyOverlap u u w := by
    exact ⟨hw,(hFlat.1 u w).1,(hFlat.1 u w).2.1.symm ▸ hw⟩
  have hqO : q ∈ O i j := hO i j ⟨hq,hqz.symm ▸ hz⟩
  have hqjO : qj ∈ O j i := hO j i ⟨hqjS,hqjz.symm ▸ hzj⟩
  have h3A (i j l : K5Chart) := (hDescent.2.2.2.2.2.2.2.2.2.1 i j l).1
  let U₀ := O i j ∩ (O3 i i j ∩ (O3 i j j ∩ O3 i j i))
  let M₀ := O j i ∩ (O3 j j i ∩ (O3 j i i ∩ O3 j i j))
  have hU₀ : IsOpen U₀ ∧ f1IsConic U₀ ∧ U₀ ⊆ f1ConicSector := by
    refine ⟨(hDom i j).2.2.2.1.inter ((h3A i i j).1.2.1.inter
      ((h3A i j j).1.2.1.inter (h3A i j i).1.2.1)),?_,?_⟩
    · intro v hv t ht
      exact ⟨(hDom i j).2.2.2.2.1 v hv.1 t ht,(h3A i i j).1.2.2.1 v hv.2.1 t ht,
        (h3A i j j).1.2.2.1 v hv.2.2.1 t ht,(h3A i j i).1.2.2.1 v hv.2.2.2 t ht⟩
    · exact fun _ hv => (hDom i j).2.2.1 ((hDom i j).2.2.2.2.2 hv.1)
  have hM₀ : IsOpen M₀ ∧ f1IsConic M₀ ∧ M₀ ⊆ f1ConicSector := by
    refine ⟨(hDom j i).2.2.2.1.inter ((h3A j j i).1.2.1.inter
      ((h3A j i i).1.2.1.inter (h3A j i j).1.2.1)),?_,?_⟩
    · intro v hv t ht
      exact ⟨(hDom j i).2.2.2.2.1 v hv.1 t ht,(h3A j j i).1.2.2.1 v hv.2.1 t ht,
        (h3A j i i).1.2.2.1 v hv.2.2.1 t ht,(h3A j i j).1.2.2.1 v hv.2.2.2 t ht⟩
    · exact fun _ hv => (hDom j i).2.2.1 ((hDom j i).2.2.2.2.2 hv.1)
  have hqjM₀ : qj ∈ M₀ :=
    ⟨hqjO,h3 j j i ⟨hqjS,hqjz.symm ▸ ⟨diagSky j zj hzj.1,hzj⟩⟩,
      h3 j i i ⟨hqjS,hqjz.symm ▸ ⟨hzj,hzj⟩⟩,
      h3 j i j ⟨hqjS,hqjz.symm ▸ ⟨hzj,diagSky j zj hzj.1⟩⟩⟩
  have hqU₀ : q ∈ U₀ :=
    ⟨hqO,h3 i i j ⟨hq,hqz.symm ▸ ⟨diagSky i z hz.1,hz⟩⟩,
      h3 i j j ⟨hq,hqz.symm ▸ ⟨hz,hz⟩⟩,h3 i j i ⟨hq,hqz.symm ▸ ⟨hz,diagSky i z hz.1⟩⟩⟩
  obtain ⟨Uold,Mold,Utest,Mtest,X,hoUold,hcUold,hUold,hoMold,hcMold,hMold,
    hoUt,hcUt,hqUt,hUt,hoMt,hcMt,hqMt,hMt,hOldMap,hOldBack,hLocOld,hLocBack,_,_,
    hXA,hXI,hXS,hXrA,hXrI,hXrS,hExp,hExpRev,hInvWin,hOldInv,hOldInv',hRead,hRead'⟩ :=
    hI i j z hInd hz q hq hqz U₀ M₀ hU₀.1 hU₀.2.1 hU₀.2.2 hM₀.1 hM₀.2.1 hM₀.2.2 hqU₀ hqjM₀
  let R := A₀ i j
  let R' := A₀ j i
  let U := Utest ∩ R ⁻¹' Mtest
  let T := Mtest ∩ R' ⁻¹' Utest
  have hSecU := hUt.trans (hUold.trans hU₀.2.2)
  have hSecM := hMt.trans (hMold.trans hM₀.2.2)
  obtain ⟨hoU,hcU⟩ := oppositePreimage hGood i j Utest Mtest hoUt hoMt hcUt hcMt hSecU hSecM
  obtain ⟨hoT,hcT⟩ := oppositePreimage hGood j i Mtest Utest hoMt hoUt hcMt hcUt hSecM hSecU
  have hqU : q ∈ U := ⟨hqUt,hqMt⟩
  have hqT : R q ∈ T := ⟨hqMt,by change R' (R q) ∈ Utest; rwa [show R' (R q) = q from hqRound]⟩
  have hUU : U ⊆ Uold := fun _ hv => hUt hv.1
  have hTT : T ⊆ Mold := fun _ hv => hMt hv.1
  have hUS := hUU.trans (hUold.trans hU₀.2.2)
  have hTS := hTT.trans (hMold.trans hM₀.2.2)
  have hUO : U ⊆ O i j := fun _ hv => (hUold (hUU hv)).1
  have hTO : T ⊆ O j i := fun _ hv => (hMold (hTT hv)).1
  have h0 : (0 : ℂ) ∈ ball 0 Rs := mem_ball_self (zero_lt_one.trans hRs)
  have hTc : 0 ≤ Bn.Tc := (mul_pos (zero_lt_one.trans hRs) (zero_lt_one.trans hRe)).le.trans hRT.le
  have hC := hCocycle P a Wmetric Bn ha hBn.1 p (hΩB hpΩ) 0 (mem_closedBall_self hTc)
  have roundTrip (i j : K5Chart) (v : F1PhasePt) (hv : v ∈ O i j) (hRv : A₀ i j v ∈ O j i) :
      A₀ j i (A₀ i j v) = v := by
    have hh := (hDom i j).2.2.2.2.2 hv
    have hr := (hDom j i).2.2.2.2.2 hRv
    have hloc := (hActual i j 0 h0 μ hμ v hh).1
    have he := (hC.2.1 i j v ⟨(hDom i j).2.2.1 hh,by simpa only [zero_mul] using hloc⟩).2.1
    change A j i p 0 (A i j p 0 v) = v at he
    have hZ : A i j p 0 v = A₀ i j v := hZero i j p hpΩ hh
    have hZ' : A j i p 0 (A₀ i j v) = A₀ j i (A₀ i j v) := hZero j i p hpΩ hr
    rwa [hZ,hZ'] at he
  have hMap : MapsTo R U T := by
    intro v hv
    have he := roundTrip i j v (hUO hv) (hMold (hMt hv.2)).1
    refine ⟨hv.2,?_⟩
    change R' (R v) ∈ Utest
    rw [show R' (R v) = v from he]
    exact hv.1
  have hBack : MapsTo R' T U := by
    intro v hv
    have he := roundTrip j i v (hTO hv) (hUold (hUt hv.2)).1
    refine ⟨hv.2,?_⟩
    change R (R' v) ∈ Mtest
    rw [show R (R' v) = v from he]
    exact hv.1
  have hMo : Mold ⊆ O_par j i := fun _ hv => (hDom j i).2.2.2.2.2 (hMold hv).1
  have hUo : Uold ⊆ O_par i j := fun _ hv => (hDom i j).2.2.2.2.2 ((hUold hv).1)
  have hClass (i j : K5Chart) {U V : Set F1PhasePt}
      (hU : U ⊆ f1ConicSector) (hV : V ⊆ f1ConicSector) (h : MapsTo (A₀ i j) U V) :
      EqOn (h5TrialRefPhase i j) (A₀ i j) U :=
    fun v hv => hReference i j v (hU hv) (hGood.2.2 i j v (hU hv) (hV (h hv))).1
  have hRefU := selectedTriple_local_restrict hUU Subset.rfl hoU hcU hoMold hcMold
    (fun _ _ _ => rfl) hLocOld
  have hRefT := selectedTriple_local_restrict hTT Subset.rfl hoT hcT hoUold hcUold
    (fun _ _ _ => rfl) hLocBack
  have hRefRound (m : ℤ) (P₀ : F1ZSym) (hP₀ : f1ZIsAnalytic m U P₀) :
      f1ZEqOn U (r i j (r j i P₀)) P₀ := by
    intro d v hv
    have hFormal : f1ZIsFormalAnalytic m U P₀ := ⟨hP₀.2.1,hP₀.2.2.1,hP₀.1,hP₀.2.2.2.1⟩
    have hn := (hGood.2.2 i j v (hUS hv) (hTS (hMap hv))).1.1
    exact (hRef.2.2 i j i U m P₀ hFormal d v
      ⟨by simpa [h5TrialRefPhase] using hv,fun h => hn (h.elim id Ne.symm)⟩).trans
      (congrArg (fun P : F1ZSym => P d v.1 v.2) (congrFun (hRef.1 i) P₀))
  have hRef' : f1IsLocalOpMap T U (r i j) (fun f v => f (R v)) :=
    have he := hClass i j hUS hTS hMap
    have hLoc := (hRef.2.1 i j T U hoT hoU hcT hcU hTS
      (fun v hv => by rw [he hv]; exact hMap hv)
      (fun v hv h => ((hGood.2.2 i j v (hUS hv) (hTS (hMap hv))).1.1 h))).1
    selectedTriple_local_restrict Subset.rfl Subset.rfl hoU hcU hoT hcT
      (fun f v hv => congrArg f (he hv)) hLoc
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
            (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero)))) := by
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
    exact ⟨fun n => (hb n).1,hUse.1,hUse.2.1,hUse.2.2.1,hUse.2.2.2.1,hUse.2.2.2.2.1,hUse.2.2.2.2.2⟩
  let Xr := f1JetNeg N (f1JetExtend N (r j i) X)
  let Xd : F1JetSym N := fun _ _ _ => 0
  let W := f4FiniteEquivUnit N (U_an i j) X
  let Wr := f4FiniteEquivUnit N (U_an j i) Xr
  let Wi := f4FiniteEquivUnit N (U_an i i) Xd
  let Wj := f4FiniteEquivUnit N (U_an j j) Xd
  have hXU (k) (hk : k ≤ N) := selectedTriple_analytic_mono hoU hcU hUU (hXA k hk)
  have hXT (k) (hk : k ≤ N) := selectedTriple_analytic_mono hoT hcT hTT (hXrA k hk)
  have hXIU : f1JetInIdeal N U X := fun d v hv => hXI d v (hUU hv)
  have hXIT : f1JetInIdeal N T Xr := fun d v hv => hXrI d v (hTT hv)
  have hEdge := compareEdge i j U Mold X hoU hcU hUO hoMold hcMold hMo hRefU
    hXU hXIU (fun d v hv => hXS d v (hUU hv)) (fun Q hQ v hv => hRead Q hQ v hv.1)
  have hEdgeR := compareEdge j i T Uold Xr hoT hcT hTO hoUold hcUold hUo hRefT
    hXT hXIT (fun d v hv => hXrS d v (hTT hv)) (fun Q hQ v hv => hRead' Q hQ v hv.1)
  obtain ⟨Oi,Oj,ti,tj,hUi,hMj,hWi,hWj⟩ := hInvWin
  have hVi : f1JetIsUnitary N N U (V i z) :=
    ⟨fun d v hv => hWi.2.2.2.2.2.2.2.1.1 d v (hUi (hUU hv)),
      fun d v hv => hWi.2.2.2.2.2.2.2.1.2 d v (hUi (hUU hv))⟩
  have hVj : f1JetIsUnitary N N T (V j zj) :=
    ⟨fun d v hv => hWj.2.2.2.2.2.2.2.1.1 d v (hMj (hTT hv)),
      fun d v hv => hWj.2.2.2.2.2.2.2.1.2 d v (hMj (hTT hv))⟩
  have hOi := (hAtlas.2.2.1 i i j).2.2.1
  have hUii : U ⊆ O i i := fun _ hv => hOi (hUold (hUU hv)).2.1
  have hUiji : U ⊆ O3 i j i := fun _ hv => (hUold (hUU hv)).2.2.2
  let chartDom := fun i : K5Chart => {q ∈ f1ConicSector | f1PhaseToContact q ∈ Bn.D.chart i}
  let E₀ := fun i j (f : F1PhasePt → ℂ) q => f (A₀ i j q)
  let C' := fun i j l a μ => f4NegUnitZ (fun τ =>
    f4TripleGen (φ_an i j τ μ 1) (φ_an j l τ μ 1) (φ_an l i τ μ 1)
      (B_an i j τ μ) (B_an j l τ μ) (B_an i l τ μ)) a
  have hAnalytic' (i j : K5Chart) :
      f4FamilyIsAnalytic 1 (ball (0 : ℂ) Rs) (O_par i j) (fun a => B_an i j a μ) ∧
        ∀ a ∈ ball (0 : ℂ) Rs,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_an i j a μ)) (f1ZSmul (-1) (B_an i j a μ)) := by
    have hA := s6Family_comp (hBA i j).1 isOpen_ball hμA (fun _ ha => ⟨ha,hμ⟩)
    exact ⟨hA,fun a ha => (hBA i j).2 a ha μ hμ⟩
  have hφdiag (i : K5Chart) (a : ℂ) (m : ℤ) (P : F1ZSym) : φ_an i i a μ m P = P := by
    change f4OrientedOverlapMap isFwd h5K5RefOp _ _ _ i i a m P = P
    rw [f4OrientedOverlapMap,ite_eq_left rfl,hRef.1 i]
    rfl
  have hRep := hRepeat K5Chart Eμ N Rs M μ chartDom O_par O O3_par O3 O4 r φ_an B_an C' E_cl hμ
    hAtlas.1 (fun i j l => (hAtlas.2.2.1 i j l).2.2.2) hDescent
    (fun i j l => ⟨(hAtlas.2.2.1 i j l).1,(hAtlas.2.2.1 i j l).2.1,(hAtlas.2.2.1 i j l).2.2.1⟩)
    hφdiag
  let Ana := fun m D (X : F1JetSym N) => ∀ n ≤ N, f1ZIsAnalytic m D (f1JetCoeff N n X)
  have hUnitNorm (D : Set F1PhasePt) : f1JetIsNormalizedUnit N D (f1JetOne N) := by
    constructor
    · intro d hd w hw
      unfold f1JetOne f1JetOfCoeffs
      apply Finset.sum_eq_zero
      intro k hk
      by_cases he : k = 0
      · simp only [he, ↓reduceIte, f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega, smul_eq_zero, true_or]
      · simp [he,f1ZZero]
    · intro w hw
      unfold f1JetOne f1JetOfCoeffs
      rw [Finset.sum_eq_single 0]
      · simp [f1ZOne,f1OfDrop,f1DropOne]
      · intro n hn hne
        simp [hne,f1ZZero]
      · exact fun h => (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim
  have analytic_of_eq {m : ℤ} {D : Set F1PhasePt} {P Q : F1JetSym N}
      (hP : Ana m D P) (he : f1JetEqOn N D P Q) : Ana m D Q := by
    intro n hn
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 D m _ _ (hP n hn)
      (fun d q hq => congrArg (fun a : JetAlgebra N => (coefficientPolynomial N a).coeff n) (he d q hq))
  have norm_of_one {D : Set F1PhasePt} {P : F1JetSym N}
      (he : f1JetEqOn N D P (f1JetOne N)) : f1JetIsNormalizedUnit N D P := by
    exact ⟨fun d hd w hw => (he d w hw).trans ((hUnitNorm D).1 d hd w hw),
      fun w hw => (he 0 w hw).trans ((hUnitNorm D).2 w hw)⟩
  let FU := fun i j X => f4FiniteEquivUnit N (U_an i j) X
  let Edge := fun (i j : K5Chart) (D : Set F1PhasePt) (X : F1JetSym N) =>
    Ana 1 D X ∧ f1JetInIdeal N D X ∧ (∀ n, f1ZIsAnalytic 1 D (b i j n)) ∧
    Ana 0 D (FU i j X) ∧ f1JetIsNormalizedUnit N D (FU i j X) ∧
    f1JetEqOn N D (f1JetProd N 0 N (FU i j X) (f1JetExp N X)) (U_an i j) ∧
    f1JetEqOn N D (f1JetProd N N 0 (f1JetExp N (f1JetNeg N X)) (f1JetAdjoint N 0 (FU i j X)))
      (f1JetAdjoint N N (U_an i j))
  have hEdgeA : Edge i j U X :=
    ⟨hXU,hXIU,hEdge.1,hEdge.2.1,hEdge.2.2.1,hEdge.2.2.2.2.1,hEdge.2.2.2.2.2.1⟩
  have hEdgeB : Edge j i T Xr :=
    ⟨hXT,hXIT,hEdgeR.1,hEdgeR.2.1,hEdgeR.2.2.1,hEdgeR.2.2.2.2.1,hEdgeR.2.2.2.2.2.1⟩
  have diagonal (u : K5Chart) (z : P9Pt) (D : Set F1PhasePt) (ho : IsOpen D) (hc : f1IsConic D)
      (hV : f1JetIsUnitary N N D (V u z)) :
      f1JetEqOn N D (FU u u Xd) (f1JetOne N) ∧ Edge u u D Xd := by
    have hDiag := hDiagonal N D u (V u z) isFwd (fun i j s => B_fwd i j s μ)
      (fun i j s => Φ_rel i j s μ) (fun i j s => Ψ_rel i j s μ) ho hc hV
    have hEq : f1JetEqOn N D (FU u u Xd) (f1JetOne N) := hDiag.2
    have hD : ∀ a : ℂ, B_an u u a μ = f1ZZero := by
      intro a
      change f4OrientedGen isFwd h5K5RefOp _ _ _ u u a = f1ZZero
      rw [f4OrientedGen,ite_eq_left rfl]
    have hb : b u u = fun _ => f1ZZero := by
      funext n d x p
      have he : (fun a => B_an u u a μ d x p) = fun _ => (0 : ℂ) :=
        funext fun a => congrArg (fun P : F1ZSym => P d x p) (hD a)
      dsimp only [b]
      rw [he]
      cases n <;> simp [f1ZZero]
    have hFund : U_an u u = f1JetOne N := by
      unfold U_an
      rw [hb]
      funext d x p
      unfold f4FiniteFundUnit f4FiniteFundUnitAt f1JetOne f1JetOfCoeffs
      refine Finset.sum_congr rfl fun k hk => ?_
      cases k with
      | zero => simp [f4FiniteFundCoeff,f1ZSmul]
      | succ k => simp [f4FiniteFundCoeff,f1ZSmul,diagonalZProd_zero,f1ZZero]
    have hz : f1JetNeg N Xd = Xd := by funext d x p; simp [Xd,f1JetNeg]
    have hExp := tripleExpZero hBCH N D ho hc
    have hZeroA := hF1.2.2.2.2.2.2.2.2.2.2.1.1 D ho hc 1
    have hXA : Ana 1 D Xd := by
      intro k hk
      have he : f1JetCoeff N k Xd = f1ZZero := by ext d x p; simp [f1JetCoeff,Xd,f1ZZero]
      rw [he]
      exact hZeroA
    have hXI : f1JetInIdeal N D Xd := fun d q hq => by simp [f1JetCoeff,Xd]
    obtain ⟨hOne,hProd,hAdj,G,hInst,cls,star,hClsOne,hClsMul,hClsEq,hClsAdj,_,_⟩ := hMon N D ho hc
    let _ : Monoid G := hInst
    have hCap : (0 : ℤ) ≤ N := by omega
    have hOneCap : Ana N D (f1JetOne N) :=
      fun k hk => hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.1 D 0 N hCap _ (hOne k hk)
    have hExpo : Ana N D (f1JetExp N Xd) := hBCH.2.1.2.2.1 N D ho hc Xd hXA hXI
    have hWA : Ana 0 D (FU u u Xd) :=
      analytic_of_eq hOne (fun e v hv => (hEq e v hv).symm)
    have hWClass : cls 0 (FU u u Xd) hWA = 1 :=
      ((hClsEq 0 0 _ _ hWA hOne).mpr hEq).trans hClsOne
    have hEClass : cls N (f1JetExp N Xd) hExpo = 1 :=
      ((hClsEq N 0 _ _ hExpo hOne).mpr hExp).trans hClsOne
    refine ⟨hEq,hXA,hXI,fun n => by rw [hb]; exact hZeroA,hWA,norm_of_one hEq,?_,?_⟩
    · rw [hFund]
      apply (hClsEq (0+N) 0 _ _ (hProd 0 N _ _ hWA hExpo) hOne).mp
      rw [hClsMul 0 N _ _ hWA hExpo,hWClass,hEClass,hClsOne,mul_one]
    · rw [hFund,hz]
      apply (hClsEq (N+0) N _ _ (hProd N 0 _ _ hExpo (hAdj 0 _ hWA)) (hAdj N _ hOneCap)).mp
      have hOneNClass := ((hClsEq N 0 _ _ hOneCap hOne).mpr (fun _ _ _ => rfl)).trans hClsOne
      have hLeftAdj := (hClsAdj 0 (FU u u Xd) hWA).symm
      have hRightAdj := (hClsAdj N (f1JetOne N) hOneCap).symm
      rw [hClsMul N 0 _ _ hExpo (hAdj 0 _ hWA),hEClass,hLeftAdj,hRightAdj,hWClass,hOneNClass,one_mul]
  obtain ⟨hWiOne,hEdgeII⟩ := diagonal i z U hoU hcU hVi
  obtain ⟨hWjOne,hEdgeJJ⟩ := diagonal j zj T hoT hcT hVj
  have hOldL := hOldRep N U T (r i j) (r j i) (fun f v => f (R v)) X hoU hcU hoT hcT hRef'
    hRefRound hXU hXIU (fun d v hv => hXS d v (hUU hv)) (fun d v hv => hExpRev d v (hTT hv))
  have hOldII : f1JetEqOn N U (f1FiniteTripleUnit N (r i i) Xd X X) (f1JetOne N) := by
    change f1JetEqOn N U (f1FiniteTripleUnit N (h5K5RefOp i i) Xd X X) _
    rw [hRef.1 i]
    exact hOldL.1
  have singleTriple (i j l : K5Chart) (G D : Set F1PhasePt) (ρ : F1PhasePt → F1PhasePt)
      (B₁ B₂ B₃ : F1JetSym N) (hoG : IsOpen G) (hcG : f1IsConic G)
      (hsG : G ⊆ f1ConicSector) (hoD : IsOpen D) (hcD : f1IsConic D)
      (hMap : MapsTo ρ G D) (hRef : f1IsLocalOpMap D G (r i j) (fun f q => f (ρ q)))
      (h₁ : Edge i j G B₁) (h₂ : Edge j l D B₂) (h₃ : Edge i l G B₃)
      (hU3 : G ⊆ O3 i j l) (hUij : G ⊆ O i j) (hUil : G ⊆ O i l)
      (hOldOne : f1JetEqOn N G (f1FiniteTripleUnit N (r i j) B₁ B₂ B₃) (f1JetOne N))
      (hRepI : i = j ∨ j = l ∨ i = l) :
      let C_old := f1FiniteTripleUnit N (r i j) B₁ B₂ B₃
      let W₁ := FU i j B₁
      let W₂ := FU j l B₂
      let W₃ := FU i l B₃
      let K := f4FiniteTripleChange N (f1FiniteOverlapMap N (r i j) B₁ 0) W₁ W₂ W₃ C_old
      f1JetEqOn N G C_old (f1JetOne N) ∧
      f1JetEqOn N G (f4ParamJet N 0 (C_an i j l)) (f1JetOne N) ∧
      f1JetEqOn N G (f4ParamJet N 0 (C_an i j l)) K := by
    intro C_old W₁ W₂ W₃ K
    obtain ⟨hBA₁,hBI₁,hb₁,hW₁,hN₁,hP₁,_⟩ := h₁
    obtain ⟨hBA₂,hBI₂,hb₂,hW₂,hN₂,hP₂,_⟩ := h₂
    obtain ⟨hBA₃,hBI₃,hb₃,hW₃,hN₃,_,hP₃⟩ := h₃
    have hOldA : Ana 0 G C_old := analytic_of_eq (hBCH.1.2.2.2.2.2.2.2.2.2.1 N G hoG hcG)
      (fun e v hv => (hOldOne e v hv).symm)
    have hLaw := hTriple N G D (r i j) (fun f v => f (ρ v)) B₁ B₂ B₃
      (b i j) (b j l) (b i l) hoG hcG hoD hcD hRef hBA₁ hBI₁ hBA₂ hBI₂ hBA₃ hBI₃
      hb₁ hb₂ hb₃ hOldA hW₁ hW₂ hW₃ hP₁ hP₂ hP₃
    have hNormK := hNorm N G D (r i j) ρ B₁ W₁ W₂ W₃ C_old hoG hcG hMap hRef hBA₁ hBI₁
      hW₁ hW₂ hW₃ hOldA hN₁ hN₂ hN₃ (norm_of_one hOldOne)
    have hPar₁ := hUij.trans (hDom i j).2.2.2.2.2
    have hPar₃ := hUil.trans (hDom i l).2.2.2.2.2
    have hV₃ := (hDom l i).1
    have hcV₃ := (hDom l i).2.1
    have hMPar := (h3ParD j l i).2.2.1
    have hRefI : f1IsLocalOpMap (O3_par j l i) G (r i j) (E₀ i j) :=
      selectedTriple_local_restrict hU3 Subset.rfl hoG hcG (h3ParD j l i).1 (h3ParD j l i).2.1
        (fun _ _ _ => rfl) (hRefs3 i j l)
    have hRefD : f1IsLocalOpMap (O_par l i) G (r i l) (E₀ i l) :=
      selectedTriple_local_restrict hUil Subset.rfl hoG hcG hV₃ hcV₃ (fun _ _ _ => rfl) (hRefsOpp i l)
    have hExact := hCjet K5Chart Eμ N Rs M μ chartDom O_par O O3_par O3 O4 r φ_an B_an C' E_cl hμ
      hAtlas.1 (fun i j l => (hAtlas.2.2.1 i j l).2.2.2) hDescent i j l G
      hoG hcG (h3ParD j l i).1 (h3ParD j l i).2.1 (hDom l i).2.2.2.1 (hDom l i).2.2.2.2.1 hV₃ hcV₃
      hsG (hMPar.trans (hDom j l).2.2.1) hU3 hPar₁ hPar₃ hMPar (hDom l i).2.2.2.2.2
      hAnalytic' (E₀ i j) (E₀ j l) (E₀ i l) hRefI (hRefsPar j l i) hRefD
      (fun Q hQ d v hv => hRefsCocycle i j l 0 Q hQ d v (hU3 hv))
      K hNormK.1 hNormK.2 (fun d v hv => (hLaw d v hv).symm)
    exact ⟨hOldOne,fun d v hv => hRep i j l hRepI d v (hU3 hv),hExact⟩
  have hRefDiag : f1IsLocalOpMap U U (r i i) (fun f v => f v) := by
    have hMapI : MapsTo (h5TrialRefPhase i i) U U := fun v hv => by
      simpa [h5TrialRefPhase] using hv
    have h := (hRef.2.1 i i U U hoU hoU hcU hcU hUS hMapI (fun _ _ hn => (hn rfl).elim)).1
    exact selectedTriple_local_restrict Subset.rfl Subset.rfl hoU hcU hoU hcU
      (fun f v hv => by simp [h5TrialRefPhase]) h
  have hIij : U ⊆ O3 i i j := fun _ hv => (hUold (hUU hv)).2.1
  have hIjj : U ⊆ O3 i j j := fun _ hv => (hUold (hUU hv)).2.2.1
  have hCase1 := singleTriple i i j U U id Xd X X hoU hcU hUS hoU hcU (fun _ h => h) hRefDiag
    hEdgeII hEdgeA hEdgeA hIij hUii hUO hOldII (Or.inl rfl)
  have hCase2 := singleTriple i j j U T R X Xd X hoU hcU hUS hoT hcT hMap hRef'
    hEdgeA hEdgeJJ hEdgeA hIjj hUO hUO hOldL.2.1 (Or.inr (Or.inl rfl))
  have hCase3 := singleTriple i j i U T R X Xr Xd hoU hcU hUS hoT hcT hMap hRef'
    hEdgeA hEdgeB hEdgeII hUiji hUO hUii hOldL.2.2 (Or.inr (Or.inr rfl))
  have hRefBack : f1IsLocalOpMap U T (r j i) (fun f v => f (R' v)) := by
    have he := hClass j i hTS hUS hBack
    have hl := (hRef.2.1 j i U T hoU hoT hcU hcT hUS
      (fun v hv => by rw [he hv]; exact hBack hv)
      (fun v hv h => ((hGood.2.2 j i v (hTS hv) (hUS (hBack hv))).1.1 h))).1
    exact selectedTriple_local_restrict Subset.rfl Subset.rfl hoT hcT hoU hcU
      (fun f v hv => congrArg f (he hv)) hl
  have hRefRound' (m : ℤ) (P₀ : F1ZSym) (hP₀ : f1ZIsAnalytic m T P₀) :
      f1ZEqOn T (r j i (r i j P₀)) P₀ := by
    intro d v hv
    have hFormal : f1ZIsFormalAnalytic m T P₀ := ⟨hP₀.2.1,hP₀.2.2.1,hP₀.1,hP₀.2.2.2.1⟩
    have hn := (hGood.2.2 j i v (hTS hv) (hUS (hBack hv))).1.1
    exact (hRef.2.2 j i j T m P₀ hFormal d v
      ⟨by simpa [h5TrialRefPhase] using hv,fun h => hn (h.elim id Ne.symm)⟩).trans
      (congrArg (fun P : F1ZSym => P d v.1 v.2) (congrFun (hRef.1 j) P₀))
  let Xrr := f1JetNeg N (f1JetExtend N (r i j) Xr)
  let Yrr := f1JetExtend N (r i j) (f1JetExtend N (r j i) X)
  have hLiftR := hBCH.2.2.2.1 N T U (r i j) (fun f v => f (R v)) hRef'
  have hLiftS := hBCH.2.2.2.1 N U T (r j i) (fun f v => f (R' v)) hRefBack
  have hYrr : f1JetEqOn N U Yrr X := by
    refine (s7JetEqOn_iff_coeff N U Yrr X).2 fun n hn => ?_
    unfold Yrr f1JetExtend
    rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn]
    exact hRefRound 1 _ (hXU n hn)
  have hXrr : f1JetEqOn N U Xrr X := by
    intro d v hv
    have he := hLiftR.2.2.2.2.1 (f1JetExtend N (r j i) X) d v hv
    have hNeg := congrArg Neg.neg he
    change Xrr d v.1 v.2 = -(-Yrr d v.1 v.2) at hNeg
    rw [neg_neg] at hNeg
    exact hNeg.trans (hYrr d v hv)
  obtain ⟨hNXR,hINXR⟩ := negative_order hF1 hXT hXIT
  have hExpTo : f1JetEqOn N U (f1JetExp N Xrr) (f1JetExtend N (r i j) (f1JetExp N (f1JetNeg N Xr))) := by
    have he := vertexExp_congr hBCH hoU (fun d v hv => (hLiftR.2.2.2.2.1 Xr d v hv).symm)
    exact fun d v hv => (he d v hv).trans ((hLiftR.2.2.2.2.2.2.2.1 _ hNXR hINXR d v hv).symm)
  have hOldR := hOldRep N T U (r j i) (r i j) (fun f v => f (R' v)) Xr hoT hcT hoU hcU hRefBack
    hRefRound' hXT hXIT (fun d v hv => hXrS d v (hTT hv)) hExpTo
  have hOldJJ : f1JetEqOn N T (f1FiniteTripleUnit N (r j j) Xd Xr Xr) (f1JetOne N) := by
    change f1JetEqOn N T (f1FiniteTripleUnit N (h5K5RefOp j j) Xd Xr Xr) _
    rw [hRef.1 j]
    exact hOldR.1
  have hOldJIJ : f1JetEqOn N T (f1FiniteTripleUnit N (r j i) Xr X Xd) (f1JetOne N) := by
    have hE := hLiftS.1 _ _ (vertexExp_congr hBCH hoU (fun d v hv => (hXrr d v hv).symm))
    have hR (P : F1JetSym N) : f1JetEqOn N T P P := fun _ _ _ => rfl
    have hprod := hBCH.1.1 N T hoT N N _ _ _ _ (hR (f1JetExp N Xr)) hE
    intro d v hv
    exact (hBCH.1.1 N T hoT (2 * N) N _ _ _ _ hprod (hR (f1JetExp N (f1JetNeg N Xd))) d v hv).trans
      (hOldR.2.2 d v hv)
  have hRefDiagJ : f1IsLocalOpMap T T (r j j) (fun f v => f v) := by
    have hM : MapsTo (h5TrialRefPhase j j) T T := fun v hv => by simpa [h5TrialRefPhase] using hv
    have h := (hRef.2.1 j j T T hoT hoT hcT hcT hTS hM (fun _ _ hn => (hn rfl).elim)).1
    exact selectedTriple_local_restrict Subset.rfl Subset.rfl hoT hcT hoT hcT
      (fun f v hv => by simp [h5TrialRefPhase]) h
  have hJji : T ⊆ O3 j j i := fun _ hv => (hMold (hTT hv)).2.1
  have hJii : T ⊆ O3 j i i := fun _ hv => (hMold (hTT hv)).2.2.1
  have hJij : T ⊆ O3 j i j := fun _ hv => (hMold (hTT hv)).2.2.2
  have hTjj := hJji.trans (hAtlas.2.2.1 j j i).2.2.1
  have hCase4 := singleTriple j j i T T id Xd Xr Xr hoT hcT hTS hoT hcT (fun _ h => h) hRefDiagJ
    hEdgeJJ hEdgeB hEdgeB hJji hTjj hTO hOldJJ (Or.inl rfl)
  have hCase5 := singleTriple j i i T U R' Xr Xd Xr hoT hcT hTS hoU hcU hBack hRefBack
    hEdgeB hEdgeII hEdgeB hJii hTO hTO hOldR.2.1 (Or.inr (Or.inl rfl))
  have hCase6 := singleTriple j i j T U R' Xr X Xd hoT hcT hTS hoU hcU hBack hRefBack
    hEdgeB hEdgeA hEdgeJJ hJij hTO hTjj hOldJIJ (Or.inr (Or.inr rfl))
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
      hInvAffine P a Wmetric Bn ℓ ℓMax K Cc hBn p (hΩB hpΩ) s hsTc i j (f1PhaseToContact q) (hAt q hq)
    have hAn (q : F1PhasePt) (hq : q ∈ D) : AnalyticAt ℂ (fun z : P9Pt => b z) (f1PhaseToContact q) := by
      have hIns : AnalyticAt ℂ (fun w : P9Pt => (p,s,w)) (f1PhaseToContact q) :=
        analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
      exact (hRead q hq).1.comp_of_eq hIns rfl
    obtain ⟨hA,hClass,hLog⟩ := hRepAffine D b ho hc hS hAn
    exact ⟨hA,hClass,hLog,fun q hq => ⟨fun t ht => ((hRead q hq).2.2.1 t ht).2,(hRead q hq).2.2.2⟩⟩
  have hUpar := hUO.trans (hDom i j).2.2.2.2.2
  have hTpar := hTO.trans (hDom j i).2.2.2.2.2
  have hUJ := (hJE.2.1 N U W hoU hcU hEdge.2.1 hEdge.2.2.1 hEdge.2.2.2.1).2
  have hVJ := (hJE.2.1 N T Wr hoT hcT hEdgeR.2.1 hEdgeR.2.2.1 hEdgeR.2.2.2.1).2
  have hAdmitI : Admits i z Oi ti :=
    ⟨hWi.1,hWi.2.1,hWi.2.2.1,hWi.2.2.2.1,hWi.2.2.2.2.1,hWi.2.2.2.2.2.1,hWi.2.2.2.2.2.2.1⟩
  have hAdmitJ : Admits j zj Oj tj :=
    ⟨hWj.1,hWj.2.1,hWj.2.2.1,hWj.2.2.2.1,hWj.2.2.2.2.1,hWj.2.2.2.2.2.1,hWj.2.2.2.2.2.2.1⟩
  refine ⟨U,T,O_par i j,O_par j i,X,hoU,hcU,hqU,hoT,hcT,hqT,
    (hDom i j).1,(hDom i j).2.1,hUpar,(hDom j i).1,(hDom j i).2.1,hTpar,hMap,hBack,
    fun d v hv => hExp d v (hUU hv),hXU,hXIU,
    ⟨Oi,Oj,ti,tj,hUU.trans hUi,hTT.trans hMj,hAdmitI,hAdmitJ⟩,
    fun d v hv => hExpRev d v (hTT hv),hWiOne,hWjOne,
    hEdge.2.2.1,hEdge.2.2.2.1,hEdgeR.2.2.1,hEdgeR.2.2.2.1,hEdge.2.1,hEdgeR.2.1,
    ⟨hAff i j U hoU hcU hUS hUpar,hAff j i T hoT hcT hTS hTpar⟩,⟨hUJ,hVJ⟩,
    hEdge.2.2.2.2.2.2,hEdgeR.2.2.2.2.2.2,hCase1,hCase2,hCase3,hCase4,hCase5,hCase6,?_⟩
  let C_old := f1FiniteTripleUnit N (r i j) X Xr Xd
  let D := f1FiniteOverlapMap N (r i j) X 0 Wr
  let Vᵣ := f1JetExtend N (r i j) Wr
  have hVᵣ : Ana 0 U Vᵣ := by
    intro n hn
    have he : f1JetCoeff N n Vᵣ = r i j (f1JetCoeff N n Wr) := by
      unfold Vᵣ f1JetExtend
      exact clockCoeffOfCoeffs hBasic N n hn _
    rw [he]
    exact (hRef'.2.2.2.2.1 0 _ (hEdgeR.2.1 n hn)).1
  have hDA : Ana 0 U D := by
    let ad := fun X' => f1JetSub N (f1JetProd N 1 0 X X') (f1JetProd N 0 1 X' X)
    let P := fun d y p => ∑ t ∈ Finset.range (N+1), ((t.factorial : ℂ))⁻¹ • (ad^[t] Vᵣ) d y p
    have hAd := hBCH.2.2.1.1 N 0 U hoU hcU X Vᵣ hXU hXIU hVᵣ
    have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
    have hSum : Ana 0 U P := by
      apply hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N+1)) N 0 U hoU hcU
        (fun t d y p => ((t.factorial : ℂ))⁻¹ • (ad^[t] Vᵣ) d y p)
      intro t ht n hn
      have he : f1JetCoeff N n (fun d y p => ((t.factorial : ℂ))⁻¹ • (ad^[t] Vᵣ) d y p) =
          f1ZSmul ((t.factorial : ℂ))⁻¹ (f1JetCoeff N n (ad^[t] Vᵣ)) := by
        ext d y p
        unfold f1JetCoeff f1ZSmul
        rw [map_smul,Polynomial.coeff_smul,smul_eq_mul]
      rw [he]
      exact hZA.2.2.2.2.1 U 0 _ _ ((hAd.1 t).1 n hn)
    exact analytic_of_eq hSum (fun d v hv => (hAd.2 d v hv).symm)
  obtain ⟨hOne,hProd,hAdj,G,hInst,cls,star,hClsOne,hClsMul,hClsEq,hClsAdj,hStarMul,hStarStar⟩ :=
    hMon N U hoU hcU
  let _ : Monoid G := hInst
  have hStarOne : star 1 = 1 := by
    have h := hStarMul 1 (star 1)
    rw [one_mul,hStarStar,one_mul] at h
    exact h.symm
  have hW := hEdge.2.1
  have hWiA := hEdgeII.2.2.2.1
  have hC : Ana 0 U C_old := analytic_of_eq hOne (fun d v hv => (hCase3.1 d v hv).symm)
  let P₀ := f1JetProd N 0 0 W D
  let Q₀ := f1JetProd N 0 0 P₀ C_old
  let S₀ := f1JetAdjoint N 0 Wi
  let J₀ := f1JetProd N 0 0 Q₀ S₀
  have hP : Ana 0 U P₀ := hProd 0 0 W D hW hDA
  have hQ : Ana 0 U Q₀ := hProd 0 0 P₀ C_old hP hC
  have hS : Ana 0 U S₀ := hAdj 0 Wi hWiA
  have hJ : Ana 0 U J₀ := hProd 0 0 Q₀ S₀ hQ hS
  have hWiClass : cls 0 Wi hWiA = 1 :=
    ((hClsEq 0 0 _ _ hWiA hOne).mpr hWiOne).trans hClsOne
  have hSClass : cls 0 S₀ hS = 1 := by
    change cls 0 (f1JetAdjoint N 0 Wi) (hAdj 0 Wi hWiA) = 1
    rw [(hClsAdj 0 Wi hWiA).symm,hWiClass,hStarOne]
  have hCClass : cls 0 C_old hC = 1 :=
    ((hClsEq 0 0 _ _ hC hOne).mpr hCase3.1).trans hClsOne
  have hEq : f1JetEqOn N U J₀ (f1JetOne N) :=
    fun d v hv => (hCase3.2.2 d v hv).symm.trans (hCase3.2.1 d v hv)
  have hchange : cls 0 P₀ hP = 1 := by
    calc
      cls 0 P₀ hP = cls 0 P₀ hP * cls 0 C_old hC := by rw [hCClass,mul_one]
      _ = cls 0 Q₀ hQ := (hClsMul 0 0 P₀ C_old hP hC).symm
      _ = cls 0 Q₀ hQ * cls 0 S₀ hS := by rw [hSClass,mul_one]
      _ = cls 0 J₀ hJ := (hClsMul 0 0 Q₀ S₀ hQ hS).symm
      _ = cls 0 (f1JetOne N) hOne := (hClsEq 0 0 _ _ hJ hOne).mpr hEq
      _ = 1 := hClsOne
  refine ⟨(hClsEq 0 0 _ _ hP hOne).mp (hchange.trans hClsOne.symm),?_⟩
  let Wstar := f1JetAdjoint N 0 W
  have hWstar := hAdj 0 W hW
  have hLeft : cls 0 Wstar hWstar * cls 0 W hW = 1 :=
    (hClsMul 0 0 Wstar W hWstar hW).symm.trans
      (((hClsEq 0 0 _ _ (hProd 0 0 _ _ hWstar hW) hOne).mpr hEdge.2.2.2.1.1).trans hClsOne)
  have hRight : cls 0 W hW * cls 0 D hDA = 1 := (hClsMul 0 0 W D hW hDA).symm.trans hchange
  apply (hClsEq 0 0 _ _ hDA hWstar).mp
  calc
    cls 0 D hDA = (cls 0 Wstar hWstar * cls 0 W hW) * cls 0 D hDA := by rw [hLeft,one_mul]
    _ = cls 0 Wstar hWstar := by rw [mul_assoc,hRight,mul_one]

end ProjectiveTwistorEinsteinGerms.Cards

end
