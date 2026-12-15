module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_ratio_triple_v5
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

-- Local cone, tube and order-zero calculations as in the H.1 germ model.

private def ratio_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem ratio_h3ToOpPt_apply (qt : H3ModPt) :
    ratio_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem ratio_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = ratio_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, ratio_h3ToOpPt_apply]


private theorem ratio_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [ratio_opModToH3Set_eq]; exact hWo.preimage ratio_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity


private theorem chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  constructor
  · intro hp
    exact ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, ((hStd.1 i).2 p hp).1⟩

private theorem ratio_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem ratio_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) : opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [ratio_opModToH3Set_eq]; exact h1o.preimage ratio_h3ToOpPt.continuous,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private theorem ratio_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem chosen_small_tube {D : Set F1PhasePt} {V : Set H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) {q : H3ModQ}
    (hVq : q ∈ V) (hq : h1ChosenStraighteningAxisV1 q 1 ∈ D) :
    ∃ r > 0, Metric.ball q r ⊆ V ∧ h3Tube (Metric.ball q r) r r ⊆ D := by
  obtain ⟨rD, hrD, hD⟩ := Metric.isOpen_iff.mp hDo _ hq
  obtain ⟨rV, hrV, hV⟩ := Metric.isOpen_iff.mp hVo _ hVq
  let r := min rD rV
  have hr : 0 < r := lt_min hrD hrV
  refine ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hV, ?_⟩
  intro p hp
  have hdist : dist (p.1, (p.2 0)⁻¹ • p.2) (h1ChosenStraighteningAxisV1 q 1) < rD := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simpa [h1ChosenStraighteningAxisV1] using hp.2.2.1.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 0).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 1).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simp [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.1, hrD]
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.1.trans_le (min_le_left _ _)
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.2.trans_le (min_le_left _ _)
  have hnorm := hD hdist
  have hscaled := hDc _ hnorm (p.2 0) hp.1
  change (p.1, p.2 0 • ((p.2 0)⁻¹ • p.2)) ∈ D at hscaled
  rwa [smul_smul, mul_inv_cancel₀ hp.1, one_smul] at hscaled

private theorem std_drop (P : F1ZSym) (v : OpModSec)
    (q : ℂ × ℂ) (t : ℂ) :
    opModPrincipal 0 (opStdModAct 0 0 P v) q t =
      f1Principal 0 P (h1SymbolAxis ![q.1, q.2]) * opModPrincipal 0 v q t := by
  simp only [opModPrincipal, opStdModAct, opModOfH3Form, add_zero, le_refl, ↓reduceIte,
    sub_self, Int.toNat_zero, h3Act, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, zpow_zero, h3ModIterQ, h3ModPiece, opModToH3Form,
    f1Principal, h1SymbolAxis]

/-- At a point of the actual triple, shrink the straightening tube into the
original phase triple. The normalized associator acts with symbol one in
the chosen standardization on this smaller tube. -/
private theorem ratio_unit_at
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j k : ι}
    {p₀ : ℂ × ℂ} {B V : Set H3ModQ} {z t : ℝ} {φ : F1PhasePt → F1PhasePt}
    {L : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (hQ : f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
      (opClassicalSymbolMap O.phiY O.cY))
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i p₀ B z t φ L F G)
    (hV : IsOpen V) (hVB : V ⊆ B)
    (h3 : h1SymbolCone V ⊆ opModDom3 O x i j k)
    {q : H3ModQ} (hq : q ∈ V)
    {v : OpModSec} (hv : opModIsAnalytic 0 (h1SymbolCone V) v) :
    opModPrincipal 0 (F (O.modAct x i (O.COp i j k) v)) (q 0,q 1) 1 =
      opModPrincipal 0 (F v) (q 0,q 1) 1 := by
  obtain ⟨hB,_,_,hz,ht,hDom,hAnal,_,hHom,_,hAxis,hOp,hLoc⟩ := hChosen
  let U := O.O3Op i j k
  let a := h1ChosenStraighteningAxisV1 q 1
  let D := h3Tube B z t ∩ φ ⁻¹' U
  have hU := hQ.2.2.1 i j k
  have hUSub : U ⊆ O.UOp i := hU.2.2.1.trans (hQ.2.1 i j).2.2
  have hDo : IsOpen D :=
    hAnal.continuousOn.isOpen_inter_preimage (chosen_isOpen_h3Tube hB z t) hU.1
  have hDc : f1IsConic D := by
    intro y hy c hc
    refine ⟨chosen_isConic_h3Tube B z t _ hy.1 c hc, ?_⟩
    change φ (y.1, c • y.2) ∈ U
    rw [hHom y hy.1 c hc]
    exact hU.2.1 _ hy.2 c hc
  have hη : (![q 0,q 1] : H3ModQ) = q := funext fun b => by fin_cases b <;> rfl
  have ha := chosen_axis_mem (hVB hq) hz ht (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨u, hu, heq⟩ := hAxis a ha
  have haD : a ∈ D := by
    refine ⟨ha.1, ?_⟩
    change φ a ∈ U
    rw [heq]
    have hp : ((q 0,q 1),u) ∈ h1SymbolCone V := ⟨by change (![q 0,q 1] : H3ModQ) ∈ V; rw [hη]; exact hq, hu⟩
    exact (h3 hp).2.2.2.2.2.2.1
  obtain ⟨r₀, hr₀, hB₀, hD₀⟩ := chosen_small_tube hDo hDc hV hq haD
  let r := min r₀ (min z t)
  have hr : 0 < r := lt_min hr₀ (lt_min hz ht)
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hrz : r ≤ z := (min_le_right _ _).trans (min_le_left _ _)
  have hrt : r ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  let A := Metric.ball q r
  have hAV : A ⊆ V := (Metric.ball_subset_ball hr₀').trans hB₀
  have hAB := hAV.trans hVB
  have hA : IsOpen A := Metric.isOpen_ball
  have hT : h3Tube A r r ⊆ D := fun _ hy => hD₀
    ⟨hy.1, Metric.ball_subset_ball hr₀' hy.2.1, hy.2.2.1.trans_le hr₀',
      hy.2.2.2.1.trans_le hr₀', hy.2.2.2.2.trans_le hr₀'⟩
  have hMap : MapsTo φ (h3Tube A r r) U := fun _ hy => (hT hy).2
  have hLocal := hOp U (h3Tube A r r) hU.1 hU.2.1 hUSub
    (chosen_isOpen_h3Tube hA r r) (chosen_isConic_h3Tube A r r)
    (hT.trans inter_subset_left) hMap
  have hNorm := hQ.2.2.2.2.2.2.2.1 i j k
  have hqa : q ∈ A := Metric.mem_ball_self hr
  have haT := (chosen_axis_mem hqa hr hr (one_ne_zero : (1 : ℂ) ≠ 0)).1
  have hPull := (hLocal.2.2.2.2.1 0 _ hNorm.1).2 _ haT
  have hOne : f1Principal 0 (L (O.COp i j k)) (h1SymbolAxis q) = 1 :=
    hPull.trans (hNorm.2.1.2 _ (hMap haT))
  have hSmall := hLoc A hA hAB
  rw [← chosen_cone_module_eq hStd (fun y hy => hDom y (hAB hy))] at hSmall
  have hv' : opModIsAnalytic 0 (h1SymbolCone A) v :=
    ratio_opModIsAnalytic_mono (W2 := h1SymbolCone V) (ratio_isOpen_opCone hA)
      (fun _ hy => ⟨hy.2, fun c hc => ⟨hy.1, mul_ne_zero hc hy.2⟩⟩)
      (fun _ hy => ⟨hAV hy.1, hy.2⟩) hv
  have hp : ((q 0,q 1), (1 : ℂ)) ∈ h1SymbolCone A := ⟨by change (![q 0,q 1] : H3ModQ) ∈ A; rw [hη]; exact hqa, one_ne_zero⟩
  have he := hSmall.2.2.2.2.2 U r r hr hrz hr hrt hU.1 hU.2.1 hUSub hMap
    0 0 _ v hNorm.1 hv' 0 _ hp
  exact he.trans ((std_drop _ _ (q 0,q 1) 1).trans (by rw [hη, hOne, one_mul]))

/-- Insert the inverse at the middle vertex, commute the middle scalar
through the original maps, and evaluate the actual triple law on the
generator. Only the common nonzero symbol is cancelled. -/
theorem S_h_3_ratio_triple_v5_v1 : T_h_3_ratio_triple_v5 := by
  intro ι O x i j k pi pj pk Bi Bj Bk zi ti zj tj zk tk φi φj φk Li Lj Lk Fi Gi Fj Gj Fk Gk
    Vi Vj Vk τij τjk τik cij cjk cik q hQ hStd hi hj hk hVi hBi hVj hBj hVk hBk Wi Wj Wk
    hij hjk hik h3 rij rjk rik hτjk hq hSame hNe
  have hη : (![q 0,q 1] : H3ModQ) = q := funext fun b => by fin_cases b <;> rfl
  let p : (ℂ × ℂ) × ℂ := ((q 0,q 1),1)
  have hp : p ∈ Wi := ⟨by change (![q 0,q 1] : H3ModQ) ∈ Vi; rw [hη]; exact hq, one_ne_zero⟩
  have hi₀ := hi
  obtain ⟨_,_,_,_,_,hDi,_,_,_,_,_,_,hIi⟩ := hi
  obtain ⟨_,_,_,_,_,hDj,_,_,_,_,_,_,hIj⟩ := hj
  obtain ⟨_,_,_,_,_,hDk,_,_,_,_,_,_,hIk⟩ := hk
  have hFi := hIi Vi hVi hBi
  have hFj := hIj Vj hVj hBj
  have hFk := hIk Vk hVk hBk
  rw [← chosen_cone_module_eq hStd (fun y hy => hDi y (hBi hy))] at hFi
  rw [← chosen_cone_module_eq hStd (fun y hy => hDj y (hBj hy))] at hFj
  rw [← chosen_cone_module_eq hStd (fun y hy => hDk y (hBk hy))] at hFk
  have hStd₀ := hStd
  obtain ⟨_,_,_,_,_,hAct,_,_,_,_,_,_,_,_,hTau,_,_,_,hTrip,_,_,_⟩ := hStd
  have tij := hTau i j Wj Wi hij
  have tjk := hTau j k Wk Wj hjk
  have tik := hTau i k Wk Wi hik
  have he := ratio_opModGen0_analytic hjk.1 hjk.2.1
  let e := Gk opModGen0
  have he' : opModIsAnalytic 0 Wk e := (hFk.2.2.2.1 0 _ he).2
  let u := O.tauMod x j k e
  let w := Gj (τjk opModGen0)
  have hu : opModIsAnalytic 0 Wj u := tjk.2.2.2 0 _ he'
  have hw : opModIsAnalytic 0 Wj w := (hFj.2.2.2.1 0 _ hτjk).2
  -- Recover the actual middle section from its standardized ratio.
  have hmid : opModEqOn Wj u (opModSmul cjk w) := by
    have hBack := (hFj.2.2.2.2.1 0 u hu).1
    have hApply := (hFj.1 0 _ _ (hFj.2.2.2.1 0 _ hu).1
      (ratio_opModIsAnalytic_smul cjk hτjk) (rjk 0 _ he)).2
    have hScale := (hFj.2.2.1 0 cjk _ hτjk).2
    exact fun d y hy => (hBack d y hy).symm.trans ((hApply d y hy).trans (hScale d y hy))
  have hcomp : opModEqOn Wi (O.tauMod x i j u) (opModSmul cjk (O.tauMod x i j w)) := by
    have h := tij.1 0 _ _ hu (ratio_opModIsAnalytic_smul cjk hw) hmid
    exact fun d y hy => (h d y hy).trans (tij.2.2.1 0 cjk _ hw d y hy)
  have hLeft := tij.2.2.2 0 _ hu
  have hRight := tij.2.2.2 0 _ hw
  have hEq := (hFi.1 0 _ _ hLeft (ratio_opModIsAnalytic_smul cjk hRight) hcomp).1
  have hMul := (hFi.2.2.1 0 cjk _ hRight).1
  have hL : opModPrincipal 0 (Fi (O.tauMod x i j u)) (q 0,q 1) 1 =
      cjk * (cij * opModPrincipal 0 (τij (τjk opModGen0)) (q 0,q 1) 1) :=
    (hEq 0 p hp).trans ((hMul 0 p hp).trans (congrArg (cjk * ·) (rij 0 _ hτjk 0 p hp)))
  -- The old triple is an equality on Wi with its actual associator.
  have hOld := hTrip i j k Wk Wi ⟨hjk.1,hjk.2.1⟩
    (fun _ hy => ⟨hjk.2.2.1 hy,hik.2.2.1 hy⟩)
    ⟨hik.2.2.2.1,hik.2.2.2.2.1⟩ h3 hik.2.2.2.2.2.2 0 e he'
  have hU := hQ.2.2.1 i j k
  have hLift : OpModDomLiftsInto O x i (O.O3Op i j k) Wi :=
    ⟨hU.1, hU.2.1, hU.2.2.1.trans (hQ.2.1 i j).2.2, hik.2.2.2.1, hik.2.2.2.2.1,
      fun _ hy => (h3 hy).1.1.1,
      fun _ hy => ⟨(h3 hy).1.1.2.2.2.1, (h3 hy).2.2.2.2.2.2.1⟩⟩
  have hv := tik.2.2.2 0 _ he'
  have hCv : opModIsAnalytic 0 Wi (O.modAct x i (O.COp i j k) (O.tauMod x i k e)) :=
    hAct i _ _ 0 0 _ _ hLift (hQ.2.2.2.2.2.2.2.1 i j k).1 hv
  have hOldF := (hFi.1 0 _ _ hLeft hCv hOld).1
  have hUnit := ratio_unit_at hQ hStd₀ hi₀ hVi hBi h3 hq hv
  have hR : opModPrincipal 0 (Fi (O.tauMod x i j u)) (q 0,q 1) 1 =
      cik * opModPrincipal 0 (τik opModGen0) (q 0,q 1) 1 :=
    (hOldF 0 p hp).trans (hUnit.trans (rik 0 _ he 0 p hp))
  apply mul_right_cancel₀ hNe
  rw [hSame] at hL
  rw [mul_comm cij cjk, mul_assoc]
  exact hL.symm.trans hR

end ProjectiveTwistorEinsteinGerms.Cards
end
