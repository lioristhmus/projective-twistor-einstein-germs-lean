module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_charts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_projective_chosen_standard_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

private def gmJ (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
private def gmL (y : P9Pt) : P9Pt := ![y 0 + y 1 * y 2, y 2, -y 1, y 3, y 4]
private def gmY (w : ℂ × ℂ) : P9Pt := ![0, 0, w.1, 0, w.2]

private abbrev gmProj (i : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i

private theorem gmJA (z : P9Pt) : AnalyticAt ℂ gmJ z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gmProj 0).analyticAt z).fun_add
      (((gmProj 1).analyticAt z).fun_mul ((gmProj 2).analyticAt z))
  · exact ((gmProj 2).analyticAt z).neg
  · exact (gmProj 1).analyticAt z
  · exact (gmProj 3).analyticAt z
  · exact (gmProj 4).analyticAt z

private theorem gmLA (z : P9Pt) : AnalyticAt ℂ gmL z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gmProj 0).analyticAt z).fun_add
      (((gmProj 1).analyticAt z).fun_mul ((gmProj 2).analyticAt z))
  · exact (gmProj 2).analyticAt z
  · exact ((gmProj 1).analyticAt z).neg
  · exact (gmProj 3).analyticAt z
  · exact (gmProj 4).analyticAt z

private theorem gmLJ (z : P9Pt) : gmL (gmJ z) = z := by
  funext i
  fin_cases i <;> simp [gmL,gmJ]
  ring

private theorem gmJL (z : P9Pt) : gmJ (gmL z) = z := by
  funext i
  fin_cases i <;> simp [gmL,gmJ]
  ring

private theorem gmStrict (z w : P9Pt) :
    p81ContactForm (gmJ z) (fderiv ℂ gmJ z w) = p81ContactForm z w ∧
    p81ContactForm (gmL z) (fderiv ℂ gmL z w) = p81ContactForm z w := by
  have d (f : P9Pt → P9Pt) (hf : AnalyticAt ℂ f z) (j : Fin 5)
      {g : P9Pt → ℂ} (e : gmProj j ∘ f = g) {g' : P9Pt →L[ℂ] ℂ}
      (hg : HasFDerivAt g g' z) : fderiv ℂ f z w j = g' w := by
    have df := (gmProj j).hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
    rw [e] at df
    exact congrArg (fun l : P9Pt →L[ℂ] ℂ => l w) (df.unique hg)
  have p (i : Fin 5) : HasFDerivAt (fun z : P9Pt => z i) (gmProj i) z := (gmProj i).hasFDerivAt
  have dz := (p 0).add ((p 1).mul (p 2))
  constructor
  · change fderiv ℂ gmJ z w 0 + z 1 * fderiv ℂ gmJ z w 1 +
      z 3 * fderiv ℂ gmJ z w 4 = _
    rw [d gmJ (gmJA z) 0 rfl dz, d gmJ (gmJA z) 1 rfl (p 2).neg,
      d gmJ (gmJA z) 4 rfl (p 4)]
    simp [p81ContactForm, gmProj]
    ring
  · change fderiv ℂ gmL z w 0 + -z 1 * fderiv ℂ gmL z w 1 +
      z 3 * fderiv ℂ gmL z w 4 = _
    rw [d gmL (gmLA z) 0 rfl dz, d gmL (gmLA z) 1 rfl (p 2),
      d gmL (gmLA z) 4 rfl (p 4)]
    simp [p81ContactForm, gmProj]
    ring

-- Quantize once at a constant parameter. Reparameterizing the operator
-- pair still allows symbols depending on all the new variables.
private theorem gmQuant
    (hD : T_9_12_darboux_inverse_edge_v1) (hP : T_9_12_reparameterized_edges_v1)
    {k : ℕ} (M : Set (ℂ × GenerationParam k)) (hM : IsOpen M)
    (w : ℂ × ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (U T V W : Set F1PhasePt) (A R : F1ZSym → F1ZSym),
      U ⊆ h2ConicTube (p9ToH2Pt (gmY w)) ρ ∧
      T ⊆ h2ConicTube (p9ToH2Pt (gmL (gmY w))) ρ ∧
      h912InverseEdgeV1 M U T V W (fun _ => f1ContactSymplect gmJ (fun _ => 1))
        (fun _ => f1ContactSymplect gmL (fun _ => 1)) (fun _ => A) (fun _ => R) ∧
      ∀ t : ℂ, t ≠ 0 →
        let x := h1ChosenStraighteningAxisV1 ![w.1,w.2] t
        let y := f1ContactToPhase (gmY w) t
        x ∈ W ∧ y ∈ V ∧ f1ContactSymplect gmJ (fun _ => 1) x = y ∧
          f1ContactSymplect gmL (fun _ => 1) y = x := by
  let B := H1PassiveParameterV1 k
  let z := gmL (gmY w)
  have hJ (p : B × P9Pt) : AnalyticAt ℂ (fun x : B × P9Pt => gmJ x.2) p :=
    (gmJA p.2).comp_of_eq analyticAt_snd rfl
  have hL (p : B × P9Pt) : AnalyticAt ℂ (fun x : B × P9Pt => gmL x.2) p :=
    (gmLA p.2).comp_of_eq analyticAt_snd rfl
  obtain ⟨Ω,h₁,h₂,U,T,V,W,A,R,hΩ,hμ,_,_,_,_,_,hU,hT,_,_,edge,_,_,_,_,hAt⟩ :=
    hD (Set.univ : Set (H1PassiveParameterV1 k)) 0 z ρ (fun _ => gmJ) (fun _ => gmL)
      (fun _ _ => 1) isOpen_univ (mem_univ _) hρ (fun p _ => hJ p) (fun p _ => hL p)
      (fun _ _ => analyticAt_const) one_ne_zero (fun _ _ y _ v => by
        rw [one_mul]; exact (gmStrict y v).1)
      (Eventually.of_forall fun p => gmLJ p.2) (Eventually.of_forall fun p => gmJL p.2)
  have he : gmJ z = gmY w := gmJL _
  have hU' : U ⊆ h2ConicTube (p9ToH2Pt (gmY w)) ρ := by rw [← he]; exact hU
  have hEdge : h912InverseEdgeV1 Ω U T V W
      (fun _ => f1ContactSymplect gmJ (fun _ => 1)) (fun _ => f1ContactSymplect gmL (fun _ => 1)) A R :=
    by simpa only [inv_one] using edge
  have hConst := hP.2.2 (fun _ : H1PassiveParameterV1 k => (0 : H1PassiveParameterV1 k))
    univ Ω U T V W (fun _ => gmJ) (fun _ => gmL) (fun _ => gmL) (fun _ => gmJ)
    (fun _ _ => 1) (fun _ _ => 1) A R isOpen_univ (fun _ _ => analyticAt_const)
    (fun _ _ => hμ) (fun _ h => (hU h).1) (fun _ h => (hT h).1)
    (fun μ h q _ => ⟨Ω,1,hΩ,h,Subset.rfl,one_pos,fun p _ => hJ p,fun p _ => hL p,
      fun _ _ => analyticAt_const,one_ne_zero,fun _ _ y _ v => by rw [one_mul]; exact (gmStrict y v).1,
      Eventually.of_forall fun p => gmLJ p.2,Eventually.of_forall fun p => gmJL p.2⟩)
    (fun μ h q _ => ⟨Ω,1,hΩ,h,Subset.rfl,one_pos,fun p _ => hL p,fun p _ => hJ p,
      fun _ _ => analyticAt_const,one_ne_zero,fun _ _ y _ v => by rw [one_mul]; exact (gmStrict y v).2,
      Eventually.of_forall fun p => gmJL p.2,Eventually.of_forall fun p => gmLJ p.2⟩) hEdge
  let e := ContinuousLinearEquiv.prodComm ℂ ℂ (GenerationParam k)
  refine ⟨U,T,V,W,A 0,R 0,hU',hT,hP.2.1 e M univ U T V W _ _ _ _
    hM (fun _ _ => mem_univ _) hConst,?_⟩
  intro t ht x y
  have hx : f1ContactToPhase z t = x := by
    ext i <;> fin_cases i <;> simp [x,z,gmL,gmY,f1ContactToPhase,h1ChosenStraighteningAxisV1]
  obtain ⟨h₁',h₂',het⟩ := hAt t ht
  obtain ⟨hf,_,hg⟩ := het 0 hμ
  change f1ContactToPhase (gmJ z) t ∈ V at h₂'
  rw [he] at h₂'
  refine ⟨hx ▸ h₁',h₂',?_,?_⟩
  · simpa only [hx,he,inv_one,one_mul] using hf
  · simpa only [hx,he,inv_one,one_mul] using hg

-- Adapt the angular derivative argument of S_9_12_old_module_angles.
-- Keep the prescribed half-form phase also on the reverse chart.
private def gmFactor (a b : Bool) (z : ℂ) :=
  if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹

private theorem gmFactorSpec (a b : Bool) (i : Fin 2) (q : H3ModQ) (h : a ≠ b → q i ≠ 0) :
    AnalyticAt ℂ (fun w : H3ModQ => gmFactor a b (w i)) q ∧
    gmFactor a b (q i) ≠ 0 ∧
    ∀ v : H3ModQ, fderiv ℂ (fun w : H3ModQ => p1FactorCoord a b (w i)) q v =
      (gmFactor a b (q i)) ^ 2 * v i := by
  let L : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have ha : AnalyticAt ℂ (fun w : H3ModQ => w i) q := L.analyticAt q
  have hp : HasFDerivAt (fun w : H3ModQ => w i) L q := L.hasFDerivAt
  by_cases he : a = b
  · simp only [p1FactorCoord,gmFactor,ite_eq_left he,one_pow,one_mul]
    exact ⟨analyticAt_const,one_ne_zero,fun v => by rw [hp.fderiv]; rfl⟩
  · have hn := h he
    have ne (a : Bool) : h4P1Phase a ≠ 0 := by cases a <;> simp [h4P1Phase, Complex.I_ne_zero]
    have sq : (h4P1Phase a / h4P1Phase b)^2 = -1 := by
      rw [div_pow]
      cases a <;> cases b <;> simp [h4P1Phase,Complex.I_sq] at he ⊢
    simp only [p1FactorCoord,gmFactor,ite_eq_right he]
    refine ⟨analyticAt_const.mul (ha.inv hn),mul_ne_zero (div_ne_zero (ne a) (ne b)) (inv_ne_zero hn),?_⟩
    intro v
    have hd : HasFDerivAt (fun w : H3ModQ => (w i)⁻¹) ((-(q i ^ 2)⁻¹) • L) q :=
      (hasDerivAt_inv hn).comp_hasFDerivAt q hp
    rw [hd.fderiv]
    change (-(q i ^ 2)⁻¹) * v i = _
    rw [mul_pow,sq,inv_pow,neg_one_mul]

-- Cone calculus reused from the selected straightening, local intertwiner
-- and moving module chart solutions.
private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private lemma h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]


private lemma h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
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


private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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
private lemma m912_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma m912_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (hS : f1IsSheafLocalOpMap U1 U2 op φ)
    (hV1sub : V1 ⊆ U1) (hV2sub : V2 ⊆ U2) :
    f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hWM =>
    hS W1 W2 hW1o hW1c (hW1s.trans hV1sub) hW2o hW2c (hW2s.trans hV2sub) hWM

private lemma m912_h1ChosenStraightening_shrink {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {qBase q0 : ℂ × ℂ} {V0 V : Set H3ModQ} {rZ0 rTh0 rZ rTh : ℝ}
    {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hSt : H1ChosenStraighteningV1 O x i qBase V0 rZ0 rTh0 phi_st straight iso isoInv)
    (hVo : IsOpen V) (hVpc : IsPreconnected V) (hq0 : (![q0.1, q0.2] : H3ModQ) ∈ V)
    (hVsub : V ⊆ V0) (hrZ : 0 < rZ) (hrZle : rZ ≤ rZ0) (hrTh : 0 < rTh) (hrThle : rTh ≤ rTh0) :
    H1ChosenStraighteningV1 O x i q0 V rZ rTh phi_st straight iso isoInv := by
  have hTsub := m912_h3Tube_mono hVsub hrZle hrThle
  refine ⟨hVo, hVpc, hq0, hrZ, hrTh,
    fun q hq t ht => hSt.2.2.2.2.2.1 q (hVsub hq) t ht,
    hSt.2.2.2.2.2.2.1.mono hTsub,
    fun pt hpt => hSt.2.2.2.2.2.2.2.1 (hTsub hpt),
    fun pt hpt c hc => hSt.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) c hc,
    fun pt hpt v => hSt.2.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) v,
    fun pt ⟨hpt, hlam⟩ => hSt.2.2.2.2.2.2.2.2.2.2.1 pt ⟨hTsub hpt, hlam⟩,
    m912_sheaf_restrict hSt.2.2.2.2.2.2.2.2.2.2.2.1 Subset.rfl hTsub,
    fun V' hV'o hV's => ?_⟩
  have hLoc := hSt.2.2.2.2.2.2.2.2.2.2.2.2 V' hV'o (hV's.trans hVsub)
  exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, hLoc.2.2.2.2.1,
    fun U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le =>
      hLoc.2.2.2.2.2 U' rZ' rTh' hrZ' (hrZ'le.trans hrZle) hrTh' (hrTh'le.trans hrThle)⟩

private theorem gmGen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Set E) (V : Set H3ModQ) (hV : IsOpen V) :
    h4JointModuleFamilyV1 M V 0 (fun _ => opModGen0) := by
  have hG : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 :=
    h4c2_opModGen0_analytic (h4c2_isOpen_opCone hV)
      (fun _ h => ⟨h.2,fun c hc => ⟨h.1,mul_ne_zero hc h.2⟩⟩)
  have hs : h3ConeDom V ⊆ opModToH3Set (h1SymbolCone V) := by
    intro p hp
    have he : (![p.1 0,p.1 1] : H3ModQ) = p.1 := funext fun i => by fin_cases i <;> rfl
    exact ⟨he.symm ▸ hp.1,hp.2⟩
  refine ⟨fun _ _ => hG,fun r x hx => ?_,fun _ W _ _ hw hW => ?_⟩
  · exact ((hG.2.2.2.2.1 r).1 x.2 (hs hx.2)).comp_of_eq analyticAt_snd rfl
  · obtain ⟨N,A,h⟩ := hG.2.2.2.2.2 W hw (hW.trans hs)
    exact ⟨N,A,h.1,h.2.1,fun _ _ => h⟩

-- At the single marked point the selected root provides an equivalence
-- on the actual germs with the unchanged raw coefficient. Restriction
-- to {0} reindexes the point map for the fixed-root comparison lemma.
private theorem gmGauge
    (hRoot : T_h_1_slit_projective_chosen_standard_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {i : ι} {V₀ : Set H3ModQ}
    (hO : OpIsLocallyStandardModuleAtV2 O 0)
    (hV₀ : IsOpen V₀) (heq : h1SymbolCone V₀ = O.modDom 0 i)
    (hRead : ∀ pt ∈ h1SymbolCone V₀, ∃ e : H1RootGermV1 O 0 i pt ≃ ℂ,
      ∀ b : H1RootGermRepV1 O 0 i pt, e (Quot.mk _ b) = opModPrincipal 0 b.rep.val pt.1 pt.2)
    {w : ℂ × ℂ} {V : Set H3ModQ} {a b : ℝ} {φ : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (K : H1ChosenStraighteningPhaseInverseV1 V a b φ)
    (hK : H1ChosenStraighteningOperatorInverseV1 K A)
    (hCh : H1ChosenStraighteningV1 O 0 i w V a b φ A F G)
    (hLift : OpModDomLiftsInto O 0 i K.U (h1SymbolCone V)) :
    let h := fun q : H3ModQ => opModPrincipal 0 (G opModGen0) (q 0,q 1) 1
    V ⊆ V₀ ∧ AnalyticOnNhd ℂ h V ∧ (∀ q ∈ V, h q ≠ 0) ∧
      ∀ pt ∈ h1SymbolCone V, ∀ b : H1RootGermRepV1 O 0 i pt,
        opModPrincipal 0 b.rep.val pt.1 pt.2 =
          h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 (F b.rep.val) pt.1 pt.2 := by
  intro h
  let C : H1SlitProjectiveGermLineV1 (fun _ : MPt => O) id i {0} V₀ (fun _ => id) := {
    frame := ⟨fun _ => LinearEquiv.refl ℂ ℂ,fun _ _ => analyticAt_const,
      fun _ => 1,fun _ _ => analyticAt_const,fun _ _ => one_ne_zero,
      fun _ => 1,fun _ _ => analyticAt_const,fun _ _ => one_ne_zero⟩
    model := by
      intro s hs pt ht
      have he : s = 0 := hs
      subst s
      exact (hRead pt ht).choose
    model_reads := by
      intro s hs pt ht v _
      have he : s = 0 := hs
      subst s
      exact (hRead pt ht).choose_spec v }
  have hSub : V ⊆ V₀ := by
    intro q hq
    have hm := hCh.2.2.2.2.2.1 q hq 1 one_ne_zero
    rw [← heq] at hm
    have he : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl
    exact he ▸ hm.1
  obtain ⟨ha,hn,hr⟩ := hRoot C (show (0 : MPt) ∈ ({0} : Set MPt) from rfl)
    w V a b φ A F G hV₀ hO
    (fun _ _ _ => ⟨fun _ hv => hv, fun _ _ _ _ _ _ => rfl⟩) hCh K hK hLift
  have ha' : AnalyticOnNhd ℂ (fun q => (1 : ℂ) * h q) (V ∩ V₀) := ha
  refine ⟨hSub,?_,?_,?_⟩
  · simpa only [one_mul,inter_eq_self_of_subset_left hSub] using ha'
  · intro q hq
    have hne : (1 : ℂ) * h q ≠ 0 := hn q ⟨hq,hSub hq⟩
    simpa using hne
  · intro pt ht v
    have hW : v.W ⊆ h1SymbolCone V₀ := heq.symm ▸ v.lift.2.2.2.2.2.1
    have h' := hr pt ⟨⟨ht.1,hSub ht.1⟩,ht.2⟩ v
    unfold h1GermAngularReadV1 at h'
    rw [C.model_reads 0 rfl pt ⟨hSub ht.1,ht.2⟩ v hW] at h'
    change opModPrincipal 0 v.rep.val pt.1 pt.2 =
      (1 * h (h1ProjectiveAngleV1 pt)) * opModPrincipal 0 (F v.rep.val) pt.1 pt.2 at h'
    rwa [one_mul] at h'

private theorem gmPoint
    (hInv : T_h_4c2b_invert_chosen_straight_v1)
    (hRoot : T_h_1_slit_projective_chosen_standard_v1)
    (hMatch : T_h_4c2d_lorentz_family_sky_straight_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {i : ι} {V₀ : Set H3ModQ}
    (hU : ∀ i, O.UOp i ⊆ f1ConicSector)
    (hO : OpIsLocallyStandardModuleAtV2 O 0)
    (hV₀ : IsOpen V₀) (heq : h1SymbolCone V₀ = O.modDom 0 i)
    (hRead : ∀ pt ∈ h1SymbolCone V₀, ∃ e : H1RootGermV1 O 0 i pt ≃ ℂ,
      ∀ b : H1RootGermRepV1 O 0 i pt, e (Quot.mk _ b) = opModPrincipal 0 b.rep.val pt.1 pt.2)
    (w : ℂ × ℂ) (hw : (w,(1 : ℂ)) ∈ O.modDom 0 i) :
    let σ := O.modPatch i
    ∃ (V : Set H3ModQ) (a b : ℝ) (φ : F1PhasePt → F1PhasePt)
      (A : F1ZSym → F1ZSym) (F G : OpModSec → OpModSec)
      (K : H1ChosenStraighteningPhaseInverseV1 V a b φ),
      let g := G opModGen0
      let h := fun q : H3ModQ => opModPrincipal 0 g (q 0,q 1) 1
      H1ChosenStraighteningV1 O 0 i w V a b φ A F G ∧
      Nonempty (H1ChosenStraighteningOperatorInverseV1 K A) ∧
      OpModDomLiftsInto O 0 i K.U (h1SymbolCone V) ∧ V ⊆ V₀ ∧
      opModIsAnalytic 0 (h1SymbolCone V) g ∧ opModEqOn (h1SymbolCone V) (F g) opModGen0 ∧
      AnalyticOnNhd ℂ h V ∧ (∀ q ∈ V, h q ≠ 0) ∧
      (∀ pt ∈ h1SymbolCone V, ∀ b : H1RootGermRepV1 O 0 i pt,
        opModPrincipal 0 b.rep.val pt.1 pt.2 =
          h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 (F b.rep.val) pt.1 pt.2) ∧
      (∀ pt ∈ h1SymbolCone V, ∀ c : ℂ,
        h (h1ProjectiveAngleV1 pt) *
          opModPrincipal 0 (F (opModSmul c opModGen0)) pt.1 pt.2 = c) ∧
      (∀ m d P f, f1ZIsAnalytic m K.U P → opModIsAnalytic d (h1SymbolCone V) f →
        opModEqOn (h1SymbolCone V) (F (O.modAct 0 i P f)) (opStdModAct m d (A P) (F f)) ∧
        opModEqOn (h1SymbolCone V) (G (opStdModAct m d (A P) (F f))) (O.modAct 0 i P f)) ∧
      (∀ (V' : Set H3ModQ) (a' b' : ℝ) (ψ : F1PhasePt → F1PhasePt)
        (A' : F1ZSym → F1ZSym) (K' : H1ChosenStraighteningPhaseInverseV1 V' a' b' ψ),
        IsOpen V' → IsPreconnected V' → (![w.1,w.2] : H3ModQ) ∈ V' → V' ⊆ V →
        0 < a' → 0 < b' → K'.U ⊆ O.UOp i →
        AnalyticOnNhd ℂ ψ (h3Tube V' a' b') →
        (∀ q ∈ h3Tube V' a' b', ∀ c : ℂ, c ≠ 0 →
          ψ (q.1,c • q.2) = ((ψ q).1,c • (ψ q).2)) →
        h1ChosenStraighteningLiouvilleV1 ψ (h3Tube V' a' b') →
        (∀ q ∈ h3Tube V' a' b' ∩ h3Lambda0Set, ∃ t : ℂ, t ≠ 0 ∧
          ψ q = f1ContactToPhase
            (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (h3BaseQ q 0,h3BaseQ q 1)) i) t) →
        f1IsSheafLocalOpMap (O.UOp i) (h3Tube V' a' b') A' ψ →
        H1ChosenStraighteningOperatorInverseV1 K' A' →
        ∃ F' G', H1ChosenStraighteningV1 O 0 i w V' a' b' ψ A' F' G' ∧
          ∀ Z, IsOpen Z → Z ⊆ V' → ∀ f, opModIsAnalytic 0 (h1SymbolCone Z) f →
            ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (F' f) pt.1 pt.2 =
              opModPrincipal 0 (F f) pt.1 pt.2) := by
  intro σ
  have h₂ := hO
  obtain ⟨_,_,_,_,_,hAct,_,_,_,_,_,_,_,hStraight,_⟩ := h₂
  obtain ⟨V₁,a₁,b₁,φ,A,F,G,hInitial⟩ := hStraight i (w,1) hw
  have hC : H1ChosenStraighteningV1 O 0 i w V₁ a₁ b₁ φ A F G := hInitial
  obtain ⟨V,a,b,U,ψ,A',hV₁,ha₁,hb₁,hV,hVc,hq,ha,hb,hDom,hUo,hUc,hUsub,hLift,
    _,hψ,hφU,hψT,hL,hR,_,hHom,_,_,hF,hB,hOpL,hOpR,hMod⟩ :=
    hInv hU hO i w V₁ a₁ b₁ φ A F G hC
  let K : H1ChosenStraighteningPhaseInverseV1 V a b φ :=
    ⟨U,ψ,hUo,hUc,hψ,hφU,hψT,hL,hR,hHom⟩
  let op : H1ChosenStraighteningOperatorInverseV1 K A := ⟨A',hF,hB,hOpL,hOpR⟩
  have chosen := m912_h1ChosenStraightening_shrink (q0 := w) hC hV hVc hq hV₁ ha ha₁ hb hb₁
  obtain ⟨hSub,hAn,hNe,hCoeff⟩ := gmGauge hRoot hO hV₀ heq hRead K op chosen hLift
  have loc := hMod V hV Subset.rfl
  have hGen := h4c2_opModGen0_analytic hLift.2.2.2.1 hLift.2.2.2.2.1
  refine ⟨V,a,b,φ,A,F,G,K,chosen,⟨op⟩,hLift,hSub,(loc.2.2.2.1 _ _ hGen).2,
    (loc.2.2.2.2.1 _ _ hGen).2,hAn,hNe,hCoeff,?_,?_,?_⟩
  · intro pt ht c
    have eq := hCoeff pt ht ⟨U,h1SymbolCone V,hLift,ht,
      ⟨opModSmul c opModGen0,h4c2_opModIsAnalytic_smul c hGen⟩⟩
    simpa [opModPrincipal,opModSmul,opModGen0] using eq.symm
  · intro m d P f hP hf
    have act := loc.2.2.2.2.2 U a b ha le_rfl hb le_rfl hUo hUc Subset.rfl hφU m d P f hP hf
    have hA := hAct i U _ m d P f hLift hP hf
    have hA' := (loc.2.2.2.1 _ _ hA).1
    have hEq := (loc.1 _ _ _ hA' (h4c2_opModIsAnalytic_congr hA' act) act).2
    exact ⟨act,fun n pt ht => (hEq n pt ht).symm.trans ((loc.2.2.2.2.1 _ _ hA).1 n pt ht)⟩
  · intro Z r s φ' B K' ho hc hz hZ hr hs hK' hφ' hhom hLi hAxis hB' op'
    obtain ⟨F',G',hc',he,_⟩ := hMatch.1 O 0 i hU hO w V a b φ A F G chosen w Z r s
      K'.U φ' K'.inv B op'.inv ho hc hz hZ hr hs K'.open_U K'.conic_U hK' hφ' K'.analytic
      K'.into_U K'.into_tube K'.left_inv K'.right_inv hhom K'.homogeneous hLi hAxis
      hB' op'.backward op'.left_inv op'.right_inv
    exact ⟨F',G',hc',he⟩

private theorem gmRead
    {out : SameRootedGeneratedOperator}
    (hX : ∀ i, out.root.index i = i ∧ out.root.X i = univ ∧
      h1SymbolCone (out.root.V i) = out.tuple.modDom 0 i)
    (hStd : ∀ i s, out.root.standard i s = id)
    (hLine : ∀ i s q, (out.root.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ)
    (i : Fin out.n) (s : MPt) (hs : s ∈ out.root.X i) (pt) (ht : pt ∈ h1SymbolCone (out.root.V i))
    (b : H1RootGermRepV1 out.tuple 0 (out.root.index i) pt) :
    h1GermAngularReadV1 (out.root.line i) s hs pt ht (Quot.mk _ b) =
      opModPrincipal 0 b.rep.val pt.1 pt.2 := by
  have hsub : b.W ⊆ h1SymbolCone (out.root.V i) := by
    rw [(hX i).2.2]
    refine Set.Subset.trans b.lift.2.2.2.2.2.1 ?_
    exact (congrArg (out.tuple.modDom 0) (hX i).1).subset
  unfold h1GermAngularReadV1
  rw [(out.root.line i).model_reads s hs pt ht b hsub,hStd,hLine]
  rfl

private theorem gmTau
    {out : SameRootedGeneratedOperator}
    (hX : ∀ i, out.root.index i = i ∧ out.root.X i = univ ∧
      h1SymbolCone (out.root.V i) = out.tuple.modDom 0 i)
    (hStd : ∀ i s, out.root.standard i s = id)
    (hLine : ∀ i s q, (out.root.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ)
    (hO : OpIsLocallyStandardModuleAtV2 out.tuple 0)
    (hRt : ∀ i j x a b z, out.tuple.rootTrans i j x a b z =
      h4P1RootTrans (out.tuple.modPatch i) (out.tuple.modPatch j)
        (p1p1Coord (a,b) (out.tuple.modPatch i) z)) :
    let O := out.tuple
    ∀ i j X Y, OpModOvPair O 0 i j X Y →
      ∀ f, opModIsAnalytic 0 X f → ∀ pt ∈ Y,
        opModPrincipal 0 (O.tauMod 0 i j f) pt.1 pt.2 =
          h4P1RootTrans (O.modPatch i) (O.modPatch j) pt.1 *
            opModPrincipal 0 f (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1) pt.2 := by
  intro O
  let R := out.root
  have hx (a) : (0 : MPt) ∈ R.X a := by rw [(hX a).2.1]; exact mem_univ _
  have hCone (a) : h1SymbolCone (R.V a) = O.modDom 0 (R.index a) := by
    rw [(hX a).1]; exact (hX a).2.2
  have lift (a) (Z : Set ((ℂ × ℂ) × ℂ)) (ho : IsOpen Z)
      (hc : ∀ pt ∈ Z, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1,c*pt.2) ∈ Z)
      (hsub : Z ⊆ O.modDom 0 (R.index a)) :
      ∃ U, OpModDomLiftsInto O 0 (R.index a) U Z ∧ Z ⊆ h1SymbolCone (R.V a) := by
    obtain ⟨U,hL⟩ := R.lift a 0 (hx a)
    have hZ : Z ⊆ h1SymbolCone (R.V a) := by rw [hCone]; exact hsub
    exact ⟨U,⟨hL.1,hL.2.1,hL.2.2.1,ho,hc,hsub,fun _ hp => hL.2.2.2.2.2.2 _ (hZ hp)⟩,hZ⟩
  have hSur : Function.Surjective R.index := fun i => ⟨i,(hX i).1⟩
  intro i j
  obtain ⟨a,rfl⟩ := hSur i
  obtain ⟨b,rfl⟩ := hSur j
  intro X Y hXY f hf pt ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hτ,_⟩ := hO
  obtain ⟨U,hU,hY⟩ := lift a Y hXY.2.2.2.1 hXY.2.2.2.2.1
    (fun _ hp => (hXY.2.2.2.2.2.1 hp).1)
  obtain ⟨V,hV,hX'⟩ := lift b X hXY.1 hXY.2.1 (fun _ hp => (hXY.2.2.1 hp).1)
  have ht' := hXY.2.2.2.2.2.2 pt ht
  have hv := (hτ _ _ _ _ hXY).2.2.2 0 f hf
  have eq := R.angular a b 0 (hx a) (hx b) U V Y X hXY hU hV hY hX' pt _ rfl
    ht ht' (hY ht) (hX' ht') ⟨f,hf⟩ hv
  have hr := gmRead (out := out) hX hStd hLine
  rw [hr a,hr b,hRt] at eq
  simpa only [p1p1Coord,p1FactorCoord,ite_true,Prod.mk.eta] using eq

private theorem gmSigned {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
    (p : GenerationParam k) (hp : p ∈ (tracedRootedSourceSelection src).domain a ha u v) :
    let O := ((tracedRootedSourceSelection src).operator a ha u v p hp).tuple
    ∀ i j x a b z, O.rootTrans i j x a b z =
      h4P1RootTrans (O.modPatch i) (O.modPatch j) (p1p1Coord (a,b) (O.modPatch i) z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hAt⟩ := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFine⟩ := (hAt p hp).choose_spec
  obtain ⟨n,C,ref,patch,frame,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,r,_,_,_,_,_,_,_,_,_,_,_,_,_,hPatch,_,hRt,_⟩ := hFine
  intro O i j x α β z
  have h (i) : O.modPatch i = patch (r i) := hPatch i
  rw [h i,h j]
  exact hRt i j x α β z

private theorem gmCentral {S : RayTuple K5Chart} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hC : IsActualCentralStorage D Y S) (hR : 1 < D.directionRadius)
    (I : K5Chart) (w : ℂ × ℂ) (hw : ‖w.1‖ ≤ 1) (hw' : ‖w.2‖ ≤ 1) :
    AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 0 I.2 I.1 w) (I,gmY w) := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I',L,T⟩
  have hz : ‖(![w.1,w.2] : K5Dir)‖ < D.directionRadius := by
    refine (pi_norm_lt_iff (by linarith)).mpr fun j => ?_
    fin_cases j
    · exact hw.trans_lt hR
    · exact hw'.trans_lt hR
  obtain ⟨hin,he⟩ := hC.2.2.2.2.1 I _ hz
  exact ⟨hin,he⟩

private theorem gmCore (I : K5Chart) (w : ℂ × ℂ) (hw : ‖w.1‖ ≤ 1) (hw' : ‖w.2‖ ≤ 1)
    (t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase (gmY w) t ∈
      {z ∈ f1ConicSector | CompactModelSkyOverlap I I (f1PhaseToContact z)} := by
  have he : f1PhaseToContact (f1ContactToPhase (gmY w) t) = gmY w := by
    funext i
    fin_cases i <;> simp [f1PhaseToContact,f1ContactToPhase,ht]
  have h : CompactModelSky (gmY w) := ⟨⟨rfl,rfl,rfl⟩,hw,hw'⟩
  refine ⟨ht,?_⟩
  rw [he]
  refine ⟨h,⟨fun e => (e rfl).elim,fun e => (e rfl).elim⟩,?_⟩
  simpa [k5Transition] using h

/-- Work in the original angular coordinates, preserving the sign of
the marked half-form and the same chosen germ before comparing charts. -/
theorem S_9_12_generated_module_charts_v1_projective_v1_v1
    (hInc : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (hD : T_9_12_darboux_inverse_edge_v1)
    (hP : T_9_12_reparameterized_edges_v1)
    (hInv : T_h_4c2b_invert_chosen_straight_v1)
    (hRoot : T_h_1_slit_projective_chosen_standard_v1)
    (hMatch : T_h_4c2d_lorentz_family_sky_straight_mod_v1) :
    T_9_12_generated_module_charts_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M J L Y χ H
  obtain ⟨hΩ,hRet,hΩB,_,hμ,hCore,_,_,_,_,_,_,_,hAt⟩ := hInc src a ha u v
  refine ⟨hΩ,hRet,hμ,fun z => ⟨gmLJ z,gmJL z,fun w => (gmStrict z w).1⟩,gmGen M,?_,?_,?_⟩
  · intro σ τ q h₁ h₂
    obtain ⟨hα,hn,hf⟩ := gmFactorSpec σ.1 τ.1 0 q h₁
    obtain ⟨hβ,hm,hg⟩ := gmFactorSpec σ.2 τ.2 1 q h₂
    have hH : AnalyticAt ℂ (H σ τ) q := hα.mul hβ
    refine ⟨mul_ne_zero hn hm,fun _ => hH.comp_of_eq analyticAt_snd rfl,?_⟩
    have h₀ (v : H3ModQ) : fderiv ℂ (fun x => (χ σ τ x).1) q v =
        (gmFactor σ.1 τ.1 (q 0)) ^ 2 * v 0 := hf v
    have h₁' (v : H3ModQ) : fderiv ℂ (fun x => (χ σ τ x).2) q v =
        (gmFactor σ.2 τ.2 (q 1)) ^ 2 * v 1 := hg v
    simp [h₀,h₁',H,h4P1RootTrans,gmFactor,mul_pow]
  · intro I w hw hw'
    constructor
    · intro μ hm
      obtain ⟨_,_,_,_,_,_,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
      have he : v.Re < u.Tc := lt_trans (by nlinarith [v.s_lt,v.e_lt]) v.prod_lt
      have hd : μ.1 ∈ Metric.closedBall (0 : ℂ) B.Tc := by
        have h : B.Tc = u.Tc := hTc
        rw [h]
        exact (Metric.mem_ball.mp hm.1).le.trans he.le
      obtain ⟨_,_,_,_,_,_,hc,_⟩ := hNorm.1.2.2.2.2.2.2.2.2 μ.2 (hΩB hm.2) μ.1 hd
      exact gmCentral hc hNorm.1.2.1.2.1 I w hw hw'
    · intro ρ hρ
      obtain ⟨U,T,V,W,A,R,hU,hT,hE,hX⟩ := gmQuant hD hP M (Metric.isOpen_ball.prod hΩ) w ρ hρ
      refine ⟨U,T,V,W,A,R,hU,hT,hE,?_⟩
      intro t ht
      obtain ⟨hx,hy,hfg⟩ := hX t ht
      exact ⟨hx,hy,(hCore I I).1 (gmCore I w hw hw' t ht),hfg⟩
  intro p hp out O R S
  obtain ⟨_,_,n,_,ref,ref',_,_,_,_,_,_,_,hInd,hSym,_,_,_,_,hIXV,hStd,hLine,_,
    _,_,_,hOS,_,_,_,_,hOp,_,_,_,_,hModel,_⟩ := hAt p hp
  have hInd₀ := hInd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨U,hU,_,hM,_⟩,_⟩ := hInd₀
  have hO : OpIsLocallyStandardModuleAtV2 O 0 := hM 0 (mem_of_mem_nhds hU)
  have hX (i) : R.index i = i ∧ R.X i = univ ∧ h1SymbolCone (R.V i) = O.modDom 0 i := by
    refine ⟨(hIXV i).1,(hIXV i).2.1,?_⟩
    have hv : R.V i = {q | sameSourceKeep O 0 i q} := (hIXV i).2.2
    rw [hv]
    ext pt
    change ((pt.1,(1 : ℂ)) ∈ O.modDom 0 i ∧ pt.2 ≠ 0) ↔ pt ∈ O.modDom 0 i
    rw [hO.2.1 i pt.1 1,hO.2.1 i pt.1 pt.2]
    simp [and_comm]
  have hRead := gmRead (out := out) hX hStd hLine
  have signed := gmSigned src a ha u v p hp
  refine ⟨ref ∘ ref',hInd,hO,Filter.Eventually.self_of_nhds hSym,fun i j => ⟨hOp i j,hOS i j⟩,hX,
    fun i s => ⟨hStd i s,hLine i s⟩,hRead,?_,?_,signed,gmTau (out := out) hX hStd hLine hO signed⟩
  · intro α β z
    obtain ⟨i,h₁,h₂,hi⟩ := hO.2.2.2.1 α β z
    let τ := O.modPatch i
    refine ⟨i,p1p1Coord (α,β) τ z,⟨?_,?_⟩,(hO.2.1 i _ 1).2 ⟨one_ne_zero,hi⟩⟩
    · by_cases e : α = τ.1
      · exact Or.inl ⟨e,by simp [p1p1Coord,p1FactorCoord,e]⟩
      · exact Or.inr ⟨e,h₁ e,by simp [p1p1Coord,p1FactorCoord,e]⟩
    · by_cases e : β = τ.2
      · exact Or.inl ⟨e,by simp [p1p1Coord,p1FactorCoord,e]⟩
      · exact Or.inr ⟨e,h₂ e,by simp [p1p1Coord,p1FactorCoord,e]⟩
  · intro i w hw σ y
    obtain ⟨I,z,hz,h₁,h₂,he⟩ := hModel σ.1 σ.2 w
    refine ⟨⟨I,z,hz,h₁,h₂,he i ((hO.2.1 i w 1).1 hw).2⟩,
      gmPoint hInv hRoot hMatch (fun j => (hInd.2.2.2.2.1 j).1) hO
        (R.open_angle i) (hX i).2.2 ?_ w hw⟩
    intro pt ht
    have aux : ∃ e : H1RootGermV1 O 0 (R.index i) pt ≃ ℂ,
        ∀ b : H1RootGermRepV1 O 0 (R.index i) pt,
          e (Quot.mk _ b) = opModPrincipal 0 b.rep.val pt.1 pt.2 := by
      have h0 : (0 : MPt) ∈ R.X i := by rw [(hX i).2.1]; exact mem_univ _
      refine ⟨(R.line i).model 0 h0 pt ht,?_⟩
      intro b
      have e := hRead i 0 h0 pt ht b
      unfold h1GermAngularReadV1 at e
      rw [hLine] at e
      exact e
    rwa [(hX i).1] at aux

end ProjectiveTwistorEinsteinGerms.Cards
end
