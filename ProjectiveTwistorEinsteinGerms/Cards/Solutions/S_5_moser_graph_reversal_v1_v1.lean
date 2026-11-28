module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_graph_reversal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

private theorem moserGraphRev_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

private def moserGraphRev_rechartSlope (s t : Bool) (z : ℂ) : ℂ :=
  if s = t then 1 else -(z ^ 2)⁻¹

private theorem moserGraphRev_angularPartial (s t : Bool) (j : Fin 2) (q : K5Dir)
    (h : s ≠ t → q j ≠ 0) (v : K5Dir) :
    fderiv ℂ (fun u : K5Dir => p1FactorCoord s t (u j)) q v = moserGraphRev_rechartSlope s t (q j) * v j := by
  by_cases same : s = t
  · simp only [p1FactorCoord, moserGraphRev_rechartSlope, ite_eq_left same, one_mul,
      (hasFDerivAt_apply (𝕜 := ℂ) j q).fderiv]
    rfl
  · simp only [p1FactorCoord, moserGraphRev_rechartSlope, ite_eq_right same]
    have L := (hasFDerivAt_inv (h same)).comp q (hasFDerivAt_apply (𝕜 := ℂ) j q)
    change fderiv ℂ ((fun z : ℂ => z⁻¹) ∘ (fun u : K5Dir => u j)) q v = _
    rw [L.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact mul_comm _ _

private theorem moserGraphRev_centralAngleSurjective (Q : K5Dir → K5Dir) (q : K5Dir) (σ τ : P1P1Chart)
    (smooth : DifferentiableAt ℂ Q q) (nz₀ : σ.1 ≠ τ.1 → q 0 ≠ 0) (nz₁ : σ.2 ≠ τ.2 → q 1 ≠ 0)
    (angle : ∀ᶠ b in 𝓝 q, Q b 0 = p1FactorCoord σ.1 τ.1 (b 0) ∧
      Q b 1 = p1FactorCoord σ.2 τ.2 (b 1)) :
    Function.Surjective (fderiv ℂ Q q) := by
  let a := moserGraphRev_rechartSlope σ.1 τ.1 (q 0)
  let b := moserGraphRev_rechartSlope σ.2 τ.2 (q 1)
  have unit (s t : Bool) (z : ℂ) (h : s ≠ t → z ≠ 0) : moserGraphRev_rechartSlope s t z ≠ 0 := by
    by_cases e : s = t
    · simp [moserGraphRev_rechartSlope, e]
    · simp [moserGraphRev_rechartSlope, e, h e]
  have ha : a ≠ 0 := unit _ _ _ nz₀
  have hb : b ≠ 0 := unit _ _ _ nz₁
  intro v
  let w : K5Dir := ![v 0 / a, v 1 / b]
  refine ⟨w, ?_⟩
  funext j
  fin_cases j
  · have g : (fun p => Q p 0) =ᶠ[𝓝 q] fun p => p1FactorCoord σ.1 τ.1 (p 0) := angle.mono fun _ h => h.1
    have eq := congrArg (fun B : K5Dir →L[ℂ] ℂ => B w) g.fderiv_eq
    rw [fderiv_apply smooth 0] at eq
    have h : fderiv ℂ Q q w 0 = a * w 0 := eq.trans (moserGraphRev_angularPartial _ _ _ _ nz₀ _)
    change fderiv ℂ Q q w 0 = v 0
    rw [h]; change a * (v 0 / a) = v 0; field_simp
  · have g : (fun p => Q p 1) =ᶠ[𝓝 q] fun p => p1FactorCoord σ.2 τ.2 (p 1) := angle.mono fun _ h => h.2
    have eq := congrArg (fun B : K5Dir →L[ℂ] ℂ => B w) g.fderiv_eq
    rw [fderiv_apply smooth 1] at eq
    have h : fderiv ℂ Q q w 1 = b * w 1 := eq.trans (moserGraphRev_angularPartial _ _ _ _ nz₁ _)
    change fderiv ℂ Q q w 1 = v 1
    rw [h]; change b * (v 1 / b) = v 1; field_simp

private theorem moserGraphRev_exactAngleSection (Q : ℂ × K5Dir → K5Dir) (q : K5Dir)
    (hq : AnalyticAt ℂ Q (0, q))
    (onto : Function.Surjective (fderiv ℂ (fun b => Q (0, b)) q)) :
    ∃ Y : ℂ → K5Dir, Y 0 = q ∧ AnalyticAt ℂ Y 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), Q (t, Y t) = Q (0, q) := by
  let L := fderiv ℂ Q (0, q)
  let M := (ContinuousLinearMap.fst ℂ ℂ K5Dir).prod L
  have slice := hq.differentiableAt.hasFDerivAt.comp q
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) q)
  have surj : Function.Surjective M := by
    rintro ⟨t, w⟩
    obtain ⟨v, hv⟩ := onto (w - L (t, 0))
    have d := congrArg (fun f : K5Dir →L[ℂ] K5Dir => f v) slice.fderiv
    have lv : L (0, v) = w - L (t, 0) := d.symm.trans hv
    refine ⟨(t, v), Prod.ext rfl ?_⟩
    change L (t, v) = w
    rw [show (t, v) = (t, 0) + (0, v) from by simp, map_add, lv]
    abel
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.toLinearMap) rfl).mpr surj
  let el := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  let f := fun p : ℂ × K5Dir => (p.1, Q p)
  have af : AnalyticAt ℂ f (0, q) := analyticAt_fst.prod hq
  have df : HasFDerivAt f (el : _ →L[ℂ] _) (0, q) := by
    rw [show (el : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hasFDerivAt_fst.prodMk hq.differentiableAt.hasFDerivAt
  have strict : HasStrictFDerivAt f (el : _ →L[ℂ] _) (0, q) := df.fderiv ▸ af.hasStrictFDerivAt
  let e := strict.toOpenPartialHomeomorph f
  have src : ((0 : ℂ), q) ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have inv : AnalyticAt ℂ e.symm (e (0, q)) := e.analyticAt_symm' src af df.fderiv
  let embed := fun t : ℂ => (t, Q (0, q))
  have ae : AnalyticAt ℂ embed 0 := analyticAt_id.prod analyticAt_const
  let Z := fun t : ℂ => e.symm (embed t)
  have az : AnalyticAt ℂ Z 0 := AnalyticAt.comp (g := e.symm) (f := embed) (x := 0) inv ae
  refine ⟨fun t => (Z t).2, congrArg Prod.snd (e.left_inv src), analyticAt_snd.comp az, ?_⟩
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), embed t ∈ e.target :=
    ae.continuousAt.tendsto.eventually (e.open_target.mem_nhds (e.map_source src))
  filter_upwards [near] with t ht
  have fixed : f (Z t) = embed t := e.right_inv ht
  have time : (Z t).1 = t := congrArg Prod.fst fixed
  have z : (t, (Z t).2) = Z t := Prod.ext time.symm rfl
  rw [z]
  exact congrArg Prod.snd fixed

private theorem moserGraphRev_composeGraphJets {n m : ℕ} (law : T_6_jet_multivariate_comp_inner) (N : ℕ)
    (F : ℂ × (Fin n → ℂ) → Fin m → ℂ) (Y Z : ℂ → Fin n → ℂ)
    (ay : AnalyticAt ℂ Y 0) (az : AnalyticAt ℂ Z 0) (af : AnalyticAt ℂ F (0, Y 0))
    (same : jetTruncVec N Y = jetTruncVec N Z) :
    jetTruncVec N (fun e => F (e, Y e)) = jetTruncVec N (fun e => F (e, Z e)) := by
  funext d
  exact law (Fin n) N (fun p => F p d) Y Z ay az ((analyticAt_pi_iff.mp af) d) same

private theorem moserGraphRev_inverseTransfer (inner : T_6_jet_multivariate_comp_inner) (N : ℕ)
    (S K : ℂ × K5Dir → P9Pt) (U : ℂ × P9Pt → P9Pt) (Y : ℂ → K5Dir) (A : ℂ → P9Pt)
    (q : K5Dir) (aY : AnalyticAt ℂ Y 0) (aA : AnalyticAt ℂ A 0)
    (aK : AnalyticAt ℂ K (0, q)) (aS : AnalyticAt ℂ S (0, Y 0))
    (aU : AnalyticAt ℂ U (0, A 0)) (start : k5GraphQ (A 0) = q) (pt : A 0 = K (0, q))
    (angle : jetTruncVec N (fun t => k5GraphQ (A t)) = jetTruncVec N (fun _ => q))
    (forward : jetTruncVec N A = jetTruncVec N (fun t => K (t, k5GraphQ (A t))))
    (inverse : jetTruncVec N (fun t => U (t, A t)) = jetTruncVec N (fun t => S (t, Y t)))
    (dirs : ∀ t b, k5GraphQ (S (t, b)) = b) :
    let B := fun t => U (t, K (t, q))
    jetTruncVec N B = jetTruncVec N (fun t => S (t, k5GraphQ (B t))) := by
  intro B
  have angleHol (Z : ℂ → P9Pt) (h : AnalyticAt ℂ Z 0) :
      AnalyticAt ℂ (fun t => k5GraphQ (Z t)) 0 := by
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · exact (analyticAt_pi_iff.mp h) 2
    · exact (analyticAt_pi_iff.mp h) 4
  have aKq : AnalyticAt ℂ (fun t : ℂ => K (t, q)) 0 :=
    aK.comp (f := fun t : ℂ => (t, q)) (analyticAt_id.prod analyticAt_const)
  have aB : AnalyticAt ℂ B 0 :=
    aU.comp_of_eq (analyticAt_id.prod aKq) (Prod.ext rfl pt.symm)
  let QA := fun t => k5GraphQ (A t)
  have atAngle : AnalyticAt ℂ K (0, QA 0) := by change AnalyticAt ℂ K (0, k5GraphQ (A 0)); rw [start]; exact aK
  have fixedAngle := moserGraphRev_composeGraphJets inner N K QA (fun _ => q) (angleHol A aA) analyticAt_const atAngle angle
  have fix := forward.trans fixedAngle
  have cmp := moserGraphRev_composeGraphJets inner N U A (fun t => K (t, q)) aA aKq aU fix
  have into : jetTruncVec N B = jetTruncVec N (fun t => S (t, Y t)) := cmp.symm.trans inverse
  have newQ : jetTruncVec N (fun t => k5GraphQ (B t)) = jetTruncVec N Y := by
    have atDir : jetTruncVec N (fun t => k5GraphQ (B t)) = jetTruncVec N (fun t => k5GraphQ (S (t, Y t))) := by
      funext j; fin_cases j
      · exact congrFun into 2
      · exact congrFun into 4
    simpa only [dirs] using atDir
  exact into.trans (moserGraphRev_composeGraphJets inner N S Y (fun t => k5GraphQ (B t)) aY (angleHol B aB) aS newQ.symm)

theorem S_5_moser_graph_reversal_v1_v1
    (res : T_6_jet_trunc_residue)
    (inner : T_6_jet_multivariate_comp_inner)
    (outer : T_6_jet_multivariate_comp_outer)
    (coeff : T_6_jet_coeff_trunc_formula)
    (movContact : T_5_moser_local_moving_contact_v1) :
    T_5_moser_graph_reversal_v1 := by
  intro N C st σ τ S K q i j T U A Q v B aS aK here dirs nz₀ nz₁ rechart fwd
  obtain ⟨maps, inv, _⟩ := movContact.1 C st
  have aA : AnalyticAt ℂ A (0, q) :=
    AnalyticAt.comp (g := T) (f := fun z : ℂ × K5Dir => (z.1, S z)) (x := (0, q)) (maps i j 0 (S (0, q)) here) (analyticAt_fst.prod aS)
  have aQ : AnalyticAt ℂ Q (0, q) := by
    apply AnalyticAt.pi
    intro l; fin_cases l
    · exact (analyticAt_pi_iff.mp aA) 2
    · exact (analyticAt_pi_iff.mp aA) 4
  have smooth : DifferentiableAt ℂ (fun b => Q (0, b)) q :=
    (aQ.comp (f := fun b => ((0 : ℂ), b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have onto := moserGraphRev_centralAngleSurjective (fun b => Q (0, b)) q σ τ smooth nz₀ nz₁ rechart
  obtain ⟨Y, zero, ay, fixed⟩ := moserGraphRev_exactAngleSection Q q aQ onto
  have fix : jetTruncVec N (fun t => Q (t, Y t)) = jetTruncVec N (fun _ => v) := by
    funext d
    exact moserGraphRev_jetTrunc_congr N (fixed.mono fun _ eq => congrFun eq d)
  let Z := fun t => S (t, Y t)
  let W := fun t => A (t, Y t)
  have center : ((0 : ℂ), Y 0) = (0, q) := Prod.ext rfl zero
  have az : AnalyticAt ℂ Z 0 := aS.comp_of_eq (analyticAt_id.prod ay) center
  have aw : AnalyticAt ℂ W 0 := aA.comp_of_eq (analyticAt_id.prod ay) center
  have rhs : AnalyticAt ℂ (fun z : ℂ × K5Dir => K (z.1, Q z)) (0, q) :=
    aK.comp (f := fun z : ℂ × K5Dir => (z.1, Q z)) (analyticAt_fst.prod aQ)
  have forward : jetTruncVec N W = jetTruncVec N (fun t => K (t, k5GraphQ (W t))) := by
    funext d
    apply outer K5Dir N (fun z => A z d) (fun z => K (z.1, Q z) d) Y ay
    · rw [zero]; exact (analyticAt_pi_iff.mp aA) d
    · rw [zero]; exact (analyticAt_pi_iff.mp rhs) d
    · rw [zero]
      filter_upwards [fwd] with b hb m hm
      have c := congrArg (fun a => jetCoeff N a m) (congrFun hb d)
      change jetCoeff N (jetTrunc N (fun t => A (t, b) d)) m = jetCoeff N (jetTrunc N (fun t => K (t, Q (t, b)) d)) m at c
      exact ((coeff N _ m).trans (ite_eq_left hm)).symm.trans (c.trans ((coeff N _ m).trans (ite_eq_left hm)))
  have start : k5GraphQ (W 0) = v := by simp [W, zero, v, Q]
  have body : W 0 = K (0, v) := by
    funext d
    have c := congrArg (residue N) (congrFun fwd.self_of_nhds d)
    change residue N (jetTrunc N (fun t => A (t, q) d)) = residue N (jetTrunc N (fun t => K (t, Q (t, q)) d)) at c
    rw [res N _, res N _] at c
    simpa only [W, zero, v] using c
  have ahU : AnalyticAt ℂ U (0, W 0) := by
    change AnalyticAt ℂ U (0, T (0, S (0, Y 0)))
    rw [zero]
    exact maps j i 0 _ (inv i j _ here).1
  have inside : Z 0 ∈ C.overlap i j := by simpa only [Z, zero] using here
  apply moserGraphRev_inverseTransfer inner N S K U Y W v ay aw aK (zero.symm ▸ aS) ahU start body fix forward _ dirs
  exact movContact.2.1 C st i j Z az inside

end ProjectiveTwistorEinsteinGerms.Cards
