module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_frame_vertex_principal_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology BigOperators

private theorem vertexOfCoeffs (N : ℕ) (P : F1JetSym N) :
    f1JetOfCoeffs N (fun k => f1JetCoeff N k P) = P := by
  ext d y p
  unfold f1JetOfCoeffs f1JetCoeff
  have hdeg : (coefficientPolynomial N (P d y p)).natDegree < N + 1 := by
    by_cases hz : coefficientPolynomial N (P d y p) = 0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (coefficientPolynomial_degree_lt N _)
  have hsum : coefficientPolynomial N (P d y p) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((coefficientPolynomial N (P d y p)).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial N (P d y p)) (N + 1) hdeg]
    refine Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
  conv_rhs => rw [← coefficientPolynomial_represents N (P d y p), hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Algebra.smul_def]
  rfl

private theorem vertexPrincipalAnalytic {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : AnalyticOnNhd ℂ (f1Principal 0 P) U := by
  have he : f1Principal 0 P = f1Piece (f1ToDrop 0 P) 0 := by
    funext q
    change P 0 q.1 q.2 = P (0 - ((0 : ℕ) : ℤ)) q.1 q.2
    rw [Nat.cast_zero,sub_zero]
  rw [he]
  exact (hP.2.2.2.1 0).1

private abbrev PhaseIndex := Fin 3 ⊕ Fin 3

private def phaseAsCoordinates (q : F1PhasePt) : PhaseIndex → ℂ :=
  Sum.elim q.1 q.2

private def phaseOfCoordinates (w : PhaseIndex → ℂ) : F1PhasePt :=
  ((fun i => w (Sum.inl i)),(fun i => w (Sum.inr i)))

private theorem phaseAsCoordinates_analytic (q : F1PhasePt) : AnalyticAt ℂ phaseAsCoordinates q := by
  let y (i : Fin 3) : F1Coord →L[ℂ] ℂ := ContinuousLinearMap.proj i
  apply AnalyticAt.pi
  intro r
  cases r with
  | inl i => exact ((y i).analyticAt _).comp analyticAt_fst
  | inr i => exact ((y i).analyticAt _).comp analyticAt_snd

private theorem phaseOfCoordinates_analytic (w : PhaseIndex → ℂ) :
    AnalyticAt ℂ phaseOfCoordinates w := by
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) (Sum.inl i : PhaseIndex)).analyticAt w
  · apply AnalyticAt.pi
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) (Sum.inr i : PhaseIndex)).analyticAt w

private theorem phaseCoordinates_roundTrip (q : F1PhasePt) :
    phaseOfCoordinates (phaseAsCoordinates q) = q := by
  apply Prod.ext <;> funext a <;> rfl

private theorem finiteSeriesAnalytic {N : ℕ} {U : Set F1PhasePt} {P : F1JetSym N}
    (hP : ∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k P)) {q : F1PhasePt} (hq : q ∈ U) :
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => ∑ k ∈ Finset.range (N+1),
      x.1 ^ k * f1Principal 0 (f1JetCoeff N k P) x.2) (0,q) := by
  refine Finset.analyticAt_fun_sum _ fun k hk => ?_
  have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hs : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (0,q) := analyticAt_snd
  have hAdd : AnalyticAt ℂ (f1Principal 0 (f1JetCoeff N k P) ∘ fun x : ℂ × F1PhasePt => x.2)
      (0,q) := (vertexPrincipalAnalytic (hP k hn) q hq).comp hs
  exact (analyticAt_fst.pow k).fun_mul hAdd

private theorem finiteSeriesJet (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) (N : ℕ) (P : F1JetSym N) (q : F1PhasePt) :
    jetTrunc N (fun a => ∑ k ∈ Finset.range (N+1), a ^ k *
      f1Principal 0 (f1JetCoeff N k P) q) = f1JetPrincipal N 0 P q := by
  obtain ⟨_,_,hConst,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  have ho (k : ℕ) : AnalyticAt ℂ (fun a : ℂ => a ^ k) 0 := analyticAt_id.pow k
  rw [hSum N (Finset.range (N+1)) (fun k a => a^k * f1Principal 0 (f1JetCoeff N k P) q)
    (fun k _ => (ho k).fun_mul analyticAt_const)]
  unfold f1JetPrincipal
  conv_rhs => rw [← vertexOfCoeffs N P]
  unfold f1JetOfCoeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  have hC : AnalyticAt ℂ (fun _ : ℂ => f1Principal 0 (f1JetCoeff N k P) q) 0 :=
    analyticAt_const
  rw [hMul N (ho k) hC,hConst N,hPow.2.2.2.2.2.1,Algebra.smul_def,mul_comm]
  rfl

private theorem finiteOuterCongruence (hComp : T_6_jet_multivariate_comp_outer)
    (hCal : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    (F G : ℂ × F1PhasePt → ℂ) (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0)
    (hF : AnalyticAt ℂ F (0,Y 0)) (hG : AnalyticAt ℂ G (0,Y 0))
    (hEq : ∀ᶠ w in 𝓝 (Y 0), jetTrunc N (fun a => F (a,w)) = jetTrunc N (fun a => G (a,w))) :
    jetTrunc N (fun a => F (a,Y a)) = jetTrunc N (fun a => G (a,Y a)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hCoeff,_,_⟩ := hCal.1
  exact hComp F1PhasePt N F G Y hY hF hG (hEq.mono fun _ hw => (hCoeff N _ _).1 hw)

set_option maxHeartbeats 1050000 in
theorem S_9_7_old_frame_vertex_principal_composition_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) (hPow : T_5_ft13_defect_and_constant_v1)
    (hOuter : T_6_jet_multivariate_comp_outer) (hInner : T_6_jet_multivariate_comp_congruent) :
    T_9_7_old_frame_vertex_principal_composition_v1 := by
  intro N U W q w Zi ZiInv Zj raw normalized Vi Vj B r Q bare Qj Qi Pout series
    hU hW hq hw hZ0 hInv0 hRaw0 hJ0 hN0 hZa hIa hRawA hJA hNA hUndo hQ hQj hQi hRight hBare hLeft hSquare
  let X := fun a => ZiInv a q
  let Y := fun a => raw a (X a)
  let L := fun a => Zj a (Y a)
  let R := fun a => normalized a q
  let rawJ := fun x : ℂ × F1PhasePt => raw x.1 x.2
  let ZJJ := fun x : ℂ × F1PhasePt => Zj x.1 x.2
  let normJ := fun x : ℂ × F1PhasePt => normalized x.1 x.2
  have hX0 : X 0 = q := hInv0
  have hY0 : Y 0 = w := by unfold Y; rw [hX0,hRaw0]
  have hL0 : L 0 = w := by unfold L; rw [hY0,hJ0]
  have hLine : AnalyticAt ℂ (fun a : ℂ => (a,q)) 0 := analyticAt_id.prod analyticAt_const
  have hX : AnalyticAt ℂ X 0 := hIa.comp (f := fun a : ℂ => (a,q)) hLine
  have hXI : AnalyticAt ℂ (fun a : ℂ => (a,X a)) 0 := analyticAt_id.prod hX
  have hY : AnalyticAt ℂ Y 0 := hRawA.comp_of_eq hXI (Prod.ext rfl hX0)
  have hYI : AnalyticAt ℂ (fun a : ℂ => (a,Y a)) 0 := analyticAt_id.prod hY
  have hL : AnalyticAt ℂ L 0 := hJA.comp_of_eq hYI (Prod.ext rfl hY0)
  have hR : AnalyticAt ℂ R 0 := hNA.comp (f := fun a : ℂ => (a,q)) hLine
  have hXiS : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => series Qi x.1 x.2) (0,q) :=
    finiteSeriesAnalytic hQi hq
  have hJwS : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => series Qj x.1 x.2) (0,w) :=
    finiteSeriesAnalytic hQj hw
  have hQwS : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => series Q x.1 x.2) (0,w) :=
    finiteSeriesAnalytic hQ hw
  have hJs : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => series Qj x.1 (raw x.1 x.2)) (0,q) :=
    hJwS.comp_of_eq (analyticAt_fst.prod hRawA) (Prod.ext rfl hRaw0)
  have hQs : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => series Q x.1 (Zj x.1 x.2)) (0,w) :=
    hQwS.comp_of_eq (analyticAt_fst.prod hJA) (Prod.ext rfl hJ0)
  have hNearU : ∀ᶠ x in 𝓝 q, x ∈ U := hU.mem_nhds hq
  have hNearW : ∀ᶠ x in 𝓝 w, x ∈ W := hW.mem_nhds hw
  have hA1 := finiteOuterCongruence hOuter hCal N (fun x => series Qi x.1 x.2)
    (fun x => series Qj x.1 (raw x.1 x.2)) X hX
    (by rw [hX0]; exact hXiS) (by rw [hX0]; exact hJs)
    (by rw [hX0]; exact hNearU.mono fun u hu => (finiteSeriesJet hCal hPow N Qi u).trans (hBare u hu))
  have hA2 := finiteOuterCongruence hOuter hCal N (fun x => series Qj x.1 x.2)
    (fun x => series Q x.1 (Zj x.1 x.2)) Y hY
    (by rw [hY0]; exact hJwS) (by rw [hY0]; exact hQs)
    (by rw [hY0]; exact hNearW.mono fun u hu => (finiteSeriesJet hCal hPow N Qj u).trans (hRight u hu))
  let next := fun x : ℂ × F1PhasePt => Zj x.1 (raw x.1 x.2)
  let via := fun x : ℂ × F1PhasePt => normalized x.1 (Zi x.1 x.2)
  have hNext : AnalyticAt ℂ next (0,q) :=
    hJA.comp_of_eq (analyticAt_fst.prod hRawA) (Prod.ext rfl hRaw0)
  have hVia : AnalyticAt ℂ via (0,q) :=
    hNA.comp_of_eq (analyticAt_fst.prod hZa) (Prod.ext rfl hZ0)
  have hCoord (r : PhaseIndex) :
      jetTrunc N (fun a => phaseAsCoordinates (L a) r) =
        jetTrunc N (fun a => phaseAsCoordinates (R a) r) := by
    let pr := fun z : F1PhasePt => phaseAsCoordinates z r
    have hPrA (z : F1PhasePt) : AnalyticAt ℂ pr z := by
      let clm : (PhaseIndex → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj r
      exact (clm.analyticAt (phaseAsCoordinates z)).comp (phaseAsCoordinates_analytic z)
    have hHe : ∀ᶠ u in 𝓝 q,
        jetTrunc N (fun a => pr (next (a,u))) = jetTrunc N (fun a => pr (via (a,u))) := by
      filter_upwards [hSquare] with u hu
      cases r with
      | inl l => exact (hu l).1
      | inr l => exact (hu l).2
    have hA := finiteOuterCongruence hOuter hCal N (fun x => pr (next x))
      (fun x => pr (via x)) X hX
      (by rw [hX0]; exact (hPrA _).comp hNext)
      (by rw [hX0]; exact (hPrA _).comp hVia) (by rw [hX0]; exact hHe)
    refine hA.trans (hCal.1.2.1 N ?_)
    filter_upwards [hUndo] with a ha
    change pr (normalized a (Zi a (ZiInv a q))) = pr (normalized a q)
    rw [ha]
  let L' := fun a => phaseAsCoordinates (L a)
  let R' := fun a => phaseAsCoordinates (R a)
  have hL' : AnalyticAt ℂ L' 0 := (phaseAsCoordinates_analytic (L 0)).comp hL
  have hR' : AnalyticAt ℂ R' 0 := (phaseAsCoordinates_analytic (R 0)).comp hR
  have hL'0 : L' 0 = phaseAsCoordinates w := congrArg phaseAsCoordinates hL0
  let test := fun x : ℂ × (PhaseIndex → ℂ) => series Q x.1 (phaseOfCoordinates x.2)
  have hTest : AnalyticAt ℂ test (0, L' 0) := by
    have he : phaseOfCoordinates (L' 0) = w := by rw [hL'0,phaseCoordinates_roundTrip]
    have hT : AnalyticAt ℂ (fun x : ℂ × (PhaseIndex → ℂ) => (x.1,phaseOfCoordinates x.2)) (0,L' 0) := by
      have hS : AnalyticAt ℂ (fun x : ℂ × (PhaseIndex → ℂ) => x.2) (0,L' 0) := analyticAt_snd
      have hP : AnalyticAt ℂ (phaseOfCoordinates ∘ fun x : ℂ × (PhaseIndex → ℂ) => x.2) (0,L' 0) :=
        (phaseOfCoordinates_analytic (L' 0)).comp
          (f := fun x : ℂ × (PhaseIndex → ℂ) => x.2) hS
      exact analyticAt_fst.prod hP
    exact hQwS.comp_of_eq hT (Prod.ext rfl he)
  have hv : jetTruncVec N L' = jetTruncVec N R' := funext hCoord
  have hf := hInner PhaseIndex N test test L' R' hL' hR' hTest hTest
    (Filter.Eventually.of_forall fun _ => rfl) hv
  have hAR : jetTrunc N (fun a => series Q a (L a)) =
      jetTrunc N (fun a => series Q a (R a)) := by
    simpa only [test,L',R',phaseCoordinates_roundTrip] using hf
  exact hLeft.trans (hA1.trans (hA2.trans hAR))

end ProjectiveTwistorEinsteinGerms.Cards

end

