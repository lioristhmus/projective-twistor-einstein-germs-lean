module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_finite_hamiltonian_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_jets_from_left_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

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

private theorem clockRescaleCongruent (hR : T_6_jet_trunc_remainder)
    (hQR : T_6_jet_trunc_of_remainder) (hCal : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : jetTrunc N f = jetTrunc N g) (t : ℂ) :
    jetTrunc N (fun ε => f (t*ε)) = jetTrunc N (fun ε => g (t*ε)) := by
  let D := fun ε => f ε - g ε
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hZero := hCal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDz : jetTrunc N D = 0 := by
    change jetTrunc N (fun ε => f ε - g ε) = 0
    rw [hSub N hf hg, h, sub_self]
  have hP : jetTruncPoly N D = 0 := by
    unfold jetTruncPoly
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [(hZero N D).mp hDz k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), map_zero, zero_mul]
  obtain ⟨R, hRa, hRe⟩ := hR N D (hf.fun_sub hg)
  have hScale : AnalyticAt ℂ (fun ε : ℂ => t * ε) 0 := analyticAt_const.fun_mul analyticAt_id
  have hSc0 : t * (0 : ℂ) = 0 := mul_zero _
  let Q := fun ε => t ^ (N + 1) * R (t * ε)
  have hQA : AnalyticAt ℂ Q 0 :=
    analyticAt_const.fun_mul (hRa.comp_of_eq hScale hSc0)
  have hF : AnalyticAt ℂ (fun ε => f (t * ε)) 0 := hf.comp_of_eq hScale hSc0
  have hG : AnalyticAt ℂ (fun ε => g (t * ε)) 0 := hg.comp_of_eq hScale hSc0
  have hQ : jetTrunc N (fun ε => f (t * ε) - g (t * ε)) = 0 := by
    have hEq : ∀ ε : ℂ, f (t * ε) - g (t * ε) =
        (0 : Polynomial ℂ).eval ε + ε ^ (N + 1) * Q ε := by
      intro ε
      change D (t * ε) = _
      rw [hRe, hP, Polynomial.eval_zero, Polynomial.eval_zero, zero_add, zero_add, mul_pow]
      dsimp [Q]
      ring
    rw [hQR N _ Q 0 hQA (Filter.Eventually.of_forall hEq), map_zero]
  rw [hSub N hF hG] at hQ
  exact sub_eq_zero.mp hQ

private theorem clockVelocityCongruent (hR : T_6_jet_trunc_remainder)
    (hQR : T_6_jet_trunc_of_remainder) (hCal : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : jetTrunc N f = jetTrunc N g) (t : ℂ) :
    jetTrunc N (fun ε => ε * deriv f (t*ε)) =
      jetTrunc N (fun ε => ε * deriv g (t*ε)) := by
  let F := fun p : ℂ × ℂ => f (p.2 * p.1)
  let G := fun p : ℂ × ℂ => g (p.2 * p.1)
  have hmul : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 * p.1) (0,t) :=
    analyticAt_snd.fun_mul analyticAt_fst
  have hF : AnalyticAt ℂ F (0,t) := hf.comp_of_eq hmul (mul_zero _)
  have hG : AnalyticAt ℂ G (0,t) := hg.comp_of_eq hmul (mul_zero _)
  have hEq : ∀ᶠ s in 𝓝 t, jetTrunc N (fun ε => F (ε,s)) = jetTrunc N (fun ε => G (ε,s)) :=
    .of_forall fun s => clockRescaleCongruent hR hQR hCal N f g hf hg h s
  obtain ⟨_,_,_,hDer,_,_,_,_,_,_,_,_⟩ := hCal.2.1
  have hVal := hDer N hF hG hEq
  have hChain (v : ℂ → ℂ) (hv : AnalyticAt ℂ v 0) :
      (fun ε => deriv (fun s => v (s*ε)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ε * deriv v (t*ε) := by
    have hs : AnalyticAt ℂ (fun ε : ℂ => t * ε) 0 := analyticAt_const.fun_mul analyticAt_id
    have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ v (t * ε) :=
      hs.continuousAt.eventually (show ∀ᶠ x in 𝓝 (t * 0), AnalyticAt ℂ v x by
        rw [mul_zero]
        exact hv.eventually_analyticAt)
    filter_upwards [hNear] with ε he
    have hTime := (hasDerivAt_id t).mul_const ε
    have hv' := he.differentiableAt.hasDerivAt
    exact ((hv'.comp t hTime).deriv).trans (by rw [one_mul, mul_comm])
  exact (hCal.1.2.1 N (hChain f hf)).symm.trans (hVal.trans (hCal.1.2.1 N (hChain g hg)))

set_option maxHeartbeats 1000000 in
theorem S_9_7_adjacent_finite_hamiltonian_clock_v1_v1
    (hInv : T_6_3_inverse_jets_from_left_germs) (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1)
    (hR : T_6_jet_trunc_remainder) (hQR : T_6_jet_trunc_of_remainder) :
    T_9_7_adjacent_finite_hamiltonian_clock_v1 := by
  intro N F G I J q hF₀ hG₀ hFa hGa hIa hJa hIL hJL hJet H t
  let qv := phaseAsCoordinates q
  let σ := fun x : ℂ × (PhaseIndex → ℂ) => (x.1,phaseOfCoordinates x.2)
  let pack := fun (L : ℂ × F1PhasePt → F1PhasePt) x => phaseAsCoordinates (L (σ x))
  have hσ₀ : σ (0,qv) = (0,q) := rfl
  have hPr2 : AnalyticAt ℂ (fun x : ℂ × (PhaseIndex → ℂ) => x.2) ((0 : ℂ),qv) :=
    analyticAt_snd
  have hUnpack : AnalyticAt ℂ (fun x : ℂ × (PhaseIndex → ℂ) => phaseOfCoordinates x.2) ((0 : ℂ),qv) :=
    (phaseOfCoordinates_analytic qv).comp_of_eq hPr2 rfl
  have hσ : AnalyticAt ℂ σ (0,qv) := analyticAt_fst.prod hUnpack
  have hPack (L : ℂ × F1PhasePt → F1PhasePt) (ha : AnalyticAt ℂ L (0,q)) :
      AnalyticAt ℂ (pack L) (0,qv) :=
    (phaseAsCoordinates_analytic _).comp (ha.comp_of_eq hσ hσ₀)
  have hInv₀ (L K : ℂ × F1PhasePt → F1PhasePt)
      (hL : L (0,q) = q) (hK : ∀ᶠ p in 𝓝 ((0 : ℂ),q), K (p.1,L p) = p.2) :
      K (0,q) = q := by
    have h := hK.self_of_nhds
    rw [hL] at h
    exact h
  have hI₀ := hInv₀ F I hF₀ hIL
  have hJ₀ := hInv₀ G J hG₀ hJL
  have hLift (L K : ℂ × F1PhasePt → F1PhasePt)
      (hK : ∀ᶠ p in 𝓝 ((0 : ℂ),q), K (p.1,L p) = p.2) :
      ∀ᶠ p in 𝓝 ((0 : ℂ),qv), pack K (p.1,pack L p) = p.2 := by
    have hNear : ∀ᶠ p in 𝓝 ((0 : ℂ),qv), K ((σ p).1,L (σ p)) = (σ p).2 :=
      hσ.continuousAt.tendsto.eventually (by rw [hσ₀]; exact hK)
    filter_upwards [hNear] with p hp
    have he := congrArg phaseAsCoordinates hp
    funext j
    cases j with
    | inl j => exact congrFun he (Sum.inl j)
    | inr j => exact congrFun he (Sum.inr j)
  have hLiftJet : ∀ᶠ w in 𝓝 qv,
      jetTruncVec N (fun ε => pack F (ε,w)) = jetTruncVec N (fun ε => pack G (ε,w)) := by
    have hNear := (phaseOfCoordinates_analytic qv).continuousAt.tendsto.eventually
      (show ∀ᶠ w in 𝓝 (phaseOfCoordinates qv),
        (∀ r : Fin 3, jetTrunc N (fun ε => (F (ε,w)).1 r) = jetTrunc N (fun ε => (G (ε,w)).1 r)) ∧
        (∀ r : Fin 3, jetTrunc N (fun ε => (F (ε,w)).2 r) = jetTrunc N (fun ε => (G (ε,w)).2 r))
        from hJet)
    filter_upwards [hNear] with w hw
    funext j
    cases j with
    | inl j => exact hw.1 j
    | inr j => exact hw.2 j
  have hInvert := (hInv PhaseIndex N (pack F) (pack G) (pack I) (pack J) qv qv
    (congrArg phaseAsCoordinates hF₀) (congrArg phaseAsCoordinates hG₀)
    (hPack F hFa) (hPack G hGa) (hPack I hIa) (hPack J hJa) (hLift F I hIL) (hLift G J hJL)
    hLiftJet).self_of_nhds
  let X := fun ε => phaseAsCoordinates (I (t*ε,q))
  let Y := fun ε => phaseAsCoordinates (J (t*ε,q))
  have ht : AnalyticAt ℂ (fun ε : ℂ => (t*ε,q)) 0 :=
    (analyticAt_const.fun_mul analyticAt_id).prod analyticAt_const
  have ht₀ : (t * (0:ℂ),q) = (0,q) := Prod.ext (mul_zero _) rfl
  have hX : AnalyticAt ℂ X 0 := (phaseAsCoordinates_analytic _).comp (hIa.comp_of_eq ht ht₀)
  have hY : AnalyticAt ℂ Y 0 := (phaseAsCoordinates_analytic _).comp (hJa.comp_of_eq ht ht₀)
  have hX₀ : X 0 = qv := by
    exact (congrArg (phaseAsCoordinates ∘ I) ht₀).trans (congrArg phaseAsCoordinates hI₀)
  let pr (j : PhaseIndex) : (PhaseIndex → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hA (L : ℂ × F1PhasePt → F1PhasePt) (ha : AnalyticAt ℂ L (0,q)) (j : PhaseIndex) :
      AnalyticAt ℂ (fun ε => phaseAsCoordinates (L (ε,q)) j) 0 :=
    ((pr j).analyticAt _).comp ((phaseAsCoordinates_analytic _).comp
      (ha.comp (f := fun ε : ℂ => (ε,q)) (analyticAt_id.prod analyticAt_const)))
  have hXY : jetTruncVec N X = jetTruncVec N Y := by
    funext j
    exact clockRescaleCongruent hR hQR hCal N _ _ (hA I hIa j) (hA J hJa j)
      (congrFun hInvert j) t
  let B := fun (L : ℂ × F1PhasePt → F1PhasePt) (r : Fin 3) (u : ℂ × (PhaseIndex → ℂ)) =>
    (L (t*u.1,phaseOfCoordinates u.2)).2 r
  let V := fun (L : ℂ × F1PhasePt → F1PhasePt) (r : Fin 3) (u : ℂ × (PhaseIndex → ℂ)) =>
    u.1 * (fderiv ℂ L (t*u.1,phaseOfCoordinates u.2) (1,0)).1 r
  let rY (r : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  let rP (r : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hτ : AnalyticAt ℂ (fun u : ℂ × (PhaseIndex → ℂ) => (t*u.1,phaseOfCoordinates u.2)) (0,qv) :=
    (analyticAt_const.fun_mul analyticAt_fst).prod hUnpack
  have hτ₀ : (t * (0:ℂ),phaseOfCoordinates qv) = (0,q) := ht₀
  have hB (L : ℂ × F1PhasePt → F1PhasePt) (ha : AnalyticAt ℂ L (0,q)) (r : Fin 3) :
      AnalyticAt ℂ (B L r) (0,qv) := ((rP r).analyticAt _).comp (ha.comp_of_eq hτ hτ₀)
  have hV (L : ℂ × F1PhasePt → F1PhasePt) (ha : AnalyticAt ℂ L (0,q)) (r : Fin 3) :
      AnalyticAt ℂ (V L r) (0,qv) :=
    analyticAt_fst.fun_mul (((rY r).analyticAt _).comp
      ((((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ),(0 : F1PhasePt))).analyticAt _).comp
        ha.fderiv).comp_of_eq hτ hτ₀))
  have hDeriv (L : ℂ × F1PhasePt → F1PhasePt) (r : Fin 3) (w : F1PhasePt)
      (hw : AnalyticAt ℂ L (0,w)) :
      (fun ε => ε * (fderiv ℂ L (t*ε,w) (1,0)).1 r) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ε * deriv (fun a => (L (a,w)).1 r) (t*ε) := by
    have hPath : AnalyticAt ℂ (fun ε : ℂ => (t*ε,w)) 0 :=
      (analyticAt_const.fun_mul analyticAt_id).prod analyticAt_const
    have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ L (t*ε,w) :=
      hPath.continuousAt.eventually (show ∀ᶠ p in 𝓝 (t*0,w), AnalyticAt ℂ L p by
        rw [mul_zero]
        exact hw.eventually_analyticAt)
    filter_upwards [hNear] with ε he
    have hLine : HasDerivAt (fun a : ℂ => (a,w)) ((1 : ℂ),(0 : F1PhasePt)) (t*ε) :=
      (hasDerivAt_id (t*ε)).prodMk (hasDerivAt_const (t*ε) w)
    have hf := he.differentiableAt.hasFDerivAt.comp_hasDerivAt (t*ε) hLine
    have hDer : deriv (fun a => (L (a,w)).1 r) (t*ε) =
        (fderiv ℂ L (t*ε,w) (1,0)).1 r :=
      ((rY r).hasFDerivAt.comp_hasDerivAt (t*ε) hf).deriv
    exact congrArg (ε * ·) hDer.symm
  have hSpace : ∀ᶠ w in 𝓝 qv,
      let z := phaseOfCoordinates w
      AnalyticAt ℂ F (0,z) ∧ AnalyticAt ℂ G (0,z) ∧
      (∀ r : Fin 3, jetTrunc N (fun ε => (F (ε,z)).1 r) = jetTrunc N (fun ε => (G (ε,z)).1 r)) ∧
      (∀ r : Fin 3, jetTrunc N (fun ε => (F (ε,z)).2 r) = jetTrunc N (fun ε => (G (ε,z)).2 r)) := by
    have hZ : ContinuousAt (fun w : PhaseIndex → ℂ => ((0:ℂ),phaseOfCoordinates w)) qv :=
      continuousAt_const.prodMk (phaseOfCoordinates_analytic qv).continuousAt
    exact (hZ.tendsto.eventually hFa.eventually_analyticAt).and
      ((hZ.tendsto.eventually hGa.eventually_analyticAt).and
        ((phaseOfCoordinates_analytic qv).continuousAt.tendsto.eventually hJet))
  have hJoint (L : ℂ × F1PhasePt → F1PhasePt) {w : PhaseIndex → ℂ}
      (ha : AnalyticAt ℂ L (0,phaseOfCoordinates w)) (pr : F1PhasePt →L[ℂ] ℂ) :
      AnalyticAt ℂ (fun ε => pr (L (ε,phaseOfCoordinates w))) 0 :=
    (pr.analyticAt _).comp (ha.comp (f := fun ε : ℂ => (ε,phaseOfCoordinates w))
      (analyticAt_id.prod analyticAt_const))
  have hBE (r : Fin 3) : ∀ᶠ w in 𝓝 qv,
      jetTrunc N (fun ε => B F r (ε,w)) = jetTrunc N (fun ε => B G r (ε,w)) := by
    filter_upwards [hSpace] with w hw
    exact clockRescaleCongruent hR hQR hCal N _ _ (hJoint F hw.1 (rP r))
      (hJoint G hw.2.1 (rP r)) (hw.2.2.2 r) t
  have hVE (r : Fin 3) : ∀ᶠ w in 𝓝 qv,
      jetTrunc N (fun ε => V F r (ε,w)) = jetTrunc N (fun ε => V G r (ε,w)) := by
    filter_upwards [hSpace] with w hw
    exact (hCal.1.2.1 N (hDeriv F r _ hw.1)).trans
      ((clockVelocityCongruent hR hQR hCal N _ _ (hJoint F hw.1 (rY r))
        (hJoint G hw.2.1 (rY r)) (hw.2.2.1 r) t).trans
          (hCal.1.2.1 N (hDeriv G r _ hw.2.1)).symm)
  obtain ⟨_,_,_,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  have hProduct (r : Fin 3) :
      jetTrunc N (fun ε => B F r (ε,X ε) * V F r (ε,X ε)) =
        jetTrunc N (fun ε => B G r (ε,Y ε) * V G r (ε,Y ε)) :=
    hComp PhaseIndex N (fun u => B F r u * V F r u) (fun u => B G r u * V G r u)
      X Y hX hY
      (by rw [hX₀]; exact (hB F hFa r).fun_mul (hV F hFa r))
      (by rw [hX₀]; exact (hB G hGa r).fun_mul (hV G hGa r))
      (by rw [hX₀]; filter_upwards [hSpace, hBE r,hVE r] with w hw hb hv
          have hτW : AnalyticAt ℂ (fun ε : ℂ => (t*ε,phaseOfCoordinates w)) 0 :=
            (analyticAt_const.fun_mul analyticAt_id).prod analyticAt_const
          have hτW₀ : (t * (0:ℂ),phaseOfCoordinates w) = (0,phaseOfCoordinates w) :=
            Prod.ext (mul_zero _) rfl
          have hP (L : ℂ × F1PhasePt → F1PhasePt) (ha : AnalyticAt ℂ L (0,phaseOfCoordinates w)) :
              AnalyticAt ℂ (fun ε => B L r (ε,w)) 0 :=
            ((rP r).analyticAt _).comp (ha.comp_of_eq hτW hτW₀)
          have hY (L : ℂ × F1PhasePt → F1PhasePt) (ha : AnalyticAt ℂ L (0,phaseOfCoordinates w)) :
              AnalyticAt ℂ (fun ε => V L r (ε,w)) 0 :=
            analyticAt_id.fun_mul (((rY r).analyticAt _).comp
              ((((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ),(0 : F1PhasePt))).analyticAt _).comp
                ha.fderiv).comp_of_eq hτW hτW₀))
          exact (hMul N (hP F hw.1) (hY F hw.1)).trans
            ((congrArg₂ (· * ·) hb hv).trans (hMul N (hP G hw.2.1) (hY G hw.2.1)).symm))
      hXY
  have hY₀ : Y 0 = qv := by
    exact (congrArg (phaseAsCoordinates ∘ J) ht₀).trans (congrArg phaseAsCoordinates hJ₀)
  have hFlowAna (L : ℂ × F1PhasePt → F1PhasePt) (Z : ℂ → PhaseIndex → ℂ)
      (ha : AnalyticAt ℂ L (0,q)) (hZ : AnalyticAt ℂ Z 0) (hZ₀ : Z 0 = qv) (r : Fin 3) :
      AnalyticAt ℂ (fun ε => B L r (ε,Z ε) * V L r (ε,Z ε)) 0 := by
    have hOut : AnalyticAt ℂ (fun w => B L r w * V L r w) (0,Z 0) := by
      rw [hZ₀]
      exact (hB L ha r).fun_mul (hV L ha r)
    exact hOut.comp (f := fun ε : ℂ => (ε,Z ε)) (analyticAt_id.prod hZ)
  have hE := (hSum N Finset.univ (fun r ε => B F r (ε,X ε) * V F r (ε,X ε))
    (fun r _ => hFlowAna F X hFa hX hX₀ r)).trans
    ((Finset.sum_congr rfl (fun r _ => hProduct r)).trans
      (hSum N Finset.univ (fun r ε => B G r (ε,Y ε) * V G r (ε,Y ε))
        (fun r _ => hFlowAna G Y hGa hY hY₀ r)).symm)
  exact hE

end ProjectiveTwistorEinsteinGerms.Cards

end
