module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_fundamental_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem vertexFundTaylorProduct (hCal : T_5_ft14_step_jet_calculus_v1)
    (hCoef : T_6_jet_coeff_trunc_formula) (hCoefMul : T_5_jet_coeff_mul)
    (n : ℕ) (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ampTaylorCoeff (fun ε => f ε * g ε) n =
      ∑ r ∈ Finset.range (n+1), ampTaylorCoeff f r * ampTaylorCoeff g (n-r) := by
  have hMul := hCal.1.2.2.2.2.2.2.1
  have h := congrArg (fun a => jetCoeff n a n) (hMul n hf hg)
  rw [hCoefMul n _ _ n le_rfl, hCoef n _ n, ite_eq_left le_rfl] at h
  refine h.trans (Finset.sum_congr rfl fun r hr => ?_)
  have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [hCoef n _ r, hCoef n _ (n-r), ite_eq_left hrn, ite_eq_left (Nat.sub_le _ _)]

private theorem vertexFundTaylorShift (hCal : T_5_ft14_step_jet_calculus_v1)
    (hCoef : T_6_jet_coeff_trunc_formula) (hCoefMul : T_5_jet_coeff_mul)
    (hBasic : T_5_jet_coeff_basic) (hId : ∀ M : ℕ, jetTrunc M (fun ε : ℂ => ε) = parameter M)
    (n : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ampTaylorCoeff (fun ε => ε * f ε) (n+1) = ampTaylorCoeff f n := by
  have hMul := hCal.1.2.2.2.2.2.2.1
  have h := congrArg (fun a => jetCoeff (n+1) a (n+1)) (hMul (n+1) analyticAt_id hf)
  change jetCoeff (n+1) (jetTrunc (n+1) (fun ε => ε * f ε)) (n+1) =
    jetCoeff (n+1) (jetTrunc (n+1) (fun ε : ℂ => ε) * jetTrunc (n+1) f) (n+1) at h
  rw [hId, hCoef (n+1) _ (n+1), ite_eq_left le_rfl, hCoefMul (n+1) _ _ (n+1) le_rfl] at h
  rw [Finset.sum_eq_single 1] at h
  · rw [← pow_one (parameter (n+1)), (hBasic (n+1)).2.2.2.2.1 1 1 (Nat.succ_le_succ (Nat.zero_le _)),
      ite_eq_left rfl, one_mul, Nat.add_sub_cancel, hCoef (n+1) _ n, ite_eq_left (Nat.le_succ n)] at h
    exact h
  · intro r _ hr
    rw [← pow_one (parameter (n+1)), (hBasic (n+1)).2.2.2.2.1 1 r (Nat.succ_le_succ (Nat.zero_le _)),
      ite_eq_right hr, zero_mul]
  · intro hm
    exact (hm (Finset.mem_range.mpr (by omega))).elim

private theorem vertexFundTaylorDeriv (n : ℕ) (f : ℂ → ℂ) :
    ampTaylorCoeff (deriv f) n = (n+1 : ℕ) * ampTaylorCoeff f (n+1) := by
  simp only [ampTaylorCoeff, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, smul_eq_mul]
  have hFac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hN : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hFac,hN]

private theorem vertexFundPoissonGerm (U : Set F1PhasePt) (hU : IsOpen U)
    {f g F G : F1PhasePt → ℂ} (hF : EqOn f F U) (hG : EqOn g G U) :
    EqOn (f1Poisson f g) (f1Poisson F G) U := by
  intro q hq
  have hNear : ∀ᶠ x in 𝓝 q, x ∈ U := hU.mem_nhds hq
  have h₁ : f =ᶠ[𝓝 q] F := hNear.mono fun _ hx => hF hx
  have h₂ : g =ᶠ[𝓝 q] G := hNear.mono fun _ hx => hG hx
  simp only [f1Poisson, f1DP, f1DY, h₁.fderiv_eq, h₂.fderiv_eq]

private theorem vertexFundTaylorPoisson (hCal : T_5_ft14_step_jet_calculus_v1)
    (hCoef : T_6_jet_coeff_trunc_formula) (hCoefMul : T_5_jet_coeff_mul)
    (hSpatial : T_6_amp_coeff_spatial_deriv) (U : Set F1PhasePt) (ρ : ℝ)
    (hU : IsOpen U) (hρ : 0 < ρ) (K A : ℂ × F1PhasePt → ℂ)
    (hK : AnalyticOnNhd ℂ K (ball (0 : ℂ) ρ ×ˢ U))
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ ×ˢ U)) (q : F1PhasePt) (hq : q ∈ U) :
    let Kc := fun n z => ampTaylorCoeff (fun ε => K (ε,z)) n
    let Ac := fun n z => ampTaylorCoeff (fun ε => A (ε,z)) n
    AnalyticAt ℂ (fun ε => f1Poisson (fun z => K (ε,z)) (fun z => A (ε,z)) q) 0 ∧
      ∀ n, ampTaylorCoeff (fun ε => f1Poisson (fun z => K (ε,z)) (fun z => A (ε,z)) q) n =
        ∑ r ∈ Finset.range (n+1), f1Poisson (Kc r) (Ac (n-r)) q := by
  intro Kc Ac
  have haK := hK (0,q) ⟨mem_ball_self hρ,hq⟩
  have haA := hA (0,q) ⟨mem_ball_self hρ,hq⟩
  have hAnal (F : ℂ × F1PhasePt → ℂ) (hF : AnalyticAt ℂ F (0,q)) (v : F1PhasePt) :
      AnalyticAt ℂ (fun ε => fderiv ℂ (fun z => F (ε,z)) q v) 0 := by
    have hPath : AnalyticAt ℂ (fun ε : ℂ => (ε,q)) 0 := analyticAt_id.prod analyticAt_const
    refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),v)).analyticAt _).comp
      (hF.fderiv.comp (f := fun ε : ℂ => (ε,q)) hPath)).congr ?_
    filter_upwards [hPath.continuousAt.eventually hF.eventually_analyticAt] with ε hε
    have hLine : HasFDerivAt (fun z : F1PhasePt => (ε,z)) (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) q :=
      (hasFDerivAt_const ε q).prodMk (hasFDerivAt_id q)
    exact (congrArg (fun D : F1PhasePt →L[ℂ] ℂ => D v) ((hε.differentiableAt.hasFDerivAt.comp q hLine).fderiv)).symm
  have hD (F : ℂ × F1PhasePt → ℂ) (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ ×ˢ U))
      (n : ℕ) (v : F1PhasePt) :
      ampTaylorCoeff (fun ε => fderiv ℂ (fun z => F (ε,z)) q v) n =
        fderiv ℂ (fun z => ampTaylorCoeff (fun ε => F (ε,z)) n) q v := by
    have h := (hSpatial F1PhasePt U ρ F hU hρ hF).2 n 1 q hq (fun _ => v)
    simpa only [iteratedFDeriv_one_apply] using h.symm
  let F := fun (i : Fin 3) ε => f1DP i (fun z => K (ε,z)) q * f1DY i (fun z => A (ε,z)) q
  let G := fun (i : Fin 3) ε => f1DY i (fun z => K (ε,z)) q * f1DP i (fun z => A (ε,z)) q
  have hF (i : Fin 3) : AnalyticAt ℂ (F i) 0 :=
    (hAnal K haK (0,Pi.single i 1)).fun_mul (hAnal A haA (Pi.single i 1,0))
  have hG (i : Fin 3) : AnalyticAt ℂ (G i) 0 :=
    (hAnal K haK (Pi.single i 1,0)).fun_mul (hAnal A haA (0,Pi.single i 1))
  have hTerm (i : Fin 3) : AnalyticAt ℂ (fun ε => F i ε - G i ε) 0 := (hF i).fun_sub (hG i)
  refine ⟨Finset.analyticAt_fun_sum Finset.univ (fun i _ => hTerm i), fun n => ?_⟩
  have hConvF (i : Fin 3) :
      ampTaylorCoeff (F i) n =
        ∑ r ∈ Finset.range (n+1), f1DP i (Kc r) q * f1DY i (Ac (n-r)) q := by
    unfold F
    refine (vertexFundTaylorProduct hCal hCoef hCoefMul n _ _
      (hAnal K haK (0,Pi.single i 1)) (hAnal A haA (Pi.single i 1,0))).trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg₂ (· * ·) (hD K hK r (0,Pi.single i 1)) (hD A hA (n-r) (Pi.single i 1,0))
  have hConvG (i : Fin 3) :
      ampTaylorCoeff (G i) n =
        ∑ r ∈ Finset.range (n+1), f1DY i (Kc r) q * f1DP i (Ac (n-r)) q := by
    unfold G
    refine (vertexFundTaylorProduct hCal hCoef hCoefMul n _ _
      (hAnal K haK (Pi.single i 1,0)) (hAnal A haA (0,Pi.single i 1))).trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg₂ (· * ·) (hD K hK r (Pi.single i 1,0)) (hD A hA (n-r) (0,Pi.single i 1))
  obtain ⟨_,_,_,_,_,_,_,_,hSub,hSum,_⟩ := hCal.1
  have hS := congrArg (fun a => jetCoeff n a n) (hSum n Finset.univ (fun i ε => F i ε - G i ε)
      (fun i _ => hTerm i))
  have hSumCoeff (s : Finset (Fin 3)) (f : Fin 3 → JetAlgebra n) :
      jetCoeff n (∑ i ∈ s, f i) n = ∑ i ∈ s, jetCoeff n (f i) n := by
    simp only [jetCoeff,map_sum,Polynomial.finsetSum_coeff]
  change ampTaylorCoeff (fun ε => ∑ i : Fin 3, (F i ε - G i ε)) n = _
  rw [hCoef n _ n, ite_eq_left le_rfl, hSumCoeff] at hS
  refine hS.trans ?_
  unfold f1Poisson
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hSub n (hF i) (hG i)]
  unfold jetCoeff
  rw [map_sub,Polynomial.coeff_sub]
  change jetCoeff n (jetTrunc n (F i)) n - jetCoeff n (jetTrunc n (G i)) n = _
  rw [hCoef n _ n, hCoef n _ n, ite_eq_left le_rfl, hConvF i, hConvG i, Finset.sum_sub_distrib]
  simp only [ite_eq_left le_rfl]

set_option maxHeartbeats 1000000 in
theorem S_9_7_finite_vertex_fundamental_principal_v1_v1
    (hFund : T_f_7_fund_unit_v1) (hF1 : T_f_1_local_model_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hCoef : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    (hCoefMul : T_5_jet_coeff_mul) (hPower : T_5_ft13_defect_and_constant_v1) :
    T_9_7_finite_vertex_fundamental_principal_v1 := by
  intro N U ρ K A P0 b T hρ hU hConic hK hA hHom hP0 h0 hODE
  let Kc := fun n (q : F1PhasePt) => ampTaylorCoeff (fun ε => K (ε,q)) n
  let Ac := fun n (q : F1PhasePt) => ampTaylorCoeff (fun ε => A (ε,q)) n
  have hKc (r : ℕ) : AnalyticOnNhd ℂ (Kc r) U :=
    (hSpatial F1PhasePt U ρ K hU hρ hK).1 r
  have hKhom (r : ℕ) : f1IsHomog 1 U (Kc r) := by
    intro q hq c hc
    have hEq : (fun ε => K (ε,(q.1,c • q.2))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => c * K (ε,q) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with ε he
      simpa only [zpow_one] using hHom ε he q hq c hc
    unfold Kc ampTaylorCoeff
    rw [hEq.iteratedDeriv_eq r, iteratedDeriv_const_mul_field]
    simp only [smul_eq_mul, zpow_one]
    ring
  have hToOf (P : F1DropSym) : f1ToDrop 1 (f1OfDrop 1 P) = P := by
    funext r y p
    unfold f1ToDrop f1OfDrop
    have hle : 1 - (r : ℤ) ≤ 1 := by omega
    have he : (1 - (1 - (r : ℤ))).toNat = r := by omega
    rw [ite_eq_left hle,he]
  have hLift (r : ℕ) := hF1.2.2.2.1 U (Kc r) hU hConic (hKc r) (hKhom r)
  have hBan (r : ℕ) : f1ZIsAnalytic 1 U (b r) := by
    refine ⟨fun d hd q _ => ?_,?_⟩
    · simp [b,f1OfDrop,not_le.mpr hd]
    · change f1DropIsAnalytic 1 U (f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (Kc r))))
      rw [hToOf]
      exact (hLift r).1
  have hSkew (r : ℕ) : f1ZEqOn U (f1ZAdjoint 1 (b r)) (f1ZSmul (-1) (b r)) := by
    intro d q hq
    change f1OfDrop 1 (f1DropAdjoint (f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (Kc r))))) d q.1 q.2 =
      (-1 : ℂ) * f1OfDrop 1 (f1SkewLift (Kc r)) d q.1 q.2
    rw [hToOf]
    by_cases hd : d ≤ 1
    · simpa only [f1OfDrop, hd, ite_true, neg_one_mul] using (hLift r).2.2 ((1-d).toNat) q hq
    · simp [f1OfDrop,hd]
  have hPrincipal (r : ℕ) : EqOn (f1Principal 1 (b r)) (Kc r) U := by
    intro q hq
    simpa only [b, f1Principal, f1OfDrop, le_refl, ite_true, sub_self, Int.toNat_zero] using (hLift r).2.1 q hq
  have hTaylor (n : ℕ) (hn : n < N) (q : F1PhasePt) (hq : q ∈ U) :
      Ac (n+1) q = (((n+1 : ℕ) : ℂ))⁻¹ *
        ∑ j ∈ Finset.range (n+1), f1Poisson (Kc j) (Ac (n-j)) q := by
    have hPoisson := vertexFundTaylorPoisson hCal hCoef hCoefMul hSpatial U ρ hU hρ K A hK hA q hq
    have hAa : AnalyticAt ℂ (fun a => A (a,q)) 0 :=
      (hA (0,q) ⟨mem_ball_self hρ,hq⟩).comp (f := fun ε : ℂ => (ε,q))
        (analyticAt_id.prod analyticAt_const)
    have hEq := congrArg (fun a => jetCoeff N a (n+1)) (hODE q hq)
    have hn' : n+1 ≤ N := Nat.succ_le_of_lt hn
    rw [hCoef N _ _ , hCoef N _ _, ite_eq_left hn', ite_eq_left hn',
      vertexFundTaylorShift hCal hCoef hCoefMul hBasic hPower.2.2.2.2.1 n _ hAa.deriv,
      vertexFundTaylorShift hCal hCoef hCoefMul hBasic hPower.2.2.2.2.1 n _ hPoisson.1,
      vertexFundTaylorDeriv, hPoisson.2] at hEq
    have hNe : (((n+1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    unfold Ac
    rw [← hEq, ← mul_assoc, inv_mul_cancel₀ hNe, one_mul]
  obtain ⟨g,hg₀,hgStep,_,hgEq⟩ :=
    hFund.2.2.2.2.2.2 N U 0 b P0 hU hConic hBan hSkew hP0
  have hg (n : ℕ) (hn : n ≤ N) : EqOn (f1Principal 0 (g n)) (Ac n) U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq
      cases n with
      | zero =>
        rw [hg₀, ← h0 q hq]
        simp [Ac,ampTaylorCoeff]
      | succ m =>
        rw [hgStep m, hTaylor m (Nat.lt_of_succ_le hn) q hq]
        change _ * (∑ r ∈ Finset.range (m+1), f1Principal (1+0-1) (f1ZComm 1 0 (b r) (g (m-r))) q) =
          _ * _
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hComm := (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 U 1 0 (b r) (g (m-r))).2 q hq
        exact hComm.trans (vertexFundPoissonGerm U hU (hPrincipal r)
          (ih (m-r) (by omega) (by omega)) hq)
  intro q hq
  change f1JetAd N N 0 T (f1JetAdjoint N N T)
    (f1JetOfCoeffs N (fun r => if r = 0 then P0 else f1ZZero)) 0 q.1 q.2 = _
  rw [hgEq 0 q hq]
  unfold f1JetOfCoeffs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hTaylorPoly,_⟩ := hCal.2.1
  refine Eq.trans ?_ (hTaylorPoly N (fun ε => A (ε,q)))
  obtain ⟨_,_,hConst,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  refine Eq.trans ?_ (hSum N (Finset.range (N+1)) (fun r ε => Ac r q * ε ^ r)
    (fun r _ => analyticAt_const.fun_mul (analyticAt_id.pow r))).symm
  refine Finset.sum_congr rfl fun r hr => ?_
  have hPow : AnalyticAt ℂ (fun ε : ℂ => ε ^ r) 0 := analyticAt_id.pow r
  rw [hMul N analyticAt_const hPow, hConst, hPower.2.2.2.2.2.1]
  exact (congrArg (· • parameter N ^ r)
    (hg r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) hq)).trans (Algebra.smul_def _ _)

end ProjectiveTwistorEinsteinGerms.Cards

end
