module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_skew_clock_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Metric Set
open scoped BigOperators Topology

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

private def clockQ (H : F1PhasePt → ℂ) : F1ZSym := f1OfDrop 1 (f1DropQ0 H)

private theorem clockQ_value (H : F1PhasePt → ℂ) (d : ℤ) (q : F1PhasePt) :
    clockQ H d q.1 q.2 = if d = 1 then H q else 0 := by
  by_cases he : d = 1
  · simp [he,clockQ,f1OfDrop,f1DropQ0]
  · by_cases hd : d ≤ 1
    · have hdrop : (1 - d).toNat ≠ 0 := by omega
      simp [he,hd,hdrop,clockQ,f1OfDrop,f1DropQ0]
    · simp [he,hd,clockQ,f1OfDrop]

private theorem clockSkew_asAdjoint (H : F1PhasePt → ℂ) :
    f1OfDrop 1 (f1SkewLift H) =
      f1ZSmul (1 / 2 : ℂ) (f1ZSub (clockQ H) (f1ZAdjoint 1 (clockQ H))) := by
  have hRead : f1ToDrop 1 (clockQ H) = f1DropQ0 H := by
    funext k y p
    unfold clockQ f1ToDrop f1OfDrop
    have hle : 1 - (k : ℤ) ≤ 1 := by omega
    have he : (1 - (1 - (k : ℤ))).toNat = k := by omega
    rw [ite_eq_left hle,he]
  funext d y p
  unfold f1ZSmul f1ZSub f1ZAdjoint
  rw [hRead]
  by_cases hd : d ≤ 1
  · simp [clockQ,f1OfDrop,hd,f1SkewLift]
  · simp [clockQ,f1OfDrop,hd]

private theorem clockFundCoeffCongr (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (ho : IsOpen U) {b c : ℕ → F1ZSym}
    (he : ∀ k, f1ZEqOn U (b k) (c k)) :
    ∀ k, f1ZEqOn U (f4FiniteFundCoeff b k) (f4FiniteFundCoeff c k) := by
  have hProd := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d q hq
    cases k with
    | zero => simp only [f4FiniteFundCoeff]
    | succ k =>
      simp only [f4FiniteFundCoeff, f1ZSmul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hProd U ho 1 ((k-j : ℕ) : ℤ) _ _ _ _ (he j) (ih (k-j) (by omega)) d q hq

set_option maxHeartbeats 1400000 in
theorem S_9_7_finite_skew_clock_unit_v1_v1
    (hTT : T_f_6_tube_transport_v1) (hF7 : T_f_7_fund_unit_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) : T_9_7_finite_skew_clock_unit_v1 := by
  intro N U r K b V hr ho hc hU hK hHom
  let D := ball (0 : ℂ) r
  let B := fun a => f1OfDrop 1 (f1SkewLift (fun q => K (a,q)))
  let Q := fun a => clockQ (fun q => K (a,q))
  let T := fun n (F : ℂ → F1ZSym) d y p =>
    ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => F a d y p) 0
  let A := fun a => f1ZAdjoint 1 (Q a)
  have h0 : (0 : ℂ) ∈ D := mem_ball_self hr
  have hQ : f4FamilyIsFormalAnalytic 1 D U Q := by
    refine ⟨isOpen_ball,ho,hc,fun a _ d hd q _ => ?_,fun k => ?_⟩
    · change clockQ _ d q.1 q.2 = 0
      rw [clockQ_value,ite_eq_right (ne_of_gt hd)]
    · have he (a : ℂ) (q : F1PhasePt) :
          Q a (1 - (k : ℤ)) q.1 q.2 = if k = 0 then K (a,q) else 0 := by
        rw [show Q a = clockQ (fun q => K (a,q)) from rfl, clockQ_value _ _ q]
        by_cases hk : k = 0
        · subst k; simp
        · have hn : (1 - (k : ℤ)) ≠ 1 := by omega
          rw [ite_eq_right hk,ite_eq_right hn]
      by_cases hk : k = 0
      · refine ⟨?_,fun a ha q hq t ht => ?_⟩
        · rw [show (fun x : ℂ × F1PhasePt => Q x.1 (1 - (k : ℤ)) x.2.1 x.2.2) =
              K from funext fun x => (he x.1 x.2).trans (ite_eq_left hk)]
          exact hK
        · change Q a (1 - (k : ℤ)) (q.1,t • q.2).1 (q.1,t • q.2).2 =
            t ^ (1 - (k : ℤ)) * Q a (1 - (k : ℤ)) q.1 q.2
          rw [he a (q.1,t • q.2), he a q, ite_eq_left hk, ite_eq_left hk, hk, Nat.cast_zero, sub_zero]
          exact hHom a ha q hq t ht
      · refine ⟨?_,fun a _ q _ t _ => ?_⟩
        · rw [show (fun x : ℂ × F1PhasePt => Q x.1 (1 - (k : ℤ)) x.2.1 x.2.2) =
              (fun _ => 0) from funext fun x => (he x.1 x.2).trans (ite_eq_right hk)]
          exact analyticOnNhd_const
        · change Q a (1 - (k : ℤ)) (q.1,t • q.2).1 (q.1,t • q.2).2 =
            t ^ (1 - (k : ℤ)) * Q a (1 - (k : ℤ)) q.1 q.2
          rw [he a (q.1,t • q.2), he a q, ite_eq_right hk, ite_eq_right hk, mul_zero]
  have hQa (d : ℤ) (q : F1PhasePt) (hq : q ∈ U) :
      AnalyticAt ℂ (fun a => Q a d q.1 q.2) 0 := by
    change AnalyticAt ℂ (fun a => clockQ (fun w => K (a,w)) d q.1 q.2) 0
    rw [show (fun a : ℂ => clockQ (fun w => K (a,w)) d q.1 q.2) =
      (fun a => if d = 1 then K (a,q) else 0) from funext fun a => clockQ_value _ _ _]
    split_ifs
    · exact (hK (0,q) ⟨h0,hq⟩).comp (f := fun a : ℂ => (a,q)) (analyticAt_id.prod analyticAt_const)
    · exact analyticAt_const
  have hB := hTT.2.2.1 ℂ D U (fun a q => K (a,q)) isOpen_ball ho hc hK hHom
  have hBB (a : ℂ) : B a = f1ZSmul (1 / 2 : ℂ) (f1ZSub (Q a) (A a)) :=
    clockSkew_asAdjoint _
  have hBa (d : ℤ) (q : F1PhasePt) (hq : q ∈ U) :
      AnalyticAt ℂ (fun a => B a d q.1 q.2) 0 := by
    by_cases hd : d ≤ 1
    · let k := (1-d).toNat
      have he : 1 - (k : ℤ) = d := by dsimp [k]; omega
      rw [← he]
      exact ((hB.1.1.2.2.2.2 k).1 (0,q) ⟨h0,hq⟩).comp (f := fun a : ℂ => (a,q))
        (analyticAt_id.prod analyticAt_const)
    · have hz : (fun a => B a d q.1 q.2) = fun _ => 0 := by
        funext a
        simp [B,f1OfDrop,hd]
      rw [hz]
      exact analyticAt_const
  have hAa (d : ℤ) (q : F1PhasePt) (hq : q ∈ U) :
      AnalyticAt ℂ (fun a => A a d q.1 q.2) 0 := by
    have he : (fun a => A a d q.1 q.2) = fun a => Q a d q.1 q.2 - 2 * B a d q.1 q.2 := by
      funext a
      rw [hBB a]
      unfold f1ZSmul f1ZSub
      ring
    rw [he]
    exact (hQa d q hq).fun_sub (analyticAt_const.fun_mul (hBa d q hq))
  have hTA (n : ℕ) : f1ZEqOn U (T n A) (f1ZAdjoint 1 (T n Q)) := by
    have hAdj := hF7.2.2.1 0 r U n 1 Q hr ho hc hQ
    intro d q hq
    have he := congrArg (fun x : JetAlgebra n => jetCoeff n x n) (hAdj d q hq)
    change f1JetCoeff n n (f4ParamJet n 0 A) d q.1 q.2 =
      f1JetCoeff n n (f1JetAdjoint n 1 (f4ParamJet n 0 Q)) d q.1 q.2 at he
    have hCoef (F : ℂ → F1ZSym) : f1JetCoeff n n (f4ParamJet n 0 F) = T n F := by
      unfold f4ParamJet T
      exact clockCoeffOfCoeffs hBasic n n le_rfl _
    have hAdjCoef : f1JetCoeff n n (f1JetAdjoint n 1 (f4ParamJet n 0 Q)) =
        f1ZAdjoint 1 (T n Q) := by
      unfold f1JetAdjoint
      rw [clockCoeffOfCoeffs hBasic n n le_rfl, hCoef Q]
    rw [hCoef A,hAdjCoef] at he
    exact he
  have hTQ (n : ℕ) : T n Q = clockQ (fun q => ampTaylorCoeff (fun a => K (a,q)) n) := by
    funext d y p
    change ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => clockQ (fun w => K (a,w)) d y p) 0 =
      clockQ (fun q => ampTaylorCoeff (fun a => K (a,q)) n) d y p
    have hQeq : (fun a => clockQ (fun w => K (a,w)) d y p) =
        fun a => if d = 1 then K (a,(y,p)) else 0 :=
      funext fun a => clockQ_value _ d (y,p)
    rw [hQeq, clockQ_value _ d (y,p)]
    by_cases hd : d = 1 <;> simp [hd,ampTaylorCoeff,smul_eq_mul]
  have hbEq (n : ℕ) : f1ZEqOn U (T n B) (b n) := by
    intro d q hq
    change ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun a => B a d q.1 q.2) 0 = b n d q.1 q.2
    have he := funext fun a => congrFun (congrFun (congrFun (hBB a) d) q.1) q.2
    rw [he]
    change _ * iteratedDeriv n (fun a => (1/2 : ℂ) * (Q a d q.1 q.2 - A a d q.1 q.2)) 0 = _
    rw [iteratedDeriv_const_mul_field]
    change _ * ((1/2 : ℂ) * iteratedDeriv n
      ((fun a => Q a d q.1 q.2) - (fun a => A a d q.1 q.2)) 0) = _
    rw [iteratedDeriv_sub (hQa d q hq).contDiffAt (hAa d q hq).contDiffAt]
    change _ = f1OfDrop 1 (f1SkewLift (fun u => ampTaylorCoeff (fun a => K (a,u)) n)) d q.1 q.2
    rw [clockSkew_asAdjoint, ← hTQ n]
    unfold f1ZSmul f1ZSub
    rw [← hTA n d q hq]
    unfold T
    ring
  let V' := f4FiniteFundUnit N (fun n => T n B)
  have hF := hF7.1 N r U B hr hU hB.1 hB.2.2
  have hV' : ∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k V') := hF.2.1 1
  have hcEq := clockFundCoeffCongr hF1 ho hbEq
  have hVC (k : ℕ) (hk : k ≤ N) :
      f1ZEqOn U (f1JetCoeff N k V') (f1JetCoeff N k V) := by
    unfold V' V f4FiniteFundUnit f4FiniteFundUnitAt
    rw [clockCoeffOfCoeffs hBasic N k hk, clockCoeffOfCoeffs hBasic N k hk]
    intro d q hq
    simp only [f1ZSmul, hcEq k d q hq]
  have hEq : f1JetEqOn N U V' V := by
    intro d q hq
    unfold V' V f4FiniteFundUnit f4FiniteFundUnitAt f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f1ZSmul,hcEq k d q hq]
  have hAdjEq : f1JetEqOn N U (f1JetAdjoint N N V') (f1JetAdjoint N N V) := by
    intro d q hq
    unfold f1JetAdjoint f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    have hnk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hLoc := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc N _ _ (hVC k hnk)
    exact congrArg (fun z : ℂ => z • parameter N ^ k) (hLoc d q hq)
  have hLocalProd := hBCH.1.1 N U ho (N : ℤ) (N : ℤ)
  have hUnitary : f1JetIsUnitary N N U V' := hF.2.2.2.2.1 1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun k hk => hZA.2.2.2.2.2.2.2.2.2.1 U N _ _ (hV' k hk) (hVC k hk), ⟨?_,?_⟩,?_⟩
  · have h := hLocalProd _ _ _ _ hAdjEq hEq
    exact fun d q hq => (h d q hq).symm.trans (hUnitary.1 d q hq)
  · have h := hLocalProd _ _ _ _ hEq hAdjEq
    exact fun d q hq => (h d q hq).symm.trans (hUnitary.2 d q hq)
  · obtain ⟨X,hX,hI,hS,hExp⟩ := hF.2.2.2.2.2.1
    exact ⟨X,hX,hI,hS,fun d q hq => (hExp d q hq).trans (hEq d q hq)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
