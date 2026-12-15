module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum2_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum2_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_mixed_chain_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Filter Set

private def zeta : F1PhasePt → ℂ := fun q => q.1 2
private def pd (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private abbrev dx := f1DP 2

private theorem binomPascal (a : ℂ) (n : ℕ) :
    h5PiBinom (a + 1) (n + 1) = h5PiBinom a (n + 1) + h5PiBinom a n := by
  induction n with
  | zero => simp [h5PiBinom]
  | succ n ih =>
    let N : ℂ := (n : ℂ) + 1
    have hN : N ≠ 0 := by
      dsimp [N]
      exact_mod_cast Nat.succ_ne_zero n
    have hN' : N + 1 ≠ 0 := by
      dsimp [N]
      exact_mod_cast Nat.succ_ne_zero (n+1)
    have hb : h5PiBinom a (n + 1) * N = (a - (n : ℂ)) * h5PiBinom a n := by
      rw [h5PiBinom, div_mul_cancel₀ _ hN]
    simp only [h5PiBinom.eq_2 (a + 1) (n+1), h5PiBinom.eq_2 a (n+1), ih, Nat.cast_add, Nat.cast_one]
    change (a + 1 - N) * (h5PiBinom a (n+1) + h5PiBinom a n) / (N+1) =
      (a - N) * h5PiBinom a (n+1) / (N+1) + h5PiBinom a (n+1)
    apply (div_eq_iff hN').2
    rw [add_mul, div_mul_cancel₀ _ hN']
    linear_combination -hb

private theorem f1ToOfDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private theorem analyticZeta (q : F1PhasePt) : AnalyticAt ℂ zeta q :=
  ((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private theorem analyticDp {f : F1PhasePt → ℂ} {q : F1PhasePt} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (dx f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ (pd 2)).analyticAt _).comp hf.fderiv

private theorem analyticIterDp (n : ℕ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (dx^[n] f) q := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact analyticDp ih

private theorem dpCongr (n : ℕ) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (h : f =ᶠ[𝓝 q] g) : dx^[n] f =ᶠ[𝓝 q] dx^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.fderiv.fun_comp fun L => L (pd 2)

private theorem derivAlong {f : F1PhasePt → ℂ} (q : F1PhasePt) (c : ℂ)
    (hf : DifferentiableAt ℂ f q) :
    HasDerivAt (fun v : ℂ => f (q + (v*c) • (pd 2))) (c * dx f q) 0 := by
  have hl : HasDerivAt (fun v : ℂ => q + (v*c) • (pd 2)) (c • (pd 2)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const c).smul_const (pd 2)).const_add q
  have h : HasDerivAt (fun v : ℂ => f (q + (v*c) • (pd 2))) ((fderiv ℂ f q) (c • (pd 2))) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hf.hasFDerivAt hl (by simp)
  change HasDerivAt (fun v : ℂ => f (q + (v*c) • (pd 2))) (c • (fderiv ℂ f q) (pd 2)) 0
  rw [map_smul] at h
  exact h

private theorem dpFromLine {f : F1PhasePt → ℂ} {q : F1PhasePt} {a : ℂ}
    (hf : DifferentiableAt ℂ f q) (h : HasDerivAt (fun v : ℂ => f (q + v • (pd 2))) a 0) :
    dx f q = a := by
  have h' : HasDerivAt (fun v : ℂ => f (q + v • (pd 2))) (dx f q) 0 := by
    simpa using derivAlong q 1 hf
  exact h'.unique h

private theorem affineFiber (q : F1PhasePt) (v : ℂ) :
    h5PiRefPhase (q + v • (pd 2)) = h5PiRefPhase q + (v * (- (zeta q)^2)) • (pd 2) := by
  rcases q with ⟨y,p⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [h5PiRefPhase,pd]
  · have vec (w : ℂ) : w • (Pi.single (2 : Fin 3) 1 : F1Coord) = ![0,0,w] := by
      funext j; fin_cases j <;> simp
    have hp0 : Matrix.vecHead p = p 0 := rfl
    have hp1 : Matrix.vecHead (Matrix.vecTail p) = p 1 := rfl
    have hp2 : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail p)) = p 2 := rfl
    fin_cases i <;> simp [h5PiRefPhase,pd,zeta,vec,hp0,hp1,hp2]
    ring

private theorem analyticRef {q : F1PhasePt} (hz : zeta q ≠ 0) :
    AnalyticAt ℂ h5PiRefPhase q := by
  have y (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have p (i : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have h₁ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).1) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 0).div (y 2) hz
    · exact (y 1).div (y 2) hz
    · exact (y 2).inv hz
  have h₂ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).2) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 2).mul (p 0)
    · exact (y 2).mul (p 1)
    · exact (y 2).neg.mul (((y 0).mul (p 0)).add ((y 1).mul (p 1)) |>.add ((y 2).mul (p 2)))
  exact h₁.prod h₂

private theorem dpPhiSummand (m : ℤ) (k r : ℕ) (P : F1DropSym)
    {q : F1PhasePt} (hz : zeta q ≠ 0) (hP : AnalyticAt ℂ (f1Piece P r) (h5PiRefPhase q)) :
    dx (fun u => (-zeta u) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase u)) q =
      (-zeta q) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
        ((- (zeta q)^2) * dx^[k-r+1] (f1Piece P r) (h5PiRefPhase q)) := by
  have ha := analyticIterDp (k-r) hP
  apply dpFromLine
    ((((analyticZeta q).neg.pow (k-r)).mul analyticAt_const).mul
      (ha.comp (analyticRef hz))).differentiableAt
  have h := (derivAlong (h5PiRefPhase q) (-(zeta q)^2) ha.differentiableAt).const_mul
    ((-zeta q) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r))
  rw [Function.iterate_succ_apply']
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) 
  have hz' : zeta (q + v • (pd 2)) = zeta q := by simp [zeta,pd]
  change (-zeta (q + v • (pd 2))) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase (q + v • (pd 2))) =
      (-zeta q) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
        dx^[k-r] (f1Piece P r) (h5PiRefPhase q + (v * (-zeta q ^ 2)) • (pd 2))
  rw [affineFiber, hz']

private theorem analyticSum {f : ℕ → F1PhasePt → ℂ} {q : F1PhasePt}
    (s : Finset ℕ) (h : ∀ r ∈ s, AnalyticAt ℂ (f r) q) :
    AnalyticAt ℂ (fun u => ∑ r ∈ s, f r u) q := by
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert r s hr ih =>
    simp only [Finset.sum_insert hr]
    exact (h r (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem analyticPhi (m : ℤ) (k : ℕ) (P : F1DropSym)
    {q : F1PhasePt} (hz : zeta q ≠ 0)
    (hP : ∀ r, AnalyticAt ℂ (f1Piece P r) (h5PiRefPhase q)) :
    AnalyticAt ℂ (f1Piece (h5PiRefDrop m P) k) q := by
  change AnalyticAt ℂ (fun u => ∑ r ∈ Finset.range (k+1),
    (-zeta u) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase u)) q
  apply analyticSum
  intro r _
  exact (((analyticZeta q).neg.pow (k-r)).mul analyticAt_const).mul
    ((analyticIterDp (k-r) (hP r)).comp (analyticRef hz))

private theorem dpPhi (m : ℤ) (k : ℕ) (P : F1DropSym)
    {q : F1PhasePt} (hz : zeta q ≠ 0)
    (hP : ∀ r, AnalyticAt ℂ (f1Piece P r) (h5PiRefPhase q)) :
    dx (f1Piece (h5PiRefDrop m P) k) q =
      ∑ r ∈ Finset.range (k + 1),
        (-zeta q) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
          ((- (zeta q)^2) * dx^[k-r+1] (f1Piece P r) (h5PiRefPhase q)) := by
  let f : ℕ → F1PhasePt → ℂ := fun r u =>
    (-zeta u) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase u)
  have hd : ∀ r ∈ Finset.range (k+1), DifferentiableAt ℂ (f r) q := fun r _ =>
    ((((analyticZeta q).neg.pow (k-r)).mul analyticAt_const).mul
      ((analyticIterDp (k-r) (hP r)).comp (analyticRef hz))).differentiableAt
  change fderiv ℂ (fun u => ∑ r ∈ Finset.range (k+1), f r u) q (pd 2) = _
  rw [fderiv_fun_sum hd, sum_apply]
  exact Finset.sum_congr rfl fun r _ => dpPhiSummand m k r P hz (hP r)

private theorem refScale (q : F1PhasePt) (c : ℂ) :
    h5PiRefPhase (q.1,c • q.2) = ((h5PiRefPhase q).1,c • (h5PiRefPhase q).2) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [h5PiRefPhase] <;> ring

private theorem targetOpen {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (h5PiAdjDom U) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  exact ((analyticZeta q).continuousAt.eventually_ne hq.1).and
    ((analyticRef hq.1).continuousAt.eventually_mem (hU.mem_nhds hq.2))

private theorem targetConic {U : Set F1PhasePt} (hC : f1IsConic U) :
    f1IsConic (h5PiAdjDom U) := by
  intro q hq c hc
  refine ⟨hq.1, ?_⟩
  rw [refScale]
  exact hC _ hq.2 c hc

private theorem iterHomog (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (e : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog e U f)
    (n : ℕ) :
    AnalyticOnNhd ℂ (dx^[n] f) U ∧ f1IsHomog (e-(n : ℤ)) U (dx^[n] f) := by
  induction n with
  | zero => simpa using And.intro hf hh
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      show e-((n+1 : ℕ) : ℤ) = (e-(n : ℤ))-1 by omega]
    exact (mix U hU hC _ _ ih.1 ih.2).1 2

private theorem refHomog (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece P r)) (k : ℕ) :
    f1IsHomog (m-(k : ℤ)) (h5PiAdjDom U) (f1Piece (h5PiRefDrop m P) k) := by
  intro q hq c hc
  unfold f1Piece h5PiRefDrop
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h : m-(r : ℤ)-((k-r : ℕ) : ℤ) = m-(k : ℤ) := by
    simp only [Finset.mem_range] at hr
    omega
  have hm := (iterHomog mix hU hC (m-(r : ℤ)) (hP r).1 (hP r).2 (k-r)).2 (h5PiRefPhase q) hq.2 c hc
  change (-q.1 2)^(k-r) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase (q.1,c • q.2)) =
    c^(m-(k : ℤ)) * ((-q.1 2)^(k-r) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase q))
  rw [refScale q c, ← h]
  change dx^[k-r] (f1Piece P r) ((h5PiRefPhase q).1,c • (h5PiRefPhase q).2) =
    c ^ (m-(r : ℤ)-((k-r : ℕ) : ℤ)) * dx^[k-r] (f1Piece P r) (h5PiRefPhase q) at hm
  rw [hm]
  ring

private theorem partialComm (v w : F1PhasePt) {f : F1PhasePt → ℂ}
    {q : F1PhasePt} (hf : AnalyticAt ℂ f q) :
    fderiv ℂ (fun u => fderiv ℂ f u w) q v =
      fderiv ℂ (fun u => fderiv ℂ f u v) q w := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 q, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : F1PhasePt) :
      fderiv ℂ (fun u => fderiv ℂ f u b) q a = fderiv ℂ (fderiv ℂ f) q a b := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w

private def pMom : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem dMulPlus (j : ℕ) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    dx (fun u => pMom u * f u + (j : ℂ) * g u) q =
      pMom q * dx f q + f q + (j : ℂ) * dx g q := by
  have hm : DifferentiableAt ℂ (fun u => pMom u * f u) q :=
    pMom.differentiableAt.mul hf.differentiableAt
  have hc := hg.differentiableAt.hasFDerivAt.const_mul (j : ℂ)
  unfold dx f1DP
  rw [fderiv_fun_add hm hc.differentiableAt, fderiv_fun_mul pMom.differentiableAt hf.differentiableAt,
    pMom.fderiv,hc.fderiv]
  simp [pMom,smul_eq_mul]

private theorem dpMulIter (j : ℕ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    dx^[j] (fun u => pMom u * f u) =ᶠ[𝓝 q] fun u =>
      pMom u * dx^[j] f u + (j : ℂ) * dx^[j-1] f u := by
  induction j with
  | zero => exact Eventually.of_forall fun u => by simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine (dpCongr 1 ih).trans ?_
    filter_upwards [(analyticIterDp j hf).eventually_analyticAt,
      (analyticIterDp (j-1) hf).eventually_analyticAt] with u hu hv
    rw [Function.iterate_one,dMulPlus j hu hv]
    cases j with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [Function.iterate_succ_apply' dx (n+1) f,
        Function.iterate_succ_apply' dx n f]
      push_cast
      ring

private def C (a z : ℂ) (j : ℕ) : ℂ := (-z)^j * h5PiBinom a j

private theorem C_pascal (a z : ℂ) (j : ℕ) :
    C (a+1) z (j+1) = C a z (j+1) - z * C a z j := by
  unfold C
  rw [binomPascal,pow_succ]
  ring

private theorem C_recur (a z : ℂ) (j : ℕ) :
    ((j+1 : ℕ) : ℂ) * C (a+1) z (j+1) =
      (a+1-(j : ℂ)) * (-z) * C (a+1) z j := by
  have ne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  unfold C
  rw [h5PiBinom.eq_2,pow_succ]
  push_cast
  field_simp [ne]

private theorem oneTerm (a z S : ℂ) (j : ℕ) (F : ℕ → ℂ) :
    C (a+1) z j * (S * F j + (j : ℂ) * F (j-1)) =
      S * (C a z j * F j) +
      (if 1 ≤ j then -z * S * (C a z (j-1) * F j) -
        z * (a-(j : ℂ)+2) * (C a z (j-1) * F (j-1)) else 0) +
      (if 2 ≤ j then z^2 * (a-(j : ℂ)+2) * (C a z (j-2) * F (j-1)) else 0) := by
  cases j with
  | zero => simp [C,h5PiBinom]
  | succ j =>
    simp only [Nat.succ_le_succ, Nat.zero_le, ite_true, Nat.add_sub_cancel]
    have h := C_recur a z j
    apply Eq.trans (show _ = S * (C (a+1) z (j+1) * F (j+1)) +
      ((((j+1 : ℕ) : ℂ)) * C (a+1) z (j+1)) * F j by ring)
    rw [h,C_pascal a z j]
    cases j with
    | zero => simp [C,h5PiBinom]; ring
    | succ j =>
      rw [C_pascal a z j]
      simp
      ring

private def A (m : ℤ) (r : ℕ) : ℂ := (m : ℂ)-(r : ℂ)+1
private def V (P : F1DropSym) (q : F1PhasePt) (r j : ℕ) : ℂ :=
  dx^[j] (f1Piece P r) (h5PiRefPhase q)

private theorem pad (k n : ℕ) (F : ℕ → ℂ) :
    (if n ≤ k then ∑ r ∈ Finset.range (k-n+1), F r else 0) =
      ∑ r ∈ Finset.range (k+1), if n ≤ k-r then F r else 0 := by
  by_cases hn : n ≤ k
  · rw [ite_eq_left hn]
    calc
      _ = ∑ r ∈ Finset.range (k-n+1), if n ≤ k-r then F r else 0 :=
        Finset.sum_congr rfl fun r hr => by
          simp only [Finset.mem_range] at hr
          rw [ite_eq_left (by omega : n ≤ k-r)]
      _ = _ := Finset.sum_subset (by
        intro r hr
        simp only [Finset.mem_range] at hr ⊢
        omega) (by
        intro r hr hnr
        simp only [Finset.mem_range] at hr hnr
        rw [ite_eq_right (by omega : ¬n ≤ k-r)])
  · rw [ite_eq_right hn]
    symm
    exact Finset.sum_eq_zero fun r _ => ite_eq_right (by omega : ¬n ≤ k-r)

private def top (q : F1PhasePt) := (h5PiRefPhase q).2 2

private theorem topForm (q : F1PhasePt) : top q = -zeta q * f1EulerK q := rfl

private theorem valRef (m : ℤ) (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1Piece (h5PiRefDrop m P) k q =
      ∑ r ∈ Finset.range (k+1), C (A m r) (zeta q) (k-r) * V P q r (k-r) := rfl

private theorem dpRef (m : ℤ) (P : F1DropSym) (k : ℕ)
    {q : F1PhasePt} (hz : zeta q ≠ 0)
    (ha : ∀ r, AnalyticAt ℂ (f1Piece P r) (h5PiRefPhase q)) :
    dx (f1Piece (h5PiRefDrop m P) k) q =
      -zeta q^2 * ∑ r ∈ Finset.range (k+1), C (A m r) (zeta q) (k-r) * V P q r (k-r+1) := by
  rw [dpPhi m k P hz ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp [A,C,V]
  ring

private theorem refFirstSecond (cal : T_f_1_local_model_v1)
    (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) (m : ℤ) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece P r)) (k : ℕ)
    {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    h5PiMom2First (f1Piece (h5PiRefDrop m P) k) q =
      (-zeta q * ((m : ℂ)-(k : ℂ)+2)) *
        (∑ r ∈ Finset.range (k+1), C (A m r) (zeta q) (k-r) * V P q r (k-r)) -
      (zeta q * top q) *
        (∑ r ∈ Finset.range (k+1), C (A m r) (zeta q) (k-r) * V P q r (k-r+1))
    ∧ h5PiMom2Second (f1Piece (h5PiRefDrop m P) k) q =
      (zeta q^2 * ((m : ℂ)-(k : ℂ)+1)) *
        ∑ r ∈ Finset.range (k+1), C (A m r) (zeta q) (k-r) * V P q r (k-r+1) := by
  have euler := cal.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  let f := f1Piece (h5PiRefDrop m P) k
  have hf : AnalyticOnNhd ℂ f (h5PiAdjDom U) :=
    fun u hu => analyticPhi m k P hu.1 (fun r => (hP r).1 _ hu.2)
  have hh := refHomog mix hU hC m hP k
  have he := euler (m-(k : ℤ)) (h5PiAdjDom U) (targetConic hC) f hf hh q hq
  have hD := ((mix _ (targetOpen hU) (targetConic hC) _ f hf hh).1 2)
  have he' := euler (m-(k : ℤ)-1) (h5PiAdjDom U) (targetConic hC) _ hD.1 hD.2 q hq
  have comm (i : Fin 3) : f1DP 2 (f1DP i f) q = f1DP i (f1DP 2 f) q :=
    partialComm (pd 2) (pd i) (hf q hq)
  have hdiff := dpRef m P k hq.1 (fun r => (hP r).1 _ hq.2)
  constructor
  · change h5PiMom2First f q = _
    unfold h5PiMom2First
    rw [he,show f1DP 2 f q = _ from hdiff,show f q = _ from valRef m P k q,topForm]
    change -zeta q * _ - _ - 2 * zeta q * _ = _
    push_cast
    ring
  · change h5PiMom2Second f q = _
    unfold h5PiMom2Second
    simp only [comm]
    rw [he',show f1DP 2 f q = _ from hdiff]
    push_cast
    ring

private theorem sourceSum (act : T_h_5_pi_reference_momentum2_action_v1)
    (m : ℤ) (P : F1DropSym) (k : ℕ) {q : F1PhasePt}
    (ha : ∀ r, AnalyticAt ℂ (f1Piece P r) (h5PiRefPhase q)) :
    f1Piece (h5PiRefDrop (m+1) (f1DropProd P (f1DropQ0 fun u => u.2 2))) k q =
      ∑ r ∈ Finset.range (k+1), C (A m r + 1) (zeta q) (k-r) *
        (top q * V P q r (k-r) + ((k-r : ℕ) : ℂ) * V P q r (k-r-1)) := by
  rw [valRef]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : f1Piece (f1DropProd P (f1DropQ0 fun u => u.2 2)) r =
      fun u => pMom u * f1Piece P r u :=
    funext fun u => (act.2 P r u).1
  dsimp only [V]
  rw [e, (dpMulIter (k-r) (ha r)).eq_of_nhds,
    show A (m+1) r = A m r+1 by unfold A; push_cast; ring]
  rfl

private theorem targetSum (act : T_h_5_pi_reference_momentum2_action_v1)
    (cal : T_f_1_local_model_v1) (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) (m : ℤ) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece P r)) (k : ℕ)
    {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    f1Piece (f1DropProd (h5PiRefDrop m P) h5PiMom2Symbol) k q =
      ∑ r ∈ Finset.range (k+1),
        (top q * (C (A m r) (zeta q) (k-r) * V P q r (k-r)) +
        (if 1 ≤ k-r then -zeta q * top q *
            (C (A m r) (zeta q) (k-r-1) * V P q r (k-r)) -
          zeta q * (A m r-((k-r : ℕ) : ℂ)+2) *
            (C (A m r) (zeta q) (k-r-1) * V P q r (k-r-1)) else 0) +
        (if 2 ≤ k-r then zeta q^2 * (A m r-((k-r : ℕ) : ℂ)+2) *
          (C (A m r) (zeta q) (k-r-2) * V P q r (k-r-1)) else 0)) := by
  have h1 := (refFirstSecond cal mix hU hC m hP (k-1) hq).1
  have h2 := (refFirstSecond cal mix hU hC m hP (k-2) hq).2
  rw [(act.2 (h5PiRefDrop m P) k q).2, valRef, h1, h2]
  change top q * _ + _ + _ = _
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [pad k 1, pad k 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have e1 : k-1-r = k-r-1 := by omega
  have e2 : k-2-r = k-r-2 := by omega
  rw [e1,e2]
  split_ifs with h1 h2
  · have E1 : (m : ℂ)-((k-1 : ℕ) : ℂ)+2 = A m r-((k-r : ℕ) : ℂ)+2 := by
      unfold A
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hr']
      push_cast
      ring
    have E2 : (m : ℂ)-((k-2 : ℕ) : ℂ)+1 = A m r-((k-r : ℕ) : ℂ)+2 := by
      unfold A
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub hr']
      push_cast
      ring
    rw [E1,E2,show k-r-1+1 = k-r by omega,show k-r-2+1 = k-r-1 by omega]
    ring
  · have E1 : (m : ℂ)-((k-1 : ℕ) : ℂ)+2 = A m r-((k-r : ℕ) : ℂ)+2 := by
      unfold A
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hr']
      push_cast
      ring
    rw [E1,show k-r-1+1 = k-r by omega]
    ring
  · omega
  · rfl

theorem S_h_5_pi_reference_momentum2_v1_v1
    (act : T_h_5_pi_reference_momentum2_action_v1)
    (cal : T_f_1_local_model_v1)
    (mix : T_h_5_pi_adjoint_mixed_chain_v1) : T_h_5_pi_reference_momentum2_v1 := by
  intro U m P hP d q hq
  have hp : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece (f1ToDrop m P) r) := hP.2.2.2
  by_cases hd : d ≤ m+1
  · have hM : f1ToDrop 1 (f1ZCoordP 2) = f1DropQ0 fun u => u.2 2 := by
      rw [f1ZCoordP,f1ToOfDrop]
    unfold h5PiRefOp f1ZProd
    simp only [f1ToOfDrop, hM, act.1, f1OfDrop, ite_eq_left hd]
    let k := (m+1-d).toNat
    change f1Piece (h5PiRefDrop (m+1)
      (f1DropProd (f1ToDrop m P) (f1DropQ0 fun u => u.2 2))) k q =
      f1Piece (f1DropProd (h5PiRefDrop m (f1ToDrop m P)) h5PiMom2Symbol) k q
    rw [sourceSum act m (f1ToDrop m P) k (fun r => (hp r).1 _ hq.2),
      targetSum act cal mix hP.1 hP.2.1 m hp k (show q ∈ h5PiAdjDom U from hq)]
    exact Finset.sum_congr rfl fun r _ =>
      oneTerm (A m r) (zeta q) (top q) (k-r) (V (f1ToDrop m P) q r)
  · simp [h5PiRefOp,f1ZProd,f1OfDrop,hd]

end ProjectiveTwistorEinsteinGerms.Cards
end
