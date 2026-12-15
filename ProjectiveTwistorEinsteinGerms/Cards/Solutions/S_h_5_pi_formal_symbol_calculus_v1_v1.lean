module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_adjoint_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Filter Set

private def zeta : F1PhasePt → ℂ := fun q => q.1 2
private def pd (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private abbrev dx := f1DP 2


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

private theorem refLocal {U : Set F1PhasePt} (hU : IsOpen U) (m : ℤ) (k : ℕ)
    {P Q : F1DropSym} (h : h5DropAgree U k P Q) :
    h5DropAgree (h5PiAdjDom U) k (h5PiRefDrop m P) (h5PiRefDrop m Q) := by
  intro j hj q hq
  change h5PiRefDrop m P j q.1 q.2 = h5PiRefDrop m Q j q.1 q.2
  unfold h5PiRefDrop
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ k := by simp only [Finset.mem_range] at hr; omega
  have e : f1Piece P r =ᶠ[𝓝 (h5PiRefPhase q)] f1Piece Q r :=
    Filter.mem_of_superset (hU.mem_nhds hq.2) (h r hr')
  rw [(dpCongr (j-r) e).eq_of_nhds]

private theorem toFormal {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) (P : F1DropSym) (hP : h5DropFormal m U P) :
    f1ZIsFormalAnalytic m U (f1OfDrop m P) := by
  refine ⟨hU,hC,?_,?_⟩
  · intro d hd q _
    exact ite_eq_right (not_le.mpr hd)
  · intro r
    change AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1OfDrop m P)) r) U ∧
      f1IsHomog (m-(r : ℤ)) U (f1Piece (f1ToDrop m (f1OfDrop m P)) r)
    rw [f1ToOfDrop]
    exact hP r

private theorem adjDrop (adj : T_h_5_pi_reference_adjoint_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) (P : F1DropSym) (hP : h5DropFormal m U P) (k : ℕ) :
    h5DropAgree (h5PiAdjDom U) k (f1DropAdjoint (h5PiRefDrop m P))
      (h5PiRefDrop m (f1DropAdjoint P)) := by
  intro r hr q hq
  have h := adj U m (f1OfDrop m P) (toFormal hU hC m P hP) (m-(r : ℤ)) q hq
  have hd : m-(r : ℤ) ≤ m := by omega
  have hk : (m-(m-(r : ℤ))).toNat = r := by omega
  simp only [f1ZAdjoint,h5PiRefOp,f1ToOfDrop,f1OfDrop,ite_eq_left hd,hk] at h
  exact h

private theorem dpAddIter (n : ℕ) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    dx^[n] (fun u => f u + g u) =ᶠ[𝓝 q] fun u => dx^[n] f u + dx^[n] g u := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (dpCongr 1 ih).trans ?_
    filter_upwards [(analyticIterDp n hf).eventually_analyticAt,
      (analyticIterDp n hg).eventually_analyticAt] with u hu hv
    change fderiv ℂ (fun w => dx^[n] f w + dx^[n] g w) u (pd 2) = _
    rw [fderiv_fun_add hu.differentiableAt hv.differentiableAt]
    rfl

private theorem refAdd {U : Set F1PhasePt} (m : ℤ) (P Q : F1DropSym)
    (hP : h5DropFormal m U P) (hQ : h5DropFormal m U Q) (k : ℕ) :
    h5DropAgree (h5PiAdjDom U) k
      (h5PiRefDrop m (P+Q)) (h5PiRefDrop m P + h5PiRefDrop m Q) := by
  intro r _ q hq
  change h5PiRefDrop m (P+Q) r q.1 q.2 =
    h5PiRefDrop m P r q.1 q.2 + h5PiRefDrop m Q r q.1 q.2
  unfold h5PiRefDrop
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : f1Piece (P+Q) j = fun u => f1Piece P j u + f1Piece Q j u := rfl
  rw [e,(dpAddIter (r-j) ((hP j).1 _ hq.2) ((hQ j).1 _ hq.2)).eq_of_nhds,
    mul_add]

theorem S_h_5_pi_formal_symbol_calculus_v1_v1 (mix : T_h_5_pi_adjoint_mixed_chain_v1)
    (adj : T_h_5_pi_reference_adjoint_v1) : T_h_5_pi_formal_symbol_calculus_v1 := by
  intro U hU hC
  refine ⟨targetOpen hU,targetConic hC,?_,?_,adjDrop adj hU hC,refAdd⟩
  · exact refLocal hU
  · intro m P hP r
    exact ⟨fun q hq => analyticPhi m r P hq.1 (fun j => (hP j).1 _ hq.2),
      refHomog mix hU hC m hP r⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
