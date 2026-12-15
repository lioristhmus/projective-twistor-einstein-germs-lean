module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_fixed_reference_switches_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_raw_reference_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_formal_symbol_calculus_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private abbrev dx := f1DP 2
private def coef (m : ℤ) (r j : ℕ) (z : ℂ) : ℂ :=
  (-z)^j * h5PiBinom ((m : ℂ)-(r : ℂ)+1) j

private theorem f1ToOfDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private theorem factorialBinom (a : ℂ) (j : ℕ) :
    ((j+1).factorial : ℂ) * h5PiBinom a (j+1) =
      (a-(j : ℂ)) * ((j.factorial : ℂ) * h5PiBinom a j) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,h5PiBinom]
  have hn : (j : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  field_simp [hn]

private theorem binomComp (a : ℂ) (j i : ℕ) :
    h5PiBinom a j * h5PiBinom (a-(j : ℂ)) i =
      ((j+i).choose j : ℂ) * h5PiBinom a (j+i) := by
  let B (a : ℂ) (j : ℕ) := (j.factorial : ℂ) * h5PiBinom a j
  have h (i : ℕ) : B a j * B (a-(j : ℂ)) i = B a (j+i) := by
    induction i with
    | zero => simp [B,h5PiBinom]
    | succ i ih =>
      rw [show j+(i+1)=j+i+1 by omega]
      simp only [B,factorialBinom] at ih ⊢
      push_cast
      linear_combination (a-(j : ℂ)-(i : ℂ)) * ih
  have hF : ((j+i).choose j : ℂ) * (j.factorial : ℂ) * (i.factorial : ℂ) =
      ((j+i).factorial : ℂ) := by
    have hN := Nat.choose_mul_factorial_mul_factorial (show j ≤ j+i by omega)
    rw [show j+i-j=i by omega] at hN
    exact_mod_cast hN
  have hh := h i
  change (j.factorial : ℂ) * h5PiBinom a j *
    ((i.factorial : ℂ) * h5PiBinom (a-(j : ℂ)) i) =
      ((j+i).factorial : ℂ) * h5PiBinom a (j+i) at hh
  rw [← hF] at hh
  apply mul_right_cancel₀ (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)))
  linear_combination hh

private theorem alternatingChoose (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (-1 : ℂ)^j * ((n.choose j : ℕ) : ℂ)) = if n=0 then 1 else 0 := by
  have h := add_pow (-1 : ℂ) 1 n
  simp only [one_pow,mul_one,neg_add_cancel] at h
  rw [← h]
  by_cases hn : n=0
  · simp [hn]
  · simp [hn]

private theorem coefComp (m : ℤ) (r j i : ℕ) {z : ℂ} (hz : z ≠ 0) :
    coef m (r+j) i z * (-(z⁻¹)^2)^i * coef m r j z⁻¹ =
      (-1 : ℂ)^j * ((j+i).choose j : ℂ) *
        ((z⁻¹)^(j+i) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (j+i)) := by
  let a : ℂ := (m : ℂ)-(r : ℂ)+1
  have e : (m : ℂ)-((r+j : ℕ) : ℂ)+1 = a-(j : ℂ) := by push_cast; dsimp [a]; ring
  have h1 : (-z)*(-(z⁻¹)^2) = z⁻¹ := by field_simp
  unfold coef
  rw [e]
  calc
    _ = ((-z)^i * (-(z⁻¹)^2)^i) * (-z⁻¹)^j *
      (h5PiBinom a j * h5PiBinom (a-(j : ℂ)) i) := by ring
    _ = _ := by
      rw [← mul_pow,h1,binomComp,neg_pow,pow_add (z⁻¹) j i]
      ring

private theorem iterScale (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (t : ℂ) :
    iteratedDeriv n (fun s => f (s*c)) t = c^n * iteratedDeriv n f (t*c) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    rw [show iteratedDeriv n (fun s => f (s*c)) = fun s => c^n * iteratedDeriv n f (s*c) from funext ih]
    rw [deriv_const_mul_field]
    have hr : (fun s => iteratedDeriv n f (s*c)) = fun s => iteratedDeriv n f (c*s) :=
      funext fun s => by rw [mul_comm]
    rw [hr,deriv_comp_mul_left c (iteratedDeriv n f) t,smul_eq_mul,mul_comm c t,pow_succ]
    ring

private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v


private theorem s1DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s1DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s1DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s1DirD v f) U :=
  fun q hq => s1DirD_analyticAt v (hf q hq)


private theorem s1DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((s1DirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact s1DirD_analyticOnNhd v ih


private theorem s1DirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s1DirD v)^[n] f q = iteratedDeriv n (fun z : ℂ => f (q + z • v)) 0 := by
  induction n generalizing f with
  | zero =>
    intro q _
    simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun z : ℂ => deriv (fun w : ℂ => f (q + w • v)) z) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => s1DirD v f (q + z • v) := by
      have hcont : ContinuousAt (fun z : ℂ => q + z • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hq0 : q + (0 : ℂ) • v = q := by simp
      have hmem : (fun z : ℂ => q + z • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.preimage_mem_nhds (by rw [hq0]; exact hU.mem_nhds hq)
      filter_upwards [hmem] with z hz
      have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
        let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun w : ℂ => q + M w) (M 1) z :=
          ((M.hasFDerivAt (x := z)).const_add q).hasDerivAt
        have hMeq : (fun w : ℂ => q + M w) = fun w : ℂ => q + w • v := funext fun w => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      exact ((hf _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    exact ih (s1DirD_analyticOnNhd v hf) q hq

private theorem alongAnalytic {f : F1PhasePt → ℂ} {x : F1PhasePt}
    (hf : AnalyticAt ℂ f x) (s : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => f (x + (t*s) • h5PiTraceDirection)) 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (s • h5PiTraceDirection)
  have e (t : ℂ) : x + L t = x+(t*s) • h5PiTraceDirection := by simp [L,mul_smul]
  have hx : x+L 0 = x := by simp
  have hh : AnalyticAt ℂ f (x+L 0) := by rw [hx]; exact hf
  have hl : AnalyticAt ℂ (fun t : ℂ => x + L t) (0 : ℂ) :=
    (analyticAt_const (v := x)).add (L.analyticAt 0)
  have h : AnalyticAt ℂ (f ∘ (fun t : ℂ => x+L t)) 0 :=
    AnalyticAt.comp (f := fun t : ℂ => x+L t) (x := (0 : ℂ)) hh hl
  have eF : f ∘ (fun t : ℂ => x+L t) = fun t => f (x+(t*s) • h5PiTraceDirection) :=
    funext fun t => congrArg f (e t)
  rwa [eF] at h

private theorem dropDeriv (sw : T_h_5_fixed_reference_switches_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (m : ℤ) (P : F1DropSym) (hp : h5DropFormal m U P)
    {x : F1PhasePt} (hx : x ∈ h5PiAdjDom U) (i l : ℕ) :
    dx^[i] (f1Piece (h5PiRefDrop m P) l) x =
      ∑ r ∈ Finset.range (l+1), coef m r (l-r) (x.1 2) *
        (-(x.1 2)^2)^i * dx^[i+(l-r)] (f1Piece P r) (h5PiRefPhase x) := by
  let z := x.1 2
  let b := -(z^2)
  have hh := ref U hU hC
  have hForm := hh.2.2.2.1 m P hp
  have eqLine (t : ℂ) :
      f1Piece (h5PiRefDrop m P) l (x+t • h5PiTraceDirection) =
        ∑ r ∈ Finset.range (l+1), coef m r (l-r) z *
          dx^[l-r] (f1Piece P r) (h5PiRefPhase x + (t*b) • h5PiTraceDirection) := by
    have hz : (x+t • h5PiTraceDirection).1 2 = z := by simp [h5PiTraceDirection,z]
    unfold f1Piece h5PiRefDrop
    have e := sw.2.2.2.1 x t
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = coef m r (l-r) z *
      dx^[l-r] (f1Piece P r) (h5PiRefPhase x + (t*b) • h5PiTraceDirection)
    rw [e,hz]
    simp only [coef,b,mul_comm t]
    rfl
  change (s1DirD h5PiTraceDirection)^[i] (f1Piece (h5PiRefDrop m P) l) x = _
  rw [s1DirD_iter_eq_iteratedDeriv _ _ hh.1 (hForm l).1 x hx]
  rw [show (fun t : ℂ => f1Piece (h5PiRefDrop m P) l (x+t • h5PiTraceDirection)) = _ from funext eqLine]
  have ha (r : ℕ) := s1DirD_iter_analyticOnNhd h5PiTraceDirection (l-r) (hp r).1
  let F (r : ℕ) (t : ℂ) := coef m r (l-r) z *
    dx^[l-r] (f1Piece P r) (h5PiRefPhase x + (t*b) • h5PiTraceDirection)
  have hF (r : ℕ) : AnalyticAt ℂ (F r) 0 :=
    (alongAnalytic (ha r _ hx.2) b).const_smul (c := coef m r (l-r) z)
  change iteratedDeriv i (fun t => ∑ r ∈ Finset.range (l+1), F r t) 0 = _
  rw [iteratedDeriv_fun_sum (f := F) (fun r _ => (hF r).contDiffAt)]
  refine Finset.sum_congr rfl fun r _ => ?_
  change iteratedDeriv i (fun t : ℂ => coef m r (l-r) z *
    dx^[l-r] (f1Piece P r) (h5PiRefPhase x + (t*b) • h5PiTraceDirection)) 0 = _
  rw [iteratedDeriv_const_mul_field]
  let G (t : ℂ) := dx^[l-r] (f1Piece P r) (h5PiRefPhase x + t • h5PiTraceDirection)
  change coef m r (l-r) z * iteratedDeriv i (fun t => G (t*b)) 0 = _
  rw [iterScale i b G 0,zero_mul]
  change coef m r (l-r) z * (b^i * iteratedDeriv i
    (fun t : ℂ => dx^[l-r] (f1Piece P r) (h5PiRefPhase x + t • h5PiTraceDirection)) 0) = _
  have hd : iteratedDeriv i
      (fun t : ℂ => dx^[l-r] (f1Piece P r) (h5PiRefPhase x + t • h5PiTraceDirection)) 0 =
      dx^[i] (dx^[l-r] (f1Piece P r)) (h5PiRefPhase x) :=
    (s1DirD_iter_eq_iteratedDeriv h5PiTraceDirection i hU (ha r) _ hx.2).symm
  rw [hd,← Function.iterate_add_apply]
  exact (mul_assoc _ _ _).symm

private theorem inverseDrop (sw : T_h_5_fixed_reference_switches_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) (m : ℤ) (P : F1DropSym)
    (hp : h5DropFormal m U P) (k : ℕ) {q : F1PhasePt} (hz : q.1 2 ≠ 0) (hq : q ∈ U) :
    f1Piece (h5PiRefDrop m (h5PiRefDrop m P)) k q = f1Piece P k q := by
  let z := q.1 2
  let y := h5PiRefPhase q
  have he := sw.2.2.1 q hz
  have hyz : y.1 2 = z⁻¹ := rfl
  have hy : y ∈ h5PiAdjDom U := by
    refine ⟨by rw [hyz]; exact inv_ne_zero hz,?_⟩
    change h5PiRefPhase (h5PiRefPhase q) ∈ U
    rw [he]
    exact hq
  let G := fun r j => (-1 : ℂ)^j * (((k-r).choose j : ℕ) : ℂ) *
    ((z⁻¹)^(k-r) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r)) *
    dx^[k-r] (f1Piece P r) q
  calc
    _ = ∑ l ∈ Finset.range (k+1), ∑ r ∈ Finset.range (l+1), G r (l-r) := by
      change (∑ l ∈ Finset.range (k+1), coef m l (k-l) z *
        dx^[k-l] (f1Piece (h5PiRefDrop m P) l) y) = _
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [dropDeriv sw ref hU hC m P hp hy (k-l) l,Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlk := Finset.mem_range.mp hl
      have hrl := Finset.mem_range.mp hr
      have e1 : r+(l-r)=l := by omega
      have e2 : l-r+(k-l)=k-r := by omega
      have e3 : k-l+(l-r)=k-r := by omega
      have hcoef := coefComp m r (l-r) (k-l) hz
      rw [e1,e2] at hcoef
      rw [e3,he,hyz]
      change coef m l (k-l) z *
          (coef m r (l-r) z⁻¹ * (-(z⁻¹)^2)^(k-l) * dx^[k-r] (f1Piece P r) q) =
        G r (l-r)
      unfold G
      linear_combination dx^[k-r] (f1Piece P r) q * hcoef
    _ = ∑ r ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1-r), G r j :=
      Finset.sum_range_diag_flip (k+1) G
    _ = ∑ r ∈ Finset.range (k+1), if r=k then f1Piece P k q else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk := Finset.mem_range.mp hr
      unfold G
      let C := (z⁻¹)^(k-r) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r)
      let F := dx^[k-r] (f1Piece P r) q
      have er : k+1-r = (k-r)+1 := by omega
      change (∑ j ∈ Finset.range (k+1-r), (-1 : ℂ)^j * (((k-r).choose j : ℕ) : ℂ) * C * F) = _
      rw [er,← Finset.sum_mul,← Finset.sum_mul,alternatingChoose]
      by_cases h : r=k
      · subst r
        simp [C,F,h5PiBinom]
      · simp [h,show k-r ≠ 0 by omega]
    _ = _ := by simp [Finset.mem_range]

private theorem inverseOld (sw : T_h_5_fixed_reference_switches_v1)
    (ref : T_h_5_pi_formal_symbol_calculus_v1) {U : Set F1PhasePt}
    {m : ℤ} {P : F1ZSym} (hp : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn {q | q.1 2 ≠ 0 ∧ q ∈ U} (h5PiRefOp m (h5PiRefOp m P)) P := by
  intro d q hq
  by_cases hd : d ≤ m
  · simp only [h5PiRefOp,f1ToOfDrop,f1OfDrop,ite_eq_left hd]
    have h := inverseDrop sw ref hp.1 hp.2.1 m _ hp.2.2.2 (m-d).toNat hq.1 hq.2
    change h5PiRefDrop m (h5PiRefDrop m (f1ToDrop m P)) (m-d).toNat q.1 q.2 =
      P (m-((m-d).toNat : ℤ)) q.1 q.2 at h
    simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hd),sub_sub_cancel] using h
  · simp only [h5PiRefOp,f1OfDrop,ite_eq_right hd]
    exact (hp.2.2.1 d (lt_of_not_ge hd) q hq.2).symm

private theorem formalRef (ref : T_h_5_pi_formal_symbol_calculus_v1) {U : Set F1PhasePt}
    {m : ℤ} {P : F1ZSym} (hp : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m (h5PiAdjDom U) (h5PiRefOp m P) := by
  have h := ref U hp.1 hp.2.1
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro d hd q _
    simp [h5PiRefOp,f1OfDrop,not_le.mpr hd]
  · intro r
    change AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (h5PiRefOp m P)) r) _ ∧
      f1IsHomog (m-(r : ℤ)) _ (f1Piece (f1ToDrop m (h5PiRefOp m P)) r)
    simp only [h5PiRefOp,f1ToOfDrop]
    exact h.2.2.2.1 m _ hp.2.2.2 r

theorem S_h_5_pi_reference_inverse_v1_v1 (sw : T_h_5_fixed_reference_switches_v1)
    (raw : T_h_5_pi_raw_reference_v1) (ref : T_h_5_pi_formal_symbol_calculus_v1) :
    T_h_5_pi_reference_inverse_v1 := by
  intro U m P hp d q hq
  have hy : h5PiRefPhase q ∈ h5PiAdjDom U := by
    refine ⟨inv_ne_zero hq.1,?_⟩
    rw [sw.2.2.1 q hq.1]
    exact hq.2
  have h := raw.2.2.2 U m P hp
  have hEq : f1ZEqOn (h5PiAdjDom U) (h5PiRefRaw P) (h5PiRefOp m P) :=
    fun e x hx => h e x hx.2
  have ev := raw.2.2.1 (h5PiAdjDom U) (ref U hp.1 hp.2.1).1 _ _ hEq d q hy
  exact ev.trans ((raw.2.2.2 (h5PiAdjDom U) m _ (formalRef ref hp) d q hy).trans
    (inverseOld sw ref hp d q hq))

end ProjectiveTwistorEinsteinGerms.Cards
end
