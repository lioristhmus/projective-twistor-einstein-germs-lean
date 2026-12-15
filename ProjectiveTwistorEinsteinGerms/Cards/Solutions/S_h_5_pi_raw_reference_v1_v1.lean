module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_raw_reference_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private theorem sumAt (f : H5PiTrace) (ha : ∀ j, AnalyticAt ℂ (f j) 0)
    (n : ℕ) (hn : ∀ j ≥ n, iteratedDeriv j (f j) 0 = 0) :
    h5PiTraceEval f = ∑ j ∈ Finset.range n, iteratedDeriv j (f j) 0 := by
  let w : h5PiValidTrace := ⟨f,ha,n,hn⟩
  have he := DFunLike.congr_fun (Classical.choose_spec h5PiFiniteEval.exists_extend) w
  change h5PiTraceEval f = ∑ᶠ j, iteratedDeriv j (f j) 0 at he
  rw [he]
  exact finsum_eq_sum_of_support_subset _ (fun j hj => Finset.mem_range.mpr
    (lt_of_not_ge fun h => hj (hn j h)))

private theorem lineAnalytic (q : F1PhasePt) (t : ℂ) : AnalyticAt ℂ (h5PiRefLine q) t := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight h5PiTraceDirection
  exact analyticAt_const.add (L.analyticAt t)

private theorem lineNear {U : Set F1PhasePt} (hU : IsOpen U) {q : F1PhasePt}
    (hq : h5PiRefPhase q ∈ U) : ∀ᶠ t in 𝓝 (0 : ℂ), h5PiRefLine q t ∈ U := by
  apply (lineAnalytic q 0).continuousAt.preimage_mem_nhds
  simpa [h5PiRefLine] using hU.mem_nhds hq

private theorem traceEq {U : Set F1PhasePt} (hU : IsOpen U) {P Q : F1ZSym}
    (he : f1ZEqOn U P Q) (d : ℤ) {q : F1PhasePt} (hq : h5PiRefPhase q ∈ U) :
    h5PiTraceEval (h5PiRawTrace P d q) = h5PiTraceEval (h5PiRawTrace Q d q) := by
  let f := h5PiRawTrace P d q - h5PiRawTrace Q d q
  have ev (j : ℕ) : f j =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ => (0 : ℂ)) := by
    filter_upwards [lineNear hU hq] with t ht
    change (_ * f1ZPiece P _ (h5PiRefLine q t)) -
      (_ * f1ZPiece Q _ (h5PiRefLine q t)) = 0
    rw [show f1ZPiece P (d+(j : ℤ)) (h5PiRefLine q t) =
      f1ZPiece Q (d+(j : ℤ)) (h5PiRefLine q t) from he _ _ ht,sub_self]
  have a (j : ℕ) : AnalyticAt ℂ (f j) 0 := analyticAt_const.congr (ev j).symm
  have z (j : ℕ) : iteratedDeriv j (f j) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq j (ev j)]
    cases j <;> simp
  have e := sumAt f a 0 (fun j _ => z j)
  have ez : h5PiTraceEval f = 0 := by simpa using e
  exact sub_eq_zero.mp (by simpa only [f,map_sub] using ez)

private theorem traceHigh {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hU : IsOpen U) (hP : f1InFiltration m U P) (d : ℤ) {q : F1PhasePt}
    (hq : h5PiRefPhase q ∈ U) {j : ℕ} (hj : m < d+(j : ℤ)) :
    h5PiRawTrace P d q j =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ => (0 : ℂ)) := by
  filter_upwards [lineNear hU hq] with t ht
  change _ * f1ZPiece P (d+(j : ℤ)) (h5PiRefLine q t) = 0
  rw [show f1ZPiece P (d+(j : ℤ)) (h5PiRefLine q t) = 0 from hP _ hj _ ht,mul_zero]

private theorem traceDerivHigh {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hU : IsOpen U) (hP : f1InFiltration m U P) (d : ℤ) {q : F1PhasePt}
    (hq : h5PiRefPhase q ∈ U) {j : ℕ} (hj : m < d+(j : ℤ)) :
    iteratedDeriv j (h5PiRawTrace P d q j) 0 = 0 := by
  rw [Filter.EventuallyEq.iteratedDeriv_eq j (traceHigh hU hP d hq hj)]
  cases j <;> simp

private theorem traceAnalytic {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) {q : F1PhasePt}
    (hq : h5PiRefPhase q ∈ U) (j : ℕ) :
    AnalyticAt ℂ (h5PiRawTrace P d q j) 0 := by
  by_cases hj : d+(j : ℤ) ≤ m
  · let r := (m - (d+(j : ℤ))).toNat
    have hr : (r : ℤ) = m-(d+(j : ℤ)) := Int.toNat_of_nonneg (by omega)
    have hed : m-(r : ℤ) = d+(j : ℤ) := by omega
    have hf := (hP.2.2.2 r).1 _ hq
    rw [hed] at hf
    have hl : h5PiRefLine q 0 = h5PiRefPhase q := by simp [h5PiRefLine]
    rw [← hl] at hf
    exact (hf.comp (lineAnalytic q 0)).const_smul
      (c := (-q.1 2)^j * h5PiBinom ((d : ℂ)+(j : ℂ)+1) j)
  · have ev := traceHigh hP.1 hP.2.2.1 d hq (lt_of_not_ge hj)
    exact analyticAt_const.congr ev.symm

private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v


private theorem s1DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s1DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s1DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s1DirD v f) U :=
  fun q hq => s1DirD_analyticAt v (hf q hq)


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

private theorem traceDerivative {U : Set F1PhasePt} (hU : IsOpen U)
    {P : F1ZSym} (d : ℤ) (j : ℕ) {q : F1PhasePt} (hq : h5PiRefPhase q ∈ U)
    (hP : AnalyticOnNhd ℂ (f1ZPiece P (d+(j : ℤ))) U) :
    iteratedDeriv j (h5PiRawTrace P d q j) 0 =
      (-q.1 2)^j * h5PiBinom ((d : ℂ)+(j : ℂ)+1) j *
        (f1DP 2)^[j] (f1ZPiece P (d+(j : ℤ))) (h5PiRefPhase q) := by
  change iteratedDeriv j (fun t : ℂ =>
    (-q.1 2)^j * h5PiBinom ((d : ℂ)+(j : ℂ)+1) j *
      f1ZPiece P (d+(j : ℤ)) (h5PiRefPhase q + t • h5PiTraceDirection)) 0 = _
  rw [iteratedDeriv_const_mul_field]
  exact congrArg (fun a : ℂ => (-q.1 2)^j * h5PiBinom ((d : ℂ)+(j : ℂ)+1) j * a)
    (s1DirD_iter_eq_iteratedDeriv h5PiTraceDirection j hU hP _ hq).symm

private theorem rawAgree {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) {q : F1PhasePt}
    (hq : h5PiRefPhase q ∈ U) :
    h5PiRefRaw P d q.1 q.2 = h5PiRefOp m P d q.1 q.2 := by
  by_cases hd : d ≤ m
  · let k := (m-d).toNat
    have hk : (k : ℤ) = m-d := Int.toNat_of_nonneg (by omega)
    have hz (j : ℕ) (hj : k+1 ≤ j) : iteratedDeriv j (h5PiRawTrace P d q j) 0 = 0 :=
      traceDerivHigh hP.1 hP.2.2.1 d hq (by omega)
    change h5PiTraceEval (h5PiRawTrace P d q) = _
    rw [sumAt _ (traceAnalytic hP d hq) (k+1) hz]
    unfold h5PiRefOp f1OfDrop h5PiRefDrop
    rw [ite_eq_left hd,← Finset.sum_range_reflect (fun j => iteratedDeriv j (h5PiRawTrace P d q j) 0)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk := Finset.mem_range.mp hr
    have hj : k+1-1-r = k-r := by omega
    rw [hj]
    have hdeg : d+((k-r : ℕ) : ℤ) = m-(r : ℤ) := by omega
    have hf : AnalyticOnNhd ℂ (f1ZPiece P (d+((k-r : ℕ) : ℤ))) U :=
      by rw [hdeg]; exact (hP.2.2.2 r).1
    rw [traceDerivative hP.1 d (k-r) hq hf,hdeg]
    have hcast : (d : ℂ)+((k-r : ℕ) : ℂ)+1 = (m : ℂ)-(r : ℂ)+1 := by exact_mod_cast (show
      d+((k-r : ℕ) : ℤ)+1 = m-(r : ℤ)+1 by omega)
    rw [hcast]
    rfl
  · have hz (j : ℕ) : iteratedDeriv j (h5PiRawTrace P d q j) 0 = 0 :=
      traceDerivHigh hP.1 hP.2.2.1 d hq (by omega)
    change h5PiTraceEval (h5PiRawTrace P d q) = _
    rw [sumAt _ (traceAnalytic hP d hq) 0 (fun j _ => hz j)]
    simp [h5PiRefOp,f1OfDrop,hd]

theorem S_h_5_pi_raw_reference_v1_v1 : T_h_5_pi_raw_reference_v1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro P Q
    funext d y p
    have he : h5PiRawTrace (f1ZAdd P Q) d (y,p) =
        h5PiRawTrace P d (y,p) + h5PiRawTrace Q d (y,p) := by
      funext j t
      simp [h5PiRawTrace,f1ZPiece,f1ZAdd,mul_add]
    change h5PiTraceEval (h5PiRawTrace (f1ZAdd P Q) d (y,p)) =
      h5PiTraceEval _ + h5PiTraceEval _
    rw [he,map_add]
  · intro c P
    funext d y p
    have he : h5PiRawTrace (f1ZSmul c P) d (y,p) = c • h5PiRawTrace P d (y,p) := by
      funext j t
      simp only [h5PiRawTrace,f1ZPiece,f1ZSmul,Pi.smul_apply,smul_eq_mul]
      ring
    change h5PiTraceEval (h5PiRawTrace (f1ZSmul c P) d (y,p)) = c * h5PiTraceEval _
    rw [he,map_smul,smul_eq_mul]
  · intro U hU P Q h d q hq
    exact traceEq hU h d hq
  · intro U m P hP d q hq
    exact rawAgree hP d hq

end ProjectiveTwistorEinsteinGerms.Cards
end
