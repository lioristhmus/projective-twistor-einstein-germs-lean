module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_gevrey_v1
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

private def zeta : F1PhasePt → ℂ := fun q => q.1 2
private def direction : F1PhasePt := (0,Pi.single 2 1)
private abbrev dx := f1DP 2

private theorem f1ToOfDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext k y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m - (k : ℤ) ≤ m)]
  congr 1
  omega

private def s4DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v


private theorem s4DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s4DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s4DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s4DirD v f) U :=
  fun q hq => s4DirD_analyticAt v (hf q hq)

private theorem s4DirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s4DirD v)^[n] f q = iteratedDeriv n (fun t : ℂ => f (q + t • v)) 0 := by
  induction n generalizing f with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, ih (s4DirD_analyticOnNhd v hf) q hq, iteratedDeriv_succ']
    have hlin : ∀ z : F1PhasePt, HasDerivAt (fun t : ℂ => z + t • v) v 0 := fun z => by
      let L : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hL := ((L.hasFDerivAt (x := (0 : ℂ))).const_add z).hasDerivAt
      have h1 : (fun t : ℂ => z + L t) = fun t => z + t • v := funext fun t => by simp [L]
      have h2 : L 1 = v := by simp [L]
      rwa [h1, h2] at hL
    have hev : (fun t : ℂ => s4DirD v f (q + t • v)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => deriv (fun τ : ℂ => f (q + τ • v)) t := by
      have hopen : IsOpen {t : ℂ | q + t • v ∈ U} :=
        hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hq)] with t ht
      have h1 : HasDerivAt (fun τ : ℂ => q + τ • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add q
      exact ((hf (q + t • v) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm
    exact hev.iteratedDeriv_eq n

private theorem s4Cauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ}
    (hr : 0 < r) (hsub : ∀ t ∈ Metric.closedBall (0 : ℂ) r, q + t • v ∈ U)
    (hbound : ∀ t ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + t • v)‖ ≤ M) :
    ‖(s4DirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by simpa using hsub 0 (Metric.mem_closedBall_self hr.le)
  rw [s4DirD_iter_eq_iteratedDeriv v n hU hf q hq]
  have hdiff : DiffContOnCl ℂ (fun t : ℂ => f (q + t • v)) (Metric.ball 0 r) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hmem : q + t • v ∈ U := hsub t (Metric.ball_subset_closedBall ht)
      exact ((hf (q + t • v) hmem).differentiableAt.comp t
        ((differentiableAt_const q).add ((differentiableAt_id).smul_const v))).differentiableWithinAt
    · have hcl : closure (Metric.ball (0 : ℂ) r) = Metric.closedBall 0 r := closure_ball 0 hr.ne'
      rw [hcl] at ht
      have hmap : Continuous (fun τ : ℂ => q + τ • v) := continuous_const.add (continuous_id.smul continuous_const)
      exact (ContinuousAt.comp (g := f) (f := fun τ : ℂ => q + τ • v)
        (hf (q + t • v) (hsub t ht)).continuousAt hmap.continuousAt).continuousWithinAt
  have hnorm := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff
    (fun t ht => hbound t (Metric.sphere_subset_closedBall ht))
  exact hnorm.trans_eq (by ring)


private theorem analyticZeta (q : F1PhasePt) : AnalyticAt ℂ zeta q :=
  ((ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q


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

private def baseBound (m : ℤ) : ℝ := 1 + ‖(m : ℂ) + 1‖

private theorem basePos (m : ℤ) : 0 < baseBound m := by
  unfold baseBound
  positivity

private theorem singleFactor (m : ℤ) (r j : ℕ) :
    ‖(m : ℂ) - (r : ℂ) + 1 - (j : ℂ)‖ ≤ baseBound m * ((r+j+1 : ℕ) : ℝ) := by
  have h : (m : ℂ) - (r : ℂ) + 1 - (j : ℂ) = ((m : ℂ)+1)-((r : ℂ)+(j : ℂ)) := by ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  have h2 := norm_add_le (r : ℂ) (j : ℂ)
  rw [Complex.norm_natCast,Complex.norm_natCast] at h2
  have h3 : ‖(m : ℂ)+1‖ + ‖(r : ℂ)+(j : ℂ)‖ ≤ ‖(m : ℂ)+1‖ + ((r : ℝ)+(j : ℝ)) :=
    add_le_add le_rfl h2
  refine h3.trans ?_
  have n := norm_nonneg ((m : ℂ) + 1)
  have hprod : 0 ≤ ‖(m : ℂ) + 1‖ * ((r : ℝ) + j) := by positivity
  push_cast
  unfold baseBound
  nlinarith

private theorem binomBound (m : ℤ) (r j : ℕ) :
    ‖h5PiBinom ((m : ℂ) - (r : ℂ) + 1) j‖ * (j.factorial : ℝ) * (r.factorial : ℝ)
      ≤ baseBound m ^ j * ((r+j).factorial : ℝ) := by
  induction j with
  | zero => simp [h5PiBinom]
  | succ j ih =>
    rw [h5PiBinom,norm_div,norm_mul,← Nat.cast_succ (R := ℂ),Complex.norm_natCast,
      Nat.factorial_succ,Nat.cast_mul]
    have hn : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      _ = ‖(m : ℂ) - (r : ℂ) + 1 - (j : ℂ)‖ *
          (‖h5PiBinom ((m : ℂ) - (r : ℂ) + 1) j‖ * (j.factorial : ℝ) * (r.factorial : ℝ)) := by
        field_simp [hn]
      _ ≤ (baseBound m * ((r+j+1 : ℕ) : ℝ)) * (baseBound m ^ j * ((r+j).factorial : ℝ)) :=
        mul_le_mul (singleFactor m r j) ih (by positivity) (by positivity [basePos m])
      _ = _ := by
        rw [show r+(j+1) = r+j+1 by omega,pow_succ,Nat.factorial_succ (r+j),Nat.cast_mul]
        ring

private theorem geomBound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1), A^r * B^(k-r)) ≤ (A+B)^k := by
  rw [add_pow]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hc : 1 ≤ (k.choose r : ℝ) := by exact_mod_cast (show 1 ≤ k.choose r from Nat.choose_pos hrk)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc
    (mul_nonneg (pow_nonneg hA _) (pow_nonneg hB _))

private theorem localBound (m : ℤ) (P : F1DropSym) (U : Set F1PhasePt) (hU : IsOpen U)
    (hf : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (q : F1PhasePt)
    (K : Set F1PhasePt) (M A Z δ : ℝ) (hP : f1DropHasGevrey K P M A)
    (hZ : 0 ≤ Z) (hζ : ‖q.1 2‖ ≤ Z) (hδ : 0 < δ) (hK : K ⊆ U)
    (ht : ∀ t ∈ Metric.closedBall (0 : ℂ) δ, h5PiRefPhase q + t • direction ∈ K) (k : ℕ) :
    ‖f1Piece (h5PiRefDrop m P) k q‖ ≤
      M * (A + baseBound m * Z / δ)^k * (k.factorial : ℝ) := by
  have hB : 0 ≤ baseBound m * Z / δ := by positivity [basePos m]
  have hb (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
      ‖(-q.1 2) ^ (k-r) * h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k-r) *
        dx^[k-r] (f1Piece P r) (h5PiRefPhase q)‖ ≤
        M * (k.factorial : ℝ) * (A^r * (baseBound m * Z / δ)^(k-r)) := by
    let j := k-r
    have hj : r+j=k := by dsimp [j]; have := Finset.mem_range.mp hr; omega
    have hd := s4Cauchy_1D_dir direction j hU (hf r) hδ
      (fun t ht' => hK (ht t ht')) (fun t ht' => hP.2.2 r _ (ht t ht'))
    change ‖dx^[j] (f1Piece P r) (h5PiRefPhase q)‖ ≤ _ at hd
    have hp : ‖q.1 2‖^j ≤ Z^j := pow_le_pow_left₀ (norm_nonneg _) hζ _
    have hfBound := binomBound m r j
    rw [hj] at hfBound
    change ‖(-q.1 2)^j * h5PiBinom _ j * dx^[j] (f1Piece P r) (h5PiRefPhase q)‖ ≤ _
    rw [norm_mul,norm_mul,norm_pow,norm_neg]
    calc
      _ ≤ Z^j * ‖h5PiBinom ((m : ℂ)-(r : ℂ)+1) j‖ *
          ((M * A^r * (r.factorial : ℝ)) * (j.factorial : ℝ) / δ^j) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hd (norm_nonneg _) (by positivity)
      _ = (M * A^r * (Z/δ)^j) *
          (‖h5PiBinom ((m : ℂ)-(r : ℂ)+1) j‖ * (j.factorial : ℝ) * (r.factorial : ℝ)) := by
        rw [div_pow]; ring
      _ ≤ (M * A^r * (Z/δ)^j) * (baseBound m ^ j * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfBound (by positivity [hP.1,hP.2.1])
      _ = _ := by change _ = M * (k.factorial : ℝ) * (A^r * (baseBound m * Z / δ)^j)
                  rw [mul_div_assoc,mul_pow]; ring
  unfold f1Piece h5PiRefDrop
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (geomBound hP.2.1.le hB k) (by positivity [hP.1])).trans_eq (by ring)

private theorem tube (U V : Set F1PhasePt) (hU : IsOpen U)
    (hV : ∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U)
    (K : Set F1PhasePt) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ K' : Set F1PhasePt, IsCompact K' ∧ K' ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∀ t ∈ Metric.closedBall (0 : ℂ) δ,
        h5PiRefPhase q + t • direction ∈ K' := by
  let I := h5PiRefPhase '' K
  have hcI : IsCompact I := hK.image_of_continuousOn
    (fun q hq => (analyticRef (hV q (hKV hq)).1).continuousAt.continuousWithinAt)
  have hsI : I ⊆ U := by
    rintro x ⟨q,hq,rfl⟩
    exact (hV q (hKV hq)).2
  obtain ⟨e,he,hsub⟩ := hcI.exists_cthickening_subset_open hU hsI
  let δ := e / (‖direction‖+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let L := fun z : F1PhasePt × ℂ => z.1 + z.2 • direction
  let K' := L '' (I ×ˢ Metric.closedBall (0 : ℂ) δ)
  have hcL : Continuous L := continuous_fst.add (continuous_snd.smul continuous_const)
  refine ⟨K',(hcI.prod (isCompact_closedBall _ _)).image hcL,?_,δ,hδ,?_⟩
  · rintro _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
    have ht' : ‖t‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_eq_norm] using ht
    apply hsub
    apply Metric.mem_cthickening_of_dist_le _ q _ _ hq
    change dist (q+t • direction) q ≤ e
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
    calc
      _ ≤ δ * ‖direction‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
      _ ≤ δ * (‖direction‖+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = e := div_mul_cancel₀ _ (by positivity)
  · exact fun q hq t ht => ⟨(h5PiRefPhase q,t),⟨⟨q,hq,rfl⟩,ht⟩,rfl⟩

private theorem paramSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (h : f4FamilyIsFormalAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) (r : ℕ) :
    AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (P μ)) r) U := by
  intro q hq
  exact ((h.2.2.2.2 r).1 (μ,q) ⟨hμ,hq⟩).comp (analyticAt_const.prod analyticAt_id)

theorem S_h_5_pi_reference_gevrey_v1_v1 : T_h_5_pi_reference_gevrey_v1 := by
  intro E _ _ Ω U V m P hP hV S K hS hSΩ hK hKV
  obtain ⟨K',hcK',hsK',δ,hδ,ht⟩ := tube U V hP.1.2.1 hV K hK hKV
  obtain ⟨M,A,hM,hA,hb⟩ := hP.2 S K' hS hSΩ hcK' hsK'
  have hz : Continuous (fun q : F1PhasePt => ‖q.1 2‖) :=
    continuous_iff_continuousAt.mpr (fun q => (analyticZeta q).continuousAt.norm)
  obtain ⟨Z,hZ⟩ := (hK.image hz).bddAbove
  let L := max Z 0
  have hL : 0 ≤ L := le_max_right _ _
  let B := A+baseBound m*L/δ
  have hB : 0 < B := add_pos_of_pos_of_nonneg hA (by positivity [basePos m])
  refine ⟨M,B,hM,hB,fun μ hμ => ⟨hM,hB,fun k q hq => ?_⟩⟩
  change ‖f1Piece (f1ToDrop m (h5PiRefOp m (P μ))) k q‖ ≤ _
  unfold h5PiRefOp
  rw [f1ToOfDrop]
  exact localBound m (f1ToDrop m (P μ)) U hP.1.2.1
    (paramSlice hP.1 (hSΩ hμ)) q K' M A L δ (hb μ hμ) hL
    ((hZ ⟨q,hq,rfl⟩).trans (le_max_left _ _)) hδ hsK' (ht q hq) k

end ProjectiveTwistorEinsteinGerms.Cards
end
