module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_laurent_kernel_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Filter Set

private def yd (i : Fin 3) : F1PhasePt := (Pi.single i 1,0)
private def pd (i : Fin 3) : F1PhasePt := (0,Pi.single i 1)
private def Deriv (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ :=
  fderiv ℂ f q v

private def scalIndep (v : F1PhasePt) (f : F1PhasePt → ℂ) : Prop :=
  ∀ q (c : ℂ), f (q+c • v) = f q

private theorem indepD {v : F1PhasePt} {f : F1PhasePt → ℂ}
    (h : scalIndep v f) : Deriv v f = fun _ => 0 := by
  funext q
  by_cases hd : DifferentiableAt ℂ f q
  · have hv : HasDerivAt (fun c : ℂ => q + c • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add q)
    have hp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hd.hasFDerivAt hv (by simp)
    have hc : HasDerivAt (fun c : ℂ => f (q+c • v)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (f q)).congr_of_eventuallyEq (Eventually.of_forall (h q))
    exact hp.unique hc
  · simp [Deriv, fderiv_zero_of_not_differentiableAt hd]

private theorem indepPres {v w : F1PhasePt} {f : F1PhasePt → ℂ}
    (h : scalIndep v f) : scalIndep v (Deriv w f) := by
  intro q c
  have hfun : (fun u => f (u+c • v)) = f := funext fun u => h u c
  have e : fderiv ℂ (fun u => f (u+c • v)) q = fderiv ℂ f (q+c • v) :=
    fderiv_comp_add_right _
  rw [hfun] at e
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L w) e.symm

private theorem indepIter {v w : F1PhasePt} {f : F1PhasePt → ℂ}
    (h : scalIndep v f) (n : ℕ) : scalIndep v ((Deriv w)^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact indepPres ih

private theorem iterZero (v : F1PhasePt) (n : ℕ) :
    (Deriv v)^[n] (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) :=
  Function.iterate_fixed (indepD (v := v) (f := fun _ => 0) (fun _ _ => rfl)) n

private theorem iterIndepZero {v : F1PhasePt} {f : F1PhasePt → ℂ}
    (h : scalIndep v f) {n : ℕ} (hn : n ≠ 0) :
    (Deriv v)^[n] f = fun _ => 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Function.iterate_succ_apply,indepD h,iterZero]

private theorem iterMultiZero (d : Fin 3 → F1PhasePt) (α : Fin 3 → ℕ)
    (j : Fin 3) {f : F1PhasePt → ℂ}
    (h : scalIndep (d j) f) (hj : α j ≠ 0) :
    (Deriv (d 2))^[α 2] ((Deriv (d 1))^[α 1] ((Deriv (d 0))^[α 0] f)) = fun _ => 0 := by
  fin_cases j
  · change scalIndep (d 0) f at h
    change α 0 ≠ 0 at hj
    rw [iterIndepZero h hj,iterZero,iterZero]
  · change scalIndep (d 1) f at h
    change α 1 ≠ 0 at hj
    have hw : scalIndep (d 1) ((Deriv (d 0))^[α 0] f) := indepIter h (α 0)
    rw [iterIndepZero hw hj,iterZero]
  · exact iterIndepZero (indepIter (indepIter h (α 0)) (α 1)) hj

private theorem indMom (target : Bool) (e : ℤ) (i : Fin 3) (hi : i ≠ 0) :
    scalIndep (pd i) (fun q => h5LaurentMomentum target q ^ e) := by
  intro q c
  have he : (q+c • pd i).2 0 = q.2 0 := by simp [pd,hi]
  have hy : (q+c • pd i).1 = q.1 := by simp [pd]
  cases target
  · change (q+c • pd i).2 0 ^ e = q.2 0 ^ e
    rw [he]
  · change ((q+c • pd i).1 2 * (q+c • pd i).2 0)^e = _
    rw [hy,he]
    rfl

private theorem indBase (target : Bool) (e : ℤ) (i : Fin 3) (hi : i ≠ 2) :
    scalIndep (yd i) (fun q => h5LaurentMomentum target q ^ e) := by
  intro q c
  have h : (q+c • yd i).1 2 = q.1 2 := by simp [yd,hi]
  have hp : (q+c • yd i).2 = q.2 := by simp [yd]
  cases target
  · change (q+c • yd i).2 0 ^ e = q.2 0 ^ e
    rw [hp]
  · change ((q+c • yd i).1 2 * (q+c • yd i).2 0)^e = _
    rw [h,hp]
    rfl

private theorem refPow (e : ℤ) :
    h5PiRefDrop e (h5LaurentSymbol false e) = h5LaurentSymbol true e := by
  funext k y p
  let q : F1PhasePt := (y,p)
  change (∑ r ∈ Finset.range (k+1),
    (-y 2)^(k-r) * h5PiBinom ((e : ℂ)-(r : ℂ)+1) (k-r) *
      (f1DP 2)^[k-r] (f1Piece (h5LaurentSymbol false e) r) (h5PiRefPhase q)) = _
  rw [Finset.sum_eq_single 0]
  · rw [show f1Piece (h5LaurentSymbol false e) 0 = (fun q => h5LaurentMomentum false q ^ e) from rfl]
    by_cases hk : k=0
    · subst k
      simp [h5PiBinom,h5LaurentSymbol,f1DropQ0,h5LaurentMomentum,h5PiRefPhase,q]
    · rw [Nat.sub_zero,show f1DP 2 = Deriv (pd 2) from rfl,
        iterIndepZero (indMom false e 2 (by decide)) hk,mul_zero]
      simp [h5LaurentSymbol,f1DropQ0,hk]
  · intro r _ hr
    have h : f1Piece (h5LaurentSymbol false e) r = fun _ => 0 := by
      funext q; simp [f1Piece,h5LaurentSymbol,f1DropQ0,hr]
    rw [h,show f1DP 2 = Deriv (pd 2) from rfl,iterZero,mul_zero]
  · simp

private theorem pureProd (target : Bool) (e f : ℤ) (l : ℕ) (q : F1PhasePt) :
    f1MultiSum l (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (fun u => h5LaurentMomentum target u ^ e) q *
      f1IterY α (fun u => h5LaurentMomentum target u ^ f) q) =
      if l=0 then (h5LaurentMomentum target q)^e * (h5LaurentMomentum target q)^f else 0 := by
  by_cases hl : l=0
  · subst l
    simp [f1MultiSum,f1MultiFact,f1IterP,f1IterY]
  · rw [ite_eq_right hl]
    unfold f1MultiSum
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    let α : Fin 3 → ℕ := ![a,b,l-a-b]
    change ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α (fun u => h5LaurentMomentum target u ^ e) q *
      f1IterY α (fun u => h5LaurentMomentum target u ^ f) q = 0
    by_cases h : a=0
    · by_cases h' : b=0
      · have hn : α 2 ≠ 0 := by change l-a-b ≠ 0; omega
        have hP : f1IterP α (fun u => h5LaurentMomentum target u ^ e) = fun _ => 0 :=
          iterMultiZero pd α 2 (indMom target e 2 (by decide)) hn
        rw [hP,mul_zero,zero_mul]
      · have hY : f1IterY α (fun u => h5LaurentMomentum target u ^ f) = fun _ => 0 :=
          iterMultiZero yd α 1 (indBase target f 1 (by decide)) h'
        rw [hY,mul_zero]
    · have hY : f1IterY α (fun u => h5LaurentMomentum target u ^ f) = fun _ => 0 :=
        iterMultiZero yd α 0 (indBase target f 0 (by decide)) h
      rw [hY,mul_zero]

private theorem iterPZero (α : Fin 3 → ℕ) : f1IterP α (fun _ => 0) = fun _ => 0 := by
  change (Deriv (pd 2))^[α 2]
    ((Deriv (pd 1))^[α 1] ((Deriv (pd 0))^[α 0] (fun _ => 0))) = _
  rw [iterZero,iterZero,iterZero]

private theorem iterYZero (α : Fin 3 → ℕ) : f1IterY α (fun _ => 0) = fun _ => 0 := by
  change (Deriv (yd 2))^[α 2]
    ((Deriv (yd 1))^[α 1] ((Deriv (yd 0))^[α 0] (fun _ => 0))) = _
  rw [iterZero,iterZero,iterZero]

private theorem powProd {U : Set F1PhasePt} (target : Bool) (e f : ℤ) (k : ℕ)
    (hn : ∀ q ∈ U, h5LaurentMomentum target q ≠ 0) :
    h5DropAgree U k (f1DropProd (h5LaurentSymbol target e) (h5LaurentSymbol target f))
      (h5LaurentSymbol target (e+f)) := by
  intro j _ q hq
  change f1DropProd _ _ j q.1 q.2 = _
  unfold f1DropProd
  rw [Finset.sum_eq_single 0]
  · rw [Nat.sub_zero,Finset.sum_eq_single 0]
    · rw [Nat.sub_zero,
        show f1Piece (h5LaurentSymbol target e) 0 = (fun q => h5LaurentMomentum target q^e) from rfl,
        show f1Piece (h5LaurentSymbol target f) 0 = (fun q => h5LaurentMomentum target q^f) from rfl,
        pureProd]
      by_cases hj : j=0
      · simp [f1Piece,h5LaurentSymbol,f1DropQ0,hj,zpow_add₀ (hn q hq)]
      · simp [f1Piece,h5LaurentSymbol,f1DropQ0,hj]
    · intro s _ hs
      have h : f1Piece (h5LaurentSymbol target f) s = fun _ => 0 := by
        funext q; simp [f1Piece,h5LaurentSymbol,f1DropQ0,hs]
      simp [h,f1MultiSum,iterYZero]
    · simp
  · intro r _ hr
    have h : f1Piece (h5LaurentSymbol target e) r = fun _ => 0 := by
      funext q; simp [f1Piece,h5LaurentSymbol,f1DropQ0,hr]
    simp [h,f1MultiSum,iterPZero]
  · simp

private def yL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
private def pL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem formalPure {U : Set F1PhasePt} (e : ℤ) (f : F1PhasePt → ℂ)
    (ha : AnalyticOnNhd ℂ f U) (hh : f1IsHomog e U f) :
    h5DropFormal e U (f1DropQ0 f) := by
  intro r
  by_cases hr : r=0
  · subst r
    change AnalyticOnNhd ℂ f U ∧ f1IsHomog (e-(0 : ℤ)) U f
    rw [sub_zero]
    exact ⟨ha,hh⟩
  · have h : f1Piece (f1DropQ0 f) r = fun _ => 0 := by funext q; simp [f1Piece,f1DropQ0,hr]
    rw [h]
    exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ => (mul_zero _).symm⟩

private theorem formalPow {U : Set F1PhasePt} (target : Bool) (e : ℤ)
    (hn : ∀ q ∈ U, h5LaurentMomentum target q ≠ 0) :
    h5DropFormal e U (h5LaurentSymbol target e) := by
  apply formalPure
  · intro q hq
    have ha : AnalyticAt ℂ (h5LaurentMomentum target) q := by
      cases target
      · exact (pL 0).analyticAt q
      · exact ((yL 2).analyticAt q).mul ((pL 0).analyticAt q)
    cases e with
    | ofNat n =>
      change AnalyticAt ℂ (h5LaurentMomentum target ^ n) q
      exact ha.pow n
    | negSucc n =>
      change AnalyticAt ℂ ((h5LaurentMomentum target ^ (n+1))⁻¹) q
      exact (ha.pow (n+1)).inv (pow_ne_zero _ (hn q hq))
  · intro q hq c hc
    have e' : h5LaurentMomentum target (q.1,c • q.2) = c * h5LaurentMomentum target q := by
      cases target
      · simp [h5LaurentMomentum]
      · simp [h5LaurentMomentum]; ring
    change h5LaurentMomentum target (q.1,c • q.2)^e = c^e * h5LaurentMomentum target q^e
    rw [e',mul_zpow]

theorem S_h_5_pi_reference_laurent_kernel_v1_v1 : T_h_5_pi_reference_laurent_kernel_v1 := by
  refine ⟨?_,fun _ t e h => formalPow t e h,refPow,fun _ t e f k h => powProd t e f k h,?_,?_⟩
  · intro U i
    apply formalPure
    · exact fun q _ => (pL i).analyticAt q
    · intro q _ c _
      simp
  · intro t
    funext r y p
    simp [h5LaurentSymbol,f1DropQ0,f1DropOne]
  · funext r y p
    simp [h5LaurentSymbol,h5MomentumSymbol,f1DropQ0,h5LaurentMomentum]

end ProjectiveTwistorEinsteinGerms.Cards
end
