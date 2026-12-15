module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum01_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Filter Set

private def zeta : F1PhasePt → ℂ := fun q => q.1 2
private def pd : F1PhasePt := (0, Pi.single 2 1)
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
  ((ContinuousLinearMap.apply ℂ ℂ pd).analyticAt _).comp hf.fderiv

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
    exact ih.fderiv.fun_comp fun L => L pd

private theorem derivAlong {f : F1PhasePt → ℂ} (q : F1PhasePt) (c : ℂ)
    (hf : DifferentiableAt ℂ f q) :
    HasDerivAt (fun v : ℂ => f (q + (v*c) • pd)) (c * dx f q) 0 := by
  have hl : HasDerivAt (fun v : ℂ => q + (v*c) • pd) (c • pd) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const c).smul_const pd).const_add q
  have h : HasDerivAt (fun v : ℂ => f (q + (v*c) • pd)) ((fderiv ℂ f q) (c • pd)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hf.hasFDerivAt hl (by simp)
  change HasDerivAt (fun v : ℂ => f (q + (v*c) • pd)) (c • (fderiv ℂ f q) pd) 0
  rw [map_smul] at h
  exact h

private theorem dpFromLine {f : F1PhasePt → ℂ} {q : F1PhasePt} {a : ℂ}
    (hf : DifferentiableAt ℂ f q) (h : HasDerivAt (fun v : ℂ => f (q + v • pd)) a 0) :
    dx f q = a := by
  have h' : HasDerivAt (fun v : ℂ => f (q + v • pd)) (dx f q) 0 := by
    simpa using derivAlong q 1 hf
  exact h'.unique h

private theorem affineFiber (q : F1PhasePt) (v : ℂ) :
    h5PiRefPhase (q + v • pd) = h5PiRefPhase q + (v * (- (zeta q)^2)) • pd := by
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
  have hz' : zeta (q + v • pd) = zeta q := by simp [zeta,pd]
  change (-zeta (q + v • pd)) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
      dx^[k-r] (f1Piece P r) (h5PiRefPhase (q + v • pd)) =
      (-zeta q) ^ (k-r) * h5PiBinom ((m : ℂ) - (r : ℂ) + 1) (k-r) *
        dx^[k-r] (f1Piece P r) (h5PiRefPhase q + (v * (-zeta q ^ 2)) • pd)
  rw [affineFiber, hz']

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
  change fderiv ℂ (fun u => ∑ r ∈ Finset.range (k+1), f r u) q pd = _
  rw [fderiv_fun_sum hd, sum_apply]
  exact Finset.sum_congr rfl fun r _ => dpPhiSummand m k r P hz (hP r)


private def momL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def zL : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 2 : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def baseMom (c a : ℂ) (i : Fin 3) (q : F1PhasePt) : ℂ :=
  (c + a * zeta q) * q.2 i

private theorem baseMom_eval (i : Fin 3) (q : F1PhasePt) :
    baseMom 1 0 i q = q.2 i := by simp [baseMom]

private theorem baseMom_y (c a : ℂ) (i j : Fin 3) :
    f1DY j (baseMom c a i) = baseMom (if j = 2 then a else 0) 0 i := by
  funext q
  have h := (((zL.hasFDerivAt (x := q)).const_mul a).const_add c).mul
    ((momL i).hasFDerivAt (x := q))
  change fderiv ℂ (baseMom c a i) q (Pi.single j 1, 0) = _
  change HasFDerivAt (baseMom c a i) _ q at h
  rw [h.fderiv]
  simp [baseMom,zL,momL,Pi.single_apply,eq_comm,mul_ite,mul_comm]

private theorem iterBaseConst (i j : Fin 3) (c : ℂ) (n : ℕ) :
    (f1DY j)^[n] (baseMom c 0 i) = baseMom (if n = 0 then c else 0) 0 i := by
  cases n with
  | zero => rfl
  | succ n =>
    have e : f1DY j (baseMom c 0 i) = baseMom 0 0 i := by simp [baseMom_y]
    have ez : f1DY j (baseMom 0 0 i) = baseMom 0 0 i := by simp [baseMom_y]
    rw [Function.iterate_succ_apply, e, Function.iterate_fixed ez]
    simp

private theorem iterBaseMom (α : Fin 3 → ℕ) (c a : ℂ) (i : Fin 3) (q : F1PhasePt) :
    f1IterY α (baseMom c a i) q =
      if α 0 = 0 ∧ α 1 = 0 then
        if α 2 = 0 then baseMom c a i q else if α 2 = 1 then a * q.2 i else 0
      else 0 := by
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      cases h2 : α 2 with
      | zero => simp
      | succ n =>
        rw [Function.iterate_succ_apply, baseMom_y, iterBaseConst]
        simp [baseMom]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1
      rw [hn, Function.iterate_succ_apply, baseMom_y, iterBaseConst, iterBaseConst]
      simp [baseMom]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hn, Function.iterate_succ_apply, baseMom_y,
      iterBaseConst, iterBaseConst, iterBaseConst]
    simp [baseMom]

private theorem iterYZero (α : Fin 3 → ℕ) : f1IterY α (fun _ => 0) = fun _ => 0 := by
  have h j : f1DY j (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := by
    funext q
    simp [f1DY]
  simp only [f1IterY,Function.iterate_fixed (h 0),Function.iterate_fixed (h 1),
    Function.iterate_fixed (h 2)]

private theorem sumBaseMom (l : ℕ) (f : F1PhasePt → ℂ) (c a : ℂ) (i : Fin 3)
    (q : F1PhasePt) :
    f1MultiSum l (fun α => ((f1MultiFact α : ℂ))⁻¹ *
      f1IterP α f q * f1IterY α (baseMom c a i) q) =
      if l = 0 then baseMom c a i q * f q else
        if l = 1 then (a * q.2 i) * dx f q else 0 := by
  unfold f1MultiSum
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    rw [Finset.sum_eq_single 0]
    · by_cases hl : l = 0
      · subst l
        simp [iterBaseMom, f1MultiFact, f1IterP]
        ring
      · by_cases hl' : l = 1
        · subst l
          simp [iterBaseMom, f1MultiFact, f1IterP, dx]
          ring
        · simp [iterBaseMom, hl, hl']
    · intro j _ hj
      simp [iterBaseMom, hj]
    · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by simp [iterBaseMom, hj]
  · simp

private theorem rightBaseMom (P : F1DropSym) (c a : ℂ) (i : Fin 3) (k : ℕ)
    (q : F1PhasePt) :
    f1Piece (f1DropProd P (f1DropQ0 (baseMom c a i))) k q =
      baseMom c a i q * f1Piece P k q +
        if k = 0 then 0 else (a * q.2 i) * dx (f1Piece P (k-1)) q := by
  unfold f1Piece f1DropProd
  have h (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
      (∑ s ∈ Finset.range (k+1-r), f1MultiSum (k-r-s) (fun α =>
        ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q *
          f1IterY α (f1Piece (f1DropQ0 (baseMom c a i)) s) q)) =
      if k-r = 0 then baseMom c a i q * f1Piece P r q
      else if k-r = 1 then (a * q.2 i) * dx (f1Piece P r) q else 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [show f1Piece (f1DropQ0 (baseMom c a i)) 0 = baseMom c a i from rfl]
      exact sumBaseMom (k-r) (f1Piece P r) c a i q
    · intro s _ hs
      have e : f1Piece (f1DropQ0 (baseMom c a i)) s = fun _ => 0 := by
        funext u
        simp [f1Piece,f1DropQ0,hs]
      simp [e, f1MultiSum, iterYZero]
    · intro hn
      simp only [Finset.mem_range] at hn hr
      omega
  change (∑ r ∈ Finset.range (k+1), ∑ s ∈ Finset.range (k+1-r),
    f1MultiSum (k-r-s) (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q *
      f1IterY α (f1Piece (f1DropQ0 (baseMom c a i)) s) q)) = _
  rw [Finset.sum_congr rfl h]
  cases k with
  | zero => simp [f1Piece]
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ez : (∑ r ∈ Finset.range k, if k+1-r=0 then baseMom c a i q * f1Piece P r q
        else if k+1-r=1 then (a*q.2 i) * dx (f1Piece P r) q else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        simp only [Finset.mem_range] at hr
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ez]
    simp [add_comm, f1Piece]
    exact Or.inl rfl

private theorem momOnLine (i : Fin 2) (q : F1PhasePt) (v : ℂ) :
    (q + v • pd).2 i.castSucc = q.2 i.castSucc := by
  have hi : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
  simp [pd, hi]

private theorem dpMomMul (i : Fin 2) (n : ℕ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    dx^[n] (fun u => u.2 i.castSucc * f u) =ᶠ[𝓝 q]
      fun u => u.2 i.castSucc * dx^[n] f u := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (dpCongr 1 ih).trans ?_
    filter_upwards [(analyticIterDp n hf).eventually_analyticAt] with u hu
    apply dpFromLine (((momL i.castSucc).analyticAt u).mul hu).differentiableAt
    have h : HasDerivAt (fun v : ℂ => u.2 i.castSucc * dx^[n] f (u + v • pd))
        (u.2 i.castSucc * dx (dx^[n] f) u) 0 := by
      simpa only [mul_one,one_mul] using
        (derivAlong u 1 hu.differentiableAt).const_mul (u.2 i.castSucc)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      change (u + v • pd).2 i.castSucc * _ = _
      rw [momOnLine])

private theorem piMom01 (i : Fin 2) (q : F1PhasePt) :
    (h5PiRefPhase q).2 i.castSucc = zeta q * q.2 i.castSucc := by
  fin_cases i <;> rfl

private theorem refMom (i : Fin 2) :
    h5PiRefDrop 1 (f1DropQ0 (baseMom 1 0 i.castSucc)) = f1DropQ0 (baseMom 0 1 i.castSucc) := by
  funext k y p
  let q : F1PhasePt := (y,p)
  unfold h5PiRefDrop
  push_cast
  change (∑ r ∈ Finset.range (k+1), (-zeta q)^(k-r) *
    h5PiBinom ((1 : ℂ)-(r : ℂ)+1) (k-r) *
      dx^[k-r] (f1Piece (f1DropQ0 (baseMom 1 0 i.castSucc)) r) (h5PiRefPhase q)) = _
  rw [Finset.sum_eq_single 0]
  · rw [show f1Piece (f1DropQ0 (baseMom 1 0 i.castSucc)) 0 =
      (fun u => u.2 i.castSucc) from funext (baseMom_eval _)]
    cases k with
    | zero => simp [piMom01, h5PiBinom, f1DropQ0,baseMom,zeta,q]
    | succ k =>
      have ep : dx (fun u : F1PhasePt => u.2 i.castSucc) = fun _ => 0 := by
        funext u
        apply dpFromLine ((momL i.castSucc).differentiableAt) 
        exact (hasDerivAt_const (0 : ℂ) (u.2 i.castSucc)).congr_of_eventuallyEq
          (Eventually.of_forall (momOnLine i u))
      have ez : dx (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := by
        funext u
        simp [dx,f1DP]
      rw [Nat.sub_zero,Function.iterate_succ_apply,ep,Function.iterate_fixed ez]
      simp [f1DropQ0]
  · intro r _ hr
    have e : f1Piece (f1DropQ0 (baseMom 1 0 i.castSucc)) r = fun _ => 0 := by
      funext u
      simp [f1Piece,f1DropQ0,hr]
    have ez : dx (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := by
      funext u
      simp [dx,f1DP]
    rw [e,Function.iterate_fixed ez,mul_zero]
  · simp

private theorem momSource (P : F1DropSym) (i : Fin 2) (r : ℕ) :
    f1Piece (f1DropProd P (f1DropQ0 (baseMom 1 0 i.castSucc))) r =
      fun u => u.2 i.castSucc * f1Piece P r u := by
  funext q
  rw [rightBaseMom,baseMom_eval]
  split <;> simp

private theorem piMomProduct (m : ℤ) (P : F1DropSym) (i : Fin 2) (k : ℕ)
    {q : F1PhasePt} (hz : zeta q ≠ 0)
    (ha : ∀ r, AnalyticAt ℂ (f1Piece P r) (h5PiRefPhase q)) :
    f1Piece (h5PiRefDrop (m+1) (f1DropProd P (f1DropQ0 (baseMom 1 0 i.castSucc)))) k q =
    f1Piece (f1DropProd (h5PiRefDrop m P)
      (h5PiRefDrop 1 (f1DropQ0 (baseMom 1 0 i.castSucc)))) k q := by
  rw [refMom,rightBaseMom]
  have left :
      f1Piece (h5PiRefDrop (m+1) (f1DropProd P (f1DropQ0 (baseMom 1 0 i.castSucc)))) k q =
      ∑ r ∈ Finset.range (k+1), (-zeta q)^(k-r) *
        h5PiBinom ((m : ℂ)-(r : ℂ)+1+1) (k-r) *
          (zeta q * q.2 i.castSucc * dx^[k-r] (f1Piece P r) (h5PiRefPhase q)) := by
    unfold f1Piece h5PiRefDrop
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [momSource, (dpMomMul i (k-r) (ha r)).eq_of_nhds,piMom01]
    simp only [Int.cast_add, Int.cast_one]
    rw [show (m : ℂ) + 1 - (r : ℂ) + 1 = (m : ℂ) - (r : ℂ) + 1 + 1 by ring]
    rfl
  rw [left]
  cases k with
  | zero => simp [f1Piece,h5PiRefDrop,baseMom,h5PiBinom]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, baseMom,
      zero_add, one_mul]
    rw [dpPhi m k P hz ha]
    change (∑ r ∈ Finset.range (k+1+1), _) =
      (zeta q * q.2 i.castSucc) *
        (∑ r ∈ Finset.range (k+1+1), (-zeta q)^(k+1-r) *
          h5PiBinom ((m : ℂ)-(r : ℂ)+1) (k+1-r) *
            dx^[k+1-r] (f1Piece P r) (h5PiRefPhase q)) +
        q.2 i.castSucc * (∑ r ∈ Finset.range (k+1), _)
    rw [Finset.mul_sum,Finset.mul_sum, Finset.sum_range_succ _ (k+1),
      Finset.sum_range_succ _ (k+1)]
    conv_rhs => rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have h : k+1-r = (k-r)+1 := by simp only [Finset.mem_range] at hr; omega
      rw [h,binomPascal,pow_succ]
      ring
    · simp [h5PiBinom]

theorem S_h_5_pi_reference_momentum01_v1_v1 : T_h_5_pi_reference_momentum01_v1 := by
  intro U m P i hP d q hq
  by_cases hd : d ≤ m+1
  · have hD : f1ToDrop 1 (f1ZCoordP i.castSucc) =
        f1DropQ0 (baseMom 1 0 i.castSucc) := by
      rw [f1ZCoordP, f1ToOfDrop]
      congr 1
      exact funext fun q => (baseMom_eval _ q).symm
    unfold h5PiRefOp f1ZProd
    simp only [f1ToOfDrop, hD]
    simpa only [f1OfDrop, ite_eq_left hd, f1Piece] using
      piMomProduct m (f1ToDrop m P) i ((m+1-d).toNat) hq.1
        (fun r => hP r _ hq.2)
  · simp [h5PiRefOp,f1ZProd,f1OfDrop,hd]

end ProjectiveTwistorEinsteinGerms.Cards
end
