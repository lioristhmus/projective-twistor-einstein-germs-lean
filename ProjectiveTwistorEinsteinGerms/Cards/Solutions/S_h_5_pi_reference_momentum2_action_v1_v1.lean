module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_momentum2_action_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

private def yL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def pL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private abbrev Y := f1DY
private abbrev D := f1DP
private def z (q : F1PhasePt) := q.1 2
private def p2 (q : F1PhasePt) := q.2 2
private def top (q : F1PhasePt) := (h5PiRefPhase q).2 2
private def low (q : F1PhasePt) := -2 * z q
private def δ (j : Fin 3) : ℂ := if j = 2 then 1 else 0

private theorem dYLin (i j : Fin 3) (q : F1PhasePt) :
    Y j (fun u => u.1 i) q = if i = j then 1 else 0 := by
  change fderiv ℂ (yL i) q (Pi.single j 1, 0) = _
  rw [(yL i).fderiv]
  simp [yL, Pi.single_apply]

private theorem dYMom (i j : Fin 3) (q : F1PhasePt) :
    Y j (fun u => u.2 i) q = 0 := by
  change fderiv ℂ (pL i) q (Pi.single j 1, 0) = _
  rw [(pL i).fderiv]
  rfl

private theorem dPMom (i j : Fin 3) (q : F1PhasePt) :
    D j (fun u => u.2 i) q = if i = j then 1 else 0 := by
  change fderiv ℂ (pL i) q (0, Pi.single j 1) = _
  rw [(pL i).fderiv]
  simp [pL, Pi.single_apply]

private theorem yMul (j : Fin 3) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    Y j (fun u => f u * g u) q = f q * Y j g q + Y j f q * g q := by
  unfold Y f1DY
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul, mul_comm]

private theorem Ksum (q : F1PhasePt) : f1EulerK q = ∑ i : Fin 3, q.1 i * q.2 i := by
  rw [Fin.sum_univ_three]
  rfl

private theorem KSmooth (q : F1PhasePt) : DifferentiableAt ℂ f1EulerK q := by
  have d i : DifferentiableAt ℂ (fun u : F1PhasePt => u.1 i * u.2 i) q :=
    ((yL i).differentiableAt).mul ((pL i).differentiableAt)
  exact ((d 0).add (d 1)).add (d 2)

private theorem dYK (j : Fin 3) (q : F1PhasePt) : Y j f1EulerK q = q.2 j := by
  have d i : DifferentiableAt ℂ (fun u : F1PhasePt => u.1 i * u.2 i) q :=
    ((yL i).differentiableAt).mul ((pL i).differentiableAt)
  have e : f1EulerK = fun u => ∑ i : Fin 3, u.1 i * u.2 i := funext Ksum
  rw [e]
  unfold Y f1DY
  rw [fderiv_fun_sum (fun i _ => d i), sum_apply]
  change (∑ i : Fin 3, Y j (fun u => u.1 i * u.2 i) q) = _
  simp_rw [yMul j (f := fun u => u.1 _) (g := fun u => u.2 _)
    ((yL _).differentiableAt) ((pL _).differentiableAt),dYMom,dYLin,
    mul_zero,zero_add,ite_mul,one_mul,zero_mul]
  simp

private def top₁ (i : Fin 3) (q : F1PhasePt) := -z q * q.2 i - δ i * f1EulerK q
private def top₂ (i j : Fin 3) (q : F1PhasePt) := -δ j * q.2 i - δ i * q.2 j

private theorem dYTop (i : Fin 3) : Y i top = top₁ i := by
  funext q
  have e : top = fun u => (-z u) * f1EulerK u := by
    funext u
    rfl
  have hz : DifferentiableAt ℂ (fun u => -z u) q := (yL 2).differentiableAt.neg
  rw [e,yMul i hz (KSmooth q),dYK]
  have h : Y i (fun u => -z u) q = -(δ i) := by
    unfold Y f1DY
    rw [fderiv_fun_neg,neg_apply]
    change -(Y i (fun u => u.1 2) q) = _
    rw [dYLin]
    simp [δ,eq_comm]
  rw [h]
  simp [top₁]
  ring

private theorem dYTop₁ (i j : Fin 3) : Y j (top₁ i) = top₂ i j := by
  funext q
  have h1 : DifferentiableAt ℂ (fun u : F1PhasePt => -z u * u.2 i) q :=
    ((yL 2).differentiableAt.neg).mul (pL i).differentiableAt
  have h2 : DifferentiableAt ℂ (fun u => δ i * f1EulerK u) q :=
    (KSmooth q).const_mul (δ i)
  have e : Y j (top₁ i) q =
      Y j (fun u => -z u * u.2 i) q - Y j (fun u => δ i * f1EulerK u) q := by
    change fderiv ℂ (fun u => -z u * u.2 i - δ i * f1EulerK u) q _ = _
    rw [fderiv_fun_sub h1 h2]
    rfl
  have hz : DifferentiableAt ℂ (fun u => -z u) q := (yL 2).differentiableAt.neg
  have hp : DifferentiableAt ℂ (fun u : F1PhasePt => u.2 i) q := (pL i).differentiableAt
  have hc : DifferentiableAt ℂ (fun _ : F1PhasePt => δ i) q := differentiableAt_const _
  rw [e,yMul j hz hp,yMul j hc (KSmooth q),dYK,dYMom]
  have h : Y j (fun u => -z u) q = -(δ j) := by
    unfold Y f1DY
    rw [fderiv_fun_neg,neg_apply]
    change -(Y j (fun u => u.1 2) q) = _
    rw [dYLin]
    simp [δ,eq_comm]
  rw [h]
  simp [top₂,f1DY]

private theorem dYMomLinear (a b : ℂ) (i j j' : Fin 3) :
    Y j' (fun u => a * u.2 i + b * u.2 j) = fun _ => 0 := by
  funext q
  change fderiv ℂ (fun u => a * pL i u + b * pL j u) q _ = _
  have e : (fun u => a * pL i u + b * pL j u) =
      ((a • pL i + b • pL j : F1PhasePt →L[ℂ] ℂ) : F1PhasePt → ℂ) := rfl
  rw [e,ContinuousLinearMap.fderiv]
  simp [pL]

private theorem dYTop₂ (i j k : Fin 3) : Y k (top₂ i j) = fun _ => 0 := by
  convert dYMomLinear (-δ j) (-δ i) i j k using 2
  funext u
  simp only [top₂]; ring

private theorem dYLow (i : Fin 3) : Y i low = fun _ => -2 * δ i := by
  funext q
  have e : low = ((-2 : ℂ) • yL 2 : F1PhasePt →L[ℂ] ℂ) := rfl
  unfold Y f1DY
  rw [e, ContinuousLinearMap.fderiv]
  simp [yL,δ,Pi.single_apply,eq_comm,mul_ite]

private theorem dYConst (i : Fin 3) (c : ℂ) : Y i (fun _ => c) = fun _ => 0 := by
  funext q
  simp [f1DY]

private def yZeroAfter : ℕ → (F1PhasePt → ℂ) → Prop
  | 0, f => f = fun _ => 0
  | n+1, f => ∀ i, yZeroAfter n (Y i f)

private theorem zeroAfter (n : ℕ) : yZeroAfter n (fun _ => 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro i
    rw [dYConst]
    exact ih

private theorem zeroAfterIter (i : Fin 3) (k n : ℕ) (f : F1PhasePt → ℂ)
    (h : yZeroAfter n f) : yZeroAfter (n-k) ((Y i)^[k] f) := by
  induction k generalizing n f with
  | zero => exact h
  | succ k ih =>
    cases n with
    | zero =>
      change f = (fun _ => 0) at h
      rw [h, Function.iterate_fixed (dYConst i 0)]
      exact zeroAfter _
    | succ n =>
      rw [Function.iterate_succ_apply, show n+1-(k+1) = n-k by omega]
      exact ih n _ (h i)

private theorem multiVanish (n : ℕ) (f : F1PhasePt → ℂ) (hf : yZeroAfter n f)
    (α : Fin 3 → ℕ) (h : n ≤ α 0 + α 1 + α 2) :
    f1IterY α f = fun _ => 0 := by
  have h0 := zeroAfterIter 0 (α 0) n f hf
  have h1 := zeroAfterIter 1 (α 1) (n-α 0) _ h0
  have h2 := zeroAfterIter 2 (α 2) (n-α 0-α 1) _ h1
  rw [show n-α 0-α 1-α 2=0 by omega] at h2
  exact h2

private theorem topVan : yZeroAfter 3 top := by
  intro i
  rw [dYTop]
  intro j
  rw [dYTop₁]
  exact dYTop₂ i j

private theorem lowVan : yZeroAfter 2 low := by
  intro i
  rw [dYLow]
  intro j
  exact dYConst j _

private theorem momVan : yZeroAfter 1 p2 := by
  intro i
  exact funext (dYMom 2 i)

private theorem zeroSum {n l : ℕ} {f : F1PhasePt → ℂ} (h : yZeroAfter n f)
    (hl : n ≤ l) (g : (Fin 3 → ℕ) → ℂ) (q : F1PhasePt) :
    f1MultiSum l (fun α => g α * f1IterY α f q) = 0 := by
  unfold f1MultiSum
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have he : f1IterY (![a,b,l-a-b]) f = fun _ => 0 := by
    apply multiVanish n f h
    change n ≤ a + b + (l-a-b)
    simp only [Finset.mem_range] at ha hb
    omega
  change g ![a,b,l-a-b] * f1IterY ![a,b,l-a-b] f q = 0
  rw [he,mul_zero]

private theorem sumLen0 (g : (Fin 3 → ℕ) → ℂ) : f1MultiSum 0 g = g ![0,0,0] := by
  simp [f1MultiSum]

private theorem sumLen1 (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![1,0,0] + g ![0,1,0] + g ![0,0,1] := by
  simp [f1MultiSum,Finset.sum_range_succ]
  ring

private theorem sumLen2 (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 2 g = g ![2,0,0] + g ![1,1,0] + g ![0,2,0] +
      g ![1,0,1] + g ![0,1,1] + g ![0,0,2] := by
  simp [f1MultiSum,Finset.sum_range_succ]
  ring

private def count (f g : F1PhasePt → ℂ) (q : F1PhasePt) (l : ℕ) :=
  f1MultiSum l (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q * f1IterY α g q)

private theorem topCount (f : F1PhasePt → ℂ) (q : F1PhasePt) (l : ℕ) :
    count f top q l =
      if l = 0 then top q * f q
      else if l = 1 then -z q * (∑ i : Fin 3, q.2 i * D i f q) - f1EulerK q * D 2 f q
      else if l = 2 then -(∑ i : Fin 3, q.2 i * D 2 (D i f) q) else 0 := by
  unfold count
  rcases l with _ | _ | _ | l
  · rw [sumLen0]
    simp [f1MultiFact,f1IterP,f1IterY,mul_comm]
  · rw [sumLen1]
    simp [f1MultiFact,f1IterP,f1IterY,dYTop,top₁,δ,Fin.sum_univ_three]
    ring
  · rw [sumLen2]
    norm_num [f1MultiFact,f1IterP,f1IterY,Function.iterate_succ_apply',
      dYTop,dYTop₁,top₂,δ,Fin.sum_univ_three]
    ring
  · simpa using zeroSum topVan (by omega : 3 ≤ l+3)
      (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q) q

private theorem lowCount (f : F1PhasePt → ℂ) (q : F1PhasePt) (l : ℕ) :
    count f low q l =
      if l = 0 then low q * f q else if l = 1 then -2 * D 2 f q else 0 := by
  unfold count
  rcases l with _ | _ | l
  · rw [sumLen0]
    simp [f1MultiFact,f1IterP,f1IterY,mul_comm]
  · rw [sumLen1]
    simp [f1MultiFact,f1IterP,f1IterY,dYLow,δ,mul_comm]
  · simpa using zeroSum lowVan (by omega : 2 ≤ l+2)
      (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q) q

private theorem momCount (f : F1PhasePt → ℂ) (q : F1PhasePt) (l : ℕ) :
    count f p2 q l = if l = 0 then p2 q * f q else 0 := by
  unfold count
  cases l with
  | zero => rw [sumLen0]; simp [f1MultiFact,f1IterP,f1IterY,mul_comm]
  | succ l =>
    simpa using zeroSum momVan (by omega : 1 ≤ l+1)
      (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q) q

private theorem refImage :
    h5PiRefDrop 1 (f1DropQ0 p2) = h5PiMom2Symbol := by
  funext k y p
  let q : F1PhasePt := (y,p)
  unfold h5PiRefDrop
  push_cast
  change (∑ r ∈ Finset.range (k+1), (-z q)^(k-r) *
    h5PiBinom ((1 : ℂ)-(r : ℂ)+1) (k-r) *
      (D 2)^[k-r] (f1Piece (f1DropQ0 p2) r) (h5PiRefPhase q)) = _
  have lin : D 2 p2 = fun _ => 1 := by
    funext u
    change D 2 (fun t : F1PhasePt => t.2 2) u = 1
    simpa using dPMom 2 2 u
  have hc (c : ℂ) : D 2 (fun _ => c) = (fun _ => 0 : F1PhasePt → ℂ) := by
    funext u
    simp [f1DP]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.sub_zero,show f1Piece (f1DropQ0 p2) 0 = p2 from rfl]
    rcases k with _ | _ | k
    · simp [h5PiMom2Symbol,h5PiBinom, q,p2]
    · simp [h5PiMom2Symbol,h5PiBinom,lin,z,q]; ring
    · rw [Function.iterate_succ_apply,lin,Function.iterate_succ_apply,hc,
        Function.iterate_fixed (hc 0),mul_zero]
      simp [h5PiMom2Symbol]
  · intro r _ hr
    have e : f1Piece (f1DropQ0 p2) r = fun _ => 0 := by
      funext u
      simp [f1Piece,f1DropQ0,hr]
    rw [e,Function.iterate_fixed (hc 0),mul_zero]
  · simp

private theorem zeroCount (f : F1PhasePt → ℂ) (q : F1PhasePt) (l : ℕ) :
    count f (fun _ => 0) q l = 0 :=
  zeroSum (zeroAfter 0) (Nat.zero_le l) _ q

private theorem sourceProduct (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1Piece (f1DropProd P (f1DropQ0 p2)) k q = p2 q * f1Piece P k q := by
  change (∑ r ∈ Finset.range (k+1), ∑ s ∈ Finset.range (k+1-r),
    count (f1Piece P r) (f1Piece (f1DropQ0 p2) s) q (k-r-s)) = _
  have h (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
      (∑ s ∈ Finset.range (k+1-r), count (f1Piece P r)
        (f1Piece (f1DropQ0 p2) s) q (k-r-s)) =
      if k-r = 0 then p2 q * f1Piece P r q else 0 := by
    rw [Finset.sum_eq_single 0]
    · exact momCount _ q _
    · intro s _ hs
      have e : f1Piece (f1DropQ0 p2) s = fun _ => 0 := by
        funext u; simp [f1Piece,f1DropQ0,hs]
      rw [e,zeroCount]
    · simp only [Finset.mem_range] at hr ⊢; omega
  rw [Finset.sum_congr rfl h,Finset.sum_eq_single k]
  · simp
  · intro r hr ne
    simp only [Finset.mem_range] at hr
    rw [ite_eq_right (by omega)]
  · simp

private theorem targetNear (k r : ℕ) (hr : r ≤ k) (f : F1PhasePt → ℂ) (q : F1PhasePt) :
    (∑ s ∈ Finset.range (k+1-r), count f (f1Piece h5PiMom2Symbol s) q (k-r-s)) =
      count f top q (k-r) + (if r < k then count f low q (k-r-1) else 0) := by
  have h : k+1-r = (k-r)+1 := by omega
  rw [h,Finset.sum_range_succ']
  change _ + count f top q (k-r-0) = _
  have e (s : ℕ) : f1Piece h5PiMom2Symbol (s+1) = if s=0 then low else fun _ => 0 := by
    funext u
    by_cases hs : s=0 <;> simp [f1Piece,h5PiMom2Symbol,low,z,hs]
  simp only [Nat.sub_zero, e]
  by_cases hlt : r < k
  · rw [ite_eq_left hlt,Finset.sum_eq_single 0]
    · simp [add_comm]
    · intro s _ hs
      rw [ite_eq_right hs,zeroCount]
    · simp only [Finset.mem_range]; omega
  · have hk : k-r = 0 := by omega
    simp [hlt,hk]

private theorem targetProduct (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1Piece (f1DropProd P h5PiMom2Symbol) k q =
      top q * f1Piece P k q +
      (if 1 ≤ k then h5PiMom2First (f1Piece P (k-1)) q else 0) +
      (if 2 ≤ k then h5PiMom2Second (f1Piece P (k-2)) q else 0) := by
  change (∑ r ∈ Finset.range (k+1), ∑ s ∈ Finset.range (k+1-r),
    count (f1Piece P r) (f1Piece h5PiMom2Symbol s) q (k-r-s)) = _
  rw [Finset.sum_congr rfl (fun r hr =>
    targetNear k r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) _ q)]
  simp_rw [topCount,lowCount]
  rcases k with _ | _ | k
  · simp
  · simp [Finset.sum_range_succ, h5PiMom2First, low,z]
    ring
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have zero :
        (∑ r ∈ Finset.range k,
          ((if k+2-r=0 then top q * f1Piece P r q
            else if k+2-r=1 then -z q * (∑ i : Fin 3, q.2 i * D i (f1Piece P r) q) -
              f1EulerK q * D 2 (f1Piece P r) q
            else if k+2-r=2 then -(∑ i : Fin 3, q.2 i * D 2 (D i (f1Piece P r)) q)
            else 0) +
          (if r < k+2 then
            (if k+2-r-1 = 0 then low q * f1Piece P r q
              else if k+2-r-1 = 1 then -2 * D 2 (f1Piece P r) q else 0) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_range] at hr
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    rw [zero]
    have h21 : k+2-(k+1)=1 := by omega
    have h20 : k+2-k=2 := by omega
    simp [h21,h20,h5PiMom2First,h5PiMom2Second,low,z]
    ring

theorem S_h_5_pi_reference_momentum2_action_v1_v1 : T_h_5_pi_reference_momentum2_action_v1 := by
  refine ⟨refImage, ?_⟩
  intro P k q
  exact ⟨sourceProduct P k q, targetProduct P k q⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
