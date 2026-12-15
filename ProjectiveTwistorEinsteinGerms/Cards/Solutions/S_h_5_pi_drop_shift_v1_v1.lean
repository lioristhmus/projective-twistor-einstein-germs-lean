module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_drop_shift_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators

private theorem sumShift (k b : ℕ) (f : ℕ → ℂ) :
    (∑ s ∈ Finset.range (k+1), if b ≤ s then f (s-b) else 0) =
      if b ≤ k then ∑ t ∈ Finset.range (k-b+1), f t else 0 := by
  by_cases h : b ≤ k
  · rw [ite_eq_left h,show k+1=b+(k-b+1) by omega,Finset.sum_range_add]
    have z : (∑ s ∈ Finset.range b, if b ≤ s then f (s-b) else 0)=0 :=
      Finset.sum_eq_zero fun s hs => ite_eq_right (by have := Finset.mem_range.mp hs; omega)
    rw [z,zero_add]
    refine Finset.sum_congr ?_ fun t ht => ?_
    · rfl
    · rw [ite_eq_left (by omega : b ≤ b+t),show b+t-b=t by omega]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun s hs => ite_eq_right
      (by have := Finset.mem_range.mp hs; omega)

private theorem pZero (α : Fin 3 → ℕ) : f1IterY α (fun _ => 0) = fun _ => 0 := by
  have h (i : Fin 3) : f1DY i (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) := by
    funext q; simp [f1DY]
  simp only [f1IterY,Function.iterate_fixed (h 0),Function.iterate_fixed (h 1),
    Function.iterate_fixed (h 2)]

private theorem dpZero (n : ℕ) : (f1DP 2)^[n] (fun _ => 0) = (fun _ => 0 : F1PhasePt → ℂ) :=
  Function.iterate_fixed (show f1DP 2 (fun _ => 0) = fun _ => 0 from by
    funext q; simp [f1DP]) n

private theorem shiftPiece (b : ℕ) (P : F1DropSym) (j : ℕ) :
    f1Piece (h5DropShift b P) j = if b ≤ j then f1Piece P (j-b) else fun _ => 0 := by
  funext q
  by_cases h : b≤j <;> simp [h5DropShift,f1Piece,h]

private theorem prodShift (b : ℕ) (P Q : F1DropSym) :
    f1DropProd P (h5DropShift b Q) = h5DropShift b (f1DropProd P Q) := by
  funext k y p
  let q : F1PhasePt := (y,p)
  let a (l r s : ℕ) := f1MultiSum l (fun α =>
    ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q)
  have inner (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
      (∑ s ∈ Finset.range (k+1-r), f1MultiSum (k-r-s) (fun α =>
        ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q *
          f1IterY α (f1Piece (h5DropShift b Q) s) q)) =
      if b ≤ k-r then ∑ t ∈ Finset.range (k-b+1-r), a (k-b-r-t) r t else 0 := by
    have hk : k+1-r = k-r+1 := by simp only [Finset.mem_range] at hr; omega
    rw [hk]
    let f (t : ℕ) := a (k-b-r-t) r t
    calc
      _ = ∑ s ∈ Finset.range (k-r+1), if b ≤ s then f (s-b) else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [shiftPiece]
        by_cases h : b ≤ s
        · rw [ite_eq_left h,ite_eq_left h]
          dsimp [f,a]
          rw [show k-r-s=k-b-r-(s-b) by omega]
        · simp [h,pZero,f1MultiSum]
      _ = _ := by
        rw [sumShift]
        by_cases h : b ≤ k-r
        · rw [ite_eq_left h,ite_eq_left h,show k-r-b+1=k-b+1-r by omega]
        · simp [h]
  unfold f1DropProd
  rw [Finset.sum_congr rfl inner]
  by_cases h : b≤k
  · simp only [h5DropShift,ite_eq_left h]
    change (∑ r ∈ Finset.range (k+1), if b≤k-r then
      ∑ t ∈ Finset.range (k-b+1-r), a (k-b-r-t) r t else 0) =
      ∑ r ∈ Finset.range (k-b+1), ∑ t ∈ Finset.range (k-b+1-r), a (k-b-r-t) r t
    symm
    calc
      _ = ∑ r ∈ Finset.range (k-b+1), if b≤k-r then
          ∑ t ∈ Finset.range (k-b+1-r), a (k-b-r-t) r t else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [ite_eq_left (by have := Finset.mem_range.mp hr; omega : b≤k-r)]
      _ = _ := Finset.sum_subset
        (by intro r hr; simp only [Finset.mem_range] at hr ⊢; omega)
        (by
          intro r hr hn
          simp only [Finset.mem_range] at hr hn
          rw [ite_eq_right (by omega : ¬ b≤k-r)])
  · rw [h5DropShift,ite_eq_right h]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right (by omega : ¬ b≤k-r)

private theorem refShift (n : ℤ) (b : ℕ) (P : F1DropSym) :
    h5PiRefDrop (n+(b : ℤ)) (h5DropShift b P) = h5DropShift b (h5PiRefDrop n P) := by
  funext k y p
  let θ := h5PiRefPhase (y,p)
  let f (t : ℕ) := (-y 2)^(k-b-t) * h5PiBinom ((n : ℂ)-(t : ℂ)+1) (k-b-t) *
    (f1DP 2)^[k-b-t] (f1Piece P t) θ
  unfold h5PiRefDrop
  calc
    _ = ∑ s ∈ Finset.range (k+1), if b≤s then f (s-b) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [shiftPiece]
      by_cases hs : b≤s
      · rw [ite_eq_left hs,ite_eq_left hs]
        dsimp [f]
        have e : ((n+(b : ℤ) : ℤ) : ℂ)-(s : ℂ)+1 = (n : ℂ)-((s-b : ℕ) : ℂ)+1 := by
          rw [Nat.cast_sub hs]
          push_cast
          ring
        rw [e,show k-s=k-b-(s-b) by omega]
      · rw [ite_eq_right hs,ite_eq_right hs,dpZero,mul_zero]
    _ = _ := by
      rw [sumShift]
      rfl

private theorem shiftCov {U : Set F1PhasePt} (n : ℤ) (b : ℕ) (Q : F1DropSym)
    (h : h5PiCovariantRight U n Q) : h5PiCovariantRight U (n+(b : ℤ)) (h5DropShift b Q) := by
  refine ⟨?_,?_⟩
  · intro j
    rw [shiftPiece]
    by_cases hj : b≤j
    · rw [ite_eq_left hj,
        show n+(b : ℤ)-(j : ℤ) = n-((j-b : ℕ) : ℤ) by omega]
      exact h.1 (j-b)
    · rw [ite_eq_right hj]
      exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ => (mul_zero _).symm⟩
  · intro m P hP k
    rw [prodShift,show m+(n+(b : ℤ))=m+n+(b : ℤ) by omega,refShift,refShift,prodShift]
    intro j hj q hq
    change h5DropShift b _ j q.1 q.2 = h5DropShift b _ j q.1 q.2
    by_cases hb : b≤j
    · simpa only [h5DropShift,ite_eq_left hb,f1Piece] using h.2 m P hP k (j-b) (by omega) hq
    · simp [h5DropShift,hb]

private theorem zeroCov (U : Set F1PhasePt) (n : ℤ) : h5PiCovariantRight U n 0 := by
  have piece (r : ℕ) : f1Piece (0 : F1DropSym) r = fun _ => 0 := rfl
  have refZero (m : ℤ) : h5PiRefDrop m (0 : F1DropSym) = 0 := by
    funext k y p
    simp [h5PiRefDrop,piece,dpZero]
  have prodZero (P : F1DropSym) : f1DropProd P (0 : F1DropSym) = 0 := by
    funext k y p
    simp [f1DropProd,f1MultiSum,piece,pZero]
  refine ⟨?_,?_⟩
  · intro j
    rw [piece]
    exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ => (mul_zero _).symm⟩
  · intro m P _ k
    rw [prodZero,refZero,refZero,prodZero]
    exact fun _ _ _ _ => rfl

theorem S_h_5_pi_drop_shift_v1_v1 : T_h_5_pi_drop_shift_v1 :=
  ⟨prodShift,refShift,fun _ n b Q h => shiftCov n b Q h,zeroCov⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
