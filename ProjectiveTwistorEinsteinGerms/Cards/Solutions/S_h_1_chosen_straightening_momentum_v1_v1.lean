module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_momentum_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped BigOperators Matrix Classical Nat Topology

private def s3DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s3DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private theorem s3DP_congr (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1DP i f) (f1DP i g) U := by
  intro q hq
  change fderiv ℂ f q (s3DirP i) = fderiv ℂ g q (s3DirP i)
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hq, hfg⟩)]

private theorem s3DY_const (i : Fin 3) (c : ℂ) (q : F1PhasePt) :
    f1DY i (fun _ => c) q = 0 := by
  change fderiv ℂ (fun _ : F1PhasePt => c) q (s3DirY i) = 0
  simp

private theorem s3DP_const (i : Fin 3) (c : ℂ) (q : F1PhasePt) :
    f1DP i (fun _ => c) q = 0 := by
  change fderiv ℂ (fun _ : F1PhasePt => c) q (s3DirP i) = 0
  simp

private theorem s3IterY_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterY α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  have hzero : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
  have hpos : ∀ (i : Fin 3) (n : ℕ) (d : ℂ), 0 < n → (f1DY i)^[n] (fun _ : F1PhasePt => d) = fun _ => 0 := by
    intro i n d hn; cases n with
    | zero => omega
    | succ m =>
      have h1 : f1DY i (fun _ => d) = fun _ => 0 := funext (s3DY_const i d)
      rw [Function.iterate_succ_apply, h1, hzero]
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hpos 2 (α 2) c (Nat.pos_of_ne_zero h2)]; simp [h2]
    · rw [hpos 1 (α 1) c (Nat.pos_of_ne_zero h1), hzero]; simp [h1]
  · rw [hpos 0 (α 0) c (Nat.pos_of_ne_zero h0), hzero, hzero]; simp [h0]

private theorem s3IterP_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterP α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  have hzero : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DP_const]
  have hpos : ∀ (i : Fin 3) (n : ℕ) (d : ℂ), 0 < n → (f1DP i)^[n] (fun _ : F1PhasePt => d) = fun _ => 0 := by
    intro i n d hn; cases n with
    | zero => omega
    | succ m =>
      have h1 : f1DP i (fun _ => d) = fun _ => 0 := funext (s3DP_const i d)
      rw [Function.iterate_succ_apply, h1, hzero]
  unfold f1IterP
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hpos 2 (α 2) c (Nat.pos_of_ne_zero h2)]; simp [h2]
    · rw [hpos 1 (α 1) c (Nat.pos_of_ne_zero h1), hzero]; simp [h1]
  · rw [hpos 0 (α 0) c (Nat.pos_of_ne_zero h0), hzero, hzero]; simp [h0]

private theorem s3DP_coordP (i j : Fin 3) (q : F1PhasePt) :
    f1DP i (fun z : F1PhasePt => z.2 j) q = if j = i then 1 else 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirP i) = _
  rw [L.hasFDerivAt.fderiv]
  simp [L, s3DirP, Pi.single_apply]

private theorem s3DP_coordY (i j : Fin 3) (q : F1PhasePt) :
    f1DP i (fun z : F1PhasePt => z.1 j) q = 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirP i) = 0
  rw [L.hasFDerivAt.fderiv]
  rfl

private theorem s3DY_coordY (i j : Fin 3) (q : F1PhasePt) :
    f1DY i (fun z : F1PhasePt => z.1 j) q = if j = i then 1 else 0 := by
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  change fderiv ℂ L q (s3DirY i) = _
  rw [L.hasFDerivAt.fderiv]
  simp [L, s3DirY, Pi.single_apply]

private theorem s3MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  unfold f1MultiSum; simp

private theorem s3MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := by
  unfold f1MultiSum
  simp [Finset.sum_range_succ, add_assoc]

/-! ### Truncation Bridge: Lifting `T_f_1` to Formal-Analytic Symbols -/

private theorem s3IterY_coordY (i : Fin 3) (α : Fin 3 → ℕ) (q : F1PhasePt) :
    f1IterY α (fun z : F1PhasePt => z.1 i) q =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 i
      else if α = Pi.single i 1 then 1 else 0 := by
  have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DY j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro j n; induction n with
    | zero => rfl
    | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
  have hstep1 : ∀ (j : Fin 3) (n : ℕ), 0 < n →
      (f1DY j)^[n] (fun z : F1PhasePt => z.1 i) =
        if n = 1 ∧ j = i then fun _ => 1 else fun _ => 0 := by
    intro j n hn; cases n with
    | zero => omega
    | succ m =>
      have h1 : f1DY j (fun z : F1PhasePt => z.1 i) = fun _ => if i = j then 1 else 0 :=
        funext (s3DY_coordY j i)
      rw [Function.iterate_succ_apply, h1]
      cases m with
      | zero =>
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      | succ m' =>
        rw [Function.iterate_succ_apply,
          show f1DY j (fun _ : F1PhasePt => if i = j then (1 : ℂ) else 0) = fun _ => 0 from
            funext (s3DY_const j _), hzero]
        simp
  unfold f1IterY
  by_cases h0 : α 0 = 0
  · rw [h0, Function.iterate_zero_apply]
    by_cases h1 : α 1 = 0
    · rw [h1, Function.iterate_zero_apply]
      by_cases h2 : α 2 = 0
      · simp [h2]
      · rw [hstep1 2 (α 2) (Nat.pos_of_ne_zero h2)]
        have hnot0 : ¬ (0 = 0 ∧ 0 = 0 ∧ α 2 = 0) := fun h => h2 h.2.2
        by_cases h21 : α 2 = 1 ∧ 2 = i
        · rw [ite_eq_left h21, ite_eq_right hnot0]
          have hα : α = Pi.single i 1 := by ext j; fin_cases j <;> simp [h0, h1, h21.1, ← h21.2]
          rw [ite_eq_left hα]
        · rw [ite_eq_right h21, ite_eq_right hnot0]
          have hα : α ≠ Pi.single i 1 := by
            intro heq; rw [heq] at h0 h1 h21
            fin_cases i
            · simp at h0
            · simp at h1
            · exact h21 ⟨by simp, rfl⟩
          rw [ite_eq_right hα]
    · rw [hstep1 1 (α 1) (Nat.pos_of_ne_zero h1)]
      have hnot0 : ¬ (0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := fun h => h1 h.2.1
      by_cases h11 : α 1 = 1 ∧ 1 = i
      · rw [ite_eq_left h11, ite_eq_right hnot0]
        by_cases h2 : α 2 = 0
        · rw [h2, Function.iterate_zero_apply]
          have hα : α = Pi.single i 1 := by ext j; fin_cases j <;> simp [h0, h2, h11.1, ← h11.2]
          rw [ite_eq_left hα]
        · have h2' : (f1DY 2)^[α 2] (fun _ : F1PhasePt => (1 : ℂ)) q = 0 := by
            simpa [f1IterY, h2] using s3IterY_const ![0, 0, α 2] 1 q
          rw [h2']
          have hα : α ≠ Pi.single i 1 := by
            intro heq; rw [heq] at h0 h1 h2
            fin_cases i
            · simp at h0
            · exact h2 (by simp)
            · exact h1 (by simp)
          rw [ite_eq_right hα]
      · rw [ite_eq_right h11, hzero, ite_eq_right hnot0]
        have hα : α ≠ Pi.single i 1 := by
          intro heq; rw [heq] at h0 h1 h11
          fin_cases i
          · simp at h0
          · exact h11 ⟨by simp, rfl⟩
          · exact h1 (by simp)
        rw [ite_eq_right hα]
  · rw [hstep1 0 (α 0) (Nat.pos_of_ne_zero h0)]
    have hnot0 : ¬ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0) := fun h => h0 h.1
    by_cases h01 : α 0 = 1 ∧ 0 = i
    · rw [ite_eq_left h01, ite_eq_right hnot0]
      by_cases h12 : α 1 = 0 ∧ α 2 = 0
      · rw [h12.1, h12.2, Function.iterate_zero_apply, Function.iterate_zero_apply]
        have hα : α = Pi.single i 1 := by ext j; fin_cases j <;> simp [h12.1, h12.2, h01.1, ← h01.2]
        rw [ite_eq_left hα]
      · have h2' : (f1DY 2)^[α 2] ((f1DY 1)^[α 1] (fun _ : F1PhasePt => (1 : ℂ))) q = 0 := by
          simpa [f1IterY, h12] using s3IterY_const ![0, α 1, α 2] 1 q
        rw [h2']
        have hα : α ≠ Pi.single i 1 := by
          intro heq; rw [heq] at h0 h12
          fin_cases i
          · exact h12 ⟨by simp, by simp⟩
          · exact h0 (by simp)
          · exact h0 (by simp)
        rw [ite_eq_right hα]
    · rw [ite_eq_right h01, hzero, hzero, ite_eq_right hnot0]
      have hα : α ≠ Pi.single i 1 := by
        intro heq; rw [heq] at h0 h01
        fin_cases i
        · exact h01 ⟨by simp, rfl⟩
        · exact h0 (by simp)
        · exact h0 (by simp)
      rw [ite_eq_right hα]

private theorem s3ZCoordP_skewAdjoint (i : Fin 3) {U : Set F1PhasePt} :
    f1ZEqOn U (f1ZAdjoint 1 (f1ZCoordP i)) (f1ZSmul (-1) (f1ZCoordP i)) := by
  intro d q _
  change (if d ≤ 1 then f1DropAdjoint (f1ToDrop 1 (f1ZCoordP i)) (1 - d).toNat q.1 q.2 else 0) =
    -1 * (if d ≤ 1 then f1DropQ0 (fun z => z.2 i) (1 - d).toNat q.1 q.2 else 0)
  split_ifs with hd
  · set k := (1 - d).toNat
    cases k with
    | zero =>
      unfold f1DropAdjoint f1MultiSum
      simp [f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
    | succ k =>
      have hR : f1DropQ0 (fun z : F1PhasePt => z.2 i) (k + 1) q.1 q.2 = 0 := by simp [f1DropQ0]
      rw [hR, mul_zero]
      unfold f1DropAdjoint
      refine Finset.sum_eq_zero fun r hr => ?_
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      by_cases hr0 : r = 0
      · subst hr0
        have ha0' : a0 ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
        have hEq : f1NegMom (f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0) =
            fun z => -z.2 i := by
          ext z; simp [f1NegMom, f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
        dsimp only; simp only [Prod.mk.eta]; rw [hEq]
        have hdy0 : ∀ j : Fin 3, f1DY j (fun z : F1PhasePt => -z.2 i) = fun _ => 0 := by
          intro j; ext z
          have h1 : (fun w : F1PhasePt => -w.2 i) = fun w => (-1 : ℂ) * w.2 i := funext fun w => by ring
          rw [h1]
          change fderiv ℂ (fun w : F1PhasePt => (-1 : ℂ) * w.2 i) z (s3DirY j) = 0
          have hfd : HasFDerivAt (fun w : F1PhasePt => w.2 i)
              ((ContinuousLinearMap.proj (R := ℂ) i).comp
                (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) z :=
            ((ContinuousLinearMap.proj (R := ℂ) i).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := z)
          rw [(hfd.const_mul (-1)).fderiv]; simp [s3DirY]
        have hY0 : f1IterY ![a0, a1, k + 1 - 0 - a0 - a1] (fun z : F1PhasePt => -z.2 i) = fun _ => 0 := by
          have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DY j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            intro j n; induction n with
            | zero => rfl
            | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DY_const]
          have hpos : ∀ (j : Fin 3) (n : ℕ), 0 < n → (f1DY j)^[n] (fun z : F1PhasePt => -z.2 i) = fun _ => 0 := by
            intro j n hn; cases n with
            | zero => omega
            | succ m => rw [Function.iterate_succ_apply, hdy0 j, hzero]
          unfold f1IterY
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          by_cases h0 : 0 < a0
          · rw [hpos 0 a0 h0, hzero, hzero]
          · have h0' : a0 = 0 := by omega
            rw [h0', Function.iterate_zero_apply]
            by_cases h1 : 0 < a1
            · rw [hpos 1 a1 h1, hzero]
            · have h1' : a1 = 0 := by omega
              rw [h1', Function.iterate_zero_apply, hpos 2 (k + 1 - 0 - 0 - 0) (by omega)]
        rw [hY0, s3IterP_const]; split_ifs <;> ring
      · have hEq : f1NegMom (f1Piece (f1ToDrop 1 (f1ZCoordP i)) r) = fun _ => 0 := by
          ext z
          have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
          have hto : ((1 : ℤ) - (1 - (r : ℤ))).toNat = r := by omega
          simp only [f1NegMom, f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hr0]
        dsimp only; simp only [Prod.mk.eta]
        rw [hEq, show f1IterY _ (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 from
          funext fun z => by rw [s3IterY_const]; split_ifs <;> rfl, s3IterP_const]
        split_ifs <;> ring
  · ring

private theorem s3ZProd_coordY_left (i : Fin 3) {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1InFiltration m U P) (d : ℤ) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZProd 0 m (f1ZCoordY i) P d q.1 q.2 = q.1 i * P d q.1 q.2 := by
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ 0 + m
  · rw [ite_eq_left hd]
    set k := (0 + m - d).toNat
    have hdm : m - (k : ℤ) = d := by omega
    unfold f1DropProd
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, Finset.sum_eq_single k]
      · rw [Nat.sub_zero, Nat.sub_self, s3MultiSum_zero]
        simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hdm]
      · intro s hs hsk
        have hlt : s < k := by have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k - s - a0 := by have := Finset.mem_range.mp ha1; omega
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z : F1PhasePt => z.1 i := by
          ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        dsimp only; simp only [Prod.mk.eta]
        rw [hEq]
        have hP0 : f1IterP ![a0, a1, k - 0 - s - a0 - a1] (fun z : F1PhasePt => z.1 i) q = 0 := by
          have hzero : ∀ (j : Fin 3) (n : ℕ), (f1DP j)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            intro j n; induction n with
            | zero => rfl
            | succ n ihn => ext z; rw [Function.iterate_succ_apply', ihn, s3DP_const]
          have hpos : ∀ (j : Fin 3) (n : ℕ), 0 < n → (f1DP j)^[n] (fun z : F1PhasePt => z.1 i) = fun _ => 0 := by
            intro j n hn; cases n with
            | zero => omega
            | succ m => rw [Function.iterate_succ_apply, show f1DP j (fun z : F1PhasePt => z.1 i) = fun _ => 0 from funext (s3DP_coordY j i), hzero]
          unfold f1IterP
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          by_cases h0 : 0 < a0
          · rw [hpos 0 a0 h0, hzero, hzero]
          · have h0' : a0 = 0 := by omega
            rw [h0', Function.iterate_zero_apply]
            by_cases h1 : 0 < a1
            · rw [hpos 1 a1 h1, hzero]
            · have h1' : a1 = 0 := by omega
              rw [h1', Function.iterate_zero_apply, hpos 2 (k - 0 - s - 0 - 0) (by omega)]
        rw [hP0, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    · intro r _ hr0
      refine Finset.sum_eq_zero fun s _ => ?_
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => 0 := by
        ext z
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have hto : ((0 : ℤ) - (0 - (r : ℤ))).toNat = r := by omega
        simp only [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hr0]
      dsimp only; simp only [Prod.mk.eta]
      rw [hEq, s3IterP_const]; split_ifs <;> ring
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
  · rw [ite_eq_right hd, hP d (by omega) q hq, mul_zero]

private theorem s3ZProd_coordY_right (i : Fin 3) {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZProd m 0 P (f1ZCoordY i) d q.1 q.2 =
      q.1 i * P d q.1 q.2 + f1DP i (f1ZPiece P (d + 1)) q := by
  have hIterY_coord : ∀ α : Fin 3 → ℕ, f1IterY α (fun z : F1PhasePt => z.1 i) q =
      if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 i else if α = Pi.single i 1 then 1 else 0 :=
    fun α => s3IterY_coordY i α q
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + 0
  · rw [ite_eq_left hd]
    generalize hk : (m + 0 - d).toNat = k
    have hdm : m - (k : ℤ) = d := by omega
    unfold f1DropProd
    have hkill_s : ∀ r ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
              f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY i)) s) q) =
        f1MultiSum (k - r) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
            f1IterY α (fun z : F1PhasePt => z.1 i) q := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero]
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z : F1PhasePt => z.1 i := by
          ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        rw [hEq]
      · intro s _ hs0
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) s = fun _ => 0 := by
          ext z
          have hle : (0 : ℤ) - (s : ℤ) ≤ 0 := by omega
          have hto : ((0 : ℤ) - (0 - (s : ℤ))).toNat = s := by omega
          simp only [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, ite_eq_left hle, hto, f1DropQ0, ite_eq_right hs0]
        dsimp only
        rw [hEq, s3IterY_const]; split_ifs <;> ring
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [Finset.sum_congr rfl hkill_s]
    cases k with
    | zero =>
      have hdm0 : d = m := by omega
      have hdp0 : f1DP i (f1ZPiece P (d + 1)) q = 0 := by
        have hz : Set.EqOn (f1ZPiece P (d + 1)) (fun _ => 0) U := fun z hz => hP.2.2.1 (d + 1) (by omega) z hz
        rw [s3DP_congr i hP.1 hz hq, s3DP_const]
      rw [hdp0, add_zero]
      simp [s3MultiSum_zero, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, hdm0]
      ring
    | succ k' =>
      have hdm1 : m - (k' : ℤ) = d + 1 := by omega
      have hsum_split :
          (∑ r ∈ Finset.range (k' + 1 + 1),
            f1MultiSum (k' + 1 - r) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) =
          (f1MultiSum 0 fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) (k' + 1)) q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) +
          (f1MultiSum 1 fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) k') q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hzero_lo : ∑ r ∈ Finset.range k',
            f1MultiSum (k' + 1 - r) (fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m P) r) q *
                f1IterY α (fun z : F1PhasePt => z.1 i) q) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrlt : r < k' := Finset.mem_range.mp hr
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ k' + 1 - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          have ha1' : a1 ≤ k' + 1 - r - a0 := by have := Finset.mem_range.mp ha1; omega
          dsimp only
          rw [hIterY_coord]
          have hsum2 : a0 + a1 + (k' + 1 - r - a0 - a1) ≥ 2 := by omega
          have hnot0 : ¬ (![a0, a1, k' + 1 - r - a0 - a1] 0 = 0 ∧ ![a0, a1, k' + 1 - r - a0 - a1] 1 = 0 ∧
              ![a0, a1, k' + 1 - r - a0 - a1] 2 = 0) := by simp; omega
          have hnot1 : ![a0, a1, k' + 1 - r - a0 - a1] ≠ Pi.single i 1 := by
            intro heq
            have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
            fin_cases i <;> simp at h0 h1 h2 <;> omega
          rw [ite_eq_right hnot0, ite_eq_right hnot1]; ring
        rw [hzero_lo, zero_add, Nat.sub_self, show k' + 1 - k' = 1 by omega, add_comm]
      rw [hsum_split, s3MultiSum_zero, s3MultiSum_one]
      have hT0 : ((f1MultiFact ![0, 0, 0] : ℂ))⁻¹ *
          f1IterP ![0, 0, 0] (f1Piece (f1ToDrop m P) (k' + 1)) q *
          f1IterY ![0, 0, 0] (fun z : F1PhasePt => z.1 i) q = q.1 i * P d q.1 q.2 := by
        simp only [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Function.iterate_zero_apply, Nat.factorial_zero,
          mul_one, Nat.cast_one, inv_one, one_mul]
        rw [hdm]; ring
      have hT1 :
          ((f1MultiFact ![0, 0, 1] : ℂ))⁻¹ * f1IterP ![0, 0, 1] (f1Piece (f1ToDrop m P) k') q *
            f1IterY ![0, 0, 1] (fun z : F1PhasePt => z.1 i) q +
          ((f1MultiFact ![0, 1, 0] : ℂ))⁻¹ * f1IterP ![0, 1, 0] (f1Piece (f1ToDrop m P) k') q *
            f1IterY ![0, 1, 0] (fun z : F1PhasePt => z.1 i) q +
          ((f1MultiFact ![1, 0, 0] : ℂ))⁻¹ * f1IterP ![1, 0, 0] (f1Piece (f1ToDrop m P) k') q *
            f1IterY ![1, 0, 0] (fun z : F1PhasePt => z.1 i) q =
          f1DP i (f1ZPiece P (d + 1)) q := by
        have hPeq : f1Piece (f1ToDrop m P) k' = f1ZPiece P (d + 1) := by
          ext z; unfold f1Piece f1ToDrop f1ZPiece; rw [hdm1]
        rw [hPeq, hIterY_coord ![0, 0, 1], hIterY_coord ![0, 1, 0], hIterY_coord ![1, 0, 0]]
        fin_cases i
        · have e0 : (![1, 0, 0] : Fin 3 → ℕ) = Pi.single 0 1 := by ext j; fin_cases j <;> rfl
          have e1 : (![0, 1, 0] : Fin 3 → ℕ) ≠ Pi.single 0 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          have e2 : (![0, 0, 1] : Fin 3 → ℕ) ≠ Pi.single 0 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          simp [e0, e1, e2, f1MultiFact, f1IterP]
        · have e0 : (![1, 0, 0] : Fin 3 → ℕ) ≠ Pi.single 1 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          have e1 : (![0, 1, 0] : Fin 3 → ℕ) = Pi.single 1 1 := by ext j; fin_cases j <;> rfl
          have e2 : (![0, 0, 1] : Fin 3 → ℕ) ≠ Pi.single 1 1 := by intro h; exact absurd (congrFun h 1) (by decide)
          simp [e0, e1, e2, f1MultiFact, f1IterP]
        · have e0 : (![1, 0, 0] : Fin 3 → ℕ) ≠ Pi.single 2 1 := by intro h; exact absurd (congrFun h 0) (by decide)
          have e1 : (![0, 1, 0] : Fin 3 → ℕ) ≠ Pi.single 2 1 := by intro h; exact absurd (congrFun h 1) (by decide)
          have e2 : (![0, 0, 1] : Fin 3 → ℕ) = Pi.single 2 1 := by ext j; fin_cases j <;> rfl
          simp [e0, e1, e2, f1MultiFact, f1IterP]
      rw [hT0, hT1]
  · rw [ite_eq_right hd]
    have hP0 : P d q.1 q.2 = 0 := hP.2.2.1 d (by omega) q hq
    have hP1 : Set.EqOn (f1ZPiece P (d + 1)) (fun _ => 0) U := fun z hz => hP.2.2.1 (d + 1) (by omega) z hz
    rw [hP0, mul_zero, zero_add, s3DP_congr i hP.1 hP1 hq, s3DP_const]

private theorem s3ZComm_coordY (i : Fin 3) {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (d : ℤ) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZComm m 0 P (f1ZCoordY i) d q.1 q.2 = f1DP i (f1ZPiece P (d + 1)) q := by
  unfold f1ZComm f1ZSub
  rw [s3ZProd_coordY_right i hP d hq, s3ZProd_coordY_left i hP.2.2.1 d hq]
  ring


private theorem chosen_coordP_comm_coordY (k j : Fin 3) {U : Set F1PhasePt}
    (hU : IsOpen U) (hP : f1ZIsFormalAnalytic 1 U (f1ZCoordP k)) :
    f1ZEqOn U (f1ZComm 1 0 (f1ZCoordP k) (f1ZCoordY j))
      (f1ZSmul (if k = j then 1 else 0) f1ZOne) := by
  intro e z hz
  rw [s3ZComm_coordY j hP e hz]
  by_cases he0 : e = 0
  · subst he0
    have hP1 : f1ZPiece (f1ZCoordP k) 1 = fun w : F1PhasePt => w.2 k := by
      ext w
      simp [f1ZPiece, f1ZCoordP, f1OfDrop, f1DropQ0]
    rw [zero_add, hP1, s3DP_coordP j k z]
    simp [f1ZSmul, f1ZOne, f1OfDrop, f1DropOne]
  · have hzero : Set.EqOn (f1ZPiece (f1ZCoordP k) (e + 1)) (fun _ => 0) U := fun w _ => by
      unfold f1ZPiece f1ZCoordP f1OfDrop
      by_cases hle : e + 1 ≤ 1
      · rw [ite_eq_left hle]
        unfold f1DropQ0
        exact ite_eq_right (by omega)
      · exact ite_eq_right hle
    rw [s3DP_congr j hU hzero hz, s3DP_const]
    unfold f1ZSmul f1ZOne f1OfDrop f1DropOne
    by_cases hle : e ≤ 0
    · rw [ite_eq_left hle, ite_eq_right (by omega : (0 - e).toNat ≠ 0), mul_zero]
    · rw [ite_eq_right hle, mul_zero]

private theorem chosen_comm_preserved {U_s U : Set F1PhasePt}
    {Φ : F1PhasePt → F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hLocal : f1IsLocalOpMap U_s U ψ (fun f p => f (Φ p)))
    {P Q : F1ZSym} {m n : ℤ} (hP : f1ZIsAnalytic m U_s P) (hQ : f1ZIsAnalytic n U_s Q) :
    f1ZEqOn U (ψ (f1ZComm m n P Q)) (f1ZComm m n (ψ P) (ψ Q)) := by
  have hEq : f1ZComm m n P Q =
      f1ZAdd (f1ZProd m n P Q) (f1ZSmul (-1) (f1ZProd n m Q P)) := by
    funext d y p
    simp [f1ZComm, f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  intro d p hp
  rw [hEq, hLocal.2.2.1 _ _ d p hp]
  unfold f1ZAdd
  rw [hLocal.2.2.2.1 (-1) _ d p hp]
  unfold f1ZSmul
  rw [hLocal.2.2.2.2.2.1 m n P Q hP hQ d p hp,
    hLocal.2.2.2.2.2.1 n m Q P hQ hP d p hp]
  simp [f1ZComm, f1ZSub, sub_eq_add_neg]

private theorem chosen_coord_comm {U_s U : Set F1PhasePt}
    {Φ : F1PhasePt → F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hLocal : f1IsLocalOpMap U_s U ψ (fun f p => f (Φ p)))
    (hU : IsOpen U_s) (hc : f1IsConic U_s) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (k j : Fin 2) :
    f1ZEqOn U (f1ZComm 1 0 (ψ (g1OpDq k)) (ψ (f1ZCoordY j.succ)))
      (f1ZSmul (if k = j then 1 else 0) f1ZOne) := by
  have hStd := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U_s hU hc
  have hP := hStd.2.2 k.succ
  have hQ := hStd.2.1 j.succ
  have hPformal : f1ZIsFormalAnalytic 1 U_s (f1ZCoordP k.succ) :=
    ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩
  have hSrc := chosen_coordP_comm_coordY k.succ j.succ hU hPformal
  have hComm := chosen_comm_preserved hLocal hP hQ
  intro d p hp
  change f1ZComm 1 0 (ψ (f1ZCoordP k.succ)) (ψ (f1ZCoordY j.succ)) d p.1 p.2 =
    f1ZSmul (if k = j then 1 else 0) f1ZOne d p.1 p.2
  have hIdx : (if k.succ = j.succ then (1 : ℂ) else 0) = (if k = j then 1 else 0) := by simp
  rw [hIdx] at hSrc
  rw [← hComm d p hp, hLocal.1 _ _ hSrc d p hp,
    hLocal.2.2.2.1 _ _ d p hp]
  unfold f1ZSmul
  rw [hLocal.2.1 d p hp]

theorem S_h_1_chosen_straightening_momentum_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1) : T_h_1_chosen_straightening_momentum_v1 := by
  intro U_s V rZ rTheta Φ ψ hU hc hVo hrZ hrTheta U hΦ hLocal hAxis B C
  have hStd := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U_s hU hc
  have hP (k : Fin 2) := hStd.2.2 k.succ
  have hQ (j : Fin 2) := hStd.2.1 j.succ
  have hB (k : Fin 2) := hLocal.2.2.2.2.1 1 (g1OpDq k) (hP k)
  have hC (j : Fin 2) := hLocal.2.2.2.2.1 0 (f1ZCoordY j.succ) (hQ j)
  refine ⟨?_, fun j => (hC j).1, ?_, chosen_coord_comm hLocal hU hc hA⟩
  · intro k
    refine ⟨(hB k).1, ?_, ?_⟩
    · intro d p hp
      have hadj := hLocal.2.2.2.2.2.2 1 (g1OpDq k) (hP k) d p hp
      have hskew := hLocal.1 _ _ (s3ZCoordP_skewAdjoint k.succ) d p hp
      have hlin := hLocal.2.2.2.1 (-1) (g1OpDq k) d p hp
      exact hadj.symm.trans (hskew.trans hlin)
    · intro p hp
      have he : h1ChosenStraighteningAxisV1 (h3BaseQ p) (p.2 0) = p := by
        apply Prod.ext
        · funext j
          fin_cases j
          · exact hp.2.1.symm
          · rfl
          · rfl
        · funext j
          fin_cases j
          · rfl
          · exact hp.2.2.1.symm
          · exact hp.2.2.2.1.symm
      obtain ⟨t', ht'⟩ := hAxis (h3BaseQ p) hp.1.2.1 (p.2 0) hp.1.1
      rw [he] at ht'
      rw [(hB k).2 p hp.1]
      change f1Principal 1 (g1OpDq k) (Φ p) = 0
      rw [ht']
      fin_cases k <;> simp [g1OpDq, f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0, h1ChosenStraighteningAxisV1]
  · intro j q hq
    let p := h1ChosenStraighteningAxisV1 q 1
    have he : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
    have hp : p ∈ U := ⟨one_ne_zero, by simpa [p, h1ChosenStraighteningAxisV1, h3BaseQ, he] using hq,
      by simp [p, h1ChosenStraighteningAxisV1, hrZ], by simp [p, h1ChosenStraighteningAxisV1, hrTheta],
      by simp [p, h1ChosenStraighteningAxisV1, hrTheta]⟩
    obtain ⟨t', ht'⟩ := hAxis q hq 1 one_ne_zero
    change f1Principal 0 (C j) p = q j
    rw [(hC j).2 p hp]
    change f1Principal 0 (f1ZCoordY j.succ) (Φ (h1ChosenStraighteningAxisV1 q 1)) = q j
    rw [ht']
    fin_cases j <;> simp [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0, h1ChosenStraighteningAxisV1]

end ProjectiveTwistorEinsteinGerms.Cards

end
