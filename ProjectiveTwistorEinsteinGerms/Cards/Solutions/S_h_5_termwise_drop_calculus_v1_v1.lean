module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology BigOperators
open Filter Set

private theorem iterLocal (v : F1PhasePt) (n : ℕ) {q : F1PhasePt}
    {f g : F1PhasePt → ℂ} (h : f =ᶠ[𝓝 q] g) :
    (fun h p => fderiv ℂ h p v)^[n] f =ᶠ[𝓝 q] (fun h p => fderiv ℂ h p v)^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.fderiv.fun_comp fun L => L v

private theorem iterPLocal (α : Fin 3 → ℕ) {q : F1PhasePt}
    {f g : F1PhasePt → ℂ} (h : f =ᶠ[𝓝 q] g) :
    f1IterP α f =ᶠ[𝓝 q] f1IterP α g :=
  iterLocal (0,Pi.single 2 1) _ (iterLocal (0,Pi.single 1 1) _ (iterLocal (0,Pi.single 0 1) _ h))

private theorem iterYLocal (α : Fin 3 → ℕ) {q : F1PhasePt}
    {f g : F1PhasePt → ℂ} (h : f =ᶠ[𝓝 q] g) :
    f1IterY α f =ᶠ[𝓝 q] f1IterY α g :=
  iterLocal (Pi.single 2 1,0) _ (iterLocal (Pi.single 1 1,0) _ (iterLocal (Pi.single 0 1,0) _ h))

private theorem prodLocal {U : Set F1PhasePt} (hU : IsOpen U) {k : ℕ} {P P' Q Q' : F1DropSym}
    (hP : h5DropAgree U k P P') (hQ : h5DropAgree U k Q Q') :
    h5DropAgree U k (f1DropProd P Q) (f1DropProd P' Q') := by
  intro j hj q hq
  change f1DropProd P Q j q.1 q.2 = f1DropProd P' Q' j q.1 q.2
  unfold f1DropProd
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  have hr' : r ≤ k := by simp only [Finset.mem_range] at hr; omega
  have hs' : s ≤ k := by simp only [Finset.mem_range] at hs; omega
  have p : f1Piece P r =ᶠ[𝓝 q] f1Piece P' r :=
    Filter.mem_of_superset (hU.mem_nhds hq) (hP r hr')
  have t : f1Piece Q s =ᶠ[𝓝 q] f1Piece Q' s :=
    Filter.mem_of_superset (hU.mem_nhds hq) (hQ s hs')
  refine congrArg (f1MultiSum (j-r-s)) (funext fun α => ?_)
  rw [(iterPLocal α p).eq_of_nhds, (iterYLocal α t).eq_of_nhds]

private theorem adjLocal {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    {k : ℕ} {P P' : F1DropSym} (hP : h5DropAgree U k P P') :
    h5DropAgree U k (f1DropAdjoint P) (f1DropAdjoint P') := by
  intro j hj q hq
  change f1DropAdjoint P j q.1 q.2 = f1DropAdjoint P' j q.1 q.2
  unfold f1DropAdjoint
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ k := by simp only [Finset.mem_range] at hr; omega
  have e : f1NegMom (f1Piece P r) =ᶠ[𝓝 q] f1NegMom (f1Piece P' r) := by
    filter_upwards [hU.mem_nhds hq] with u hu
    have hn : (u.1,-u.2) ∈ U := by simpa using hC u hu (-1 : ℂ) (by norm_num)
    exact hP r hr' hn
  refine congrArg (f1MultiSum (j-r)) (funext fun α => ?_)
  rw [(iterPLocal α (iterYLocal α e)).eq_of_nhds]

private def cut (k : ℕ) (P : F1DropSym) : F1DropSym :=
  fun r y p => if r ≤ k then P r y p else 0

private theorem cutAgree (U : Set F1PhasePt) (k : ℕ) (P : F1DropSym) :
    h5DropAgree U k P (cut k P) := by
  intro r hr q _
  simp [f1Piece,cut,hr]

private theorem cutAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    {m : ℤ} {P : F1DropSym} (hP : h5DropFormal m U P) (k : ℕ) :
    f1DropIsAnalytic m U (cut k P) := by
  refine ⟨hU,hC,?_,?_⟩
  · intro r
    by_cases hr : r ≤ k
    · have e : f1Piece (cut k P) r = f1Piece P r := by funext q; simp [f1Piece,cut,hr]
      rw [e]
      exact hP r
    · have e : f1Piece (cut k P) r = fun _ => 0 := by funext q; simp [f1Piece,cut,hr]
      rw [e]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => (mul_zero _).symm⟩
  · intro K hK hKU
    have bdd (r : ℕ) :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K, ‖f1Piece P r q‖ ≤ B := by
      obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ((hP r).1.continuousOn.mono hKU)
      exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩
    choose B hB using bdd
    let M := ∑ r ∈ Finset.range (k+1), B r
    have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => (hB r).1
    refine ⟨M,1,hM,zero_lt_one,?_⟩
    intro r q hq
    by_cases hr : r ≤ k
    · have hMr : B r ≤ M := Finset.single_le_sum (fun i _ => (hB i).1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
      have hf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos r))
      have hl : ‖f1Piece P r q‖ ≤ M := ((hB r).2 q hq).trans hMr
      simp only [cut,ite_eq_left hr,one_pow,mul_one]
      exact hl.trans (le_mul_of_one_le_right hM hf)
    · simp only [cut,ite_eq_right hr,norm_zero,one_pow,mul_one]
      positivity

private theorem formalCongr {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U) {e : ℤ}
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U)
    (hg : AnalyticOnNhd ℂ g U ∧ f1IsHomog e U g) :
    AnalyticOnNhd ℂ f U ∧ f1IsHomog e U f := by
  refine ⟨fun q hq => (hg.1 q hq).congr
    (Filter.mem_of_superset (hU.mem_nhds hq) (fun u hu => (hfg hu).symm)), ?_⟩
  intro q hq c hc
  rw [hfg (hC q hq c hc), hfg hq]
  exact hg.2 q hq c hc

theorem S_h_5_termwise_drop_calculus_v1_v1 (cal : T_f_1_local_model_v1) : T_h_5_termwise_drop_calculus_v1 := by
  intro U hU hC
  have prod := fun k P P' Q Q' (h : h5DropAgree U k P P') (h' : h5DropAgree U k Q Q') =>
    prodLocal hU h h'
  have adj := fun k P P' (h : h5DropAgree U k P P') => adjLocal hU hC h
  refine ⟨prod, adj, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n P Q hP hQ r
    have h := (cal.1 U m n m (cut r P) (cut r Q) (cut r P)
      (cutAnalytic hU hC hP r) (cutAnalytic hU hC hQ r)
      (cutAnalytic hU hC hP r)).2.2.2
    exact formalCongr hU hC (prodLocal hU (cutAgree U r P) (cutAgree U r Q) r (Nat.le_refl _))
      (h.2.2.1 r)
  · intro m P hP r
    have h := (cal.2.2.1 U m m (cut r P) (cut r P) (cutAnalytic hU hC hP r)
      (cutAnalytic hU hC hP r)).1
    exact formalCongr hU hC (adjLocal hU hC (cutAgree U r P) r (Nat.le_refl _)) (h.2.2.1 r)
  · intro m n l P Q R hP hQ hR k j hj q hq
    have cp := cutAgree U k P
    have cq := cutAgree U k Q
    have cr := cutAgree U k R
    have assoc := (cal.1 U m n l (cut k P) (cut k Q) (cut k R)
      (cutAnalytic hU hC hP k) (cutAnalytic hU hC hQ k)
      (cutAnalytic hU hC hR k)).2.2.1 j q hq
    calc
      _ = _ := prodLocal hU (prodLocal hU cp cq) cr j hj hq
      _ = _ := assoc
      _ = _ := (prodLocal hU cp (prodLocal hU cq cr) j hj hq).symm
  · intro m P hP k
    have c := cutAgree U k P
    have hc := cutAnalytic hU hC hP k
    have h := cal.2.2.1 U m m (cut k P) (cut k P) hc hc
    have h' := cal.1 U m m m (cut k P) (cut k P) (cut k P) hc hc hc
    have one : h5DropAgree U k f1DropOne f1DropOne := fun _ _ _ _ => rfl
    refine ⟨?_,?_,?_⟩
    · intro j hj q hq
      exact ((adjLocal hU hC (adjLocal hU hC c) j hj hq).trans (h.2.2.1 j q hq)).trans
        (c j hj hq).symm
    · intro j hj q hq
      exact ((prodLocal hU c one j hj hq).trans (h'.2.1 j q hq)).trans (c j hj hq).symm
    · intro j hj q hq
      exact ((prodLocal hU one c j hj hq).trans (h'.1 j q hq)).trans (c j hj hq).symm
  · intro m n P Q hP hQ k j hj q hq
    have cp := cutAgree U k P
    have cq := cutAgree U k Q
    have h := cal.2.2.1 U m n (cut k P) (cut k Q)
      (cutAnalytic hU hC hP k) (cutAnalytic hU hC hQ k)
    calc
      _ = _ := adjLocal hU hC (prodLocal hU cp cq) j hj hq
      _ = _ := h.2.2.2.1 j q hq
      _ = _ := (prodLocal hU (adjLocal hU hC cq) (adjLocal hU hC cp) j hj hq).symm

end ProjectiveTwistorEinsteinGerms.Cards
end
