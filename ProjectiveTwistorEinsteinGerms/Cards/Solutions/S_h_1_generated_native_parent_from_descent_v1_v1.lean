module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_native_parent_from_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

private lemma h4NewParent_constCoordY {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY c) := by
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ d hd _ _ => by dsimp only [f1ZCoordY, f1OfDrop]; split_ifs with h; omega; rfl,
    fun r => ⟨?_, fun _ _ q _ t _ => by cases r <;> simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]⟩⟩,
    fun _ K _ _ hKc _ => ?_⟩
  · cases r with
    | zero =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordY c (0 - (0 : ℕ)) x.2.1 x.2.2) = fun x => x.2.1 c from funext fun x => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]]
      exact (((ContinuousLinearMap.proj (R := ℂ) c).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticOnNhd (Ω ×ˢ U)
    | succ r' =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 from funext fun x => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]]
      exact analyticOnNhd_const
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun _ _ => ⟨le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (le_trans (norm_le_pi_norm q.1 c) (le_trans (le_max_left ‖q.1‖ ‖q.2‖) (hM q hq))) (le_max_right 0 M)
    | succ r' =>
      have h0 : f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2 = 0 := by simp [f1ZCoordY, f1OfDrop, f1DropQ0]
      change ‖f1ZCoordY c (0 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _; rw [h0, norm_zero]; positivity

private lemma h4NewParent_constCoordP {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f4FamilyIsAnalytic 1 Ω U (fun _ => f1ZCoordP c) := by
  have hZero : ∀ (r' : ℕ) (y p : F1Coord), f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) y p = 0 := fun r' y p => by
    have hnz : ¬ (1 + (r' : ℤ) ≤ 0) := by omega
    simp [f1ZCoordP, f1OfDrop, f1DropQ0, hnz]
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ d hd _ _ => by dsimp only [f1ZCoordP, f1OfDrop]; split_ifs with h; omega; rfl,
    fun r => ⟨?_, fun _ _ q _ t _ => by
      cases r with
      | zero => simp [f1ZPiece, f1ZCoordP, f1OfDrop, f1DropQ0]
      | succ r' => dsimp only [f1ZPiece]; rw [hZero r', hZero r', mul_zero]⟩⟩,
    fun _ K _ _ hKc _ => ?_⟩
  · cases r with
    | zero =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordP c (1 - (0 : ℕ)) x.2.1 x.2.2) = fun x => x.2.2 c from funext fun x => by simp [f1ZCoordP, f1OfDrop, f1DropQ0]]
      exact (((ContinuousLinearMap.proj (R := ℂ) c).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticOnNhd (Ω ×ˢ U)
    | succ r' =>
      rw [show (fun x : E × F1PhasePt => f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 0 from funext fun x => hZero r' x.2.1 x.2.2]
      exact analyticOnNhd_const
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun _ _ => ⟨le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (le_trans (norm_le_pi_norm q.2 c) (le_trans (le_max_right ‖q.1‖ ‖q.2‖) (hM q hq))) (le_max_right 0 M)
    | succ r' =>
      change ‖f1ZCoordP c (1 - ((r' + 1 : ℕ) : ℤ)) q.1 q.2‖ ≤ _; rw [hZero r' q.1 q.2, norm_zero]; positivity

/-- Restrict the phase and pull back an actual analytic family in the
parameter. The factorial constants are used on the compact image. -/
private lemma p4_transport_symbol {Z X : Type}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : Set Z} {Ω : Set X} {A U : Set F1PhasePt} {u : X → Z} {m : ℤ}
    {P : Z → F1ZSym} {Q : X → F1ZSym}
    (hP : f4FamilyIsAnalytic m M A P) (ho : IsOpen Ω) (hu : AnalyticOnNhd ℂ u Ω)
    (hm : MapsTo u Ω M) (hU : IsOpen U) (hUc : f1IsConic U) (hsub : U ⊆ A)
    (eq : ∀ x ∈ Ω, Q x = P (u x)) :
    f4FamilyIsAnalytic m Ω U Q := by
  refine ⟨⟨ho,hU,hUc,?_,?_⟩,?_⟩
  · intro x hx
    rw [eq x hx]
    exact fun d hd q hq => hP.1.2.2.2.1 _ (hm hx) d hd q (hsub hq)
  · intro r
    obtain ⟨han,hhom⟩ := hP.1.2.2.2.2 r
    constructor
    · intro z hz
      let F : X × F1PhasePt → Z × F1PhasePt := fun w => (u w.1,w.2)
      have hfst := (ContinuousLinearMap.fst ℂ X F1PhasePt).analyticAt z
      have hsnd := (ContinuousLinearMap.snd ℂ X F1PhasePt).analyticAt z
      have hF : AnalyticAt ℂ F z := ((hu _ hz.1).comp hfst).prod hsnd
      apply (AnalyticAt.comp (f := F) (han (F z) ⟨hm hz.1,hsub hz.2⟩) hF).congr
      filter_upwards [(ho.prod hU).mem_nhds hz] with w hw
      simp only [Function.comp_apply,F,eq _ hw.1]
    · intro x hx
      rw [eq x hx]
      exact fun q hq => hhom _ (hm hx) q (hsub hq)
  · intro S K hS hs hK hk
    obtain ⟨M₀,A₀,hM,hA,hb⟩ :=
      hP.2 _ _ (hS.image_of_continuousOn (hu.continuousOn.mono hs))
        (show u '' S ⊆ M from image_subset_iff.mpr (fun _ hx => hm (hs hx))) hK (hk.trans hsub)
    refine ⟨M₀,A₀,hM,hA,?_⟩
    intro x hx
    change f1DropHasGevrey K (f1ToDrop m (Q x)) M₀ A₀
    rw [eq _ (hs hx)]
    exact hb _ (mem_image_of_mem _ hx)

theorem S_h_1_generated_native_parent_from_descent_v1_v1
    (hAdj : T_f_8_joint_order_zero_adjoint_v1)
    (hAlgebra : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) :
    T_h_1_generated_native_parent_from_descent_v1 := by
  intro Z _ _ k ι V E U C Ωorig D O M u Qij Qji Cjij Cjjj Xij Xji Xjij Xjjj
    i j Ω Ui Uj Vi Vj p₀ qi qj hΩ hSub _ hUi hUic hUj hUjc hVi hVic hVj hVjc
    hqi hqj hActual hPhase hOppPhase hM hu hm hXij hXji hXjij hXjjj
    hQij hQji hCjij hCjjj heq
  have fw (m : ℤ) (A : F1ZSym) (h : f4FamilyIsAnalytic m M Vj (fun _ => A)) :
      f4FamilyIsAnalytic m Ω Ui (fun s => (O s.1 s.2).phiOp i j A) :=
    p4_transport_symbol (hQij _ _ h) hΩ hu hm hUi hUic hXij
      (fun s hs => congrFun (heq s hs).1 A)
  have bw (m : ℤ) (A : F1ZSym) (h : f4FamilyIsAnalytic m M Vi (fun _ => A)) :
      f4FamilyIsAnalytic m Ω Uj (fun s => (O s.1 s.2).phiOp j i A) :=
    p4_transport_symbol (hQji _ _ h) hΩ hu hm hUj hUjc hXji
      (fun s hs => congrFun (heq s hs).2.1 A)
  have hc1 : f4FamilyIsAnalytic 0 Ω Uj (fun s => (O s.1 s.2).COp j i j) :=
    p4_transport_symbol hCjij hΩ hu hm hUj hUjc hXjij (fun s hs => (heq s hs).2.2.1)
  have hc2 : f4FamilyIsAnalytic 0 Ω Uj (fun s => (O s.1 s.2).COp j j j) :=
    p4_transport_symbol hCjjj hΩ hu hm hUj hUjc hXjjj (fun s hs => (heq s hs).2.2.2)
  have corr (m : ℤ) (A : F1ZSym) (h : f4FamilyIsAnalytic m M Vi (fun _ => A)) :
      f4FamilyIsAnalytic m Ω Uj (fun s => h1CorrectedOppositeSymbolV1 (O s.1 s.2) i j m A) := by
    have prod := @hAlgebra.2.2.2.1
    have C₀ := prod 0 0 _ _ _ _ hc1 hc2
    rw [add_zero] at C₀
    have left := prod 0 m _ _ _ _ (hAdj _ _ _ C₀) (bw _ _ h)
    rw [zero_add] at left
    have both := prod m 0 _ _ _ _ left C₀
    rw [add_zero] at both
    exact both
  obtain ⟨ri, hri, hi⟩ := Metric.mem_nhds_iff.mp (hUi.mem_nhds hqi)
  obtain ⟨rj, hrj, hj⟩ := Metric.mem_nhds_iff.mp (hUj.mem_nhds hqj)
  let B : H1BufferedOriginalOverlapV1 Ωorig D O := {
    i := i
    j := j
    diagramEdge := none
    param := Ω
    param_open := hΩ
    param_subset := hSub
    U_i := Ui
    U_j := Uj
    U_i_open := hUi
    U_j_open := hUj
    U_i_conic := hUic
    U_j_conic := hUjc
    core_i := {qi}
    core_j := {qj}
    core_i_compact := isCompact_singleton
    core_j_compact := isCompact_singleton
    buffers := by
      refine ⟨min ri rj, lt_min hri hrj, ?_, ?_⟩
      · intro z hz
        have hzi : z = qi := Set.mem_singleton_iff.mp hz
        subst z
        exact (Metric.ball_subset_ball (min_le_left ri rj)).trans hi
      · intro z hz
        have hzj : z = qj := Set.mem_singleton_iff.mp hz
        subst z
        exact (Metric.ball_subset_ball (min_le_right ri rj)).trans hj
    actual := hActual
    forward_phase_an := hPhase
    opposite_phase_an := hOppPhase
    diagram_edge_coordinates := fun _ h => by cases h
    forward_coordinates := ⟨
      fun l => fw 0 _ (h4NewParent_constCoordY M Vj hM hVj hVjc l),
      fun l => fw 1 _ (h4NewParent_constCoordP M Vj hM hVj hVjc l)⟩
    opposite_coordinates := ⟨
      fun l => bw 0 _ (h4NewParent_constCoordY M Vi hM hVi hVic l),
      fun l => bw 1 _ (h4NewParent_constCoordP M Vi hM hVi hVic l)⟩
    corrected_Y := fun l => corr 0 _ (h4NewParent_constCoordY M Vi hM hVi hVic l)
    corrected_P := fun l => corr 1 _ (h4NewParent_constCoordP M Vi hM hVi hVic l)
  }
  exact ⟨B, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
