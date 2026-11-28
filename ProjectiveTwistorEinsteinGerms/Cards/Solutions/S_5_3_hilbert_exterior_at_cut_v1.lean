module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_hilbert_exterior_at_cut
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_christoffel_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields MetricFrameConnection MetricFrameOperations Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualCoordinateCalculus (clm_apply_coordinate_sum)
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped BigOperators Topology

theorem S_5_3_hilbert_exterior_at_cut_v1.metricPairDoubleSum (G : Matrix Index Index ℂ) (u v : Point) :
    metricPair G u v = ∑ i, ∑ j, G i j * u i * v j := by
  simp only [metricPair,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem S_5_3_hilbert_exterior_at_cut_v1.rotateIndexSums (f : Index → Index → Index → ℂ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  calc
    ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ k, ∑ j, f i j k :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm

theorem S_5_3_hilbert_exterior_at_cut_v1.metricDerivativeWithConnection
    (lc : T_4_christoffel_levi_civita) (g : MetricField) (x : Point)
    (det : (g x).det ≠ 0) (symm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (a u v : Point) :
    (∑ i, ∑ j, (∑ k, a k * metricFirst g x k i j) * u i * v j) =
      metricPair (g x) (christoffelAction g x a u) v +
        metricPair (g x) u (christoffelAction g x a v) := by
  let inv := ordinaryMetricInverse g
  have inverse : g x * inv x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det)
  have compatible := (lc g inv x inverse symm).2
  have tors (v : Point) :
      christoffelAction g x a v = fun m => ∑ b, a b * connectionVector g inv x b v m := by
    funext m
    simp only [christoffelAction,connectionVector,Finset.mul_sum,inv]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have write : (∑ i, ∑ j, (∑ k, a k * metricFirst g x k i j) * u i * v j) =
      ∑ k, a k * (∑ i, ∑ j, metricFirst g x k i j * u i * v j) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    refine (rotateIndexSums _).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have along (k : Index) : (∑ i, ∑ j, metricFirst g x k i j * u i * v j) =
      pair (g x) (connectionVector g inv x k u) v + pair (g x) u (connectionVector g inv x k v) := by
    rw [pair_connection_left g inv x k symm.self_of_nhds,pair_connection_right]
    simp only [compatible,Finset.sum_add_distrib,add_mul]
    have first (i j : Index) :
        (∑ m, connection g inv x k i m * g x m j) = ∑ m, g x j m * connection g inv x k i m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [symm.self_of_nhds m j,mul_comm]
    have second (i j : Index) :
        (∑ m, connection g inv x k j m * g x i m) = ∑ m, g x i m * connection g inv x k j m :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [first,second]
  have addl : metricPair (g x) (christoffelAction g x a u) v =
      ∑ k, a k * pair (g x) (connectionVector g inv x k u) v := by
    rw [metricPairDoubleSum,tors]
    simp only [pair,Finset.mul_sum,Finset.sum_mul]
    refine (rotateIndexSums _).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have addr : metricPair (g x) u (christoffelAction g x a v) =
      ∑ k, a k * pair (g x) u (connectionVector g inv x k v) := by
    rw [metricPairDoubleSum,tors]
    simp only [pair,Finset.mul_sum]
    refine (rotateIndexSums _).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [write,addl,addr]
  simp only [along,mul_add,Finset.sum_add_distrib]

theorem S_5_3_hilbert_exterior_at_cut_v1.main (lc : T_4_christoffel_levi_civita) (form : T_4_2_hilbert_form_holo) {P : Type} (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (flow : IsHitFlowData g F γ ρ R K T) (e : P ≃ Bool × Bool) (i : P)
    (w : Fin 5 → ℂ) (retained : w ∈ canonChart R (e i))
    (dK : DifferentiableAt ℂ (canonDir F (e i)) w) (v u : Fin 5 → ℂ) :
    let c := e i
    let p := hitBase c
    let x := p w
    let k := canonDir F c w
    let n := fun v => fderiv ℂ (canonDir F c) w v + christoffelAction g x (p v) k
    formDeriv (hilbertForm g F e i) w v u =
      metricPair (g x) (n v) (p u) - metricPair (g x) (n u) (p v) := by
  intro c p x k n
  let α := hilbertForm g F e i
  let L := ContinuousLinearMap.pi (fun a : Index => hitCoordCLM c a)
  have line : (L : (Fin 5 → ℂ) → Point) = p := by
    funext a j
    change hitCoordCLM c j a = hitBase c a j
    unfold hitCoordCLM hitBase
    split_ifs <;> simp
  have dP : HasFDerivAt p L w := by rw [← line]; exact L.hasFDerivAt
  have geom := flow.2.2.2.2.1
  have atX : ‖x‖ < ρ := retained.1.trans flow.2.2.1
  have nearX : ∀ᶠ y in 𝓝 x, ‖y‖ < ρ := (isOpen_lt continuous_norm continuous_const).mem_nhds atX
  have symm : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a :=
    nearX.mono fun y hy => (geom y hy).2.1
  have nd : (g x).det ≠ 0 := (geom x atX).2.2
  have metricReg (b c : Index) : DifferentiableAt ℂ (fun y => g y b c) x :=
    ((geom x atX).1 b c).differentiableAt
  have formRead := form g F γ ρ R K T R P e flow le_rfl
  have pC : Continuous p := line ▸ L.continuous
  have cutOpen : IsOpen (canonChart R c) := by
    unfold canonChart
    exact (isOpen_lt pC.norm continuous_const).inter
      ((isOpen_lt (continuous_apply 3).norm continuous_const).inter
        (isOpen_lt (continuous_apply 4).norm continuous_const))
  have dα : DifferentiableAt ℂ α w :=
    (formRead.2 i).differentiableAt (cutOpen.mem_nhds retained)
  have differential (a b : Fin 5 → ℂ) :
      fderiv ℂ α w a b = metricPair (g x) (n a) (p b) +
        metricPair (g x) k (christoffelAction g x (p a) (p b)) := by
    let κ := canonDir F c
    have dir : HasDerivAt (fun t : ℂ => w + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add w
    have dαline := dα.hasFDerivAt.comp_hasDerivAt_of_eq 0 dir (by simp)
    have left := (ContinuousLinearMap.apply ℂ ℂ b).hasFDerivAt.comp_hasDerivAt 0 dαline
    have dxline := dP.comp_hasDerivAt_of_eq 0 dir (by simp)
    have dkline := dK.hasFDerivAt.comp_hasDerivAt_of_eq 0 dir (by simp)
    have dmetric (j l : Index) :
        HasDerivAt (fun t : ℂ => g (p (w + t • a)) j l)
          (∑ t : Index, p a t * metricFirst g x t j l) 0 := by
      have d := (metricReg j l).hasFDerivAt.comp_hasDerivAt_of_eq 0 dxline (by simp [x])
      have eq : fderiv ℂ (fun y => g y j l) x (L a) =
          ∑ t : Index, p a t * metricFirst g x t j l := by
        rw [show L a = p a from congrFun line a,clm_apply_coordinate_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [← coordPartial_eq_fderiv _ x (metricReg j l) t]
        exact mul_comm _ _
      exact d.congr_deriv eq
    have dkcomp (j : Index) := (ContinuousLinearMap.proj j : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 dkline
    have sum := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun l (_ : l ∈ Finset.univ) =>
        (((dmetric j l).fun_mul (dkcomp j)).mul_const (p b l))))
    have express (t : ℂ) : α (w + t • a) b =
        ∑ j, ∑ l, g (p (w + t • a)) j l * κ (w + t • a) j * p b l :=
      (formRead.1 i _ b).trans (metricPairDoubleSum _ _ _)
    have eq := left.unique (sum.congr_of_eventuallyEq (Eventually.of_forall express))
    have raw : fderiv ℂ α w a b =
        (∑ j, ∑ l, (∑ t : Index, p a t * metricFirst g x t j l) * k j * p b l) +
        metricPair (g x) (fderiv ℂ κ w a) (p b) := by
      have expanded : fderiv ℂ α w a b =
          ∑ j, ∑ l, ((∑ t : Index, p a t * metricFirst g x t j l) * k j +
            g x j l * fderiv ℂ κ w a j) * p b l := by
        simpa only [Function.comp_apply,zero_smul,add_zero,ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.proj_apply,k,x,κ] using eq
      rw [expanded,metricPairDoubleSum]
      simp only [add_mul,Finset.sum_add_distrib]
    rw [raw,metricDerivativeWithConnection lc g x nd symm]
    simp only [metricPairDoubleSum,n,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
    ring
  have sym : christoffelAction g x (p v) (p u) = christoffelAction g x (p u) (p v) := by
    have gi : g x * ordinaryMetricInverse g x = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nd)
    have torsion := (lc g (ordinaryMetricInverse g) x gi symm).1
    funext j
    simp only [christoffelAction]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [torsion a b j]
    ring
  change fderiv ℂ α w v u - fderiv ℂ α w u v = _
  rw [differential v u,differential u v,sym]
  ring

theorem S_5_3_hilbert_exterior_at_cut_v1 (h1 : T_4_christoffel_levi_civita) (h2 : T_4_2_hilbert_form_holo) : T_5_3_hilbert_exterior_at_cut :=
  @S_5_3_hilbert_exterior_at_cut_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
