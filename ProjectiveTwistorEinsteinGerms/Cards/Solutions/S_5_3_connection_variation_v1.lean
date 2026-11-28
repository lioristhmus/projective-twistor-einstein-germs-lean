module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_connection_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator

private theorem sumCycle (f : Index → Index → Index → ℂ) :
    (∑ b, ∑ c, ∑ a, f b c a) = ∑ a, ∑ b, ∑ c, f b c a := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f b c a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem S_5_3_connection_variation_v1 (coord : T_4_coord_partial_fderiv) :
    T_5_3_connection_variation := by
  intro E _ _ g X P Q u hg hdet hX hP hQ C
  let G := fun a b m (y : Point) => connection g (ordinaryMetricInverse g) y a b m
  have hG (a b m : Index) : DifferentiableAt ℂ (G a b m) (X u) :=
    (analyticAt_connection g (X u) hg hdet a b m).differentiableAt
  have hC : DifferentiableAt ℂ C u := by
    apply differentiableAt_pi.mpr
    intro m
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (((hG a b m).comp u hX).mul (differentiableAt_pi.mp hP a)).mul (differentiableAt_pi.mp hQ b)
  refine ⟨hC,?_⟩
  intro d m
  let line := fun t : ℂ => u+t•d
  have hline : HasDerivAt line d 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℂ)).smul_const d).const_add u
  have h0 : u = line 0 := by simp [line]
  have x := hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0
  have p := hasDerivAt_pi.mp (hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0)
  have q := hasDerivAt_pi.mp (hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0)
  have l := hasDerivAt_pi.mp (hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0) m
  have term (b c : Index) := (((hG b c m).hasFDerivAt.comp_hasDerivAt_of_eq 0 x
      (congrArg X h0)).mul (p b)).mul (q c)
  have z := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => term b c))
  have eq := l.unique z
  simp only [Function.comp_apply, ← h0, Pi.mul_apply] at eq
  rw [eq]
  unfold christoffelAction
  simp only [(coord _ _ (hG _ _ _)).2,Finset.mul_sum,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  congr 2
  rw [sumCycle]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

end ProjectiveTwistorEinsteinGerms.Cards
