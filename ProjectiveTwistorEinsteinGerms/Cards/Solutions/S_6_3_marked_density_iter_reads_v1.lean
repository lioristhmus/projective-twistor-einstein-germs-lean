module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_density_iter_reads
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter

open scoped Topology

private theorem parameter_dvd_of_residue_zero {N : ℕ} {x : JetAlgebra N}
    (h : residue N x = 0) : parameter N ∣ x := by
  apply Ideal.mem_span_singleton.mp
  change x ∈ parameterIdeal N
  rw [← residue_kernel]
  exact h

private theorem isUnit_of_density_residue {N : ℕ} {x : JetAlgebra N}
    (h : residue N x ≠ 0) : IsUnit x := by
  apply (IsLocalRing.notMem_maximalIdeal (x := x)).mp
  rw [← IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N),← residue_kernel]
  exact h

/-- At step n the residual lies in (ε^(n+1)), including the zeroth step. -/
private theorem markedDensityIter_error (N : ℕ) (s : JetAlgebra N) (a : ℂ) (ha : a ≠ 0)
    (hs : residue N s = a^2) (n : ℕ) :
    residue N (markedDensityIter N s a n) = a ∧
    parameter N ^ (n+1) ∣ s-(markedDensityIter N s a n)^2 := by
  let b := algebraMap ℂ (JetAlgebra N) (2*a)⁻¹
  have rb : residue N b = (2*a)⁻¹ := (residue N).commutes _
  induction n with
  | zero =>
    have ra : residue N (algebraMap ℂ (JetAlgebra N) a) = a := (residue N).commutes _
    refine ⟨ra,?_⟩
    rw [pow_one]
    apply parameter_dvd_of_residue_zero
    simp only [markedDensityIter,map_sub,map_pow,hs,ra,sub_self]
  | succ n ih =>
    let x := markedDensityIter N s a n
    obtain ⟨rx,err⟩ := ih
    change residue N x = a at rx
    change parameter N ^ (n+1) ∣ s-x^2 at err
    have re : residue N (s-x^2) = 0 := by rw [map_sub,map_pow,hs,rx,sub_self]
    change residue N (x+b*(s-x^2)) = a ∧ _ ∣ s-(x+b*(s-x^2))^2
    constructor
    · rw [map_add,map_mul,re,mul_zero,add_zero,rx]
    · let k := 1-2*b*x-b^2*(s-x^2)
      have rk : residue N k = 0 := by
        simp only [k,map_sub,map_one,map_mul,map_ofNat,map_pow,rb,rx,re,mul_zero,sub_zero]
        field_simp [ha]
        ring
      have step := mul_dvd_mul err (parameter_dvd_of_residue_zero rk)
      rw [pow_succ (parameter N) (n+1)]
      convert step using 1
      dsimp [k]
      ring

private theorem markedDensityIter_spec (N : ℕ) (s : JetAlgebra N) (a : ℂ)
    (ha : a ≠ 0) (hs : residue N s = a^2) :
    let x := markedDensityIter N s a N
    residue N x = a ∧ x^2 = s ∧ ∀ y : JetAlgebra N, residue N y = a → y^2 = s → x = y := by
  intro x
  obtain ⟨rx,err⟩ := markedDensityIter_error N s a ha hs N
  rw [parameter_pow_succ,zero_dvd_iff] at err
  have square : x^2 = s := (sub_eq_zero.mp err).symm
  refine ⟨rx,square,?_⟩
  intro y ry sy
  have total : IsUnit (x+y) := isUnit_of_density_residue (by
    rw [map_add,show residue N x = a from rx,ry,← two_mul]
    exact mul_ne_zero (by norm_num) ha)
  apply sub_eq_zero.mp
  apply total.mul_right_cancel
  rw [zero_mul]
  linear_combination square - sy

/-- The independently computed finite branch reads the Taylor jet of any
analytic density with the given measured square and chosen central value. -/
private theorem markedDensityIter_reads (C_6_jet_trunc_residue : T_6_jet_trunc_residue) (C_6_jet_trunc_ring_hom : T_6_jet_trunc_ring_hom) (N : ℕ) (s : JetAlgebra N) (f : ℂ → ℂ)
    (analytic : AnalyticAt ℂ f 0) (unit : f 0 ≠ 0)
    (readout : s = jetTrunc N (fun e => f e^2)) :
    markedDensityIter N s (f 0) N = jetTrunc N f := by
  have lead := C_6_jet_trunc_residue N f
  have sq : (jetTrunc N f)^2 = s := by
    simpa only [pow_two,readout] using ((C_6_jet_trunc_ring_hom N f f analytic analytic).2.1).symm
  have hs : residue N s = f 0 ^ 2 := by rw [← sq,map_pow,lead]
  exact (markedDensityIter_spec N s (f 0) unit hs).2.2 _ lead sq

/-- The card `T_6_3_marked_density_iter_reads`. -/
theorem S_6_3_marked_density_iter_reads_v1
    (h1 : T_6_jet_trunc_residue)
    (h2 : T_6_jet_trunc_ring_hom) :
    T_6_3_marked_density_iter_reads := by
  unfold T_6_3_marked_density_iter_reads
  intro N s f analytic unit readout
  exact @markedDensityIter_reads h1 h2 N s f analytic unit readout

end ProjectiveTwistorEinsteinGerms.Cards
