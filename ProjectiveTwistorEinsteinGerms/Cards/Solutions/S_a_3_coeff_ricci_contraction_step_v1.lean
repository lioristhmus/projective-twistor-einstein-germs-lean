module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_ricci_contraction_step

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent FormalNormalMetric

theorem S_a_3_coeff_ricci_contraction_step_v1.swap3 {α β γ S : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid S] (f : α → β → γ → S) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem S_a_3_coeff_ricci_contraction_step_v1.swap4 {α β γ δ S : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid S]
    (f : α → β → γ → δ → S) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ z, ∑ w, ∑ x, ∑ y, f x y z w := by
  calc
    _ = ∑ x, ∑ z, ∑ w, ∑ y, f x y z w := Finset.sum_congr rfl fun x _ =>
        (S_a_3_coeff_ricci_contraction_step_v1.swap3 (fun y z w => f x y z w)).trans
          (S_a_3_coeff_ricci_contraction_step_v1.swap3 (fun w y z => f x y z w))
    _ = ∑ z, ∑ x, ∑ w, ∑ y, f x y z w := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Entrywise derivative of a matrix product. -/
theorem S_a_3_coeff_ricci_contraction_step_v1.mat_deriv {R : Type} [CommRing R] [Algebra ℂ R]
    (t : Index) (A B : Metric R) :
    (A * B).map (MvPowerSeries.pderiv t) =
      A.map (MvPowerSeries.pderiv t) * B + A * B.map (MvPowerSeries.pderiv t) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

def S_a_3_coeff_ricci_contraction_step_v1.gammaMatrix {R : Type} [CommRing R] [Algebra ℂ R]
    (g : Metric R) (t : Index) :
    Metric R :=
  Matrix.of fun e m => christoffel g e t m

/-- Derivative of the inverse metric: `∂_t g^{ad} = -Γ^a_{tm} g^{md} - g^{am} Γ^d_{tm}`. -/
theorem S_a_3_coeff_ricci_contraction_step_v1.inverse_derivative {R : Type} [CommRing R]
    [Algebra ℂ R] (g : Metric R)
    (hg : IsMarkedMetric g) (t a d : Index) :
    MvPowerSeries.pderiv t (inverse g a d) =
      -∑ m : Index, (christoffel g a t m * inverse g m d +
        inverse g a m * christoffel g d t m) := by
  let C := S_a_3_coeff_ricci_contraction_step_v1.gammaMatrix g t
  let I := inverse g
  have hIg : I * g = 1 := inverse_mul_metric g hg.2
  have hgI : g * I = 1 := metric_mul_inverse g hg.2
  have hgt : g.transpose = g := Matrix.ext fun i j => hg.1 j i
  have h1 : I.map (MvPowerSeries.pderiv t) * g + I * g.map (MvPowerSeries.pderiv t) = 0 := by
    rw [← S_a_3_coeff_ricci_contraction_step_v1.mat_deriv, hIg]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hDg : g.map (MvPowerSeries.pderiv t) = g * C + (g * C).transpose := by
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, C,
      S_a_3_coeff_ricci_contraction_step_v1.gammaMatrix, Matrix.of_apply]
    rw [metric_compatibility g hg i t k, Finset.sum_add_distrib]
  have hDgI : I.map (MvPowerSeries.pderiv t) * g = -(I * g.map (MvPowerSeries.pderiv t)) :=
    eq_neg_of_add_eq_zero_left h1
  have hD : I.map (MvPowerSeries.pderiv t) = -(C * I + I * C.transpose) := by
    calc
      _ = I.map (MvPowerSeries.pderiv t) * (g * I) := by rw [hgI, Matrix.mul_one]
      _ = (I.map (MvPowerSeries.pderiv t) * g) * I := by rw [Matrix.mul_assoc]
      _ = -(I * (g * C + C.transpose * g.transpose) * I) := by
        rw [hDgI, hDg, Matrix.transpose_mul, Matrix.neg_mul]
      _ = -((I * g) * C * I + I * C.transpose * (g.transpose * I)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hIg, hgt, hgI, Matrix.one_mul, Matrix.mul_one]
  have h := congrArg (fun M : Metric R => M a d) hD
  simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, C, I, S_a_3_coeff_ricci_contraction_step_v1.gammaMatrix,
    Matrix.of_apply] at h
  rw [h, Finset.sum_add_distrib]

theorem S_a_3_coeff_ricci_contraction_step_v1.update_vec0 (a b c d m : Index) :
    Function.update ![a, b, c, d] (0 : Fin 4) m = ![m, b, c, d] := by
  funext j
  fin_cases j <;> rfl

theorem S_a_3_coeff_ricci_contraction_step_v1.update_vec1 (a b c d m : Index) :
    Function.update ![a, b, c, d] (1 : Fin 4) m = ![a, m, c, d] := by
  funext j
  fin_cases j <;> rfl

theorem S_a_3_coeff_ricci_contraction_step_v1.update_vec2 (a b c d m : Index) :
    Function.update ![a, b, c, d] (2 : Fin 4) m = ![a, b, m, d] := by
  funext j
  fin_cases j <;> rfl

theorem S_a_3_coeff_ricci_contraction_step_v1.update_vec3 (a b c d m : Index) :
    Function.update ![a, b, c, d] (3 : Fin 4) m = ![a, b, c, m] := by
  funext j
  fin_cases j <;> rfl

theorem S_a_3_coeff_ricci_contraction_step_v1 : T_a_3_coeff_ricci_contraction_step := by
  unfold T_a_3_coeff_ricci_contraction_step
  intro R _ _ g hg r F t v b c
  have hstep : ∀ a d : Index,
      FormalOrderedCovariantJets.step g F (Sum.elim (Fin.cons t v) ![a, b, c, d]) =
        MvPowerSeries.pderiv t (F (Sum.elim v ![a, b, c, d])) -
          ((∑ i : Fin r, ∑ m : Index, christoffel g m t (v i) *
              F (Sum.elim (Function.update v i m) ![a, b, c, d])) +
            ((((∑ m : Index, christoffel g m t a * F (Sum.elim v ![m, b, c, d])) +
              ∑ m : Index, christoffel g m t b * F (Sum.elim v ![a, m, c, d])) +
              ∑ m : Index, christoffel g m t c * F (Sum.elim v ![a, b, m, d])) +
              ∑ m : Index, christoffel g m t d * F (Sum.elim v ![a, b, c, m]))) := by
    intro a d
    have htail : FormalOrderedTensorSlots.tail (Sum.elim (Fin.cons t v) ![a, b, c, d]) =
        Sum.elim v ![a, b, c, d] := by
      funext s
      rcases s with i | k
      · simp [FormalOrderedTensorSlots.tail]
      · rfl
    rw [FormalOrderedCovariantJets.step_apply, htail, Fintype.sum_sum_type, Fin.sum_univ_four]
    simp only [Sum.update_elim_inl, Sum.update_elim_inr,
      S_a_3_coeff_ricci_contraction_step_v1.update_vec0 a b c d,
      S_a_3_coeff_ricci_contraction_step_v1.update_vec1 a b c d,
      S_a_3_coeff_ricci_contraction_step_v1.update_vec2 a b c d,
      S_a_3_coeff_ricci_contraction_step_v1.update_vec3 a b c d]
    rfl
  have hinv := S_a_3_coeff_ricci_contraction_step_v1.inverse_derivative g hg t
  have eX : (∑ a : Index, ∑ d : Index, inverse g a d *
      ∑ i : Fin r, ∑ m : Index, christoffel g m t (v i) *
        F (Sum.elim (Function.update v i m) ![a, b, c, d])) =
      ∑ i : Fin r, ∑ m : Index, christoffel g m t (v i) *
        ∑ a : Index, ∑ d : Index,
          inverse g a d * F (Sum.elim (Function.update v i m) ![a, b, c, d]) := by
    simp only [Finset.mul_sum]
    refine (S_a_3_coeff_ricci_contraction_step_v1.swap4 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : (∑ a : Index, ∑ d : Index, inverse g a d *
      ∑ m : Index, christoffel g m t b * F (Sum.elim v ![a, m, c, d])) =
      ∑ m : Index, christoffel g m t b *
        ∑ a : Index, ∑ d : Index, inverse g a d * F (Sum.elim v ![a, m, c, d]) := by
    simp only [Finset.mul_sum]
    refine (S_a_3_coeff_ricci_contraction_step_v1.swap3 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have e2 : (∑ a : Index, ∑ d : Index, inverse g a d *
      ∑ m : Index, christoffel g m t c * F (Sum.elim v ![a, b, m, d])) =
      ∑ m : Index, christoffel g m t c *
        ∑ a : Index, ∑ d : Index, inverse g a d * F (Sum.elim v ![a, b, m, d]) := by
    simp only [Finset.mul_sum]
    refine (S_a_3_coeff_ricci_contraction_step_v1.swap3 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have e0 : (∑ a : Index, ∑ d : Index, inverse g a d *
      ∑ m : Index, christoffel g m t a * F (Sum.elim v ![m, b, c, d])) =
      ∑ a : Index, ∑ d : Index, F (Sum.elim v ![a, b, c, d]) *
        ∑ m : Index, christoffel g a t m * inverse g m d := by
    simp only [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have e3 : (∑ a : Index, ∑ d : Index, inverse g a d *
      ∑ m : Index, christoffel g m t d * F (Sum.elim v ![a, b, c, m])) =
      ∑ a : Index, ∑ d : Index, F (Sum.elim v ![a, b, c, d]) *
        ∑ m : Index, inverse g a m * christoffel g d t m := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  simp only [hstep, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, map_sum,
    Derivation.leibniz, smul_eq_mul, hinv, mul_neg, Finset.sum_neg_distrib]
  linear_combination -eX - e1 - e2 - e0 - e3

end ProjectiveTwistorEinsteinGerms.Cards
