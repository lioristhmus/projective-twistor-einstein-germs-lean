module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_bound_of_ray_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-! ## Polarization of a homogeneous polynomial in the four coordinates -/

/-- The sign `±1` of a Boolean. -/
def S_4_1_record_bound_of_ray_jets_v1.sgn (b : Bool) : ℂ := if b then 1 else -1

/-- The polynomial `v ↦ ∑_w v^{w₁} ⋯ v^{w_r} T(w)`. -/
def S_4_1_record_bound_of_ray_jets_v1.poly {r : ℕ} (T : (Fin r → Index) → ℂ) (v : Point) : ℂ :=
  ∑ u : Fin r → Index, (∏ j : Fin r, v (u j)) * T u

/-- The vector `∑_i ε_i e_{w_i}`. -/
def S_4_1_record_bound_of_ray_jets_v1.ray {r : ℕ} (w : Fin r → Index) (ε : Fin r → Bool) :
    Point :=
  fun c => ∑ i : Fin r, if w i = c then sgn (ε i) else 0

theorem S_4_1_record_bound_of_ray_jets_v1.norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by
  cases b <;> simp [sgn]

theorem S_4_1_record_bound_of_ray_jets_v1.sum_sgn_one :
    ∑ b : Bool, sgn b * sgn b ^ 1 = 2 := by
  norm_num [Fintype.sum_bool, sgn]

theorem S_4_1_record_bound_of_ray_jets_v1.sum_sgn_zero :
    ∑ b : Bool, sgn b * sgn b ^ 0 = 0 := by
  norm_num [Fintype.sum_bool, sgn]

theorem S_4_1_record_bound_of_ray_jets_v1.char {r : ℕ} (f : Fin r → Fin r) :
    ∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * ∏ j, sgn (ε (f j)) =
      ∏ i, ∑ b : Bool, sgn b * sgn b ^ Fintype.card {j // f j = i} := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [← Fintype.prod_fiberwise' f (fun i => sgn (ε i)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.prod_const, Finset.card_univ]

theorem S_4_1_record_bound_of_ray_jets_v1.char_bij {r : ℕ} (f : Fin r → Fin r)
    (hf : Function.Bijective f) :
    ∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * ∏ j, sgn (ε (f j)) = 2 ^ r := by
  rw [char]
  have h1 : ∀ i, Fintype.card {j // f j = i} = 1 := by
    intro i
    rw [Fintype.card_eq_one_iff]
    obtain ⟨j, hj⟩ := hf.2 i
    exact ⟨⟨j, hj⟩, fun ⟨k, hk⟩ => Subtype.ext (hf.1 (hk.trans hj.symm))⟩
  simp only [h1, sum_sgn_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem S_4_1_record_bound_of_ray_jets_v1.char_not {r : ℕ} (f : Fin r → Fin r)
    (hf : ¬ Function.Bijective f) :
    ∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * ∏ j, sgn (ε (f j)) = 0 := by
  rw [char]
  have hs : ¬ Function.Surjective f := fun hs =>
    hf ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  obtain ⟨i, hi⟩ := not_forall.mp hs
  have h0 : Fintype.card {j // f j = i} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨j, hj⟩ => hi ⟨j, hj⟩⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [h0, sum_sgn_zero]

theorem S_4_1_record_bound_of_ray_jets_v1.prod_ite {r : ℕ} (w : Fin r → Index)
    (f : Fin r → Fin r) (u : Fin r → Index) (a : Fin r → ℂ) :
    (∏ j, if w (f j) = u j then a j else 0) = if w ∘ f = u then ∏ j, a j else 0 := by
  by_cases h : w ∘ f = u
  · subst h
    simp
  · obtain ⟨j, hj⟩ : ∃ j, w (f j) ≠ u j := by
      by_contra hc
      exact h (funext fun j => not_not.mp fun hn => hc ⟨j, hn⟩)
    have hz : (∏ j, if w (f j) = u j then a j else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hz]
    simp [h]

theorem S_4_1_record_bound_of_ray_jets_v1.poly_ray {r : ℕ} (T : (Fin r → Index) → ℂ)
    (w : Fin r → Index) (ε : Fin r → Bool) :
    poly T (ray w ε) = ∑ f : Fin r → Fin r, (∏ j, sgn (ε (f j))) * T (w ∘ f) := by
  have h1 : ∀ u : Fin r → Index, (∏ j, ray w ε (u j)) =
      ∑ f : Fin r → Fin r, if w ∘ f = u then ∏ j, sgn (ε (f j)) else 0 := by
    intro u
    simp only [ray]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun f _ => prod_ite w f u (fun j => sgn (ε (f j)))
  simp only [poly, h1, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp

theorem S_4_1_record_bound_of_ray_jets_v1.perm_sum {r : ℕ} (c X : (Fin r → Fin r) → ℂ)
    (h1 : ∀ f, Function.Bijective f → c f = 2 ^ r)
    (h0 : ∀ f, ¬ Function.Bijective f → c f = 0) :
    ∑ f : Fin r → Fin r, c f * X f = ∑ κ : Equiv.Perm (Fin r), 2 ^ r * X κ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset (Equiv.Perm (Fin r))).image
        (fun κ : Equiv.Perm (Fin r) => (⇑κ : Fin r → Fin r)))) ?_,
    Finset.sum_image (by intro κ _ τ _ h; exact Equiv.ext (congrFun h))]
  · exact Finset.sum_congr rfl fun κ _ => by simp only [h1 (⇑κ) κ.bijective]
  · intro f _ hf
    have hnb : ¬ Function.Bijective f := fun hb =>
      hf (Finset.mem_image.2 ⟨Equiv.ofBijective f hb, Finset.mem_univ _, rfl⟩)
    rw [h0 f hnb, zero_mul]

theorem S_4_1_record_bound_of_ray_jets_v1.polarize {r : ℕ} (T : (Fin r → Index) → ℂ)
    (w : Fin r → Index) :
    ∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * poly T (ray w ε) =
      2 ^ r * ∑ κ : Equiv.Perm (Fin r), T (w ∘ ⇑κ) := by
  simp only [poly_ray, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hc : ∀ f : Fin r → Fin r,
      ∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * ((∏ j, sgn (ε (f j))) * T (w ∘ f)) =
        (∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * ∏ j, sgn (ε (f j))) * T (w ∘ f) := by
    intro f
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ε _ => (mul_assoc _ _ _).symm
  simp only [hc]
  exact perm_sum _ _ char_bij char_not

theorem S_4_1_record_bound_of_ray_jets_v1.ray_norm {r : ℕ} (w : Fin r → Index)
    (ε : Fin r → Bool) : ‖ray w ε‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).2 fun c => ?_
  calc ‖ray w ε c‖ ≤ ∑ i : Fin r, ‖if w i = c then sgn (ε i) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        split_ifs <;> simp [norm_sgn]
    _ = r := by simp

theorem S_4_1_record_bound_of_ray_jets_v1.poly_smul {r : ℕ} (T : (Fin r → Index) → ℂ)
    (c : ℂ) (z : Point) : poly T (c • z) = c ^ r * poly T z := by
  simp only [poly, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum, mul_assoc]

theorem S_4_1_record_bound_of_ray_jets_v1.poly_ray_bound {r : ℕ} (T : (Fin r → Index) → ℂ)
    (B : ℝ) (hP : ∀ v : Point, ‖v‖ ≤ 1 → ‖poly T v‖ ≤ B) (w : Fin r → Index)
    (ε : Fin r → Bool) : ‖poly T (ray w ε)‖ ≤ (r : ℝ) ^ r * B := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have h1 : (r : ℝ) ^ r = 1 := by rw [hr]; simp
    rw [h1, one_mul]
    exact hP _ ((ray_norm w ε).trans (by simp [hr]))
  · have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hz : ‖((r : ℂ))⁻¹ • ray w ε‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      calc (r : ℝ)⁻¹ * ‖ray w ε‖ ≤ (r : ℝ)⁻¹ * r := by gcongr; exact ray_norm w ε
        _ = 1 := inv_mul_cancel₀ hr'
    have he : ray w ε = (r : ℂ) • (((r : ℂ))⁻¹ • ray w ε) := by
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
    rw [he, poly_smul, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
    exact hP _ hz

theorem S_4_1_record_bound_of_ray_jets_v1.pol_bound {r : ℕ} (T : (Fin r → Index) → ℂ)
    (B : ℝ) (hP : ∀ v : Point, ‖v‖ ≤ 1 → ‖poly T v‖ ≤ B) (w : Fin r → Index) :
    ‖∑ κ : Equiv.Perm (Fin r), T (w ∘ ⇑κ)‖ ≤ (r : ℝ) ^ r * B := by
  have h2 : (2 : ℝ) ^ r * ‖∑ κ : Equiv.Perm (Fin r), T (w ∘ ⇑κ)‖ ≤
      2 ^ r * ((r : ℝ) ^ r * B) := by
    calc (2 : ℝ) ^ r * ‖∑ κ : Equiv.Perm (Fin r), T (w ∘ ⇑κ)‖ =
          ‖∑ ε : Fin r → Bool, (∏ i, sgn (ε i)) * poly T (ray w ε)‖ := by
          rw [polarize, norm_mul, norm_pow, Complex.norm_ofNat]
      _ ≤ ∑ ε : Fin r → Bool, ‖(∏ i, sgn (ε i)) * poly T (ray w ε)‖ := norm_sum_le _ _
      _ ≤ ∑ _ε : Fin r → Bool, (r : ℝ) ^ r * B := Finset.sum_le_sum fun ε _ => by
          rw [norm_mul, norm_prod]
          simp only [norm_sgn, Finset.prod_const_one, one_mul]
          exact poly_ray_bound T B hP w ε
      _ = 2 ^ r * ((r : ℝ) ^ r * B) := by simp
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem S_4_1_record_bound_of_ray_jets_v1.fact_pow_le (r : ℕ) :
    (r : ℝ) ^ r ≤ 3 ^ r * (Nat.factorial r : ℝ) := by
  have he : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h1 : (r : ℝ) ^ r / (Nat.factorial r) ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have h2 : Real.exp (r : ℝ) ≤ 3 ^ r := by
    rw [show (r : ℝ) = r * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he r
  have hf : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_iff₀ hf] at h1
  calc (r : ℝ) ^ r ≤ Real.exp r * (Nat.factorial r : ℝ) := h1
    _ ≤ 3 ^ r * (Nat.factorial r : ℝ) := by gcongr

/-! ## Averages, the Weyl readouts and the scalar part -/

theorem S_4_1_record_bound_of_ray_jets_v1.avg_perm_le {r : ℕ} (X : Equiv.Perm (Fin r) → ℂ)
    (M : ℝ) (h : ∀ κ, ‖X κ‖ ≤ M) :
    ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ, X κ‖ ≤ M := by
  have hf : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((Nat.factorial r : ℝ))⁻¹ * ‖∑ κ, X κ‖ ≤
        ((Nat.factorial r : ℝ))⁻¹ * ∑ _κ : Equiv.Perm (Fin r), M := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => h κ)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]

theorem S_4_1_record_bound_of_ray_jets_v1.swap3 {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem S_4_1_record_bound_of_ray_jets_v1.average_le {r : ℕ} (T : HighestSpinor.Array r)
    (M : ℝ)
    (h : ∀ u p, ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
      T (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ)‖ ≤ M)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    ‖HighestSpinor.average T u p‖ ≤ M := by
  have hκ : ∀ κ : Equiv.Perm (Fin r),
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ) =
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T (u ∘ ⇑σ) (p ∘ ⇑τ) := by
    intro κ
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.sumCongr κ (Equiv.refl (Fin 4)))) _ _
      (fun σ => ?_)
    exact Fintype.sum_equiv (Equiv.mulRight κ) _ _ (fun τ => rfl)
  have hf : ((Nat.factorial r : ℂ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  have hsum : ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        T (u ∘ ⇑σ) (p ∘ ⇑τ) =
      ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
          T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ) := by
    simp only [← Finset.mul_sum]
    rw [swap3]
    simp only [hκ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  have hA : (0 : ℝ) < Nat.factorial (r + 4) := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos _
  have hbound : ‖∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
          T ((u ∘ ⇑σ) ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) ((p ∘ ⇑τ) ∘ ⇑κ)‖ ≤
      (Nat.factorial (r + 4) : ℝ) * ((Nat.factorial r : ℝ) * M) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => h _ _)).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul]
  simp only [HighestSpinor.average]
  rw [hsum, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc (Nat.factorial (r + 4) : ℝ), ← mul_assoc,
    inv_mul_cancel₀ (mul_pos hA hB).ne', one_mul]

theorem S_4_1_record_bound_of_ray_jets_v1.readPlus_eq (C : OrderZeroCurvature.Tensor)
    (a b c d : SpinIndex) :
    OrderZeroCurvature.readPlus C a b c d = -(1 / 4 : ℂ) *
      (C (a, 0) (b, 1) (c, 0) (d, 1) - C (a, 0) (b, 1) (c, 1) (d, 0) -
        C (a, 1) (b, 0) (c, 0) (d, 1) + C (a, 1) (b, 0) (c, 1) (d, 0)) := by
  simp +decide only [OrderZeroCurvature.readPlus, Fin.sum_univ_two, epsilonUpper,
    epsilonLower, ↓reduceIte]
  ring

theorem S_4_1_record_bound_of_ray_jets_v1.readMinus_eq (C : OrderZeroCurvature.Tensor)
    (a b c d : SpinIndex) :
    OrderZeroCurvature.readMinus C a b c d = -(1 / 4 : ℂ) *
      (C (0, a) (1, b) (0, c) (1, d) - C (0, a) (1, b) (1, c) (0, d) -
        C (1, a) (0, b) (0, c) (1, d) + C (1, a) (0, b) (1, c) (0, d)) := by
  simp +decide only [OrderZeroCurvature.readMinus, Fin.sum_univ_two, epsilonUpper,
    epsilonLower, ↓reduceIte]
  ring

theorem S_4_1_record_bound_of_ray_jets_v1.lin4 {ι : Type*} (s : Finset ι) (c : ℂ)
    (A B C D : ι → ℂ) :
    c * ∑ κ ∈ s, -(1 / 4 : ℂ) * (A κ - B κ - C κ + D κ) =
      -(1 / 4 : ℂ) * (c * ∑ κ ∈ s, A κ - c * ∑ κ ∈ s, B κ - c * ∑ κ ∈ s, C κ +
        c * ∑ κ ∈ s, D κ) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

theorem S_4_1_record_bound_of_ray_jets_v1.four (x y z t : ℂ) (M : ℝ) (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) (ht : ‖t‖ ≤ M) : ‖-(1 / 4 : ℂ) * (x - y - z + t)‖ ≤ M := by
  have h1 := norm_sub_le x y
  have h2 := norm_sub_le (x - y) z
  have h3 := norm_add_le (x - y - z) t
  rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  linarith

theorem S_4_1_record_bound_of_ray_jets_v1.plus_le {r : ℕ} (J : HighestCurvature.Jet r)
    (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M)
    (a j : ℕ) : ‖residuePlusComp r (HighestCurvature.plusInput J) a j‖ ≤ M := by
  unfold residuePlusComp
  split_ifs with h
  · simp only [HighestCurvature.plusInput, HighestSpinor.plusProjection, HighestSpinor.inputOf,
      Spinor.mixedComponent_inverse, HighestSpinor.record]
    apply average_le
    intro u p
    have e : ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
        HighestCurvature.plusArray J (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ) =
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), -(1 / 4 : ℂ) *
          (J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 0) (u (Sum.inr 1), 1)
              (u (Sum.inr 2), 0) (u (Sum.inr 3), 1) -
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 0) (u (Sum.inr 1), 1)
              (u (Sum.inr 2), 1) (u (Sum.inr 3), 0) -
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 1) (u (Sum.inr 1), 0)
              (u (Sum.inr 2), 0) (u (Sum.inr 3), 1) +
            J (fun i => (u (Sum.inl (κ i)), p (κ i))) (u (Sum.inr 0), 1) (u (Sum.inr 1), 0)
              (u (Sum.inr 2), 1) (u (Sum.inr 3), 0)) := by
      simp only [HighestCurvature.plusArray, readPlus_eq, Function.comp_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    rw [e, lin4]
    exact four _ _ _ _ M (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
      (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _) (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
      (hJ (fun i => (u (Sum.inl i), p i)) _ _ _ _)
  · simpa using hM

theorem S_4_1_record_bound_of_ray_jets_v1.minus_le {r : ℕ} (J : HighestCurvature.Jet r)
    (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M)
    (a j : ℕ) : ‖residueMinusComp r (HighestCurvature.minusInput J) a j‖ ≤ M := by
  unfold residueMinusComp
  split_ifs with h
  · simp only [HighestCurvature.minusInput, HighestSpinor.minusProjection,
      TensorProduct.comm_symm, Spinor.mixedComponent_comm, HighestSpinor.plusProjection,
      HighestSpinor.inputOf, Spinor.mixedComponent_inverse, HighestSpinor.record]
    apply average_le
    intro u p
    have e : ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
        HighestCurvature.minusArray J (u ∘ ⇑(Equiv.sumCongr κ (Equiv.refl (Fin 4)))) (p ∘ ⇑κ) =
        ((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), -(1 / 4 : ℂ) *
          (J (fun i => (p (κ i), u (Sum.inl (κ i)))) (0, u (Sum.inr 0)) (1, u (Sum.inr 1))
              (0, u (Sum.inr 2)) (1, u (Sum.inr 3)) -
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (0, u (Sum.inr 0)) (1, u (Sum.inr 1))
              (1, u (Sum.inr 2)) (0, u (Sum.inr 3)) -
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (1, u (Sum.inr 0)) (0, u (Sum.inr 1))
              (0, u (Sum.inr 2)) (1, u (Sum.inr 3)) +
            J (fun i => (p (κ i), u (Sum.inl (κ i)))) (1, u (Sum.inr 0)) (0, u (Sum.inr 1))
              (1, u (Sum.inr 2)) (0, u (Sum.inr 3))) := by
      simp only [HighestCurvature.minusArray, readMinus_eq, Function.comp_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
    rw [e, lin4]
    exact four _ _ _ _ M (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
      (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _) (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
      (hJ (fun i => (p i, u (Sum.inl i))) _ _ _ _)
  · simpa using hM

/-- `‖a‖ ≤ 1`, `‖b‖ ≤ 1` give `‖a‖ ‖b‖ ≤ 1`. -/
theorem S_4_1_record_bound_of_ray_jets_v1.nmul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a‖ * ‖b‖ ≤ 1 :=
  (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

theorem S_4_1_record_bound_of_ray_jets_v1.eps_le (a b : SpinIndex) : ‖epsilonLower a b‖ ≤ 1 := by
  fin_cases a <;> fin_cases b <;> simp [epsilonLower]

theorem S_4_1_record_bound_of_ray_jets_v1.scalar_le (Λ : ℂ) (r : ℕ) (v : Fin r → Index)
    (x y z t : Index) : ‖FiniteCurvature.scalarJet r Λ v x y z t‖ ≤ ‖Λ‖ := by
  cases r with
  | zero =>
    show ‖OrderZeroCurvature.scalarPart Λ x y z t‖ ≤ ‖Λ‖
    have hm : ∀ p q : Index, ‖FixedTangent.metric p q‖ ≤ 1 := fun p q => by
      simp only [FixedTangent.metric]
      rw [norm_mul]
      exact nmul_le_one (eps_le _ _) (eps_le _ _)
    have h1 : ‖FixedTangent.metric x t * FixedTangent.metric y z -
        FixedTangent.metric y t * FixedTangent.metric x z‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have e1 := nmul_le_one (hm x t) (hm y z)
      have e2 := nmul_le_one (hm y t) (hm x z)
      linarith
    simp only [OrderZeroCurvature.scalarPart]
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    calc ‖Λ‖ / 3 * ‖FixedTangent.metric x t * FixedTangent.metric y z -
          FixedTangent.metric y t * FixedTangent.metric x z‖ ≤ ‖Λ‖ / 3 * 2 := by
          gcongr
      _ ≤ ‖Λ‖ := by linarith [norm_nonneg Λ]
  | succ n => simp [FiniteCurvature.scalarJet]

theorem S_4_1_record_bound_of_ray_jets_v1.jet_eq (Λ : ℂ) (g : MetricField) (r : ℕ)
    (w : Fin r → Index) (x y z t : Index) :
    (FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
        (LinearEquiv.refl ℂ Point) (ActualFullRiemannJets.riemannJet g) 0) -
      FiniteCurvature.scalarJet r Λ) w x y z t =
      ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![x, y, z, t]) -
        FiniteCurvature.scalarJet r Λ w x y z t := by
  simp only [Pi.sub_apply, FiniteCurvature.atOrderJet,
    ActualPointMarkedScalarProjection.framedFamily, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor, LinearEquiv.refl_apply,
    FrameContraction.transform_identity]

theorem S_4_1_record_bound_of_ray_jets_v1.sym_bound (Λ : ℂ) (g : MetricField) (r : ℕ)
    (B : ℝ)
    (hB : ∀ v : Point, ‖v‖ ≤ 1 → ∀ a b c d : Index,
      ‖∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
          ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d])‖ ≤ B)
    (hB0 : 0 ≤ B) (w : Fin r → Index) (x y z t : Index) :
    ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r),
      (FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
        (LinearEquiv.refl ℂ Point) (ActualFullRiemannJets.riemannJet g) 0) -
        FiniteCurvature.scalarJet r Λ) (w ∘ ⇑κ) x y z t‖ ≤ 3 ^ r * B + ‖Λ‖ := by
  simp only [jet_eq, Finset.sum_sub_distrib, mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (avg_perm_le _ _ fun κ => scalar_le Λ r _ x y z t))
  have hp := pol_bound (fun w' => ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w' ![x, y, z, t]))
    B (fun v hv => hB v hv x y z t) w
  have hf : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((Nat.factorial r : ℝ))⁻¹ *
        ‖∑ κ : Equiv.Perm (Fin r),
          ActualFullRiemannJets.riemannJet g r 0 (Sum.elim (w ∘ ⇑κ) ![x, y, z, t])‖ ≤
        ((Nat.factorial r : ℝ))⁻¹ * ((r : ℝ) ^ r * B) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ 3 ^ r * B := by
        rw [inv_mul_le_iff₀ hf]
        calc (r : ℝ) ^ r * B ≤ (3 ^ r * (Nat.factorial r : ℝ)) * B :=
              mul_le_mul_of_nonneg_right (fact_pow_le r) hB0
          _ = (Nat.factorial r : ℝ) * (3 ^ r * B) := by ring

theorem S_4_1_record_bound_of_ray_jets_v1 (hev : T_3_1_residue_component_ev_bounds) :
    T_4_1_record_bound_of_ray_jets := by
  unfold T_4_1_record_bound_of_ray_jets
  intro Λ g r B hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp) (0, 0) (0, 0) (0, 0) (0, 0))
  have hS := S_4_1_record_bound_of_ray_jets_v1.sym_bound Λ g r B hB hB0
  have hM : (0 : ℝ) ≤ 3 ^ r * B + ‖Λ‖ := by positivity
  have hfin : (2 : ℝ) ^ (r + 2) * (3 ^ r * B + ‖Λ‖) ≤ 4 * 6 ^ r * (B + ‖Λ‖) := by
    have h2 : (2 : ℝ) ^ (r + 2) = 4 * 2 ^ r := by ring
    have h6 : (6 : ℝ) ^ r = 2 ^ r * 3 ^ r := by
      rw [← mul_pow]
      norm_num
    have h23 : (2 : ℝ) ^ r ≤ 2 ^ r * 3 ^ r :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have h4 := mul_le_mul_of_nonneg_right h23 (norm_nonneg Λ)
    rw [h2, h6]
    linarith
  constructor
  · exact ((hev.1 r (germPlusRecord Λ g r)).2 (3 ^ r * B + ‖Λ‖)
      (S_4_1_record_bound_of_ray_jets_v1.plus_le _ _ hM hS)).trans hfin
  · exact ((hev.2 r (germMinusRecord Λ g r)).2 (3 ^ r * B + ‖Λ‖)
      (S_4_1_record_bound_of_ray_jets_v1.minus_le _ _ hM hS)).trans hfin

end ProjectiveTwistorEinsteinGerms.Cards
