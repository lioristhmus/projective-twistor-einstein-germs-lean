module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_lap_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_lap_q
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- The quadratic form `q = Σ_a x^a Σ_b η_ab x^b`. -/
def S_5_poly_lap_onto_v1.q : D5Poly := ∑ a, (X a : D5Poly) * ∑ b, metric a b • (X b : D5Poly)

/-- `μ_j = 4 (j+1) ((k − 2j) + j + 2)`. -/
def S_5_poly_lap_onto_v1.mu (k j : ℕ) : ℂ := ((4 * (j + 1) * (k - 2 * j + j + 2) : ℕ) : ℂ)

/-- `c_0 = μ_0⁻¹`, `c_{j+1} = −c_j μ_{j+1}⁻¹`. -/
def S_5_poly_lap_onto_v1.coef (k : ℕ) : ℕ → ℂ
  | 0 => (S_5_poly_lap_onto_v1.mu k 0)⁻¹
  | j + 1 => -S_5_poly_lap_onto_v1.coef k j * (S_5_poly_lap_onto_v1.mu k (j + 1))⁻¹

theorem S_5_poly_lap_onto_v1.mu_ne (k j : ℕ) : S_5_poly_lap_onto_v1.mu k j ≠ 0 :=
  Nat.cast_ne_zero.mpr (by positivity)

theorem S_5_poly_lap_onto_v1.lap_apply (f : D5Poly) :
    d5Lap f = ∑ a, ∑ c, metricInverse a c • pderiv a (pderiv c f) := by
  show d5Trace (d5Hess f) = _
  simp [d5Trace, d5Ev2, d5Ev1, d5Hess, d5PD]

theorem S_5_poly_lap_onto_v1.lap_hom (hPD : T_5_poly_pderiv_hom) {d : ℕ} {g : D5Poly}
    (hg : g ∈ d5Hom d) : d5Lap g ∈ d5Hom (d - 2) ∧ (d ≤ 1 → d5Lap g = 0) := by
  have h1 : ∀ c, pderiv c g ∈ d5Hom (d - 1) := fun c => (hPD d c g hg).1
  have h2 : ∀ a c, pderiv a (pderiv c g) ∈ d5Hom (d - 2) := fun a c => by
    have h := (hPD (d - 1) a _ (h1 c)).1
    rwa [Nat.sub_sub] at h
  refine ⟨?_, fun hd => ?_⟩
  · rw [S_5_poly_lap_onto_v1.lap_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (h2 a c)
  · rw [S_5_poly_lap_onto_v1.lap_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    have hz : pderiv a (pderiv c g) = 0 := (hPD (d - 1) a _ (h1 c)).2 (by omega)
    rw [hz, smul_zero]

theorem S_5_poly_lap_onto_v1.q_hom : S_5_poly_lap_onto_v1.q.IsHomogeneous 2 := by
  refine Submodule.sum_mem (d5Hom 2) fun a _ => ?_
  have h : (∑ b, metric a b • (X b : D5Poly)).IsHomogeneous 1 :=
    Submodule.sum_mem (d5Hom 1) fun b _ => Submodule.smul_mem _ _ (isHomogeneous_X ℂ b)
  exact (isHomogeneous_X ℂ a).mul h

theorem S_5_poly_lap_onto_v1.lap_q' (hLQ : T_5_poly_lap_q) (d : ℕ) (h : D5Poly)
    (hh : h ∈ d5Hom d) : d5Lap (S_5_poly_lap_onto_v1.q * h) =
      S_5_poly_lap_onto_v1.q * d5Lap h + ((4 * d + 8 : ℕ) : D5Poly) * h := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
  exact hLQ d h hh

theorem S_5_poly_lap_onto_v1.iter (hLQ : T_5_poly_lap_q) (d : ℕ) (g : D5Poly)
    (hg : g ∈ d5Hom d) (i : ℕ) :
    d5Lap (S_5_poly_lap_onto_v1.q ^ (i + 1) * g) =
      S_5_poly_lap_onto_v1.q ^ (i + 1) * d5Lap g +
        ((4 * (i + 1) * (d + i + 2) : ℕ) : D5Poly) * (S_5_poly_lap_onto_v1.q ^ i * g) := by
  induction i with
  | zero =>
    rw [pow_one, pow_zero, one_mul, S_5_poly_lap_onto_v1.lap_q' hLQ d g hg]
    push_cast
    ring
  | succ i ih =>
    have hmem : S_5_poly_lap_onto_v1.q ^ (i + 1) * g ∈ d5Hom (2 * (i + 1) + d) :=
      (S_5_poly_lap_onto_v1.q_hom.pow (i + 1)).mul (show g.IsHomogeneous d from hg)
    rw [pow_succ' S_5_poly_lap_onto_v1.q (i + 1), mul_assoc,
      S_5_poly_lap_onto_v1.lap_q' hLQ _ _ hmem, ih]
    push_cast
    ring

theorem S_5_poly_lap_onto_v1.tele (k : ℕ) (L : ℕ → D5Poly) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        (S_5_poly_lap_onto_v1.coef k j • (S_5_poly_lap_onto_v1.q ^ (j + 1) * L (j + 1)) +
          (S_5_poly_lap_onto_v1.coef k j * S_5_poly_lap_onto_v1.mu k j) •
            (S_5_poly_lap_onto_v1.q ^ j * L j)) =
      L 0 + S_5_poly_lap_onto_v1.coef k N • (S_5_poly_lap_onto_v1.q ^ (N + 1) * L (N + 1)) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    have h0 : S_5_poly_lap_onto_v1.coef k 0 * S_5_poly_lap_onto_v1.mu k 0 = 1 :=
      inv_mul_cancel₀ (S_5_poly_lap_onto_v1.mu_ne k 0)
    rw [h0, pow_zero, one_mul, one_smul, add_comm]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : S_5_poly_lap_onto_v1.coef k (N + 1) * S_5_poly_lap_onto_v1.mu k (N + 1) =
        -S_5_poly_lap_onto_v1.coef k N := by
      show -S_5_poly_lap_onto_v1.coef k N * (S_5_poly_lap_onto_v1.mu k (N + 1))⁻¹ *
        S_5_poly_lap_onto_v1.mu k (N + 1) = _
      rw [mul_assoc, inv_mul_cancel₀ (S_5_poly_lap_onto_v1.mu_ne k (N + 1)), mul_one]
    rw [h1]
    module

theorem S_5_poly_lap_onto_v1 (hLQ : T_5_poly_lap_q) (hPD : T_5_poly_pderiv_hom) :
    T_5_poly_lap_onto := by
  intro k p hp
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → D5Poly, L = fun j => d5Lap^[j] p := ⟨_, rfl⟩
  have hLs : ∀ j, L (j + 1) = d5Lap (L j) := by
    rw [hLdef]
    exact fun j => Function.iterate_succ_apply' _ _ _
  have hL : ∀ j, L j ∈ d5Hom (k - 2 * j) := by
    intro j
    induction j with
    | zero => simpa [hLdef] using hp
    | succ j ih =>
      rw [hLs]
      have h := (S_5_poly_lap_onto_v1.lap_hom hPD ih).1
      rwa [show k - 2 * j - 2 = k - 2 * (j + 1) by omega] at h
  have hL0 : ∀ j, k < 2 * j → L j = 0 := by
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [hLs]
      exact (S_5_poly_lap_onto_v1.lap_hom hPD (hL j)).2 (by omega)
  refine ⟨∑ j ∈ Finset.range (k + 1),
    S_5_poly_lap_onto_v1.coef k j • (S_5_poly_lap_onto_v1.q ^ (j + 1) * L j), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    by_cases hj : 2 * j ≤ k
    · have h := (S_5_poly_lap_onto_v1.q_hom.pow (j + 1)).mul
        (show (L j).IsHomogeneous (k - 2 * j) from hL j)
      rwa [show 2 * (j + 1) + (k - 2 * j) = k + 2 by omega] at h
    · rw [hL0 j (by omega), mul_zero]
      exact Submodule.zero_mem _
  · rw [map_sum]
    have hterm : ∀ j, d5Lap (S_5_poly_lap_onto_v1.coef k j •
        (S_5_poly_lap_onto_v1.q ^ (j + 1) * L j)) =
        S_5_poly_lap_onto_v1.coef k j • (S_5_poly_lap_onto_v1.q ^ (j + 1) * L (j + 1)) +
          (S_5_poly_lap_onto_v1.coef k j * S_5_poly_lap_onto_v1.mu k j) •
            (S_5_poly_lap_onto_v1.q ^ j * L j) := by
      intro j
      rw [map_smul, S_5_poly_lap_onto_v1.iter hLQ _ _ (hL j) j, ← hLs, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_add, smul_smul]
      rfl
    rw [Finset.sum_congr rfl fun j _ => hterm j, S_5_poly_lap_onto_v1.tele,
      hL0 (k + 1) (by omega), mul_zero, smul_zero, add_zero]
    simp [hLdef]

end ProjectiveTwistorEinsteinGerms.Cards
