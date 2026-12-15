module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_1_preadmission_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_transition_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_projective_coordinate_law
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_section_germ
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of Lemma I.1 (`S_i_1_preadmission_reduction_v1_v1`)

Reuses `T_5_7_affine_transition_matrix`, `T_5_7_affine_transition_cocycle`,
`T_5_7_projective_coordinate_law`, and `T_5_7_calibrated_section_germ` as explicit hypotheses
to prove the pre-admission exact D.9 defect identity, calibrated affine reduction iff,
triple-overlap affine cocycle, nilpotent/germ persistence, and explicit non-selection witnesses.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

private theorem pI1_dual_ts_ne_zero : p92T * p92S ≠ 0 := by
  intro hzero
  have hmem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈ p92DualIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa only [p92T, p92S, map_mul] using hzero
  rw [p92DualIdeal, Ideal.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hm0 : m 0 = 1 := by simp [m]
  have hm1 : m 1 = 1 := by simp [m]
  have hX0sq : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hX1sq : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have ha0 : (a * (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℂ)).coeff m = 0 := by
    rw [hX0sq, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    have hv : uv.2 ≠ Finsupp.single 0 2 := by
      intro heq
      have h0 : uv.1 0 + uv.2 0 = m 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv
      rw [heq, Finsupp.single_eq_same, hm0] at h0
      omega
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hv), mul_zero]
  have hb0 : (b * (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ)).coeff m = 0 := by
    rw [hX1sq, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [Finset.mem_antidiagonal] at huv
    have hv : uv.2 ≠ Finsupp.single 1 2 := by
      intro heq
      have h1 : uv.1 1 + uv.2 1 = m 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv
      rw [heq, Finsupp.single_eq_same, hm1] at h1
      omega
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hv), mul_zero]
  have hL : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff m = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  have hR : (a * MvPolynomial.X 0 ^ 2 + b * MvPolynomial.X 1 ^ 2).coeff m = 0 := by
    change (a * MvPolynomial.X 0 ^ 2).coeff m + (b * MvPolynomial.X 1 ^ 2).coeff m = 0
    rw [ha0, hb0, add_zero]
  rw [hab, hL] at hR
  exact one_ne_zero hR

private theorem pI1_dual_ts_sq : (p92T * p92S) ^ 2 = 0 := by
  have ht2 : p92T ^ 2 = 0 := by
    rw [p92T, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  calc
    (p92T * p92S) ^ 2 = p92T ^ 2 * p92S ^ 2 := by ring
    _ = 0 := by rw [ht2, zero_mul]

private theorem pI1_adapt_id {R : Type} [CommRing R] (B : Unit → P57Matrix R) :
    p57Adapt id (fun _ : Unit => ((1 : Rˣ), (0 : R))) (fun _ : Unit => ((1 : Rˣ), (0 : R))) B () =
      B () := by
  have hF : p57Frame ((1 : Rˣ), (0 : R)) = (1 : P57Matrix R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p57Frame]
  simp [p57Adapt, hF]

theorem S_i_1_preadmission_reduction_v1_v1
    (hmat : T_5_7_affine_transition_matrix)
    (hcoc : T_5_7_affine_transition_cocycle)
    (hproj : T_5_7_projective_coordinate_law)
    (hgerm : T_5_7_calibrated_section_germ) :
    T_i_1_preadmission_reduction_v1 := by
  unfold T_i_1_preadmission_reduction_v1
  have hpart1 : ∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R)
      (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj),
      let T := p57Adapt phi si sj B z
      (p57Frame (si (phi z))).det = 1 ∧
      (p57Frame (sj z)).det = 1 ∧
      pI1AdaptedDefect phi si sj B z = ![1, 0] - T.mulVec ![1, 0] ∧
      pI1AdaptedDefect phi si sj B z = ![1 - T 0 0, -T 1 0] ∧
      (pI1TrialDefect phi si sj B z = 0 ↔ pI1AdaptedDefect phi si sj B z = 0) := by
    intro R Zi Zj _ phi si sj B z
    have hm := hmat R Zi Zj phi si sj B z
    refine ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, ?_⟩
    constructor
    · intro hr
      simp [pI1AdaptedDefect, hr]
    · intro had
      have hui : IsUnit (p57Frame (si (phi z))).det := hm.1 ▸ isUnit_one
      have hmul := congrArg (p57Frame (si (phi z))).mulVec had
      rw [pI1AdaptedDefect, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hui,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
  have hpart2 : ∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R)
      (sj : Zj → P57State R) (B : Zj → P57Matrix R) (c : Zj → Rˣ) (z : Zj),
      (B z).det = (c z : R) →
        (pI1TrialDefect phi si sj B z = 0 ↔
          IsPI1CalibratedAffineReduction phi si sj B c z) := by
    intro R Zi Zj _ phi si sj B c z hdet
    have hm := hmat R Zi Zj phi si sj B z
    constructor
    · intro hr
      have hsec : (B z).mulVec (p57Column (sj z)) = p57Column (si (phi z)) :=
        (sub_eq_zero.mp hr).symm
      have htri := hm.2.2.2.2.2 (c z) hsec hdet
      refine ⟨htri.1, htri.2.1, ?_, ?_⟩
      · intro tauI tauJ
        have hiff := htri.2.2 tauI tauJ
        constructor
        · intro heq
          have h2 : (↑(c z)⁻¹ : R) * tauJ + pI1AffineShift phi si sj B c z = tauI :=
            congrArg Prod.snd heq
          exact hiff.mpr h2.symm
        · intro heq
          have h2 := hiff.mp heq
          exact Prod.ext rfl h2.symm
      · intro t
        have hTdet : (p57Adapt phi si sj B z).det = (c z : R) := by
          rw [htri.1]
          simp [p57Triangle, Matrix.det_fin_two_of]
        have hp := hproj R (p57Adapt phi si sj B z) (c z) hTdet
        have h10 : p57Adapt phi si sj B z 1 0 = 0 := by
          rw [htri.1]
          rfl
        have h00 : p57Adapt phi si sj B z 0 0 = 1 := by
          rw [htri.1]
          rfl
        have hinf : p57PreservesInfinity (p57Adapt phi si sj B z) := hp.2.2.1.mpr h10
        rw [hp.2.2.2.1 hinf]
        simp only [h00, one_pow, one_mul, pI1AffineShift, p57Translation]
        ring
    · rintro ⟨htri, -, -, -⟩
      rw [(hpart1 R Zi Zj phi si sj B z).2.2.2.2, (hpart1 R Zi Zj phi si sj B z).2.2.2.1]
      have h00 : p57Adapt phi si sj B z 0 0 = 1 := by rw [htri]; rfl
      have h10 : p57Adapt phi si sj B z 1 0 = 0 := by rw [htri]; rfl
      funext k
      fin_cases k <;> simp [h00, h10]
  refine ⟨hpart1, hpart2, ?_, ?_, ?_⟩
  · intro R Zi Zj Zk _ phi psi si sj sk Bij Bjk Bik cij cjk z w cik hcomp hr1 hr2 hd1 hd2
    have hsec1 : (Bij w).mulVec (p57Column (sj w)) = p57Column (si (phi w)) :=
      (sub_eq_zero.mp hr1).symm
    have hsec2 : (Bjk z).mulVec (p57Column (sk z)) = p57Column (sj w) :=
      (sub_eq_zero.mp hr2).symm
    have hc := hcoc R Zi Zj Zk phi psi si sj sk Bij Bjk Bik cij cjk z hcomp hsec1 hsec2 hd1 hd2
    have hsecik : (Bik z).mulVec (p57Column (sk z)) = p57Column (si ((phi ∘ psi) z)) := by
      rw [hcomp, ← Matrix.mulVec_mulVec, hsec2, hsec1]
      rfl
    have hrik : pI1TrialDefect (phi ∘ psi) si sk Bik z = 0 := sub_eq_zero.mpr hsecik.symm
    have hdik : (Bik z).det = (cik z : R) := by
      rw [hcomp, Matrix.det_mul, hd1, hd2]
      rfl
    have hred := (hpart2 R Zi Zk (phi ∘ psi) si sk Bik cik z hdik).mp hrik
    have hshift : pI1AffineShift (phi ∘ psi) si sk Bik cik z =
        pI1AffineShift phi si sj Bij cij w +
          (↑(cij w)⁻¹ : R) * pI1AffineShift psi sj sk Bjk cjk z := hc.2.2.2
    refine ⟨hrik, hdik, hred, hshift, ?_⟩
    intro tau
    apply Prod.ext
    · rfl
    · change (↑(cij w)⁻¹ : R) * ((↑(cjk z)⁻¹ : R) * tau +
          pI1AffineShift psi sj sk Bjk cjk z) + pI1AffineShift phi si sj Bij cij w =
        (↑(cik z)⁻¹ : R) * tau + pI1AffineShift (phi ∘ psi) si sk Bik cik z
      rw [hshift]
      have hinv : (↑(cik z)⁻¹ : R) = (↑(cij w)⁻¹ : R) * (↑(cjk z)⁻¹ : R) := by
        change (↑((cij w * cjk z)⁻¹) : R) = _
        rw [mul_inv_rev, Units.val_mul, mul_comm]
      rw [hinv]
      ring
  · refine ⟨?_, ?_⟩
    · intro R _ u0 n hn
      obtain ⟨k, hk⟩ := hn
      let y : R := (↑u0⁻¹ : R) * n
      have hyk : y ^ k = 0 := by
        rw [mul_pow, hk, mul_zero]
      have hgeom : ∀ m : ℕ, (1 + y) * (∑ j ∈ Finset.range m, (-y) ^ j) = 1 - (-y) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
      have hnegk : (-y) ^ k = 0 := by
        rw [neg_eq_neg_one_mul, mul_pow, hyk, mul_zero]
      let inv1 : R := ∑ j ∈ Finset.range k, (-y) ^ j
      have hmul1 : (1 + y) * inv1 = 1 := by
        rw [hgeom k, hnegk, sub_zero]
      have h1 : IsUnit (1 + y) :=
        ⟨⟨1 + y, inv1, hmul1, by rw [mul_comm, hmul1]⟩, rfl⟩
      have hmul : (u0 : R) * (1 + y) = (u0 : R) + n := by
        dsimp only [y]
        rw [mul_add, mul_one, ← mul_assoc, u0.mul_inv, one_mul]
      rw [← hmul]
      exact u0.isUnit.mul h1
    · intro Zi Zj _ o phi si sj B c
      constructor
      · intro hev
        filter_upwards [hev] with z hz
        exact (hpart2 ℂ Zi Zj phi si sj B c z hz.1).mp hz.2
      · intro hcont h1 hev
        have hcal := hgerm Zi Zj o phi si sj B c hcont h1 hev
        filter_upwards [hev, hcal] with z hz hcz
        have hrz : pI1TrialDefect phi si sj B z = 0 := sub_eq_zero.mpr hcz.2.2.symm
        exact ⟨hrz, (hpart2 ℂ Zi Zj phi si sj B c z hz.1).mp hrz⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro R _ _ c
      let B : Unit → P57Matrix R := fun _ => !![1, 0; 1, (c : R)]
      refine ⟨B, ?_⟩
      dsimp only
      have hdet : (B ()).det = (c : R) := by
        simp [B, Matrix.det_fin_two_of]
      have hT : p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B () = B () := pI1_adapt_id B
      have had : pI1AdaptedDefect id (fun _ => (1, 0)) (fun _ => (1, 0)) B () ≠ 0 := by
        rw [(hpart1 R Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()).2.2.2.1, hT]
        intro h0
        have h1 : (-(1 : R)) = 0 := by simpa [B] using congrFun h0 1
        exact one_ne_zero (neg_eq_zero.mp h1)
      have hp := hproj R (B ()) c hdet
      have hninf : ¬ p57PreservesInfinity (p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()) := by
        rw [hT, hp.2.2.1]
        simp [B]
      have hnslope : ¬ p57HasCalibratedSlope
          (p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()) c := by
        rw [hT]
        rintro ⟨a, ha⟩
        have htc := ha (c : R)
        rcases htc with ⟨u, hu⟩
        rw [hp.1 1 (c : R)] at hu
        have h0 : (↑c⁻¹ : R) * (B () 1 1 * 1 - B () 1 0 * (c : R)) = (u : R) * 1 :=
          congrFun hu 0
        simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, one_mul, sub_self, mul_zero] at h0
        have hu0 : (u : R) = 0 := h0.symm
        exact one_ne_zero (by rw [← u.mul_inv, hu0, zero_mul])
      have hnred : ¬ IsPI1CalibratedAffineReduction id (fun _ => (1, 0)) (fun _ => (1, 0))
          B (fun _ => c) () := by
        rw [← hpart2 R Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B (fun _ => c) () hdet,
          (hpart1 R Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()).2.2.2.2]
        exact had
      exact ⟨hdet, had, hninf, hnslope, hnred⟩
    · intro c
      let B : Unit → P57Matrix ℂ := fun _ => !![2, 0; 0, (c : ℂ) / 2]
      refine ⟨B, ?_⟩
      dsimp only
      have hdet : (B ()).det = (c : ℂ) := by
        simp [B, Matrix.det_fin_two_of]
        ring
      have hT : p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B () = B () := pI1_adapt_id B
      have hp := hproj ℂ (B ()) c hdet
      have hinf : p57PreservesInfinity (p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()) := by
        rw [hT, hp.2.2.1]
        simp [B]
      have had : pI1AdaptedDefect id (fun _ => (1, 0)) (fun _ => (1, 0)) B () ≠ 0 := by
        rw [(hpart1 ℂ Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()).2.2.2.1, hT]
        intro h0
        have h1 : (1 - (2 : ℂ)) = 0 := by simpa [B] using congrFun h0 0
        norm_num at h1
      have hnslope : ¬ p57HasCalibratedSlope
          (p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()) c := by
        rw [hT]
        intro hsl
        have hsq := hp.2.2.2.2 (hT ▸ hinf) hsl
        simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at hsq
        norm_num at hsq
      have hnred : ¬ IsPI1CalibratedAffineReduction id (fun _ => (1, 0)) (fun _ => (1, 0))
          B (fun _ => c) () := by
        rw [← hpart2 ℂ Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B (fun _ => c) () hdet,
          (hpart1 ℂ Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()).2.2.2.2]
        exact had
      exact ⟨hdet, hinf, had, hnslope, hnred⟩
    · let eps : P92DualRing := p92T * p92S
      let B : Unit → P57Matrix P92DualRing := fun _ => !![1, 0; eps, 1]
      refine ⟨B, ?_⟩
      dsimp only
      have hdet : (B ()).det = (1 : P92DualRing) := by
        simp [B, Matrix.det_fin_two_of]
      have hform : B () = (1 : P57Matrix P92DualRing) + !![0, 0; p92T * p92S, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [B, eps]
      have hT : p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B () = B () := pI1_adapt_id B
      have had : pI1AdaptedDefect id (fun _ => (1, 0)) (fun _ => (1, 0)) B () ≠ 0 := by
        rw [(hpart1 P92DualRing Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()).2.2.2.1, hT]
        intro h0
        have h1 : -eps = 0 := by simpa [B] using congrFun h0 1
        exact pI1_dual_ts_ne_zero (neg_eq_zero.mp h1)
      have hp := hproj P92DualRing (B ()) 1 (by simpa using hdet)
      have hninf : ¬ p57PreservesInfinity (p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()) := by
        rw [hT, hp.2.2.1]
        simpa [B, eps] using pI1_dual_ts_ne_zero
      have hnslope : ¬ p57HasCalibratedSlope
          (p57Adapt id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()) 1 := by
        rw [hT]
        rintro ⟨a, ha⟩
        have h0 := ha 0
        have h1 := ha 1
        have h0' : a = 0 := by
          have hp0 := hp.2.1 0 (0 + a) 1 (by simp [B])
          have heq := hp0.mp (by simpa using h0)
          simpa [B] using heq
        let u1 : P92DualRingˣ := ⟨1 - eps, 1 + eps,
          by linear_combination -pI1_dual_ts_sq, by linear_combination -pI1_dual_ts_sq⟩
        have hp1 := hp.2.1 1 (1 + a) u1 (by simp [B, u1])
        have heq1 : (1 : P92DualRing) + a = (↑u1⁻¹ : P92DualRing) * (B () 0 0 * 1 - B () 0 1) :=
          hp1.mp (by simpa using h1)
        have hinv1 : (↑u1⁻¹ : P92DualRing) = 1 + eps := rfl
        rw [h0', add_zero, hinv1] at heq1
        simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, sub_zero] at heq1
        have heps0 : eps = 0 := by linear_combination -heq1
        exact pI1_dual_ts_ne_zero heps0
      have hnred : ¬ IsPI1CalibratedAffineReduction id (fun _ => (1, 0)) (fun _ => (1, 0))
          B (fun _ => 1) () := by
        rw [← hpart2 P92DualRing Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B (fun _ => 1) ()
          (by simpa using hdet),
          (hpart1 P92DualRing Unit Unit id (fun _ => (1, 0)) (fun _ => (1, 0)) B ()).2.2.2.2]
        exact had
      exact ⟨hdet, hform, had, hninf, hnslope, hnred⟩

end ProjectiveTwistorEinsteinGerms.Cards
