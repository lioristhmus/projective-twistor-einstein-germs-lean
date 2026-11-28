module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor Filter

theorem S_c_1_spatial_radial_eval_v1.appendixCSpatialHomogeneousCoeff (m : ℕ)
    (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

end

section
open FixedTangent PlaneWaves ActualSpinTaylor MvPolynomial

def S_c_1_spatial_radial_eval_v1.c1Histogram {n : ℕ} (w : Fin n → Fin 4) : Fin 4 →₀ ℕ :=
  ∑ j, Finsupp.single (w j) 1

theorem S_c_1_spatial_radial_eval_v1.c1HistogramDegree {n : ℕ} (w : Fin n → Fin 4) :
    (c1Histogram w).degree = n := by
  simp [c1Histogram, map_sum]

theorem S_c_1_spatial_radial_eval_v1.c1HistogramProduct {n : ℕ} (w : Fin n → Fin 4) (y : Fin 4 → ℂ) :
    (c1Histogram w).prod (fun i j => y i ^ j) = ∏ j : Fin n, y (w j) := by
  classical
  have h : (monomial (c1Histogram w) (1 : ℂ)) = ∏ j : Fin n, X (w j) := by
    simpa only [c1Histogram, Finset.prod_const_one, MvPolynomial.X] using
      (MvPolynomial.monomial_sum_prod (R := ℂ) Finset.univ
        (fun j : Fin n => Finsupp.single (w j) 1) (fun _ => 1))
  have e := congrArg (eval y) h
  simpa only [eval_monomial, one_mul, map_prod, eval_X] using e

theorem S_c_1_spatial_radial_eval_v1.c1DiagonalPolynomialEval
    (p : FormalMultilinearSeries ℂ (Fin 4 → ℂ) ℂ) (n : ℕ) (y : Fin 4 → ℂ) :
    eval y (∑ w : Fin n → Fin 4, monomial (c1Histogram w)
      (p n (fun j => Pi.single (w j) (1 : ℂ)))) = p n (fun _ => y) := by
  classical
  have hy : (∑ i : Fin 4, y i • Pi.single i (1 : ℂ)) = y := by
    ext i
    simp [Pi.single_apply, smul_eq_mul]
  have expand : p n (fun _ => y) =
      ∑ w : Fin n → Fin 4, p n (fun j => y (w j) • Pi.single (w j) (1 : ℂ)) := by
    calc
      _ = p n (fun _ : Fin n => ∑ i : Fin 4, y i • Pi.single i (1 : ℂ)) :=
        congrArg (fun z : Fin 4 → ℂ => p n (fun _ => z)) hy.symm
      _ = _ := (p n).toMultilinearMap.map_sum (fun (_ : Fin n) (i : Fin 4) => y i • Pi.single i 1)
  rw [expand, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [eval_monomial, c1HistogramProduct]
  let T := (p n).toMultilinearMap
  let basis : Fin n → Fin 4 → ℂ := fun j => Pi.single (w j) 1
  change T basis * (∏ j : Fin n, y (w j)) = T (fun j => y (w j) • basis j)
  have scale := T.map_smul_univ (fun j : Fin n => y (w j)) basis
  calc
    _ = (∏ j : Fin n, y (w j)) • T basis := by simpa only [smul_eq_mul] using mul_comm (T basis) _
    _ = _ := scale.symm

/-- Evaluation of the existing finite spatial Taylor polynomial is the Taylor
coefficient of the same analytic germ along the complex radial line. -/
theorem S_c_1_spatial_radial_eval_v1.appendixCSpatialRadialEval (f : Point → ℂ) (hf : AnalyticAt ℂ f 0)
    (n : ℕ) (x : Point) :
    eval x (appendixCSpatialHomogeneous n (taylor f hf)) =
      ampTaylorCoeff (fun t : ℂ => f (t • x)) n := by
  classical
  let g := flatten f
  have hg : AnalyticAt ℂ g 0 := analytic_flatten f hf
  obtain ⟨p,hp⟩ := hg
  have hg : AnalyticAt ℂ g 0 := ⟨p,hp⟩
  let Q : MvPolynomial (Fin 4) ℂ := ∑ w : Fin n → Fin 4, monomial (c1Histogram w)
    (p n (fun j => Pi.single (w j) (1 : ℂ)))
  let e : Fin 4 ≃ Index := indexEquiv.symm
  have renameQ : rename e Q = appendixCSpatialHomogeneous n (taylor f hf) := by
    apply MvPolynomial.ext
    intro a
    let b := a.mapDomain e.symm
    have back : b.mapDomain e = a := by
      change (a.mapDomain e.symm).mapDomain e = a
      rw [← Finsupp.mapDomain_comp]
      have comp : (e : Fin 4 → Index) ∘ e.symm = id := by
        funext j
        exact e.apply_symm_apply j
      rw [comp, Finsupp.mapDomain_id]
    rw [← back, MvPolynomial.coeff_rename_mapDomain _ e.injective, appendixCSpatialHomogeneousCoeff,
      Finsupp.degree_mapDomain]
    have coeffRenamed : MvPowerSeries.coeff (b.mapDomain e) (taylor f hf) =
        MvPowerSeries.coeff b (ActualFiniteTaylor.taylor g hg) := by
      change MvPowerSeries.coeff (b.mapDomain e)
        (MvPowerSeries.rename e (ActualFiniteTaylor.taylor g hg)) = _
      simpa only [Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding] using
        MvPowerSeries.coeff_embDomain_rename e.toEmbedding (ActualFiniteTaylor.taylor g hg) b
    rw [coeffRenamed]
    by_cases hb : b.degree = n
    · rw [ite_eq_left hb]
      have h := ActualFiniteTaylor.taylor_canonical g hg p hp b
      change b.sum (fun _ j => j) = n at hb
      rw [hb] at h
      simpa only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, c1Histogram] using h.symm
    · rw [ite_eq_right hb]
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      apply Finset.sum_eq_zero
      intro w _
      have unequal : c1Histogram w ≠ b := fun eq => hb (eq ▸ c1HistogramDegree w)
      simp [unequal]
  let y := coordinates x
  have xy : (x : Index → ℂ) ∘ e = y := by
    funext j
    exact (coordinates_apply x j).symm
  rw [← renameQ, eval_rename, xy]
  have diag : eval y Q = p n (fun _ => y) := c1DiagonalPolynomialEval p n y
  rw [diag]
  let u : ℂ →L[ℂ] (Fin 4 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight y
  have hp' : HasFPowerSeriesAt g p (u 0) := by simpa only [map_zero] using hp
  have along : HasFPowerSeriesAt (g ∘ u) (p.compContinuousLinearMap u) 0 :=
    hp'.compContinuousLinearMap
  have same : g ∘ u = fun t : ℂ => f (t • x) := by
    funext t
    change f (coordinates.symm (u t)) = f (t • x)
    simp [u, y, ContinuousLinearMap.smulRight_apply, map_smul]
  rw [same] at along
  have eq := congrArg (fun s => FormalMultilinearSeries.coeff s n)
    (along.eq_formalMultilinearSeries along.analyticAt.hasFPowerSeriesAt)
  change p n (fun _ => u 1) = _ at eq
  simpa only [ampTaylorCoeff, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
    div_eq_inv_mul, u, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using eq

end

/-- Proof: diagonalize the ordered monomials of the canonical finite Taylor series in the
four marked coordinates and compare with the analytic restriction to the complex line. -/
theorem S_c_1_spatial_radial_eval_v1 : T_c_1_spatial_radial_eval := by
  unfold T_c_1_spatial_radial_eval
  exact S_c_1_spatial_radial_eval_v1.appendixCSpatialRadialEval

end ProjectiveTwistorEinsteinGerms.Cards
