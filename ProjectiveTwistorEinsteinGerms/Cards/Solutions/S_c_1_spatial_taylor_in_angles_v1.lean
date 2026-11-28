module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_taylor_in_angles
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor Filter

theorem S_c_1_spatial_taylor_in_angles_v1.appendixCSpatialHomogeneousCoeff (m : ℕ)
    (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

theorem S_c_1_spatial_taylor_in_angles_v1.appendixCSpatialHomogeneousMem (m : ℕ)
    (F : MvPowerSeries Index ℂ) :
    appendixCSpatialHomogeneous m F ∈ d5Hom m := by
  change MvPolynomial.IsHomogeneous (appendixCSpatialHomogeneous m F) m
  intro d hd
  change Finsupp.weight (fun _ : Index => (1 : ℕ)) d = m
  rw [← Finsupp.degree_eq_weight_one]
  by_contra neq
  exact hd (by rw [appendixCSpatialHomogeneousCoeff, ite_eq_right neq])

end

section
open FixedTangent PlaneWaves ActualSpinTaylor MvPolynomial Metric Set Filter
open scoped Topology

theorem S_c_1_spatial_taylor_in_angles_v1.c1AnalyticSlice (F : Point × (ℂ × ℂ) → ℂ) (q : ℂ × ℂ)
    (hF : AnalyticAt ℂ F (0,q)) : AnalyticAt ℂ (fun x : Point => F (x,q)) 0 :=
  hF.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

/-- Obtain the homogeneous spatial polynomials of the same joint graph germ
with all angular coefficients holomorphic. Evaluation functionals span the
dual of the finite-dimensional homogeneous polynomial space. -/
theorem S_c_1_spatial_taylor_in_angles_v1.appendixCSpatialTaylorInAngles
    (coeff : T_6_amp_coeff_spatial_deriv)
    (appendixCSpatialRadialEval : T_c_1_spatial_radial_eval)
    (n : ℕ) (U : Set (ℂ × ℂ)) (openU : IsOpen U) (F : Point × (ℂ × ℂ) → ℂ)
    (hF : ∀ q ∈ U, AnalyticAt ℂ F (0,q)) :
    ∃ v : ℂ × ℂ → D5Poly,
      (∀ q, v q ∈ d5Hom n) ∧
      (∀ e : Index →₀ ℕ, DifferentiableOn ℂ (fun q => (v q).coeff e) U) ∧
      ∀ q ∈ U, ∀ hf : AnalyticAt ℂ (fun x : Point => F (x,q)) 0,
        v q = appendixCSpatialHomogeneous n (taylor (fun x : Point => F (x,q)) hf) := by
  classical
  let v : (ℂ × ℂ) → d5Hom n := fun q =>
    if hq : q ∈ U then
      let hf := c1AnalyticSlice F q (hF q hq)
      ⟨appendixCSpatialHomogeneous n (taylor (fun x : Point => F (x,q)) hf),
        appendixCSpatialHomogeneousMem n _⟩
    else 0
  have same (q : ℂ × ℂ) (hq : q ∈ U) (hf : AnalyticAt ℂ (fun x : Point => F (x,q)) 0) :
      (v q).1 = appendixCSpatialHomogeneous n (taylor (fun x : Point => F (x,q)) hf) := by
    simp [v, hq]
  refine ⟨fun q => (v q).1, fun q => (v q).2, ?_, same⟩
  have evalHol (x : Point) : DifferentiableOn ℂ (fun q => eval x (v q).1) U := by
    intro q hq
    let H := fun p : ℂ × (ℂ × ℂ) => F (p.1 • x,p.2)
    have curl : AnalyticAt ℂ (fun p : ℂ × (ℂ × ℂ) => (p.1 • x, p.2)) (0,q) :=
      (analyticAt_fst.smul analyticAt_const).prod analyticAt_snd
    have hH : AnalyticAt ℂ H (0,q) := (hF q hq).comp_of_eq curl (by simp)
    obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
    let V : Set (ℂ × ℂ) := U ∩ ball q r
    have openV : IsOpen V := openU.inter isOpen_ball
    have qV : q ∈ V := ⟨hq, mem_ball_self hr⟩
    have joint : AnalyticOnNhd ℂ H (ball (0 : ℂ) r ×ˢ V) := by
      intro p hp
      apply near
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hp.1, hp.2.2⟩
    have cAt := (coeff (ℂ × ℂ) V r H openV hr joint).1 n q qV
    have eq : (fun p => ampTaylorCoeff (fun t => H (t,p)) n) =ᶠ[𝓝 q] fun p => eval x (v p).1 := by
      filter_upwards [openV.mem_nhds qV] with p hp
      let hf := c1AnalyticSlice F p (hF p hp.1)
      change ampTaylorCoeff (fun t : ℂ => F (t • x,p)) n = eval x (v p).1
      rw [same p hp.1 hf]
      exact (appendixCSpatialRadialEval (fun y : Point => F (y,p)) hf n x).symm
    exact (cAt.congr eq).differentiableAt.differentiableWithinAt
  intro e
  let _ : FiniteDimensional ℂ (d5Hom n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg Index ℂ n)
  let evalMap : Point → (d5Hom n) →ₗ[ℂ] ℂ :=
    fun x => (aeval x).toLinearMap.comp (d5Hom n).subtype
  let read : (d5Hom n) →ₗ[ℂ] ℂ :=
    (Finsupp.lapply e).comp ((AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap.comp (d5Hom n).subtype)
  have kerLe : (⨅ x, LinearMap.ker (evalMap x)) ≤ LinearMap.ker read := by
    intro p hp
    have vanish (x : Point) : eval x p.1 = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp x)
    have zero := MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero
      (show p.1.IsHomogeneous n from p.2) vanish
    rw [show p = 0 from Subtype.ext zero]
    exact (LinearMap.ker read).zero_mem
  change DifferentiableOn ℂ (fun q => read (v q)) U
  refine Submodule.span_induction (p := fun L _ => DifferentiableOn ℂ (fun q => L (v q)) U)
    ?_ ?_ ?_ ?_ (FiniteDimensional.mem_span_of_iInf_ker_le_ker kerLe)
  · rintro _ ⟨x,rfl⟩
    exact evalHol x
  · simpa only [LinearMap.zero_apply] using! (differentiableOn_const (0 : ℂ))
  · intro L M _ _ hL hM
    simpa only [LinearMap.add_apply] using! hL.fun_add hM
  · intro z L _ hL
    simpa only [LinearMap.smul_apply] using! hL.fun_const_smul z

end

/-- Proof: each evaluation of the homogeneous part is a radial Taylor coefficient, holomorphic
in the angles by `T_6_amp_coeff_spatial_deriv`; evaluation functionals span the dual of the
finite-dimensional homogeneous space, so every coefficient is holomorphic. -/
theorem S_c_1_spatial_taylor_in_angles_v1 (h₁ : T_6_amp_coeff_spatial_deriv)
    (h₂ : T_c_1_spatial_radial_eval) : T_c_1_spatial_taylor_in_angles := by
  unfold T_c_1_spatial_taylor_in_angles
  exact S_c_1_spatial_taylor_in_angles_v1.appendixCSpatialTaylorInAngles h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
