module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_curv_trconn
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_canonical_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_christoffel_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_raised_curvature_contract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_form_parallel
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_tractor_curvature_v1.idx (p : Index) :
    trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem S_4_tractor_curvature_v1.mu_vec (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trMu (trVec σ μ ρ) = μ := by
  funext p
  obtain ⟨h0, h5, hu⟩ := S_4_tractor_curvature_v1.idx p
  simp [trMu, trVec, h0, h5, hu]

theorem S_4_tractor_curvature_v1.vz (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 0 = σ := by
  simp [trVec]

theorem S_4_tractor_curvature_v1.v5 (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 5 = ρ := by
  simp [trVec]

theorem S_4_tractor_curvature_v1.vmid (σ : ℂ) (μ : Point) (ρ : ℂ) (l : Fin 6)
    (h0 : l ≠ 0) (h5 : l ≠ 5) : trVec σ μ ρ l = μ (trUnIdx l) := by
  simp [trVec, h0, h5]

theorem S_4_tractor_curvature_v1.single_mu (b : Index) :
    trMu (Pi.single (trIdx b) 1 : Fin 6 → ℂ) = (Pi.single b 1 : Point) := by
  funext p
  by_cases h : p = b
  · subst h
    simp [trMu]
  · have hne : trIdx p ≠ trIdx b := by
      intro he
      apply h
      have h1 := (S_4_tractor_curvature_v1.idx p).2.2
      have h2 := (S_4_tractor_curvature_v1.idx b).2.2
      rw [← h1, ← h2, he]
    simp [trMu, h, hne]

theorem S_4_tractor_curvature_v1.perm3 (f : Index → Index → Index → ℂ) :
    ∑ b, ∑ c, ∑ n, f b c n = ∑ n, ∑ b, ∑ c, f b c n := by
  calc ∑ b, ∑ c, ∑ n, f b c n = ∑ b, ∑ n, ∑ c, f b c n :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ n, ∑ b, ∑ c, f b c n := Finset.sum_comm

theorem S_4_tractor_curvature_v1 (h₁ : T_4_tractor_curv_trconn)
    (h₂ : T_4_tractor_canonical_algebra) (h₃ : T_4_christoffel_levi_civita)
    (h₄ : T_4_coord_partial_fderiv) (h₅ : T_4_raised_curvature_contract)
    (h₆ : T_4_tractor_form_parallel) : T_4_tractor_curvature := by
  intro Λ g x A hdet hsym hA hAd v w u
  have hgi : g x * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hsx : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  obtain ⟨hΓsym, -⟩ := h₃ g _ x hgi hsym
  have hF := h₁ Λ g x A hA hAd
  have hmv := S_4_tractor_curvature_v1.mu_vec
  have hvz := S_4_tractor_curvature_v1.vz
  have hv5 := S_4_tractor_curvature_v1.v5
  have hΓvw : ∀ p q : Point, christoffelAction g x p q = christoffelAction g x q p := by
    intro p q
    funext m
    simp only [christoffelAction]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
      rw [hΓsym b a m]
      ring))
  have hmpsym : ∀ p q : Point, metricPair (g x) p q = metricPair (g x) q p := by
    intro p q
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
      rw [hsx a b]
      ring))
  -- differentiability of `g` and of the Christoffel symbols, read off `A`
  have hgd : ∀ a b, DifferentiableAt ℂ (fun y => g y a b) x := by
    intro a b
    have he : (fun y => -A y 0 (trIdx b) (Pi.single a 1)) =ᶠ[𝓝 x] fun y => g y a b := by
      filter_upwards [hA] with y hy
      rw [hy]
      simp only [trConn, hvz, S_4_tractor_curvature_v1.single_mu]
      simp [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply]
    exact (((hAd 0 (trIdx b)).clm_apply (differentiableAt_const _)).fun_neg).congr_of_eventuallyEq
      he.symm
  have hΓd : ∀ a b p, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b p) x := by
    intro a b p
    obtain ⟨h0, h5, hu⟩ := S_4_tractor_curvature_v1.idx p
    obtain ⟨hb0, hb5, -⟩ := S_4_tractor_curvature_v1.idx b
    have he : (fun y => A y (trIdx p) (trIdx b) (Pi.single a 1)) =ᶠ[𝓝 x] fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b p := by
      filter_upwards [hA] with y hy
      rw [hy]
      simp [trConn, S_4_tractor_curvature_v1.vmid _ _ _ _ h0 h5, hu,
        S_4_tractor_curvature_v1.single_mu, Pi.single_apply, hb0.symm, hb5.symm,
        christoffelAction]
    exact ((hAd _ _).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq he.symm
  have hmpd : ∀ p q : Point, DifferentiableAt ℂ (fun y => metricPair (g y) p q) x := by
    intro p q
    show DifferentiableAt ℂ (fun y => ∑ a, p a * ∑ b, g y a b * q b) x
    exact DifferentiableAt.fun_sum (fun a _ =>
      (DifferentiableAt.fun_sum (fun b _ => (hgd a b).mul_const (q b))).const_mul (p a))
  -- the derivative of `g(p, q)` (metric compatibility, from `T_4_tractor_form_parallel`)
  have hdmp : ∀ P p q : Point, fderiv ℂ (fun y => metricPair (g y) p q) x P =
      metricPair (g x) (christoffelAction g x P p) q +
        metricPair (g x) p (christoffelAction g x P q) := by
    intro P p q
    have h := h₆ Λ g x hdet hsym hgd P (trVec 0 p 0) (trVec 0 q 0)
    rw [(h₂ Λ g x P p p p).2.2.1, (h₂ Λ g x P q q q).2.2.1] at h
    simp only [hvz, hv5, hmv, mul_zero, zero_mul, add_zero, zero_add] at h
    exact h
  -- the derivative of `Γ(p, q)`
  have hdΓ : ∀ (P p q : Point) (m : Index),
      fderiv ℂ (fun y => christoffelAction g y p q m) x P =
      ∑ a, P a * ∑ b, ∑ c, p b * q c * coordPartial a (fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x := by
    intro P p q m
    have hterm : ∀ b c, DifferentiableAt ℂ (fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m * p b * q c) x :=
      fun b c => ((hΓd b c m).mul_const (p b)).mul_const (q c)
    have hrow : ∀ b, DifferentiableAt ℂ (fun y => ∑ c, connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m * p b * q c) x :=
      fun b => DifferentiableAt.fun_sum (fun c _ => hterm b c)
    have hin : ∀ b, fderiv ℂ (fun y => ∑ c, connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m * p b * q c) x P =
        ∑ c, (∑ a, P a * coordPartial a (fun y => connection g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x) *
            p b * q c := by
      intro b
      rw [fderiv_fun_sum (fun c _ => hterm b c), _root_.sum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [fderiv_mul_const ((hΓd b c m).mul_const (p b)) (q c),
        _root_.smul_apply, smul_eq_mul, fderiv_mul_const (hΓd b c m) (p b),
        _root_.smul_apply, smul_eq_mul, (h₄ _ x (hΓd b c m)).2 P]
      ring
    unfold christoffelAction
    rw [fderiv_fun_sum (fun b _ => hrow b), _root_.sum_apply]
    simp only [hin, Finset.sum_mul, Finset.mul_sum]
    rw [S_4_tractor_curvature_v1.perm3]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring)))
  refine ⟨?_, ?_⟩
  · -- `F^D X = 0`
    have hc : ∀ (Q : MPt) (l : Fin 6), (fun y => trConn Λ g y Q (trVec 0 0 1) l) =
        fun _ => trVec 0 Q 0 l := fun Q l => funext fun y => by rw [(h₂ Λ g y Q Q Q Q).2.1]
    funext l
    rw [hF v w (trVec 0 0 1) l, hc w l, hc v l, fderiv_const_apply, fderiv_const_apply,
      (h₂ Λ g x w w w w).2.1, (h₂ Λ g x v v v v).2.1, (h₂ Λ g x v w w w).2.2.1,
      (h₂ Λ g x w v v v).2.2.1, hmpsym w v, hΓvw w v]
    simp
  · -- `F^D θ(u) = θ(R(v, w)u - (Λ/3)(g(w, u) v - g(v, u) w))`
    have hT : ∀ (Q R : Point) (l : Fin 6), (fun y => trConn Λ g y Q (trVec 0 R 0) l) =
        fun y => trVec (-metricPair (g y) Q R) (christoffelAction g y Q R)
          (-(Λ / 6) * metricPair (g y) Q R) l :=
      fun Q R l => funext fun y => by rw [(h₂ Λ g y Q R R R).2.2.1]
    funext l
    rw [hF v w (trVec 0 u 0) l, hT w u l, hT v u l, (h₂ Λ g x w u u u).2.2.1,
      (h₂ Λ g x v u u u).2.2.1]
    unfold trConn
    by_cases h0 : l = 0
    · subst h0
      simp only [hvz, hmv]
      rw [fderiv_fun_neg, fderiv_fun_neg, _root_.neg_apply,
        _root_.neg_apply, hdmp, hdmp, hΓvw w v,
        hmpsym v (christoffelAction g x w u), hmpsym w (christoffelAction g x v u)]
      ring
    by_cases h5 : l = 5
    · subst h5
      simp only [hv5, hmv]
      rw [fderiv_const_mul (hmpd w u), fderiv_const_mul (hmpd v u),
        _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, hdmp, hdmp, hΓvw w v, hmpsym v (christoffelAction g x w u),
        hmpsym w (christoffelAction g x v u)]
      ring
    · have hm : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trVec σ μ ρ l = μ (trUnIdx l) :=
        fun σ μ ρ => S_4_tractor_curvature_v1.vmid σ μ ρ l h0 h5
      simp only [hm, hvz, hv5, hmv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hdΓ v w u, hdΓ w v u, h₅ g x v w u (trUnIdx l)]
      ring

end ProjectiveTwistorEinsteinGerms.Cards
