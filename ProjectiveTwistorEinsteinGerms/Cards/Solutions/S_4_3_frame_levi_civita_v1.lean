module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_connection_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_torsion_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_screen_decomposition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_levi_civita_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_metric_nondegenerate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_dtheta_bilinear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_bundle_form_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_3_frame_levi_civita_v1.bf_add (H : Matrix (Fin 6) (Fin 6) ℂ) (u v w : Fin 6 → ℂ) :
    bundleForm H u (v + w) = bundleForm H u v + bundleForm H u w := by
  simp [bundleForm, Matrix.mulVec_add, dotProduct_add]

theorem S_4_3_frame_levi_civita_v1.bf_smul (H : Matrix (Fin 6) (Fin 6) ℂ) (u v : Fin 6 → ℂ)
    (c : ℂ) : bundleForm H u (c • v) = c * bundleForm H u v := by
  simp [bundleForm, Matrix.mulVec_smul, dotProduct_smul]

theorem S_4_3_frame_levi_civita_v1.bf_sub_left (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v w : Fin 6 → ℂ) : bundleForm H (v - w) u = bundleForm H v u - bundleForm H w u := by
  simp [bundleForm, sub_dotProduct]

theorem S_4_3_frame_levi_civita_v1.bf_smul_left (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) (c : ℂ) : bundleForm H (c • v) u = c * bundleForm H v u := by
  simp [bundleForm, smul_dotProduct]

theorem S_4_3_frame_levi_civita_v1.bf_sum_left (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : Index → ℂ) (z : Index → (Fin 6 → ℂ)) (y : Fin 6 → ℂ) :
    bundleForm H (∑ m, a m • z m) y = ∑ m, a m * bundleForm H (z m) y := by
  simp only [bundleForm, sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem S_4_3_frame_levi_civita_v1.bf_sum_right (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : Index → ℂ) (z : Index → (Fin 6 → ℂ)) (y : Fin 6 → ℂ) :
    bundleForm H y (∑ m, a m • z m) = ∑ m, a m * bundleForm H y (z m) := by
  simp only [bundleForm, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

theorem S_4_3_frame_levi_civita_v1.bf_symm (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hH : H.transpose = H) (u v : Fin 6 → ℂ) : bundleForm H u v = bundleForm H v u := by
  unfold bundleForm
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]

theorem S_4_3_frame_levi_civita_v1.bf_split (H B : Matrix (Fin 6) (Fin 6) ℂ)
    (u z du dz : Fin 6 → ℂ) :
    bundleForm (B.transpose * H + H * B) u z + bundleForm H du z + bundleForm H u dz =
      bundleForm H (du + B.mulVec u) z + bundleForm H u (dz + B.mulVec z) := by
  simp only [bundleForm, Matrix.add_mulVec, dotProduct_add, add_dotProduct, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec u B.transpose, Matrix.vecMul_transpose]
  ring

/-- `rayProj` as a linear map. -/
def S_4_3_frame_levi_civita_v1.prL (Λ : ℂ) (H : Matrix (Fin 6) (Fin 6) ℂ) (I X : Fin 6 → ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := rayProj Λ H I X
  map_add' u u' := by
    unfold rayProj
    rw [S_4_3_frame_levi_civita_v1.bf_add, S_4_3_frame_levi_civita_v1.bf_add]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c u := by
    unfold rayProj
    rw [S_4_3_frame_levi_civita_v1.bf_smul, S_4_3_frame_levi_civita_v1.bf_smul]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `rayTheta A ξ x` as a linear map. -/
def S_4_3_frame_levi_civita_v1.thL (h₆ : T_4_3_ray_theta_linear)
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x : MPt) :
    MPt →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := rayTheta A ξ x
  map_add' v w := (h₆ A ξ x v w 1).1
  map_smul' c v := (h₆ A ξ x v v c).2.1

theorem S_4_3_frame_levi_civita_v1 (h₁ : T_4_3_frame_connection_formula)
    (h₂ : T_4_3_frame_torsion_identity) (h₃ : T_4_3_screen_decomposition)
    (h₄ : T_4_3_levi_civita_unique) (h₅ : T_4_3_ray_metric_nondegenerate)
    (h₆ : T_4_3_ray_theta_linear) (h₇ : T_4_3_frame_dtheta_bilinear)
    (h₈ : T_4_bundle_form_fderiv) (h₉ : T_4_coord_partial_fderiv) :
    T_4_3_frame_levi_civita := by
  intro Λ A ιI ξ Hm x hξ hA hHd hId hDH hDI horth hT hdet hII hXX hIX hXI hN
  have hξ1 : DifferentiableAt ℂ ξ x := hξ.differentiableAt (by norm_num)
  have hξ2 : DifferentiableAt ℂ (fderiv ℂ ξ) x :=
    (hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hθd : ∀ u : MPt, DifferentiableAt ℂ (fun y => rayTheta A ξ y u) x := by
    intro u
    have h : DifferentiableAt ℂ (fun y => fderiv ℂ ξ y u + fun l => ∑ k, A y l k u * ξ y k) x :=
      (hξ2.clm_apply (differentiableAt_const u)).fun_add (differentiableAt_pi.2 fun l =>
        DifferentiableAt.fun_sum fun k _ =>
          ((hA l k).clm_apply (differentiableAt_const u)).fun_mul (differentiableAt_pi.1 hξ1 k))
    exact h
  obtain ⟨hinj, horthx, hN2, -⟩ := hN
  -- the connection formula at `x`
  have hconn := h₁ Λ A ιI ξ Hm x hHd hId hξ1 hθd hDH hDI horth
  -- the screen components `Γt a b` of `D_{e_a} θ(e_b)`
  choose Γt hΓt using fun a b : Index =>
    (h₃ Λ A ιI ξ Hm x hII hXX hIX hXI hinj horthx
      (fderiv ℂ (fun y => rayTheta A ξ y (Pi.single b 1)) x (Pi.single a 1) +
        fun l => ∑ k, A x l k (Pi.single a 1) * rayTheta A ξ x (Pi.single b 1) k)).2.2
  -- torsion-free
  have htor : ∀ a b m, Γt a b m = Γt b a m := by
    intro a b m
    have hD := h₂ A ξ x hξ hA (Pi.single a 1) (Pi.single b 1)
    rw [hN2] at hD
    have hDeq := sub_eq_zero.mp hD
    have hθeq : rayTheta A ξ x (Γt a b) = rayTheta A ξ x (Γt b a) := by
      rw [← hΓt a b, ← hΓt b a, hDeq]
    exact congrFun (hinj hθeq) m
  -- the recovered metric
  obtain ⟨hgsym, hgdet⟩ := h₅ Λ A ιI ξ Hm x hT hdet hII hXX hIX hXI hinj horthx
  have hgi : rayMetric A ξ Hm x *
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm) x = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hgdet)
  have hsymm := S_4_3_frame_levi_civita_v1.bf_symm (Hm x) hT
  -- `H(D_{e_a} θ(e_b), θ u) = H(θ(Γt a b), θ u)` and the same on the right
  have hDdec : ∀ a b, (fderiv ℂ (fun y => rayTheta A ξ y (Pi.single b 1)) x (Pi.single a 1) +
      fun l => ∑ k, A x l k (Pi.single a 1) * rayTheta A ξ x (Pi.single b 1) k) =
      rayTheta A ξ x (Γt a b) -
        bundleForm (Hm x) (rayTheta A ξ x (Pi.single a 1)) (rayTheta A ξ x (Pi.single b 1)) •
          ιI x -
        ((Λ / 3) * bundleForm (Hm x) (rayTheta A ξ x (Pi.single a 1))
          (rayTheta A ξ x (Pi.single b 1))) • ξ x := by
    intro a b
    rw [← hΓt a b]
    exact hconn (Pi.single a 1) (Pi.single b 1)
  have hθsum : ∀ z : MPt, rayTheta A ξ x z = ∑ m, z m • rayTheta A ξ x (Pi.single m 1) :=
    fun z => (h₆ A ξ x z z 1).2.2
  have hleft : ∀ a b c, bundleForm (Hm x)
      (fderiv ℂ (fun y => rayTheta A ξ y (Pi.single b 1)) x (Pi.single a 1) +
        fun l => ∑ k, A x l k (Pi.single a 1) * rayTheta A ξ x (Pi.single b 1) k)
      (rayTheta A ξ x (Pi.single c 1)) = ∑ m, Γt a b m * rayMetric A ξ Hm x m c := by
    intro a b c
    rw [hDdec, S_4_3_frame_levi_civita_v1.bf_sub_left, S_4_3_frame_levi_civita_v1.bf_sub_left,
      S_4_3_frame_levi_civita_v1.bf_smul_left, S_4_3_frame_levi_civita_v1.bf_smul_left,
      (horthx _).1, (horthx _).2, hθsum (Γt a b), S_4_3_frame_levi_civita_v1.bf_sum_left]
    simp only [mul_zero, sub_zero, rayMetric, Matrix.of_apply]
  have hright : ∀ a b c, bundleForm (Hm x) (rayTheta A ξ x (Pi.single b 1))
      (fderiv ℂ (fun y => rayTheta A ξ y (Pi.single c 1)) x (Pi.single a 1) +
        fun l => ∑ k, A x l k (Pi.single a 1) * rayTheta A ξ x (Pi.single c 1) k) =
      ∑ m, Γt a c m * rayMetric A ξ Hm x b m := by
    intro a b c
    rw [hsymm, hleft a c b]
    exact Finset.sum_congr rfl (fun m _ => by rw [hgsym m b])
  -- metric compatibility
  have hmet : ∀ a b c, metricFirst (rayMetric A ξ Hm) x a b c =
      ∑ m, (Γt a b m * rayMetric A ξ Hm x m c + Γt a c m * rayMetric A ξ Hm x b m) := by
    intro a b c
    obtain ⟨hdf, hd⟩ := h₈ MPt Hm (fun y => rayTheta A ξ y (Pi.single b 1))
      (fun y => rayTheta A ξ y (Pi.single c 1)) x hHd (hθd _) (hθd _)
    have hfun : (fun y => rayMetric A ξ Hm y b c) =
        fun y => bundleForm (Hm y) (rayTheta A ξ y (Pi.single b 1))
          (rayTheta A ξ y (Pi.single c 1)) := rfl
    have hmf : metricFirst (rayMetric A ξ Hm) x a b c =
        fderiv ℂ (fun y => rayMetric A ξ Hm y b c) x (Pi.single a 1) := by
      rw [hfun]
      exact (h₉ _ x hdf).1 a
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 6) (Fin 6) ℂ,
        B = Matrix.of fun l k => A x l k (Pi.single a 1) := ⟨_, rfl⟩
    have hBv : ∀ z : Fin 6 → ℂ, B.mulVec z = fun l => ∑ k, A x l k (Pi.single a 1) * z k := by
      intro z
      funext l
      simp [hB, Matrix.mulVec, dotProduct]
    have hN' : (Matrix.of fun i j => fderiv ℂ (fun q => Hm q i j) x (Pi.single a 1)) =
        B.transpose * Hm x + Hm x * B := by
      ext i j
      simp only [hB, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, hDH, Finset.sum_add_distrib]
    rw [hmf, hfun, hd, hN', S_4_3_frame_levi_civita_v1.bf_split, hBv, hBv, hleft, hright,
      ← Finset.sum_add_distrib]
  have hLC : ∀ a b m, Γt a b m = connection (rayMetric A ξ Hm)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) x a b m :=
    h₄ _ _ x Γt hgi hgsym htor hmet
  -- general directions by bilinearity
  intro v w
  rw [h₇ A ξ x hξ hA v w]
  change S_4_3_frame_levi_civita_v1.prL Λ (Hm x) (ιI x) (ξ x) _ = _
  rw [map_sum]
  have htarget : (fun m => ∑ a, ∑ b, v a * w b * connection (rayMetric A ξ Hm)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) x a b m) =
      ∑ a, ∑ b, (v a * w b) • Γt a b := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hLC]
  rw [htarget]
  change _ = S_4_3_frame_levi_civita_v1.thL h₆ A ξ x _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_smul, map_smul]
  congr 1
  exact hΓt a b

end ProjectiveTwistorEinsteinGerms.Cards
