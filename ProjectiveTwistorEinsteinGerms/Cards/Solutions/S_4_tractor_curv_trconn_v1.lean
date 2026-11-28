module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_curv_trconn
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_tractor_curv_trconn_v1.chr_add (g : MetricField) (y v μ μ' : Point) :
    christoffelAction g y v (μ + μ') = christoffelAction g y v μ + christoffelAction g y v μ' := by
  funext m
  simp only [christoffelAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem S_4_tractor_curv_trconn_v1.chr_smul (g : MetricField) (y v μ : Point) (c : ℂ) :
    christoffelAction g y v (c • μ) = c • christoffelAction g y v μ := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem S_4_tractor_curv_trconn_v1.mp_add (m : Matrix Index Index ℂ) (v μ μ' : Point) :
    metricPair m v (μ + μ') = metricPair m v μ + metricPair m v μ' := by
  simp [metricPair, Matrix.mulVec_add, dotProduct_add]

theorem S_4_tractor_curv_trconn_v1.mp_smul (m : Matrix Index Index ℂ) (v μ : Point) (c : ℂ) :
    metricPair m v (c • μ) = c * metricPair m v μ := by
  simp [metricPair, Matrix.mulVec_smul, dotProduct_smul]

/-- The zeroth-order part of the tractor connection is linear in the tractor. -/
def S_4_tractor_curv_trconn_v1.trL (Λ : ℂ) (g : MetricField) (y v : Point) :
    (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := trConn Λ g y v
  map_add' z z' := by
    have hmu : trMu (z + z') = trMu z + trMu z' := rfl
    unfold trConn
    rw [hmu, S_4_tractor_curv_trconn_v1.chr_add, S_4_tractor_curv_trconn_v1.mp_add]
    funext l
    simp only [trVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  map_smul' c z := by
    have hmu : trMu (c • z) = c • trMu z := rfl
    unfold trConn
    rw [hmu, S_4_tractor_curv_trconn_v1.chr_smul, S_4_tractor_curv_trconn_v1.mp_smul]
    funext l
    simp only [trVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem S_4_tractor_curv_trconn_v1.conn_sum (Λ : ℂ) (g : MetricField) (y v : Point)
    (z : Fin 6 → ℂ) (l : Fin 6) :
    ∑ k, trConn Λ g y v (Pi.single k 1) l * z k = trConn Λ g y v z l := by
  have hz : z = ∑ k, z k • (Pi.single k 1 : Fin 6 → ℂ) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz]
  change _ = (S_4_tractor_curv_trconn_v1.trL Λ g y v) (∑ k, z k • Pi.single k 1) l
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem S_4_tractor_curv_trconn_v1.clm_const (c : MPt → (MPt →L[ℂ] ℂ)) (x v w : MPt)
    (hc : DifferentiableAt ℂ c x) : fderiv ℂ (fun y => c y w) x v = fderiv ℂ c x v w := by
  rw [fderiv_clm_apply hc (differentiableAt_const w)]
  simp [fderiv_const_apply]

theorem S_4_tractor_curv_trconn_v1.swap (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (z : Fin 6 → ℂ) (x P Q : MPt) (l : Fin 6) :
    ∑ k, (∑ m, A x l m P * A x m k Q) * z k = ∑ m, A x l m P * ∑ k, A x m k Q * z k := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- The curvature of `d + A` on a constant vector. -/
theorem S_4_tractor_curv_trconn_v1.curv_const (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (x : MPt) (hAd : ∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) (v w : MPt)
    (z : Fin 6 → ℂ) (l : Fin 6) :
    (rayCurv A x v w).mulVec z l =
      fderiv ℂ (fun y => ∑ k, A y l k w * z k) x v - fderiv ℂ (fun y => ∑ k, A y l k v * z k) x w
        + (∑ m, A x l m v * ∑ k, A x m k w * z k) - ∑ m, A x l m w * ∑ k, A x m k v * z k := by
  have hd : ∀ (P Q : MPt), fderiv ℂ (fun y => ∑ k, A y l k Q * z k) x P =
      ∑ k, fderiv ℂ (fun y => A y l k) x P Q * z k := by
    intro P Q
    have hk : ∀ k, DifferentiableAt ℂ (fun y => A y l k Q * z k) x :=
      fun k => ((hAd l k).clm_apply (differentiableAt_const Q)).mul_const (z k)
    rw [fderiv_fun_sum (fun k _ => hk k), _root_.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [fderiv_mul_const ((hAd l k).clm_apply (differentiableAt_const Q)) (z k),
      _root_.smul_apply, smul_eq_mul,
      S_4_tractor_curv_trconn_v1.clm_const (fun y => A y l k) x P Q (hAd l k), mul_comm]
  rw [hd v w, hd w v]
  simp only [rayCurv, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [S_4_tractor_curv_trconn_v1.swap A z x v w l, S_4_tractor_curv_trconn_v1.swap A z x w v l]
  ring

theorem S_4_tractor_curv_trconn_v1 : T_4_tractor_curv_trconn := by
  intro Λ g x A hA hAd v w z l
  have hAct : ∀ᶠ y in 𝓝 x, ∀ (v : MPt) (z : Fin 6 → ℂ) (l : Fin 6),
      ∑ k, A y l k v * z k = trConn Λ g y v z l := by
    filter_upwards [hA] with y hy
    intro v z l
    rw [← S_4_tractor_curv_trconn_v1.conn_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [hy])
  have hActx := hAct.self_of_nhds
  rw [S_4_tractor_curv_trconn_v1.curv_const A x hAd v w z l]
  have he : ∀ Q : MPt, (fun y => ∑ k, A y l k Q * z k) =ᶠ[𝓝 x]
      fun y => trConn Λ g y Q z l := fun Q => hAct.mono (fun y hy => hy Q z l)
  rw [(he w).fderiv_eq, (he v).fderiv_eq]
  simp only [hActx]

end ProjectiveTwistorEinsteinGerms.Cards
