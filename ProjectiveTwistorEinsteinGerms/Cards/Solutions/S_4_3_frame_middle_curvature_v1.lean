module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_middle_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_curvature_commutator
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_raised_curvature_contract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- `Γ_y(p, q)^m = Σ_{a,b} p^a q^b Γ^m_{ab}(y)` for the recovered metric. -/
def S_4_3_frame_middle_curvature_v1.Gam (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (y p q : MPt) : MPt :=
  fun m => ∑ a, ∑ b, p a * q b * connection (rayMetric A ξ Hm)
    (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) y a b m

/-- `g_y(p, q)` for the recovered metric. -/
def S_4_3_frame_middle_curvature_v1.Gm (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (y p q : MPt) : ℂ :=
  metricPair (rayMetric A ξ Hm y) p q

theorem S_4_3_frame_middle_curvature_v1.bf_add (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v w : Fin 6 → ℂ) : bundleForm H u (v + w) = bundleForm H u v + bundleForm H u w := by
  simp [bundleForm, Matrix.mulVec_add, dotProduct_add]

theorem S_4_3_frame_middle_curvature_v1.bf_smul (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) (c : ℂ) : bundleForm H u (c • v) = c * bundleForm H u v := by
  simp [bundleForm, Matrix.mulVec_smul, dotProduct_smul]

/-- `rayProj` as a linear map. -/
def S_4_3_frame_middle_curvature_v1.prL (Λ : ℂ) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (I X : Fin 6 → ℂ) : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := rayProj Λ H I X
  map_add' u u' := by
    unfold rayProj
    rw [S_4_3_frame_middle_curvature_v1.bf_add, S_4_3_frame_middle_curvature_v1.bf_add]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c u := by
    unfold rayProj
    rw [S_4_3_frame_middle_curvature_v1.bf_smul, S_4_3_frame_middle_curvature_v1.bf_smul]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `rayTheta A ξ x` as a linear map. -/
def S_4_3_frame_middle_curvature_v1.thL (h : T_4_3_ray_theta_linear)
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x : MPt) :
    MPt →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := rayTheta A ξ x
  map_add' v w := (h A ξ x v w 1).1
  map_smul' c v := (h A ξ x v v c).2.1

theorem S_4_3_frame_middle_curvature_v1.perm3 (f : Index → Index → Index → ℂ) :
    ∑ b, ∑ c, ∑ n, f b c n = ∑ n, ∑ b, ∑ c, f b c n := by
  calc ∑ b, ∑ c, ∑ n, f b c n = ∑ b, ∑ n, ∑ c, f b c n :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ n, ∑ b, ∑ c, f b c n := Finset.sum_comm

theorem S_4_3_frame_middle_curvature_v1.gam_lin (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (y p γ : MPt) :
    S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y p γ =
      ∑ m, γ m • S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y p (Pi.single m 1) := by
  funext n
  simp only [S_4_3_frame_middle_curvature_v1.Gam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem S_4_3_frame_middle_curvature_v1 (h₁ : T_4_3_frame_curvature_commutator)
    (h₂ : T_4_3_ray_theta_linear) (h₃ : T_4_raised_curvature_contract)
    (h₄ : T_4_coord_partial_fderiv) : T_4_3_frame_middle_curvature := by
  intro Λ A ιI ξ Hm x hθ2 hAd hΓd hgd hId hξd hDI hconn hII hXX hIX hXI horth v w u
  have hθd : ∀ z : MPt, DifferentiableAt ℂ (fun y => rayTheta A ξ y z) x :=
    fun z => (hθ2 z).differentiableAt (by norm_num)
  have hγd : ∀ p q m, DifferentiableAt ℂ
      (fun y => S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y p q m) x := by
    intro p q m
    show DifferentiableAt ℂ (fun y => ∑ a, ∑ b, p a * q b * connection (rayMetric A ξ Hm)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) y a b m) x
    exact DifferentiableAt.fun_sum (fun a _ => DifferentiableAt.fun_sum (fun b _ =>
      (hΓd a b m).const_mul (p a * q b)))
  have hgmd : ∀ p q, DifferentiableAt ℂ
      (fun y => S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y p q) x := by
    intro p q
    show DifferentiableAt ℂ (fun y => ∑ a, p a * ∑ b, rayMetric A ξ Hm y a b * q b) x
    exact DifferentiableAt.fun_sum (fun a _ =>
      (DifferentiableAt.fun_sum (fun b _ => (hgd a b).mul_const (q b))).const_mul (p a))
  have hconn' : ∀ᶠ y in 𝓝 x, ∀ W U : MPt,
      (fderiv ℂ (fun y' => rayTheta A ξ y' U) y W +
          fun l => ∑ k, A y l k W * rayTheta A ξ y U k) =
        rayTheta A ξ y (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W U) -
          S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y W U • ιI y -
          ((Λ / 3) * S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y W U) • ξ y := hconn
  have hcx := hconn'.self_of_nhds
  have hθsum : ∀ y z : MPt, rayTheta A ξ y z = ∑ m, z m • rayTheta A ξ y (Pi.single m 1) :=
    fun y z => (h₂ A ξ y z z 1).2.2
  set P := S_4_3_frame_middle_curvature_v1.prL Λ (Hm x) (ιI x) (ξ x)
  set T := S_4_3_frame_middle_curvature_v1.thL h₂ A ξ x
  have hTapp : ∀ z, T z = rayTheta A ξ x z := fun z => rfl
  have hPI : P (ιI x) = 0 := by
    show rayProj Λ (Hm x) (ιI x) (ξ x) (ιI x) = 0
    unfold rayProj
    rw [hXI, hII]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hPX : P (ξ x) = 0 := by
    show rayProj Λ (Hm x) (ιI x) (ξ x) (ξ x) = 0
    unfold rayProj
    rw [hXX, hIX]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hPθ : ∀ z, P (rayTheta A ξ x z) = rayTheta A ξ x z := by
    intro z
    show rayProj Λ (Hm x) (ιI x) (ξ x) (rayTheta A ξ x z) = rayTheta A ξ x z
    unfold rayProj
    rw [(horth z).1, (horth z).2]
    simp
  have hM : ∀ (V : MPt) (z : Fin 6 → ℂ),
      (fun l => ∑ k, A x l k V * z k) = (Matrix.of fun l k => A x l k V).mulVec z := by
    intro V z
    funext l
    simp [Matrix.mulVec, dotProduct]
  -- the projected second covariant derivative
  have key : ∀ V W : MPt,
      P (fderiv ℂ (fun y => fderiv ℂ (fun y' => rayTheta A ξ y' u) y W +
          fun l => ∑ k, A y l k W * rayTheta A ξ y u k) x V +
        fun l => ∑ k, A x l k V * (fderiv ℂ (fun y' => rayTheta A ξ y' u) x W k +
          ∑ m, A x k m W * rayTheta A ξ x u m)) =
      T ((fun m => fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u m) x V)
        + S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x V
            (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x W u) -
        ((Λ / 3) * S_4_3_frame_middle_curvature_v1.Gm A ξ Hm x W u) • V) := by
    intro V W
    obtain ⟨R, hR⟩ : ∃ R : MPt → (Fin 6 → ℂ), R = fun y =>
        (∑ m, S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u m •
          rayTheta A ξ y (Pi.single m 1)) -
        S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y W u • ιI y -
        ((Λ / 3) * S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y W u) • ξ y := ⟨_, rfl⟩
    have hEq : (fun y => fderiv ℂ (fun y' => rayTheta A ξ y' u) y W +
        fun l => ∑ k, A y l k W * rayTheta A ξ y u k) =ᶠ[𝓝 x] R := by
      filter_upwards [hconn'] with y hy
      rw [hy W u, hθsum y (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u), hR]
    have hRd : HasFDerivAt R
        ((∑ m, (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x W u m •
            fderiv ℂ (fun y => rayTheta A ξ y (Pi.single m 1)) x +
          (fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u m) x).smulRight
            (rayTheta A ξ x (Pi.single m 1)))) -
        (S_4_3_frame_middle_curvature_v1.Gm A ξ Hm x W u • fderiv ℂ ιI x +
          (fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y W u) x).smulRight
            (ιI x)) -
        (((Λ / 3) * S_4_3_frame_middle_curvature_v1.Gm A ξ Hm x W u) • fderiv ℂ ξ x +
          ((Λ / 3) • fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gm A ξ Hm y W u)
            x).smulRight (ξ x))) x := by
      rw [hR]
      exact ((HasFDerivAt.fun_sum (fun m _ =>
          (hγd W u m).hasFDerivAt.smul (hθd (Pi.single m 1)).hasFDerivAt)).fun_sub
        ((hgmd W u).hasFDerivAt.smul hId.hasFDerivAt)).fun_sub
        (((hgmd W u).hasFDerivAt.const_mul (Λ / 3)).smul hξd.hasFDerivAt)
    have h0 := hEq.self_of_nhds
    have hk : ∀ k, (fderiv ℂ (fun y' => rayTheta A ξ y' u) x W k +
        ∑ m, A x k m W * rayTheta A ξ x u m) = R x k := fun k => congrFun h0 k
    simp only [hk]
    rw [hEq.fderiv_eq, hRd.fderiv, hM V (R x), hR]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, Matrix.mulVec_sub, Matrix.mulVec_sum,
      Matrix.mulVec_smul]
    -- the three covariant derivatives at `x`
    have e1 : ∀ m, fderiv ℂ (fun y => rayTheta A ξ y (Pi.single m 1)) x V =
        (rayTheta A ξ x (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x V (Pi.single m 1)) -
          S_4_3_frame_middle_curvature_v1.Gm A ξ Hm x V (Pi.single m 1) • ιI x -
          ((Λ / 3) * S_4_3_frame_middle_curvature_v1.Gm A ξ Hm x V (Pi.single m 1)) • ξ x) -
        (Matrix.of fun l k => A x l k V).mulVec (rayTheta A ξ x (Pi.single m 1)) := by
      intro m
      rw [← hcx V (Pi.single m 1), hM]
      abel
    have e2 : fderiv ℂ ιI x V = -(Matrix.of fun l k => A x l k V).mulVec (ιI x) := by
      rw [← hM]
      funext l
      have h := hDI V l
      simp only [Pi.neg_apply]
      linear_combination h
    have e3 : fderiv ℂ ξ x V =
        rayTheta A ξ x V - (Matrix.of fun l k => A x l k V).mulVec (ξ x) := by
      rw [← hM]
      funext l
      simp only [rayTheta, Pi.sub_apply]
      ring
    simp only [e1, e2, e3]
    have hT1 : T (fun m => fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u m)
        x V) = ∑ m, fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u m) x V •
          rayTheta A ξ x (Pi.single m 1) := by
      rw [hTapp, hθsum]
    have hT2 : T (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x V
        (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x W u)) =
        ∑ m, S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x W u m •
          rayTheta A ξ x (S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x V (Pi.single m 1)) := by
      rw [S_4_3_frame_middle_curvature_v1.gam_lin A ξ Hm x V, map_sum]
      exact Finset.sum_congr rfl (fun m _ => by rw [map_smul, hTapp])
    rw [map_sub T, map_add T, hT1, hT2, map_smul T, hTapp]
    simp only [map_add, map_sub, map_sum, map_smul, map_neg, hPI, hPX, hPθ, smul_zero,
      smul_sub, smul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_const_zero]
    abel
  -- the commutator and the antisymmetrization
  have hcom := h₁ A (fun y => rayTheta A ξ y u) x (hθ2 u) hAd v w
  have hdγ : ∀ (V W : MPt) (m : Index),
      fderiv ℂ (fun y => S_4_3_frame_middle_curvature_v1.Gam A ξ Hm y W u m) x V =
      ∑ a, V a * ∑ b, ∑ c, W b * u c * coordPartial a (fun y => connection (rayMetric A ξ Hm)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
          y b c m) x := by
    intro V W m
    have hterm : ∀ b c, DifferentiableAt ℂ (fun y => W b * u c * connection (rayMetric A ξ Hm)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
          y b c m) x := fun b c => (hΓd b c m).const_mul (W b * u c)
    have hrow : ∀ b, DifferentiableAt ℂ (fun y => ∑ c, W b * u c * connection
        (rayMetric A ξ Hm)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
          y b c m) x := fun b => DifferentiableAt.fun_sum (fun c _ => hterm b c)
    have hin : ∀ b, fderiv ℂ (fun y => ∑ c, W b * u c * connection (rayMetric A ξ Hm)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
          y b c m) x V = ∑ c, W b * u c * ∑ a, V a * coordPartial a (fun y =>
            connection (rayMetric A ξ Hm)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
              y b c m) x := by
      intro b
      rw [fderiv_fun_sum (fun c _ => hterm b c), _root_.sum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [fderiv_const_mul (hΓd b c m) (W b * u c), _root_.smul_apply, smul_eq_mul,
        (h₄ _ x (hΓd b c m)).2 V]
    show fderiv ℂ (fun y => ∑ b, ∑ c, W b * u c * connection (rayMetric A ξ Hm)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
          y b c m) x V = _
    rw [fderiv_fun_sum (fun b _ => hrow b), _root_.sum_apply]
    simp only [hin, Finset.mul_sum]
    rw [S_4_3_frame_middle_curvature_v1.perm3]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by ring)))
  have hGCA : ∀ p q : MPt, S_4_3_frame_middle_curvature_v1.Gam A ξ Hm x p q =
      christoffelAction (rayMetric A ξ Hm) x p q := by
    intro p q
    funext m
    simp only [S_4_3_frame_middle_curvature_v1.Gam, christoffelAction]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  change P ((rayCurv A x v w).mulVec (rayTheta A ξ x u)) = T _
  rw [← hcom, map_sub, key v w, key w v, ← map_sub]
  congr 1
  funext m
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdγ, hGCA,
    S_4_3_frame_middle_curvature_v1.Gm]
  rw [h₃ (rayMetric A ξ Hm) x v w u m]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
