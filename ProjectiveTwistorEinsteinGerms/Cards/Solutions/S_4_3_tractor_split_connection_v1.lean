module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_split_connection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_scale_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_parallel_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_regularity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_levi_civita
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_connection_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_3_tractor_split_connection_v1
    (hSplit : T_4_3_tractor_scale_split) (hData : T_4_3_frame_pointwise_data)
    (hPar : T_4_3_frame_parallel_all) (hReg : T_4_3_frame_regularity)
    (hLC : T_4_3_frame_levi_civita) (hConn : T_4_3_frame_connection_formula)
    (hMetric : T_4_3_metric_pair_theta) (hLin : T_4_3_ray_theta_linear) :
    T_4_3_tractor_split_connection := by
  intro Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame hNormal
  dsimp only
  let J := rayTractorSplit Λ A ιI ξ
  let g := rayMetric A ξ Hm
  let a := Λ / 6
  have hdata := hData Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame
  have hpar := hPar Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame
  have hreg := (hReg A ξ Hm (by
    filter_upwards [hFrame, hdata] with x hx hd
    exact ⟨hx.2.1, hx.2.2.1, hd.2.2.2.2.2.2.1⟩)).1
  have horth : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ y in 𝓝 x,
      ∀ w, bundleForm (Hm y) (ιI y) (rayTheta A ξ y w) = 0 ∧
        bundleForm (Hm y) (ξ y) (rayTheta A ξ y w) = 0 :=
    (hNormal.mono fun _ hf => hf.2.1).eventually_nhds
  filter_upwards [hFrame, hNormal, hdata, hpar, hreg, horth] with x hx hn hd hp hr ho
  obtain ⟨hsym, hdet, hii, hxx, hix, hxi, hHd, hId⟩ := hd
  intro u
  let μ := trMu u
  have hu : (fun y => (J y).mulVec u) =
      fun y => u 0 • (ιI y + a • ξ y) + rayTheta A ξ y μ + u 5 • ξ y :=
    funext fun y => (hSplit Λ A ιI ξ Hm y).1 u
  have hξ := hx.2.1
  have hθ := hr.2.2.2 μ
  have hdf := (((hId.hasFDerivAt.add (hξ.hasFDerivAt.const_smul a)).const_smul
    (u 0)).add hθ.hasFDerivAt).add (hξ.hasFDerivAt.const_smul (u 5))
  change DifferentiableAt ℂ (fun y => (J y).mulVec u) x ∧ ∀ v : MPt,
    fderiv ℂ (fun y => (J y).mulVec u) x v +
      (Matrix.of fun l k => A x l k v).mulVec ((J x).mulVec u) =
    (J x).mulVec (trConn Λ g x v u)
  refine ⟨by rw [hu]; exact hdf.differentiableAt, ?_⟩
  intro v
  let B : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun l k => A x l k v
  let m := metricPair (g x) v μ
  let w := christoffelAction g x v μ
  have hB (q : Fin 6 → ℂ) : B.mulVec q = (fun l => ∑ k, A x l k v * q k) := rfl
  have hDI : fderiv ℂ ιI x v + B.mulVec (ιI x) = 0 := by
    rw [hB]
    funext l
    exact (hp v).2 l
  have hDX : fderiv ℂ ξ x v + B.mulVec (ξ x) = rayTheta A ξ x v := rfl
  have hΓ : (fun m => ∑ a₁, ∑ b, v a₁ * μ b *
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a₁ b m) =
      w := by
    funext j
    unfold w christoffelAction
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hP := hLC Λ A ιI ξ Hm x hr.1 hx.2.2.1 hHd hId (fun v => (hp v).1)
    (fun v => (hp v).2) ho hsym hdet hii hxx hix hxi hn v μ
  change _ = rayTheta A ξ x (fun m => ∑ a₁, ∑ b, v a₁ * μ b *
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a₁ b m) at hP
  rw [hΓ] at hP
  have hDθ : fderiv ℂ (fun y => rayTheta A ξ y μ) x v + B.mulVec (rayTheta A ξ x μ) =
      rayTheta A ξ x w - m • ιI x - ((Λ / 3) * m) • ξ x := by
    have h := hConn Λ A ιI ξ Hm x hHd hId hξ hr.2.2.2 (fun v => (hp v).1)
      (fun v => (hp v).2) ho v μ
    rw [hP, ← hMetric A ξ Hm x] at h
    exact h
  have huv := congrFun hu x
  have hdf' : fderiv ℂ (fun y => u 0 • (ιI y + a • ξ y) + rayTheta A ξ y μ + u 5 • ξ y) x =
      _ := hdf.fderiv
  change fderiv ℂ (fun y => (J y).mulVec u) x v + B.mulVec ((J x).mulVec u) = _
  rw [hu, hdf', huv]
  calc
    _ = u 0 • ((fderiv ℂ ιI x v + B.mulVec (ιI x)) +
          a • (fderiv ℂ ξ x v + B.mulVec (ξ x))) +
        (fderiv ℂ (fun y => rayTheta A ξ y μ) x v + B.mulVec (rayTheta A ξ x μ)) +
        u 5 • (fderiv ℂ ξ x v + B.mulVec (ξ x)) := by
          simp only [add_apply, smul_apply,
            Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
          abel
    _ = (J x).mulVec (trConn Λ g x v u) := by
          rw [hDI, hDX, hDθ]
          unfold trConn
          rw [(hSplit Λ A ιI ξ Hm x).2.1]
          -- The tangent component is Γ(v, μ) plus the scale-dependent multiple of v.
          change _ = (-m) • (ιI x + a • ξ x) +
            rayTheta A ξ x (w + (a * u 0 + u 5) • v) + (-a * m) • ξ x
          have hlinear : rayTheta A ξ x (w + (a * u 0 + u 5) • v) =
              rayTheta A ξ x w + (a * u 0 + u 5) • rayTheta A ξ x v := by
            rw [(hLin A ξ x w ((a * u 0 + u 5) • v) 0).1,
              (hLin A ξ x v 0 (a * u 0 + u 5)).2.1]
          rw [hlinear]
          funext l
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, a]
          ring

end ProjectiveTwistorEinsteinGerms.Cards
