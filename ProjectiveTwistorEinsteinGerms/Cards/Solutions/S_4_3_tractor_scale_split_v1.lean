module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_scale_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_tractor_scale_split_v1 (hθ : T_4_3_ray_theta_linear)
    (hmetric : T_4_3_metric_pair_theta) (hslots : T_4_2_tractor_const_data) :
    T_4_3_tractor_scale_split := by
  intro Λ A ιI ξ Hm x
  dsimp only
  let a := Λ / 6
  let e := ιI x + a • ξ x
  let θ := rayTheta A ξ x
  let J := rayTractorSplit Λ A ιI ξ x
  let L : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
    { toFun := fun u => u 0 • e + θ (trMu u) + u 5 • ξ x
      map_add' := by
        intro u v
        change (u 0 + v 0) • e + θ (trMu u + trMu v) + (u 5 + v 5) • ξ x =
          (u 0 • e + θ (trMu u) + u 5 • ξ x) + (v 0 • e + θ (trMu v) + v 5 • ξ x)
        dsimp only [θ]
        rw [(hθ A ξ x (trMu u) (trMu v) 0).1, add_smul, add_smul]
        abel
      map_smul' := by
        intro c u
        change (c * u 0) • e + θ (c • trMu u) + (c * u 5) • ξ x =
          c • (u 0 • e + θ (trMu u) + u 5 • ξ x)
        dsimp only [θ]
        rw [(hθ A ξ x (trMu u) 0 c).2.1]
        simp only [mul_smul, smul_add] }
  have hJ (u : Fin 6 → ℂ) : J.mulVec u = u 0 • e + θ (trMu u) + u 5 • ξ x :=
    LinearMap.toMatrix'_mulVec L u
  have hvec (σ : ℂ) (μ : MPt) (ρ : ℂ) :
      J.mulVec (trVec σ μ ρ) = σ • e + θ μ + ρ • ξ x := by
    rw [hJ, (hslots.1 σ ρ μ).1, (hslots.1 σ ρ μ).2.1, (hslots.1 σ ρ μ).2.2]
  have h0 : θ 0 = 0 := by
    simpa only [zero_smul] using (hθ A ξ x 0 0 (0 : ℂ)).2.1
  refine ⟨hJ, hvec, ?_, ?_, ?_, ?_⟩
  · rw [trI, hvec, h0, one_smul, add_zero]
    have hneg : -Λ / 6 = -a := by dsimp only [a]; ring
    simp only [e, hneg, neg_smul, add_neg_cancel_right]
  · change J.mulVec trX = ξ x
    simp only [trX, hvec, h0, zero_smul, zero_add, one_smul]
  · intro v
    change J.mulVec (trTheta v) = θ v
    simp only [trTheta, hvec, zero_smul, zero_add, add_zero]
  · intro hsym hii hxx hix hxi horth hgd
    have hswap (u v : Fin 6 → ℂ) : bundleForm (Hm x) u v = bundleForm (Hm x) v u := by
      unfold bundleForm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    have hpair (u v : Fin 6 → ℂ) :
        bundleForm (J.transpose * Hm x * J) u v =
          trFormAt (rayMetric A ξ Hm x) u v := by
      have hcongr : bundleForm (J.transpose * Hm x * J) u v =
          bundleForm (Hm x) (J.mulVec u) (J.mulVec v) := by
        unfold bundleForm
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      have hbackI (w : MPt) : bundleForm (Hm x) (θ w) (ιI x) = 0 :=
        (hswap _ _).trans (horth w).1
      have hbackX (w : MPt) : bundleForm (Hm x) (θ w) (ξ x) = 0 :=
        (hswap _ _).trans (horth w).2
      have hfrontI (w : MPt) : bundleForm (Hm x) (ιI x) (θ w) = 0 := (horth w).1
      have hfrontX (w : MPt) : bundleForm (Hm x) (ξ x) (θ w) = 0 := (horth w).2
      rw [hcongr, hJ, hJ]
      dsimp only [e]
      simp only [trFormAt]
      -- Keep the nine basic pairings opaque until bilinearity has expanded the expression.
      have hsmulL (c : ℂ) (p q : Fin 6 → ℂ) :
          bundleForm (Hm x) (c • p) q = c * bundleForm (Hm x) p q := by
        simp [bundleForm, smul_dotProduct]
      have hsmulR (c : ℂ) (p q : Fin 6 → ℂ) :
          bundleForm (Hm x) p (c • q) = c * bundleForm (Hm x) p q := by
        simp [bundleForm, Matrix.mulVec_smul, dotProduct_smul]
      have haddL (p q r : Fin 6 → ℂ) :
          bundleForm (Hm x) (p + q) r = bundleForm (Hm x) p r + bundleForm (Hm x) q r := by
        simp [bundleForm, add_dotProduct]
      have haddR (p q r : Fin 6 → ℂ) :
          bundleForm (Hm x) p (q + r) = bundleForm (Hm x) p q + bundleForm (Hm x) p r := by
        simp [bundleForm, Matrix.mulVec_add, dotProduct_add]
      simp only [haddL, haddR, hsmulL, hsmulR, hii, hxx, hix, hxi,
        hbackI, hbackX, hfrontI, hfrontX]
      dsimp only [a, θ]
      rw [hmetric A ξ Hm x]
      ring
    have hmat : J.transpose * Hm x * J = trFormMatAt (rayMetric A ξ Hm x) := by
      apply Matrix.ext
      intro l k
      have h := hpair (Pi.single l 1) (Pi.single k 1)
      simpa only [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul,
        Matrix.col_apply, trFormMatAt, Matrix.of_apply] using h
    refine ⟨hmat, fun hd => ?_⟩
    have hz : (trFormMatAt (rayMetric A ξ Hm x)).det = 0 := by
      rw [← hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd]
      simp
    exact hslots.2.2.2.2.1 _ hgd hz

end ProjectiveTwistorEinsteinGerms.Cards
