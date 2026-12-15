module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Proof of `T_8_1_comparison_frame_pullback_v1`

Stage-1 proof (zero `Closed.C_*` imports) proving:
1. Frame-independence of `X = ∑ ξ_k E_k` and `e_θ(v) = ∑ rayTheta_k(v) E_k` on any `IsRayData`.
2. Pullback of a target reconstruction frame along `IsRayComparisonT S₁ S₂ h` (adapting the
   `Ebar` construction of `S_4_3_ray_comparison_induced_isometry_v1`) combined with frame
   independence and `T_4_3_compared_kodaira_chain`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

private abbrev P81RayMat := Matrix (Fin 6) (Fin 6) ℂ
private abbrev P81RayVec := Fin 6 → ℂ

private def p81PullbackA (ψ : MPt → MPt)
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) :
    MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
  fun x l k => (A (ψ x) l k).comp (fderiv ℂ ψ x)

private theorem p81PullbackA_diff
    {ψ : MPt → MPt} {A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)} {x : MPt}
    (hψ : AnalyticAt ℂ ψ x) (hA : ∀ l k, DifferentiableAt ℂ (fun y => A y l k) (ψ x))
    (l k : Fin 6) : DifferentiableAt ℂ (fun y => p81PullbackA ψ A y l k) x :=
  ((hA l k).comp x hψ.differentiableAt).clm_comp hψ.fderiv.differentiableAt

private theorem p81RayTheta_pullback
    {ψ : MPt → MPt} {A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)} {ξ : MPt → P81RayVec} {x : MPt}
    (hψ : DifferentiableAt ℂ ψ x) (hξ : DifferentiableAt ℂ ξ (ψ x)) (v : MPt) :
    rayTheta (p81PullbackA ψ A) (ξ ∘ ψ) x v = rayTheta A ξ (ψ x) (fderiv ℂ ψ x v) := by
  funext l
  rw [rayTheta, rayTheta, (hξ.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv]
  rfl

private theorem p81MulVecAlongFiber
    {q : MPt × (ℂ × ℂ) → Fin 5 → ℂ} {K : (Fin 5 → ℂ) → P81RayMat}
    {e : MPt × (ℂ × ℂ) → P81RayVec} {p : MPt × (ℂ × ℂ)}
    (hq : DifferentiableAt ℂ q p) (hK : ∀ l k, DifferentiableAt ℂ (fun y => K y l k) (q p))
    (he : DifferentiableAt ℂ e p) :
    DifferentiableAt ℂ (fun s => (K (q s)).mulVec (e s)) p ∧
      ∀ d, fderiv ℂ q p d = 0 →
        fderiv ℂ (fun s => (K (q s)).mulVec (e s)) p d =
          (K (q p)).mulVec (fderiv ℂ e p d) := by
  have hKq (l k : Fin 6) := (hK l k).hasFDerivAt.comp p hq.hasFDerivAt
  have hek (k : Fin 6) := (differentiableAt_pi.1 he k).hasFDerivAt
  have hd (l : Fin 6) :
      HasFDerivAt (fun s => ∑ k, K (q s) l k * e s k)
        (∑ k, (K (q p) l k • fderiv ℂ (fun s => e s k) p +
          e p k • (fderiv ℂ (fun y => K y l k) (q p)).comp (fderiv ℂ q p))) p :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hKq l k).fun_mul (hek k))
  have h : DifferentiableAt ℂ (fun s => (K (q s)).mulVec (e s)) p :=
    differentiableAt_pi.2 fun l => (hd l).differentiableAt
  refine ⟨h, ?_⟩
  intro d hdq
  funext l
  have hl := congrArg (fun L : _ →L[ℂ] ℂ => L d) (fderiv_apply h l)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hl
  rw [← hl]
  change fderiv ℂ (fun s => ∑ k, K (q s) l k * e s k) p d = _
  rw [(hd l).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, hdq, map_zero, smul_zero, add_zero, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_apply he k]
  rfl

private theorem p81_same_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm, he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem p81_same_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r} (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, he⟩ := h
  obtain ⟨hn, hf⟩ := h'
  obtain ⟨ho, hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho, hc.symm.trans (by rwa [he])⟩

private theorem p81_same_rep {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q} (hs : AtlasSame O φ p q) {j : ι} (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hj' := p81_same_trans ha (p81_same_symm ha hs)
    (show AtlasSame O φ p (j, atlasCoord φ p j) from ⟨hj, rfl⟩)
  exact ⟨hj'.1, hj'.2.symm⟩

private theorem p81_bundle_cocycle {ι : Type} {U O φ G}
    (hG : IsHoloBundle (ι := ι) (n := 5) U O φ 6 G)
    {p q r} (hp : AtlasSame O φ p q) (hq : AtlasSame O φ q r) :
    G q.1 r.1 q.2 * G p.1 q.1 p.2 = G p.1 r.1 p.2 := by
  have he : φ p.1 q.1 p.2 = q.2 := hp.2
  have hmem : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [he]; exact hq.1
  simpa only [he] using hG.2.2 p.1 q.1 r.1 p.2 hp.1 hmem

private theorem p81_bundle_unit {ι : Type} {U O φ G}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) (hG : IsHoloBundle U O φ 6 G)
    {p q} (h : AtlasSame O φ p q) : IsUnit (G p.1 q.1 p.2).det :=
  Matrix.isUnit_det_of_left_inverse
    ((p81_bundle_cocycle hG h (p81_same_symm ha h)).trans
      (hG.2.1 p.1 p.2 ((ha.2.1 p.1 q.1).2 h.1)))

private theorem p81_p1_untwisted {F : Type} {P : Bool → ℂ → Prop}
    {e : Bool → ℂ → F} {a b : Bool} {z w : ℂ}
    (hchange : ∀ z, z ≠ 0 → P false z → P true z⁻¹ → e false z = e true z⁻¹)
    (he : P1Same a z b w) (hz : P a z) (hw : P b w) : e a z = e b w := by
  rcases he with ⟨rfl, rfl⟩ | ⟨hab, hn, rfl⟩
  · rfl
  · cases a <;> cases b
    · exact (hab rfl).elim
    · exact hchange z hn hz hw
    · have hv := hchange z⁻¹ (inv_ne_zero hn) hw
      rw [inv_inv] at hv
      exact (hv hz).symm
    · exact (hab rfl).elim

private theorem p81_untwisted_eval {ι : Type} {U O φ G}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {e : Bool → Bool → ℂ × ℂ → ι → P81RayVec}
    (ha : IsHoloAtlas 5 U O φ) (hσ : IsSkyChartCompatible O φ σ)
    (he : IsSkyVecSection O φ G σ 0 0 e)
    {a b a' b' : Bool} {z z' : ℂ × ℂ} {i j : ι}
    (hp : P1P1Same a b z a' b' z') (hi : AtlasInChart O (σ a b z) i)
    (hj : AtlasInChart O (σ a' b' z') j) :
    e a' b' z' j = (G i j (atlasCoord φ (σ a b z) i)).mulVec (e a b z i) := by
  have hrep := p81_same_rep ha (hσ a b z a' b' z' hp) hi
  have hmid := (p81_same_rep ha
    (hσ a b z a' b (z'.1, z.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩) hi).1
  have hfirst : e a b z i = e a' b (z'.1, z.2) i := by
    have h := p81_p1_untwisted
      (P := fun a u => AtlasInChart O (σ a b (u, z.2)) i)
      (e := fun a u => e a b (u, z.2) i)
      (fun u hu h₁ h₂ => by
        simpa only [zpow_zero, one_smul] using he.2.2.1 b (u, z.2) i hu h₁ h₂)
      hp.1 (by simpa only [Prod.mk.eta] using hi) hmid
    simpa only [Prod.mk.eta] using h
  have hsecond : e a' b (z'.1, z.2) i = e a' b' z' i := by
    have h := p81_p1_untwisted
      (P := fun b v => AtlasInChart O (σ a' b (z'.1, v)) i)
      (e := fun b v => e a' b (z'.1, v) i)
      (fun v hv h₁ h₂ => by
        simpa only [zpow_zero, one_smul] using he.2.2.2 a' (z'.1, v) i hv h₁ h₂)
      hp.2 hmid (by simpa only [Prod.mk.eta] using hrep.1)
    simpa only [Prod.mk.eta] using h
  rw [he.2.1 a' b' z' i j hrep.1 hj, ← hrep.2, ← hsecond, ← hfirst]

private theorem p81_form_mulVec (M H : P81RayMat) (u v : P81RayVec) :
    bundleForm H (M.mulVec u) (M.mulVec v) = bundleForm (M.transpose * H * M) u v := by
  simp only [bundleForm]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u M.transpose,
    Matrix.vecMul_transpose]

private theorem sum_smul_change (M : P81RayMat) (u : P81RayVec) (e : Fin 6 → P81RayVec) :
    (∑ k, u k • (∑ l, M l k • e l)) = ∑ l, (M.mulVec u l) • e l := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem frame_indep_core
    (hConst : T_4_3_frame_change_const)
    (hFiber : T_4_3_frame_change_fiber)
    (hSpan : T_4_3_frame_change_span)
    (hAffUniq : T_4_3_affine_coeff_unique)
    (hQSpan : T_4_3_qfiber_span)
    {Λ : ℂ} {ι : Type} {U O φ α c Q G H I Y T}
    (hData : IsRayData (ι := ι) Λ U O φ α c Q G H I Y T)
    {E E' : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → P81RayVec}
    {A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)}
    {ιI ξ ιI' ξ' : MPt → P81RayVec} {Hm Hm' : MPt → P81RayMat}
    (hF : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x)
    (hF' : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E' A' ιI' ξ' Hm' x) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart O (Q x a b z) i →
      (∑ k, ξ' x k • E' x k a b z i) = (∑ k, ξ x k • E x k a b z i) ∧
      ∀ v : MPt,
        (∑ k, rayTheta A' ξ' x v k • E' x k a b z i) =
          (∑ k, rayTheta A ξ x v k • E x k a b z i) := by
  obtain ⟨M, hM⟩ := hConst Λ ι U O φ α c Q G H I Y T hData E E' A A' ιI ξ ιI' ξ' Hm Hm' hF hF'
  have hAff := hAffUniq Λ ι U O φ α c Q G H I Y T hData
  have hQS := hQSpan ι U O φ α c Q hData.1
  have hXiEq : ∀ᶠ x in 𝓝 (0 : MPt), (M x).mulVec (ξ' x) = ξ x := by
    filter_upwards [hM, hF, hF', hAff] with x hMx hFx hF'x hAx
    refine hAx (E x) hFx.1 (fun a b z i hi => (hFx.2.2.2 a b z i hi).1)
      ((M x).mulVec (ξ' x)) (ξ x) ?_ ?_
    · intro a b z i hi
      obtain ⟨t, ht⟩ := (hF'x.2.2.2 a b z i hi).2.2.2.1
      refine ⟨t, ?_⟩
      have hsub : (∑ l, ((M x).mulVec (ξ' x) l) • E x l a b z i) =
          ∑ k, ξ' x k • E' x k a b z i := by
        rw [← sum_smul_change (M x) (ξ' x) (fun l => E x l a b z i)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hMx.2 a b z i hi k]
      rw [hsub]
      exact ht
    · intro a b z i hi
      exact (hFx.2.2.2 a b z i hi).2.2.2.1
  filter_upwards [hM, hM.eventually_nhds, hF, hF', hXiEq, hXiEq.eventually_nhds, hQS]
    with x hMx hMn hFx hF'x hXix hXin hQSx
  have hConnLaw : ∀ v : MPt, M x * Matrix.of (fun m k => A' x m k v) =
      Matrix.of (fun l m => A x l m v) * M x +
        Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) x v) := by
    refine hSpan M A A' x _ hQSx ?_
    rintro v ⟨a, b, z, i, w, hInNear, _, hKer⟩
    have hi : AtlasInChart O (Q x a b z) i := hInNear.self_of_nhds
    have hEqNear : ∀ᶠ q : MPt × (ℂ × ℂ) in 𝓝 (x, z), ∀ k,
        E' q.1 k a b q.2 i = ∑ l, M q.1 l k • E q.1 l a b q.2 i := by
      have hMn' := (continuous_fst.continuousAt.tendsto (x := (x, z))).eventually hMn
      filter_upwards [hMn', hInNear] with q hMq hInq k
      exact hMq.2 a b q.2 i hInq k
    exact hFiber (fun k q => E q.1 k a b q.2 i) (fun k q => E' q.1 k a b q.2 i) M A A' (x, z) v w
      (hFx.2.2.2 a b z i hi).2.1 hMx.1 (hFx.2.2.2 a b z i hi).1 hEqNear
      ((hFx.2.2.2 a b z i hi).2.2.2.2.2 v w hKer)
      ((hF'x.2.2.2 a b z i hi).2.2.2.2.2 v w hKer)
  have hThetaEq (v : MPt) : (M x).mulVec (rayTheta A' ξ' x v) = rayTheta A ξ x v := by
    funext l
    have hXiComp : (fun y => ξ y l) =ᶠ[𝓝 x] (fun y => ∑ k, M y l k * ξ' y k) :=
      hXin.mono fun y hy => congrFun hy.symm l
    have hdProd : HasFDerivAt (fun y => ∑ k, M y l k * ξ' y k)
        (∑ k, (M x l k • fderiv ℂ (fun y => ξ' y k) x +
          ξ' x k • fderiv ℂ (fun y => M y l k) x)) x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hMx.1 l k).hasFDerivAt.fun_mul (differentiableAt_pi.1 hF'x.2.1 k).hasFDerivAt
    have hdXi : fderiv ℂ ξ x v l =
        ∑ k, (M x l k * fderiv ℂ ξ' x v k + fderiv ℂ (fun y => M y l k) x v * ξ' x k) := by
      have h1 := congrArg (fun L : MPt →L[ℂ] ℂ => L v) (fderiv_apply hFx.2.1 l)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h1
      rw [← h1, hXiComp.fderiv_eq, hdProd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := congrArg (fun L : MPt →L[ℂ] ℂ => L v) (fderiv_apply hF'x.2.1 k)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
      rw [h2, mul_comm (ξ' x k)]
    have hLaw := fun k => congrFun (congrFun (hConnLaw v) l) k
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply] at hLaw
    change ∑ m, M x l m * (fderiv ℂ ξ' x v m + ∑ k, A' x m k v * ξ' x k) =
      fderiv ℂ ξ x v l + ∑ m, A x l m v * ξ x m
    rw [hdXi]
    have hXiSub : ∑ m, A x l m v * ξ x m =
        ∑ k, (∑ m, A x l m v * M x m k) * ξ' x k := by
      have h1 : ∑ m, A x l m v * ξ x m =
          ∑ m, ∑ k, A x l m v * (M x m k * ξ' x k) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← hXix]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hXiSub, ← Finset.sum_add_distrib]
    have hLHS : ∑ m, M x l m * (fderiv ℂ ξ' x v m + ∑ k, A' x m k v * ξ' x k) =
        ∑ k, (M x l k * fderiv ℂ ξ' x v k + (∑ m, M x l m * A' x m k v) * ξ' x k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hLHS]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLaw k]
    ring
  intro a b z i hi
  refine ⟨?_, fun v => ?_⟩
  · have hE : ∀ k, E' x k a b z i = ∑ l, M x l k • E x l a b z i := hMx.2 a b z i hi
    calc ∑ k, ξ' x k • E' x k a b z i
        = ∑ k, ξ' x k • ∑ l, M x l k • E x l a b z i :=
            Finset.sum_congr rfl fun k _ => by rw [hE k]
      _ = ∑ l, ((M x).mulVec (ξ' x) l) • E x l a b z i :=
            sum_smul_change (M x) (ξ' x) (fun l => E x l a b z i)
      _ = ∑ l, ξ x l • E x l a b z i := by rw [hXix]
  · have hE : ∀ k, E' x k a b z i = ∑ l, M x l k • E x l a b z i := hMx.2 a b z i hi
    calc ∑ k, rayTheta A' ξ' x v k • E' x k a b z i
        = ∑ k, rayTheta A' ξ' x v k • ∑ l, M x l k • E x l a b z i :=
            Finset.sum_congr rfl fun k _ => by rw [hE k]
      _ = ∑ l, ((M x).mulVec (rayTheta A' ξ' x v) l) • E x l a b z i :=
            sum_smul_change (M x) (rayTheta A' ξ' x v) (fun l => E x l a b z i)
      _ = ∑ l, rayTheta A ξ x v l • E x l a b z i := by rw [hThetaEq v]

/-- Proof of `T_8_1_comparison_frame_pullback_v1` from ten closed Stage-1 theorem cards. -/
theorem S_8_1_comparison_frame_pullback_v1_v1
    (hConst : T_4_3_frame_change_const)
    (hFiber : T_4_3_frame_change_fiber)
    (hSpan : T_4_3_frame_change_span)
    (hAffUniq : T_4_3_affine_coeff_unique)
    (hQSpan : T_4_3_qfiber_span)
    (hChart : T_4_2_ray_atlas_chart)
    (hSkyChart : T_4_3_sky_coord_chart)
    (hAngular : T_4_3_incidence_angular_lift)
    (hKodChain : T_4_3_compared_kodaira_chain)
    (hInv : T_matrix_inv_differentiableAt) :
    T_8_1_comparison_frame_pullback_v1 := by
  classical
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ hData _ _ _ _ _ _ _ _ _ _ hF hF' =>
    frame_indep_core hConst hFiber hSpan hAffUniq hQSpan hData hF hF', ?_⟩
  intro Λ ι κ S₁ S₂ h hS₁ hS₂ hC
  rcases S₁ with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases S₂ with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFrame₁ hFrame₂ i₀ j₀ d hd
  change IsRayObject Λ U O φ α c Q G H I Y T at hS₁
  change IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' at hS₂
  let hData := hS₁.1
  let hData' := hS₂.1
  let ha := hData.1.1
  let hb := hData'.1.1
  rcases hC with ⟨hψ, hψ0, _, hV, _, hf, _, _, _, _, hMap, hBd, hBT, hB⟩
  have hΨ : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hψ0] using hψ.continuousAt.tendsto
  let point (x : MPt) (a b : Bool) (z : ℂ × ℂ) (i : ι) := (i, atlasCoord φ (Q x a b z) i)
  let compared (x : MPt) (p r : ι × (Fin 5 → ℂ)) (a b : Bool) (z : ℂ × ℂ) : Prop :=
    AtlasSame O φ p r ∧ r.2 ∈ V r.1 ∧ AtlasSame O' φ' (f r) (Q' (ψ x) a b z)
  let C (p r : ι × (Fin 5 → ℂ)) (j : κ) : P81RayMat := B r.1 j r.2 * G p.1 r.1 p.2
  let value (x : MPt) (k : Fin 6) (p : ι × (Fin 5 → ℂ)) : P81RayVec :=
    Classical.epsilon fun u : P81RayVec => ∀ r a b z j, compared x p r a b z →
      AtlasInChart O' (f r) j → (C p r j).mulVec u = E₂ (ψ x) k a b z j
  let Ebar (x : MPt) (k : Fin 6) (a b : Bool) (z : ℂ × ℂ) (i : ι) := value x k (point x a b z i)
  have hCunit {p r : ι × (Fin 5 → ℂ)} {j : κ} (hp : AtlasSame O φ p r)
      (hr : r.2 ∈ V r.1) (hj : AtlasInChart O' (f r) j) : IsUnit (C p r j).det := by
    change IsUnit (B r.1 j r.2 * G p.1 r.1 p.2).det
    rw [Matrix.det_mul]
    exact (isUnit_iff_ne_zero.2 (hB r.1 j r.2 hr hj).2.1).mul (p81_bundle_unit ha hData.2.1 hp)
  have hRead {x : MPt} {p r : ι × (Fin 5 → ℂ)} {a b : Bool} {z : ℂ × ℂ} {j : κ}
      (hSky : IsSkyAt O' φ' α' c' Q' (ψ x))
      (hF' : IsRayFrameAt O' φ' Q' G' H' I' Y' T' E₂ A₂ ιI₂ ξ₂ Hm₂ (ψ x))
      (hr : compared x p r a b z) (hj : AtlasInChart O' (f r) j) :
      ∀ k r' a' b' z' j', compared x p r' a' b' z' →
        AtlasInChart O' (f r') j' → (C p r' j').mulVec (value x k p) = E₂ (ψ x) k a' b' z' j' := by
    intro k
    have hExist : ∃ u : P81RayVec, ∀ r' a' b' z' j', compared x p r' a' b' z' →
        AtlasInChart O' (f r') j' → (C p r' j').mulVec u = E₂ (ψ x) k a' b' z' j' := by
      let u : P81RayVec := ((C p r j)⁻¹).mulVec (E₂ (ψ x) k a b z j)
      have hChosen : (C p r j).mulVec u = E₂ (ψ x) k a b z j := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hCunit hr.1 hr.2.1 hj), Matrix.one_mulVec]
      refine ⟨u, ?_⟩
      intro r' a' b' z' j' hr' hj'
      have hrr := p81_same_trans ha (p81_same_symm ha hr.1) hr'.1
      have hff := hf.1 r r' hr.2.1 hr'.2.1 hrr
      have hQQ := p81_same_trans hb (p81_same_symm hb hr.2.2)
        (p81_same_trans hb hff hr'.2.2)
      have hProj := hSky.2.1.1 a b z a' b' z' hQQ
      have hj0 := p81_same_rep hb hr.2.2 hj
      have hj1 := (p81_same_rep hb hr'.2.2 hj').1
      have hEv := p81_untwisted_eval hb hSky.1 (hF'.1 k) hProj hj0.1 hj1
      rw [← hj0.2] at hEv
      have hTr := hBT r.1 r'.1 j j' r.2 r'.2 hr.2.1 hr'.2.1 hrr hj hj'
      have hCeq : C p r' j' = G' j j' (atlasCoord φ' (f r) j) * C p r j := by
        dsimp only [C]
        rw [← p81_bundle_cocycle hData.2.1 hr.1 hrr, ← Matrix.mul_assoc, hTr, Matrix.mul_assoc]
      change (C p r' j').mulVec u = _
      rw [hCeq, ← Matrix.mulVec_mulVec, hChosen, hEv]
    exact Classical.epsilon_spec hExist
  have hMapPoint : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
      ∃ r : ι × (Fin 5 → ℂ), ∃ a' b' z',
        AtlasSame O φ (Q x a b z) r ∧ r.2 ∈ V r.1 ∧ AtlasSame O' φ' (f r) (Q' (ψ x) a' b' z') := by
    filter_upwards [hMap] with x hx a b z
    obtain ⟨r₁, r₂, hr⟩ := hx
    obtain ⟨p, hp, hVp, hTp⟩ := hr a b z
    exact ⟨p, (r₁ a z.1).1, (r₂ b z.2).1, ((r₁ a z.1).2, (r₂ b z.2).2), hp, hVp, hTp⟩
  have hWitness {x : MPt}
      (hx : ∀ a b z, ∃ r : ι × (Fin 5 → ℂ), ∃ a' b' z',
        AtlasSame O φ (Q x a b z) r ∧ r.2 ∈ V r.1 ∧ AtlasSame O' φ' (f r) (Q' (ψ x) a' b' z'))
      {a b : Bool} {z : ℂ × ℂ} {i : ι} (hi : AtlasInChart O (Q x a b z) i) :
      ∃ (r : ι × (Fin 5 → ℂ)) (a' b' : Bool) (z' : ℂ × ℂ) (j : κ),
        compared x (point x a b z i) r a' b' z' ∧ AtlasInChart O' (f r) j := by
    obtain ⟨r, a', b', z', hr, hVr, hT⟩ := hx a b z
    obtain ⟨j, hj⟩ := hf.2 r hVr
    have hpr : AtlasSame O φ (Q x a b z) (point x a b z i) := ⟨hi, rfl⟩
    exact ⟨r, a', b', z', j, ⟨p81_same_trans ha (p81_same_symm ha hpr) hr, hVr, hT⟩,
      hj.1.self_of_nhds⟩
  have hBundles {x : MPt} {p r : ι × (Fin 5 → ℂ)} {a b : Bool} {z : ℂ × ℂ} {j : κ}
      (hr : compared x p r a b z) (hj : AtlasInChart O' (f r) j) :
      let coord := atlasCoord φ' (Q' (ψ x) a b z) j
      (C p r j).transpose * H' j coord * C p r j = H p.1 p.2 ∧
      (C p r j).mulVec (I p.1 p.2) = I' j coord ∧
      (∃ s : ℂ, s ≠ 0 ∧ (C p r j).mulVec (T p.1 p.2) = s • T' j coord) ∧
      (∃ t : ℂ, (C p r j).mulVec (Y p.1 p.2) = Y' j coord + t • T' j coord) := by
    have hCoord := (p81_same_rep hb hr.2.2 hj).2
    obtain ⟨hBH, _, hBI, ⟨s, hs, hBST⟩, ⟨t, hBSY⟩⟩ := hB r.1 j r.2 hr.2.1 hj
    obtain ⟨u, v, hv, hGST, hGSY⟩ := hData.2.2.2.2.1.2.2 p.1 r.1 p.2 hr.1.1
    have hTransCoord : φ p.1 r.1 p.2 = r.2 := hr.1.2
    rw [hTransCoord] at hGST hGSY
    dsimp only
    rw [← hCoord]
    refine ⟨?_, ?_, ⟨v * s, mul_ne_zero hv hs, ?_⟩, ⟨t + u * s, ?_⟩⟩
    · have hGH := hData.2.2.1.2.2 p.1 r.1 p.2 hr.1.1
      rw [hTransCoord] at hGH
      dsimp only [C]
      rw [← hGH, ← hBH, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    · have hGI := hData.2.2.2.1.2 p.1 r.1 p.2 hr.1.1
        ((ha.2.1 _ _).2 hr.1.1) (by rw [hTransCoord]; exact (hV.1 _).2 hr.2.1)
      rw [hTransCoord] at hGI
      simp only [C, ← Matrix.mulVec_mulVec, ← hGI, hBI]
    · simp only [C, ← Matrix.mulVec_mulVec, hGST, Matrix.mulVec_smul, hBST, smul_smul]
    · simp only [C, ← Matrix.mulVec_mulVec, hGSY, Matrix.mulVec_add, Matrix.mulVec_smul,
        hBSY, hBST, smul_smul, add_assoc, add_smul]
  have hTarget := hΨ.eventually (hFrame₂.and hData'.1.2.2.2)
  have hAngularNear := hΨ.eventually (hAngular κ U' O' φ' α' c' Q' hData'.1)
  have hTargetChart := hΨ.eventually (hSkyChart κ U' O' φ' α' c' Q' hData'.1)
  have hNew : ∀ᶠ x in 𝓝 (0 : MPt),
      IsRayFrameAt O φ Q G H I Y T Ebar (p81PullbackA ψ A₂) (ιI₂ ∘ ψ) (ξ₂ ∘ ψ) (Hm₂ ∘ ψ) x := by
    filter_upwards [hTarget, hTarget.eventually_nhds, hAngularNear, hTargetChart,
      hMapPoint, hMapPoint.eventually_nhds, hψ.eventually_analyticAt,
      hSkyChart ι U O φ α c Q hData.1, hData.1.2.2.2]
      with x hTx hTnx hAng hTargetChartx hxMap hxMapNear hψx hSourceChart hSx
    have hEval (a b : Bool) (z : ℂ × ℂ) (i : ι) (hi : AtlasInChart O (Q x a b z) i) :
        ∃ (r : ι × (Fin 5 → ℂ)) (a' b' : Bool) (z' : ℂ × ℂ) (j : κ),
          compared x (point x a b z i) r a' b' z' ∧ AtlasInChart O' (f r) j :=
      hWitness hxMap hi
    have hDifferential (a b : Bool) (z : ℂ × ℂ) (i : ι) (hi : AtlasInChart O (Q x a b z) i) :
        (∀ k, DifferentiableAt ℂ (fun s : MPt × (ℂ × ℂ) => Ebar s.1 k a b s.2 i) (x, z)) ∧
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun s : MPt × (ℂ × ℂ) => atlasCoord φ (Q s.1 a b s.2) i) (x, z) (v, w) = 0 →
          ∀ k, fderiv ℂ (fun s : MPt × (ℂ × ℂ) => Ebar s.1 k a b s.2 i) (x, z) (v, w) =
            ∑ l, p81PullbackA ψ A₂ x l k v • Ebar x l a b z i := by
      obtain ⟨r, a', b', z', j, hr, hj⟩ := hEval a b z i hi
      let q := fun s : MPt × (ℂ × ℂ) => atlasCoord φ (Q s.1 a b s.2) i
      let R := fun y : Fin 5 → ℂ => (r.1, φ i r.1 y)
      let F := fun y : Fin 5 → ℂ => atlasCoord φ' (f (R y)) j
      let M := fun y : Fin 5 → ℂ => C (i, y) (R y) j
      let K := fun y => (M y)⁻¹
      have hq := (hSourceChart a b z i hi).2.differentiableAt (by decide)
      have hφ0 : φ i r.1 (q (x, z)) = r.2 := hr.1.2
      have hO : ∀ᶠ y in 𝓝 (q (x, z)), y ∈ O i r.1 := (ha.2.1 i r.1).1.mem_nhds hr.1.1
      have hφ : DifferentiableAt ℂ (φ i r.1) (q (x, z)) :=
        (ha.2.2.2.1 i r.1).differentiableAt hO
      obtain ⟨j₁, hj₁⟩ := hf.2 r hr.2.1
      have hHol := (hChart (Fin 5 → ℂ) κ 5 U' O' φ' (fun y => f (r.1, y)) r.2 j j₁ hb hj₁ hj).1
      have hFd : DifferentiableAt ℂ F (q (x, z)) := by
        have hD : DifferentiableAt ℂ (fun y => atlasCoord φ' (f (r.1, y)) j) (φ i r.1 (q (x, z))) := by
          rw [hφ0]
          exact hHol.2
        exact hD.comp (q (x, z)) hφ
      have hVn : ∀ᶠ y in 𝓝 r.2, y ∈ V r.1 := (hV.1 r.1).1.mem_nhds hr.2.1
      have hVj : ∀ᶠ y in 𝓝 r.2, y ∈ V r.1 ∧ AtlasInChart O' (f (r.1, y)) j := hVn.and hHol.1
      have hφt : Tendsto (φ i r.1) (𝓝 (q (x, z))) (𝓝 r.2) := by
        rw [← hφ0]
        exact hφ.continuousAt.tendsto
      have hRepNear : ∀ᶠ s : MPt × (ℂ × ℂ) in 𝓝 (x, z),
          AtlasSame O φ (point s.1 a b s.2 i) (R (q s)) ∧
          (R (q s)).2 ∈ V (R (q s)).1 ∧ AtlasInChart O' (f (R (q s))) j := by
        have hh := hq.continuousAt.tendsto.eventually (hO.and (hφt.eventually hVj))
        exact hh.mono fun _ hs => ⟨⟨hs.1, rfl⟩, hs.2⟩
      have hR0 : R (q (x, z)) = r := Prod.ext rfl hφ0
      have hJtarget := p81_same_rep hb hr.2.2 hj
      have hF0 : F (q (x, z)) = atlasCoord φ' (Q' (ψ x) a' b' z') j := by
        dsimp only [F]
        rw [hR0]
        exact hJtarget.2
      obtain ⟨L, hL0, hLd, hL⟩ := hAng a' b' z' j hJtarget.1
      change L (ψ x, atlasCoord φ' (Q' (ψ x) a' b' z') j) = z' at hL0
      rw [← hF0] at hL0 hLd hL
      let P := fun s : MPt × (ℂ × ℂ) => (ψ s.1, F (q s))
      let Z := fun s => L (P s)
      let J := fun s : MPt × (ℂ × ℂ) => (ψ s.1, Z s)
      have hψp : DifferentiableAt ℂ (fun s : MPt × (ℂ × ℂ) => ψ s.1) (x, z) :=
        hψx.differentiableAt.comp (x, z) differentiableAt_fst
      have hPd : DifferentiableAt ℂ P (x, z) := hψp.prodMk (hFd.comp (x, z) hq)
      have hZd : DifferentiableAt ℂ Z (x, z) := hLd.comp (x, z) hPd
      have hJd : DifferentiableAt ℂ J (x, z) := hψp.prodMk hZd
      have hJ0 : J (x, z) = (ψ x, z') := Prod.ext rfl hL0
      have hFst : Tendsto (Prod.fst : MPt × (ℂ × ℂ) → MPt) (𝓝 (x, z)) (𝓝 x) :=
        continuous_fst.continuousAt.tendsto
      have hTargetRep : ∀ᶠ s : MPt × (ℂ × ℂ) in 𝓝 (x, z),
          AtlasSame O' φ' (Q' (J s).1 a' b' (J s).2) (j, F (q s)) := by
        have hN := hPd.continuousAt.tendsto.eventually hL
        have hSkyN := hFst.eventually hxMapNear
        filter_upwards [hN, hSkyN, hRepNear, (hSourceChart a b z i hi).1]
          with s hLift hSky hRep hQ
        obtain ⟨r₀, c₁, c₂, w, hr₀, hVr₀, hf₀⟩ := hSky a b s.2
        have hOriginal : AtlasSame O φ (Q s.1 a b s.2) (point s.1 a b s.2 i) := ⟨hQ, rfl⟩
        have hrr := p81_same_trans ha (p81_same_symm ha hr₀)
          (p81_same_trans ha hOriginal hRep.1)
        have hff := hf.1 r₀ (R (q s)) hVr₀ hRep.2.1 hrr
        have hFj : AtlasSame O' φ' (f (R (q s))) (j, F (q s)) := ⟨hRep.2.2, rfl⟩
        exact hLift ⟨c₁, c₂, w, p81_same_trans hb (p81_same_symm hb hf₀)
          (p81_same_trans hb hff hFj)⟩
      have hLocalE : ∀ᶠ s : MPt × (ℂ × ℂ) in 𝓝 (x, z), ∀ k,
          Ebar s.1 k a b s.2 i = (K (q s)).mulVec (E₂ (J s).1 k a' b' (J s).2 j) := by
        have hSkyNear := hFst.eventually hTnx
        filter_upwards [hSkyNear, hRepNear, hTargetRep] with s hs hsR hsT k
        have hFj : AtlasSame O' φ' (f (R (q s))) (j, F (q s)) := ⟨hsR.2.2, rfl⟩
        have hAt : compared s.1 (point s.1 a b s.2 i) (R (q s)) a' b' (J s).2 :=
          ⟨hsR.1, hsR.2.1, p81_same_trans hb hFj (p81_same_symm hb hsT)⟩
        have hE := hRead hs.2 hs.1 hAt hsR.2.2 k _ _ _ _ _ hAt hsR.2.2
        have hu := hCunit hsR.1 hsR.2.1 hsR.2.2
        change Ebar s.1 k a b s.2 i = ((M (q s))⁻¹).mulVec _
        rw [← hE, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      have hMd (l k : Fin 6) : DifferentiableAt ℂ (fun y => M y l k) (q (x, z)) := by
        simp only [M, C, Matrix.mul_apply]
        apply DifferentiableAt.fun_sum
        intro m _
        have hBdAt : DifferentiableAt ℂ (fun u => B r.1 j u l m) r.2 :=
          (hBd r.1 j l m).differentiableAt hVj
        have hBR : DifferentiableAt ℂ (fun u => B r.1 j u l m) (φ i r.1 (q (x, z))) := by
          rwa [hφ0]
        exact (hBR.comp (q (x, z)) hφ).fun_mul ((hData.2.1.1 i r.1 m k).differentiableAt hO)
      have hMunit : IsUnit (M (q (x, z))).det := by
        dsimp only [M]
        rw [hR0]
        exact hCunit hr.1 hr.2.1 hj
      have hKd := hInv (Fin 5 → ℂ) (Fin 6) M (q (x, z)) hMd hMunit.ne_zero
      let e := fun k (s : MPt × (ℂ × ℂ)) => E₂ s.1 k a' b' s.2 j
      have hFpoint := hTx.1.2.2.2 a' b' z' j hJtarget.1
      have heD (k : Fin 6) : DifferentiableAt ℂ (e k) (J (x, z)) := by
        rw [hJ0]
        exact hFpoint.2.1 k
      have hLocalEq (k : Fin 6) :
          (fun s : MPt × (ℂ × ℂ) => Ebar s.1 k a b s.2 i) =ᶠ[𝓝 (x, z)]
            fun s => (K (q s)).mulVec ((e k ∘ J) s) := hLocalE.mono fun _ hs => hs k
      have hFiberE (k : Fin 6) :=
        p81MulVecAlongFiber (q := q) (K := K) (e := e k ∘ J) hq hKd ((heD k).comp (x, z) hJd)
      refine ⟨fun k => (hFiberE k).1.congr_of_eventuallyEq (hLocalEq k), ?_⟩
      intro v w hvw k
      let q' := fun s : MPt × (ℂ × ℂ) => atlasCoord φ' (Q' s.1 a' b' s.2) j
      have hq'D : DifferentiableAt ℂ q' (J (x, z)) := by
        rw [hJ0]
        exact (hTargetChartx a' b' z' j hJtarget.1).2.differentiableAt (by decide)
      have hqEquality : q' ∘ J =ᶠ[𝓝 (x, z)] F ∘ q := hTargetRep.mono fun _ hs => hs.2
      have hqKer : fderiv ℂ q' (J (x, z)) (fderiv ℂ J (x, z) (v, w)) = 0 := by
        change fderiv ℂ q (x, z) (v, w) = 0 at hvw
        rw [← ContinuousLinearMap.comp_apply, ← (hq'D.hasFDerivAt.comp (x, z) hJd.hasFDerivAt).fderiv,
          hqEquality.fderiv_eq, (hFd.hasFDerivAt.comp (x, z) hq.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, hvw, map_zero]
      have hJderiv : fderiv ℂ J (x, z) (v, w) = (fderiv ℂ ψ x v, fderiv ℂ Z (x, z) (v, w)) := by
        have hJderiv' : HasFDerivAt J
            (((fderiv ℂ ψ x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (fderiv ℂ Z (x, z))) (x, z) :=
          (hψx.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hZd.hasFDerivAt
        rw [hJderiv'.fderiv]
        rfl
      rw [hJ0, hJderiv] at hqKer
      have heEval := hFpoint.2.2.2.2.2 (fderiv ℂ ψ x v) (fderiv ℂ Z (x, z) (v, w)) hqKer k
      have heCalc : fderiv ℂ (e k ∘ J) (x, z) (v, w) =
          ∑ l, A₂ (ψ x) l k (fderiv ℂ ψ x v) • e l (ψ x, z') := by
        rw [((heD k).hasFDerivAt.comp (x, z) hJd.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, hJ0, hJderiv]
        exact heEval
      have heBase (l : Fin 6) : Ebar x l a b z i = (K (q (x, z))).mulVec (e l (ψ x, z')) := by
        have hh := hLocalE.self_of_nhds l
        change Ebar x l a b z i = (K (q (x, z))).mulVec (e l (J (x, z))) at hh
        rw [hJ0] at hh
        exact hh
      change fderiv ℂ q (x, z) (v, w) = 0 at hvw
      rw [(hLocalEq k).fderiv_eq, (hFiberE k).2 (v, w) hvw, heCalc, Matrix.mulVec_sum]
      simp only [heBase, p81PullbackA, ContinuousLinearMap.comp_apply, Matrix.mulVec_smul]
    have hTransition (a b : Bool) (z : ℂ × ℂ) (i i' : ι)
        (hi : AtlasInChart O (Q x a b z) i) (hi' : AtlasInChart O (Q x a b z) i') (k : Fin 6) :
        Ebar x k a b z i' =
          (G i i' (atlasCoord φ (Q x a b z) i)).mulVec (Ebar x k a b z i) := by
      obtain ⟨r, a', b', z', j, hr, hj⟩ := hEval a b z i hi
      have hpi : AtlasSame O φ (Q x a b z) (point x a b z i) := ⟨hi, rfl⟩
      have hpi' : AtlasSame O φ (Q x a b z) (point x a b z i') := ⟨hi', rfl⟩
      have hii' := p81_same_trans ha (p81_same_symm ha hpi) hpi'
      have hr' : compared x (point x a b z i') r a' b' z' :=
        ⟨p81_same_trans ha (p81_same_symm ha hii') hr.1, hr.2⟩
      have hE := hRead hTx.2 hTx.1 hr hj k _ _ _ _ _ hr hj
      have hE' := hRead hTx.2 hTx.1 hr' hj k _ _ _ _ _ hr' hj
      have hMtrans : C (point x a b z i') r j * G i i' (atlasCoord φ (Q x a b z) i) =
          C (point x a b z i) r j := by
        dsimp only [C]
        rw [Matrix.mul_assoc]
        exact congrArg (B r.1 j r.2 * ·) (p81_bundle_cocycle hData.2.1 hii' hr'.1)
      apply Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).2 (hCunit hr'.1 hr'.2.1 hj))
      change (C (point x a b z i') r j).mulVec (value x k (point x a b z i')) = _
      rw [Matrix.mulVec_mulVec, hMtrans]
      exact hE'.trans hE.symm
    refine ⟨?_, hTx.1.2.1.comp x hψx.differentiableAt,
      p81PullbackA_diff hψx hTx.1.2.2.1, ?_⟩
    · intro k
      refine ⟨?_, fun a b z i i' hi hi' => hTransition a b z i i' hi hi' k, ?_, ?_⟩
      · intro a b i z hi
        exact (((hDifferential a b z i hi).1 k).comp z
          ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
      · intro b z i hz hi _
        have hsame := hSx.1 false b z true b (z.1⁻¹, z.2)
          ⟨Or.inr ⟨Bool.false_ne_true, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        simp only [zpow_zero, one_smul]
        exact congrArg (fun u => value x k (i, u)) (p81_same_rep ha hsame hi).2
      · intro a z i hz hi _
        have hsame := hSx.1 a false z a true (z.1, z.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz, rfl⟩⟩
        simp only [zpow_zero, one_smul]
        exact congrArg (fun u => value x k (i, u)) (p81_same_rep ha hsame hi).2
    · intro a b z i hi
      obtain ⟨r, a', b', z', j, hr, hj⟩ := hEval a b z i hi
      let p := point x a b z i
      let M := C p r j
      have hReadback (k : Fin 6) : M.mulVec (Ebar x k a b z i) = E₂ (ψ x) k a' b' z' j :=
        hRead hTx.2 hTx.1 hr hj k _ _ _ _ _ hr hj
      have hFpoint := hTx.1.2.2.2 a' b' z' j (p81_same_rep hb hr.2.2 hj).1
      have hMinj : Function.Injective M.mulVec :=
        Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hCunit hr.1 hr.2.1 hj))
      obtain ⟨hHM, hIM, ⟨s, hs, hTM⟩, ⟨t, hYM⟩⟩ := hBundles hr hj
      refine ⟨?_, (hDifferential a b z i hi).1, ?_, ?_, ?_, (hDifferential a b z i hi).2⟩
      · apply Fintype.linearIndependent_iff.2
        intro coeff hc k
        apply Fintype.linearIndependent_iff.1 hFpoint.1 coeff _ k
        simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, hReadback, Matrix.mulVec_zero]
          using congrArg M.mulVec hc
      · apply hMinj
        simp only [Function.comp_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, hReadback]
        exact hIM.trans hFpoint.2.2.1
      · obtain ⟨u, hu⟩ := hFpoint.2.2.2.1
        change M.mulVec (T i (atlasCoord φ (Q x a b z) i)) =
          s • T' j (atlasCoord φ' (Q' (ψ x) a' b' z') j) at hTM
        change M.mulVec (Y i (atlasCoord φ (Q x a b z) i)) =
          Y' j (atlasCoord φ' (Q' (ψ x) a' b' z') j) +
            t • T' j (atlasCoord φ' (Q' (ψ x) a' b' z') j) at hYM
        refine ⟨(u - t) / s, hMinj ?_⟩
        simp only [Function.comp_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, hReadback, hu,
          Matrix.mulVec_add, hYM, hTM, smul_smul, div_mul_cancel₀ _ hs, add_assoc, ← add_smul]
        rw [show t + (u - t) = u by ring]
      · intro k l
        change Hm₂ (ψ x) k l = bundleForm (H p.1 p.2) (Ebar x k a b z i) (Ebar x l a b z i)
        rw [← hHM, ← p81_form_mulVec, hReadback, hReadback]
        exact hFpoint.2.2.2.2.1 k l
  have hIndep := frame_indep_core hConst hFiber hSpan hAffUniq hQSpan hData hFrame₁ hNew
  filter_upwards [hIndep, hTarget, hAngularNear, hTargetChart, hMapPoint, hMapPoint.eventually_nhds,
    hψ.eventually_analyticAt, hSkyChart ι U O φ α c Q hData.1]
    with x hIx hTx hAng hTargetChartx hxMap hxMapNear hψx hSourceChart
  intro a b z hi y hyV hj
  obtain ⟨r, a', b', z', hr, hVr, hT⟩ := hxMap a b z
  have hpr : AtlasSame O φ (Q x a b z) (i₀, y) := ⟨hi, rfl⟩
  have hrr : AtlasSame O φ (i₀, y) r := p81_same_trans ha (p81_same_symm ha hpr) hr
  have hff : AtlasSame O' φ' (f (i₀, y)) (f r) := hf.1 (i₀, y) r hyV hVr hrr
  have hSameTarget : AtlasSame O' φ' (f (i₀, y)) (Q' (ψ x) a' b' z') :=
    p81_same_trans hb hff hT
  have hjTarget := p81_same_rep hb hSameTarget hj
  have hyU : y ∈ U i₀ := (hV.1 i₀).2 hyV
  have hSelfSame : AtlasSame O φ (point x a b z i₀) (i₀, y) :=
    ⟨by rw [(ha.2.2.1 i₀).1]; exact hyU, (ha.2.2.1 i₀).2 y hyU⟩
  have hCompSelf : compared x (point x a b z i₀) (i₀, y) a' b' z' :=
    ⟨hSelfSame, hyV, hSameTarget⟩
  have hGid : G i₀ i₀ y = 1 := hData.2.1.2.1 i₀ y hyU
  have hReadB (k : Fin 6) : (B i₀ j₀ y).mulVec (Ebar x k a b z i₀) = E₂ (ψ x) k a' b' z' j₀ := by
    have h1 := hRead hTx.2 hTx.1 hCompSelf hj k (i₀, y) a' b' z' j₀ hCompSelf hj
    change (B i₀ j₀ y * G i₀ i₀ y).mulVec (Ebar x k a b z i₀) = _ at h1
    rwa [hGid, Matrix.mul_one] at h1
  obtain ⟨hXeq, hθeq⟩ := hIx a b z i₀ hi
  refine ⟨a', b', z', hSameTarget, hjTarget.1, ?_, ?_, ?_⟩
  · rw [← hXeq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, Function.comp_apply, hReadB k]
  · intro v
    rw [← hθeq v, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, p81RayTheta_pullback hψx.differentiableAt hTx.1.2.1 v, hReadB k]
  · -- Exact `d y` Kodaira chain via `T_4_3_compared_kodaira_chain`
    let q₁ : MPt → (Fin 5 → ℂ) := fun u => atlasCoord φ (Q u a b z) i₀
    let K : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w => atlasCoord φ' (f (i₀, w)) j₀
    let Q₂ : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun p => atlasCoord φ' (Q' p.1 a' b' p.2) j₀
    have hq₁In : ∀ᶠ u in 𝓝 x, AtlasInChart O (Q u a b z) i₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := x)).eventually
        (hSourceChart a b z i₀ hi).1
    have hq₁D : DifferentiableAt ℂ q₁ x := by
      show DifferentiableAt ℂ
        ((fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i₀) ∘ fun u => (u, z)) x
      exact ((hSourceChart a b z i₀ hi).2.differentiableAt (by decide)).comp x
        (differentiableAt_id.prodMk (differentiableAt_const z))
    obtain ⟨j₁, hj₁⟩ := hf.2 (i₀, y) hyV
    have hKhol := (hChart (Fin 5 → ℂ) κ 5 U' O' φ' (fun w => f (i₀, w)) y j₀ j₁ hb hj₁ hj).1
    have hKD : DifferentiableAt ℂ K y := hKhol.2
    have hQ₂D : DifferentiableAt ℂ Q₂ (ψ x, z') :=
      (hTargetChartx a' b' z' j₀ hjTarget.1).2.differentiableAt (by decide)
    obtain ⟨L, hL0, hLd, hL⟩ := hAng a' b' z' j₀ hjTarget.1
    have hKyEq : K y = atlasCoord φ' (Q' (ψ x) a' b' z') j₀ := hjTarget.2
    change L (ψ x, atlasCoord φ' (Q' (ψ x) a' b' z') j₀) = z' at hL0
    rw [← hKyEq] at hL0 hLd hL
    let aLift : MPt → ℂ × ℂ := fun u => L (ψ u, K (q₁ u))
    have haLift0 : aLift x = z' := hL0
    have hKqD : DifferentiableAt ℂ (fun u => K (q₁ u)) x := by
      show DifferentiableAt ℂ (K ∘ q₁) x
      exact hKD.comp x hq₁D
    have hPairD : DifferentiableAt ℂ (fun u => (ψ u, K (q₁ u))) x :=
      hψx.differentiableAt.prodMk hKqD
    have haLiftD : DifferentiableAt ℂ aLift x := by
      show DifferentiableAt ℂ (L ∘ fun u => (ψ u, K (q₁ u))) x
      exact hLd.comp x hPairD
    have hPull : (fun u => Q₂ (ψ u, aLift u)) =ᶠ[𝓝 x] (fun u => K (q₁ u)) := by
      have hVn : ∀ᶠ w in 𝓝 y, w ∈ V i₀ := (hV.1 i₀).1.mem_nhds hyV
      have hqV : ∀ᶠ u in 𝓝 x, q₁ u ∈ V i₀ ∧ AtlasInChart O' (f (i₀, q₁ u)) j₀ :=
        hq₁D.continuousAt.tendsto.eventually (hVn.and hKhol.1)
      have hPL : ∀ᶠ u in 𝓝 x, (∃ c₁ c₂ w, AtlasSame O' φ' (Q' (ψ u) c₁ c₂ w) (j₀, K (q₁ u))) →
          AtlasSame O' φ' (Q' (ψ u) a' b' (aLift u)) (j₀, K (q₁ u)) :=
        hPairD.continuousAt.tendsto.eventually hL
      filter_upwards [hq₁In, hqV, hxMapNear, hPL] with u huIn huV huMap huL
      obtain ⟨r₀, c₁, c₂, w, hr₀, hVr₀, hf₀⟩ := huMap a b z
      have hOrig : AtlasSame O φ (Q u a b z) (i₀, q₁ u) := ⟨huIn, rfl⟩
      have hrr' := p81_same_trans ha (p81_same_symm ha hr₀) hOrig
      have hff' := hf.1 r₀ (i₀, q₁ u) hVr₀ huV.1 hrr'
      have hFj : AtlasSame O' φ' (f (i₀, q₁ u)) (j₀, K (q₁ u)) := ⟨huV.2, rfl⟩
      have hSame := huL ⟨c₁, c₂, w, p81_same_trans hb (p81_same_symm hb hf₀)
        (p81_same_trans hb hff' hFj)⟩
      exact hSame.2
    have hLeg : ∀ w, α' j₀ (Q₂ (ψ x, z')) (fderiv ℂ (fun ζ => Q₂ (ψ x, ζ)) z' w) = 0 :=
      hTx.2.2.2.1 a' b' z' j₀ hjTarget.1
    have hContactY : ∀ w, α' j₀ (K y) (fderiv ℂ K y w) = d y * α i₀ y w := (hd y hyV hj).2
    have hRes := hKodChain q₁ K Q₂ ψ aLift x (α i₀ y) (α' j₀ (K y)) (d y)
      hq₁D hKD (by rwa [haLift0]) hψx.differentiableAt haLiftD hPull hContactY
      (by rw [haLift0, hKyEq]; exact hLeg)
    intro v
    have hResv := hRes v
    rw [haLift0, hKyEq] at hResv
    exact hResv

end ProjectiveTwistorEinsteinGerms.Cards

end
