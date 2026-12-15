module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_3_ray_affine_physical_hom_v1` (Section 8.3 Block RA: Ray & Contact-Affine Physical Spin Arrows and Hom Bijections)

Given the moving-base pullback core `T_8_3_ray_affine_pullback_v1`, proves the 6D scale-plane Gram
determinant `-1`, `(I, X, DX)` 6D vertical fiber generation, full moving physical Hom bijections
(`Equiv`), 6D vertical rigidity, central spin distinction, source-dependent composition, inverse
law `(-A⁻¹ a, A⁻¹)`, contact-affine coherence, and exact `SL_2 × SL_2` associativity for arbitrary
independently admitted ray objects.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback Filter Set
open scoped Topology BigOperators Matrix

private abbrev RATangentMat := Matrix FixedTangent.Index FixedTangent.Index ℂ
private abbrev RARayConn := MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)
private abbrev RARayVec := Fin 6 → ℂ

/-! ### Part 1: 6D Scale-Plane Gram Determinant `-1` and `(I, X, DX)` Fiber Generation -/

private lemma ra_scalePlaneGram_det (Λ : ℂ) : (scalePlaneGramMatrix Λ).det = -1 := by
  unfold scalePlaneGramMatrix
  simp [Matrix.det_fin_two]

private lemma ra_bundleForm_symm {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hsym : Hᵀ = H) (u v : Fin r → ℂ) :
    bundleForm H u v = bundleForm H v u := by
  unfold bundleForm
  calc
    dotProduct u (H.mulVec v) = dotProduct u (Hᵀ.mulVec v) := by rw [hsym]
    _ = dotProduct (Matrix.vecMul u Hᵀ) v := Matrix.dotProduct_mulVec u Hᵀ v
    _ = dotProduct (H.mulVec u) v := by rw [Matrix.vecMul_transpose]
    _ = dotProduct v (H.mulVec u) := dotProduct_comm _ _

private lemma ra_bundleForm_linear_frame {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (E : Fin r → (Fin r → ℂ)) (Hm : Matrix (Fin r) (Fin r) ℂ)
    (hHm : ∀ k l, Hm k l = bundleForm H (E k) (E l)) (u v : Fin r → ℂ) :
    bundleForm Hm u v = bundleForm H (∑ k, u k • E k) (∑ l, v l • E l) := by
  simp only [bundleForm, dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hHm]
  calc
    (∑ k : Fin r, u k * ∑ l : Fin r, (∑ a : Fin r, E k a * ∑ b : Fin r, H a b * E l b) * v l)
      = ∑ k : Fin r, ∑ l : Fin r, ∑ a : Fin r, ∑ b : Fin r,
          u k * E k a * (H a b * (v l * E l b)) := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        ring
    _ = ∑ a : Fin r, ∑ k : Fin r, ∑ l : Fin r, ∑ b : Fin r,
          u k * E k a * (H a b * (v l * E l b)) := by
        calc
          (∑ k : Fin r, ∑ l : Fin r, ∑ a : Fin r, ∑ b : Fin r,
              u k * E k a * (H a b * (v l * E l b)))
            = ∑ k : Fin r, ∑ a : Fin r, ∑ l : Fin r, ∑ b : Fin r,
                u k * E k a * (H a b * (v l * E l b)) := by
              apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
          _ = ∑ a : Fin r, ∑ k : Fin r, ∑ l : Fin r, ∑ b : Fin r,
                u k * E k a * (H a b * (v l * E l b)) := Finset.sum_comm
    _ = ∑ a : Fin r, (∑ k : Fin r, u k * E k a) *
          (∑ b : Fin r, H a b * ∑ l : Fin r, v l * E l b) := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum, Finset.mul_sum]

private lemma ra_bundleForm_add_right {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (u v w : Fin r → ℂ) :
    bundleForm H u (v + w) = bundleForm H u v + bundleForm H u w := by
  unfold bundleForm
  rw [Matrix.mulVec_add, dotProduct_add]

private lemma ra_bundleForm_add_left {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (u v w : Fin r → ℂ) :
    bundleForm H (u + v) w = bundleForm H u w + bundleForm H v w := by
  unfold bundleForm
  rw [add_dotProduct]

private lemma ra_bundleForm_smul_right {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (c : ℂ) (u v : Fin r → ℂ) :
    bundleForm H u (c • v) = c * bundleForm H u v := by
  unfold bundleForm
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma ra_bundleForm_smul_left {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (c : ℂ) (u v : Fin r → ℂ) :
    bundleForm H (c • u) v = c * bundleForm H u v := by
  unfold bundleForm
  rw [smul_dotProduct, smul_eq_mul]

private lemma ra_rayTheta_linear (A : RARayConn) (ξ : MPt → RARayVec) (x : MPt) :
    (∀ u v, rayTheta A ξ x (u + v) = rayTheta A ξ x u + rayTheta A ξ x v) ∧
    (∀ (c : ℂ) v, rayTheta A ξ x (c • v) = c • rayTheta A ξ x v) ∧
    rayTheta A ξ x 0 = 0 := by
  refine ⟨fun u v => ?_, fun c v => ?_, ?_⟩
  · funext l
    simp only [rayTheta, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp only [rayTheta, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  · funext l
    simp [rayTheta]

private lemma ra_sixFiber_generation {Λ : ℂ} {ι : Type} {S : RayTuple ι}
    (hS : IsRayObjectT Λ S) :
    match S with
    | (_, O, φ, _, _, Q, G, H, I, Y, T) =>
      ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
        (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt),
          IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
          IsRegularNormalAt Λ A ιI ξ Hm x) →
        ∀ᶠ x in 𝓝 (0 : MPt),
          (Matrix.of ![![bundleForm (Hm x) (ιI x) (ιI x), bundleForm (Hm x) (ιI x) (ξ x)],
                       ![bundleForm (Hm x) (ξ x) (ιI x), bundleForm (Hm x) (ξ x) (ξ x)]] =
            scalePlaneGramMatrix Λ) ∧
          LinearIndependent ℂ (raySixFiberBasis A ιI ξ x) ∧
          Submodule.span ℂ (Set.range (raySixFiberBasis A ιI ξ x)) = ⊤ := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  change IsRayObject Λ U O φ α c Q G H I Y T at hS
  intro E A ιI ξ Hm hFr
  obtain ⟨hInc, _, hQuad, _, _, hII, hFiber, _, _⟩ := hS.1
  obtain ⟨hAtlas, _, ⟨W, hW_nhds, hHol⟩, _⟩ := hInc
  filter_upwards [hFr, hW_nhds] with x ⟨hFrame, hRN⟩ hxW
  obtain ⟨i₀, hi₀_ev, _⟩ := hHol false false (x, (0, 0)) ⟨hxW, mem_univ _⟩
  have hi₀ : AtlasInChart O (Q x false false (0, 0)) i₀ := hi₀_ev.self_of_nhds
  let y := atlasCoord φ (Q x false false (0, 0)) i₀
  have hy_U : y ∈ U i₀ := by
    have h1 := hAtlas.2.2.2.2.1 (Q x false false (0, 0)).1 i₀ hi₀
    exact (hAtlas.2.1 i₀ (Q x false false (0, 0)).1).2 h1
  obtain ⟨_, _, hI_eval, ⟨t, hX_eval⟩, hHm_eval, _⟩ := hFrame.2.2.2 false false (0, 0) i₀ hi₀
  have hsym := (hQuad.2.1 i₀ y hy_U).1
  have hlin := ra_bundleForm_linear_frame (H i₀ y) (fun k => E x k false false (0, 0) i₀) (Hm x)
    hHm_eval
  have hH_II : bundleForm (Hm x) (ιI x) (ιI x) = -Λ / 3 := by
    rw [hlin, ← hI_eval]
    exact hII i₀ y hy_U
  have hH_IX : bundleForm (Hm x) (ιI x) (ξ x) = 1 := by
    rw [hlin, ← hI_eval, hX_eval, ra_bundleForm_add_right, ra_bundleForm_smul_right,
      (hFiber i₀ y hy_U).2.2.2.1, (hFiber i₀ y hy_U).2.2.2.2, mul_zero, add_zero]
  have hH_XI : bundleForm (Hm x) (ξ x) (ιI x) = 1 := by
    rw [hlin, ← hI_eval, hX_eval, ra_bundleForm_symm hsym, ra_bundleForm_add_right,
      ra_bundleForm_smul_right, (hFiber i₀ y hy_U).2.2.2.1, (hFiber i₀ y hy_U).2.2.2.2,
      mul_zero, add_zero]
  have hH_XX : bundleForm (Hm x) (ξ x) (ξ x) = 0 := by
    rw [hlin, hX_eval, ra_bundleForm_add_left, ra_bundleForm_add_right, ra_bundleForm_add_right,
      ra_bundleForm_smul_left, ra_bundleForm_smul_right, ra_bundleForm_smul_left,
      ra_bundleForm_smul_right, ra_bundleForm_symm hsym (T i₀ y) (Y i₀ y),
      (hFiber i₀ y hy_U).1, (hFiber i₀ y hy_U).2.1, (hFiber i₀ y hy_U).2.2.1]
    ring
  have hGram :
      Matrix.of ![![bundleForm (Hm x) (ιI x) (ιI x), bundleForm (Hm x) (ιI x) (ξ x)],
                   ![bundleForm (Hm x) (ξ x) (ιI x), bundleForm (Hm x) (ξ x) (ξ x)]] =
        scalePlaneGramMatrix Λ := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [scalePlaneGramMatrix, hH_II, hH_IX, hH_XI, hH_XX]
  have hLI : LinearIndependent ℂ (raySixFiberBasis A ιI ξ x) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hθlin := ra_rayTheta_linear A ξ x
    let v : MPt :=
      coeff 2 • Pi.single ((0, 0) : Index) 1 +
      coeff 3 • Pi.single ((0, 1) : Index) 1 +
      coeff 4 • Pi.single ((1, 0) : Index) 1 +
      coeff 5 • Pi.single ((1, 1) : Index) 1
    have hv_eq : coeff 0 • ιI x + coeff 1 • ξ x + rayTheta A ξ x v = 0 := by
      rw [← hsum]
      simp only [Fin.sum_univ_six, raySixFiberBasis, v, hθlin.1, hθlin.2.1]
      abel
    have hpairX : bundleForm (Hm x) (ξ x) (coeff 0 • ιI x + coeff 1 • ξ x + rayTheta A ξ x v) = 0 := by
      rw [hv_eq]; unfold bundleForm; simp
    rw [ra_bundleForm_add_right, ra_bundleForm_add_right, ra_bundleForm_smul_right,
      ra_bundleForm_smul_right, hH_XI, hH_XX, (hRN.2.1 v).2] at hpairX
    have hc0 : coeff 0 = 0 := by simpa only [mul_one, mul_zero, add_zero] using hpairX
    have hpairI : bundleForm (Hm x) (ιI x) (coeff 0 • ιI x + coeff 1 • ξ x + rayTheta A ξ x v) = 0 := by
      rw [hv_eq]; unfold bundleForm; simp
    rw [ra_bundleForm_add_right, ra_bundleForm_add_right, ra_bundleForm_smul_right,
      ra_bundleForm_smul_right, hH_II, hH_IX, (hRN.2.1 v).1, hc0] at hpairI
    have hc1 : coeff 1 = 0 := by simpa only [zero_mul, zero_add, mul_one, add_zero] using hpairI
    rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add] at hv_eq
    have hv0 : v = 0 := hRN.1 (hv_eq.trans hθlin.2.2.symm)
    have hc2 : coeff 2 = 0 := by
      have h := congrFun hv0 (0, 0); simp [v] at h; exact h
    have hc3 : coeff 3 = 0 := by
      have h := congrFun hv0 (0, 1); simp [v] at h; exact h
    have hc4 : coeff 4 = 0 := by
      have h := congrFun hv0 (1, 0); simp [v] at h; exact h
    have hc5 : coeff 5 = 0 := by
      have h := congrFun hv0 (1, 1); simp [v] at h; exact h
    intro k
    fin_cases k <;> assumption
  have hSpan : Submodule.span ℂ (Set.range (raySixFiberBasis A ιI ξ x)) = ⊤ := by
    have hcard : Fintype.card (Fin 6) = Module.finrank ℂ (Fin 6 → ℂ) := by simp
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank hLI hcard).span_eq
  exact ⟨hGram, hLI, hSpan⟩

private lemma ra_mulVec_single_one {m n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] (M : Matrix m n R) (i : m) (j : n) :
    M.mulVec (Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma ra_toMatrix'_toLin' {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommSemiring R] (M : Matrix m m R) :
    LinearMap.toMatrix' (Matrix.toLin' M) = M := by
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.toLin'_apply, ra_mulVec_single_one]

private lemma ra_jacobian_id (x : Point) : jacobian id x = 1 := by
  unfold jacobian
  rw [fderiv_id]
  exact LinearMap.toMatrix'_id

private lemma ra_pullback_id (h : MetricField) (x : Point) : pullback id h =ᶠ[𝓝 x] h := by
  refine Eventually.of_forall fun y => ?_
  unfold pullback
  rw [ra_jacobian_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

private lemma ra_jacobian_comp {F G : Point → Point} {x : Point}
    (hF : DifferentiableAt ℂ F (G x)) (hG : DifferentiableAt ℂ G x) :
    jacobian (fun y => F (G y)) x = jacobian F (G x) * jacobian G x := by
  unfold jacobian
  have hd : fderiv ℂ (fun y => F (G y)) x = (fderiv ℂ F (G x)).comp (fderiv ℂ G x) :=
    (hF.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  rw [hd]
  exact LinearMap.toMatrix'_comp (fderiv ℂ F (G x)).toLinearMap (fderiv ℂ G x).toLinearMap

private lemma ra_pullback_comp {F G : Point → Point} {h : MetricField} {x : Point}
    (hF : DifferentiableAt ℂ F (G x)) (hG : DifferentiableAt ℂ G x) :
    pullback (fun y => F (G y)) h x = pullback G (pullback F h) x := by
  unfold pullback
  rw [ra_jacobian_comp hF hG, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma ra_movingP81_of_prop81_id {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ}
    {V₁ : ι → Set (Fin 5 → ℂ)} {Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V₂ : κ → Set (Fin 5 → ℂ)} {Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {V' : κ → Set (Fin 5 → ℂ)}
    {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    {B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {i : ι} {j : κ} {C : P81SourceComparison}
    (hP : IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ (id, V, V', f, f', B) i j C) :
    IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ (id, V, V', f, f', B) i j C := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  exact hP

private lemma ra_rayComparison_congr_base {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ}
    {ψ₁ ψ₂ : MPt → MPt} {V : ι → Set (Fin 5 → ℂ)} {V' : κ → Set (Fin 5 → ℂ)}
    {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    {B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    (hψ : ψ₁ =ᶠ[𝓝 (0 : MPt)] ψ₂) (hAna₂ : AnalyticAt ℂ ψ₂ 0)
    (hCmp : IsRayComparisonT S₁ S₂ (ψ₁, V, V', f, f', B)) :
    IsRayComparisonT S₁ S₂ (ψ₂, V, V', f, f', B) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hCmp
  refine ⟨hAna₂, hψ.self_of_nhds.symm.trans h2, h3.congr_of_eventuallyEq hψ.symm,
    h4, h5, h6, h7, h8, h9, h10, ?_, h12, h13, h14⟩
  filter_upwards [h11, hψ] with x hx hxeq
  simpa only [← hxeq] using hx

private lemma ra_prop81_congr_base {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ}
    {V₁ : ι → Set (Fin 5 → ℂ)} {Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V₂ : κ → Set (Fin 5 → ℂ)} {Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {ψ₁ ψ₂ : MPt → MPt} {V : ι → Set (Fin 5 → ℂ)} {V' : κ → Set (Fin 5 → ℂ)}
    {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    {B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {i : ι} {j : κ} {C : P81SourceComparison}
    (hψ : ψ₁ =ᶠ[𝓝 (0 : MPt)] ψ₂)
    (hP : IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ (ψ₁, V, V', f, f', B) i j C) :
    IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ (ψ₂, V, V', f, f', B) i j C := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1, h2, h3, ?_⟩
  intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
  filter_upwards [h4 E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂, hψ] with x hx hxeq
  simpa only [← hxeq] using hx

/-! ### Part 2c & 2d: Physical Hom Bijections (`Equiv`), 6D Vertical Rigidity, Prop 8.1 Lifts, and Central Arrow -/

private lemma ra_part2c_i
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {ι κ : Type} (hι : Fintype ι) (hκ : Fintype κ)
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    {g₁ g₂ : MetricField} (hg₁ : RayRecoversT S₁ g₁) (hg₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ₂)
    {h : RayHom ι κ} {A : FullSpinGroup.Spin}
    (hCmp : IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h A) :
    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.1 A ∧
    ∃! p : Point × FullSpinGroup.Spin,
      p.1 ∈ Metric.ball (0 : Point) ρ' ∧
      IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁) ∧
      h.1 0 = φ₂ p.1 ∧ p.2 = A := by
  have hMark₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι hι S₁ hS₁ g₁ hg₁).1
  have hMark₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ κ hκ S₂ hS₂ g₂ hg₂).1
  obtain ⟨⟨hψ_ana, hψ_ball, hψ_inv, hψ_d⟩, hCmp_id⟩ := (hPull.2.1 ι κ S₁ S₂ ρ' E₂ φ₂ ψ₂ h A).mp hCmp
  have hPb := hAdm.2 h.1 A hψ_ana (Metric.ball_subset_ball hρ'le hψ_ball) hψ_inv hψ_d
  have hFixIso : IsFixedMarkIsometryVia id g₁ (pullback h.1 g₂) :=
    ((hRec Λ ι hι S₁ hS₁).2.2 κ hκ (rayBasePullback h.1 S₂) hPb.1 g₁ (pullback h.1 g₂) hg₁ hPb.2).1 _ hCmp_id
  have hpb_eq : pullback h.1 g₂ =ᶠ[𝓝 (0 : Point)] g₁ :=
    (ra_pullback_id (pullback h.1 g₂) 0).symm.trans hFixIso.2.2.2
  have hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.1 A :=
    ⟨hψ_ana, hψ_ball, hψ_inv, hψ_d, hpb_eq⟩
  obtain ⟨hNorm₂, hRad₂, hφ₂_ana, hφ₂_0, hφ₂_d, hψ₂_ana, hψ₂_0, hψ₂_d, hψφ₂, hφψ₂, hball₂⟩ := hAdm.1
  have hNorm' : IsMarkedNormalEinsteinOn Λ hN₂ ρ' :=
    ⟨hρ'pos, hNorm₂.2.1, fun x hx => hNorm₂.2.2 x (Metric.ball_subset_ball hρ'le hx)⟩
  have hRad' : IsRadialFrameOn hN₂ ρ' E₂ :=
    ⟨hRad₂.1, fun x hx => hRad₂.2 x (Metric.ball_subset_ball hρ'le hx)⟩
  have hGen2 := hGen.2.1 Λ g₁ g₂ hMark₁ hMark₂ hN₂ ρ' E₂ φ₂ ψ₂ hNorm' hRad'
    hφ₂_ana hφ₂_0 hφ₂_d hψ₂_ana hψ₂_0 hψ₂_d hψφ₂ hφψ₂
    (fun x hx => hball₂ x (Metric.ball_subset_ball hρ'le hx))
  exact ⟨hIso, hGen2.2.1 h.1 A hIso.1 hIso.2.1 hIso.2.2.1 hIso.2.2.2.1 hIso.2.2.2.2⟩

private lemma ra_part2c_ii_ray
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    {Λ : ℂ} {ι κ : Type} (hι : Fintype ι) (hκ : Fintype κ)
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} (hS₁ : IsRayObjectT Λ S₁)
    {g₁ g₂ : MetricField} (hg₁ : RayRecoversT S₁ g₁)
    {hN₂ : MetricField} {ρ₂ ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) (hρ'le : ρ' ≤ ρ₂)
    {h₁ h₂ : RayHom ι κ} {A₁ A₂ : FullSpinGroup.Spin}
    (hCmp₁ : IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h₁ A₁)
    (hCmp₂ : IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h₂ A₂)
    (hψ_eq : h₁.1 =ᶠ[𝓝 (0 : Point)] h₂.1) (hA_eq : A₁ = A₂) :
    RayPhysicalComparisonGermEq S₁ S₂ (h₁, A₁) (h₂, A₂) := by
  obtain ⟨⟨hψ₁_ana, hψ₁_ball, hψ₁_inv, hψ₁_d⟩, hC₁⟩ := (hPull.2.1 ι κ S₁ S₂ ρ' E₂ φ₂ ψ₂ h₁ A₁).mp hCmp₁
  obtain ⟨_, hC₂⟩ := (hPull.2.1 ι κ S₁ S₂ ρ' E₂ φ₂ ψ₂ h₂ A₂).mp hCmp₂
  have hPb₁ := hAdm.2 h₁.1 A₁ hψ₁_ana (Metric.ball_subset_ball hρ'le hψ₁_ball) hψ₁_inv hψ₁_d
  rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  have hQ_eq : (fun x => Q₂ (h₂.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => Q₂ (h₁.1 x)) :=
    hψ_eq.symm.mono fun x hx => by dsimp only; rw [hx]
  have hC₂' : IsRayComparisonT S₁ (rayBasePullback h₁.1 (U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂))
      (id, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2.1, h₂.2.2.2.2.2) := by
    rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
    exact hPull.2.2.2.2.2.2.2.1 ι κ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁
      U₂ O₂ φ₂' α₂ c₂ _ _ G₂ H₂ I₂ Y₂ T₂ _ hQ_eq hC₂
  have hGerm := ((hRec Λ ι hι S₁ hS₁).2.2 κ hκ _ hPb₁.1 g₁ (pullback h₁.1 g₂) hg₁ hPb₁.2).2.2
    (id, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2.1, h₁.2.2.2.2.2)
    (id, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2.1, h₂.2.2.2.2.2) hC₁ hC₂' EventuallyEq.rfl
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases h₁ with ⟨ψ₁, V₁, V₁', f₁, f₁', B₁⟩
  rcases h₂ with ⟨ψ₂', V₂, V₂', f₂, f₂', B₂⟩
  exact ⟨⟨hψ_eq, hGerm.2⟩, hA_eq⟩

private lemma ra_part2c_ii_aff
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    {Λ : ℂ} {ι κ : Type} (hι : Fintype ι) (hκ : Fintype κ)
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} (hS₁ : IsRayObjectT Λ S₁)
    {g₁ g₂ : MetricField} (hg₁ : RayRecoversT S₁ g₁)
    {hN₂ : MetricField} {ρ₂ ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) (hρ'le : ρ' ≤ ρ₂)
    {D₁ D₂ : AffinePhysicalArrowData ι κ}
    (hD₁ : IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D₁)
    (hD₂ : IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D₂)
    (hψ_eq : D₁.rayHom.1 =ᶠ[𝓝 (0 : Point)] D₂.rayHom.1) (hA_eq : D₁.spin = D₂.spin) :
    AffinePhysicalArrowGermEq S₁ S₂ D₁ D₂ := by
  have hRayGerm := ra_part2c_ii_ray hPull hRec hι hκ hS₁ hg₁ hAdm hρ'le hD₁.1 hD₂.1 hψ_eq hA_eq
  obtain ⟨⟨hψ₁_ana, hψ₁_ball, hψ₁_inv, hψ₁_d⟩, hC₁⟩ :=
    (hPull.2.1 ι κ S₁ S₂ ρ' E₂ φ₂ ψ₂ D₁.rayHom D₁.spin).mp hD₁.1
  obtain ⟨⟨hψ₂_ana, hψ₂_ball, hψ₂_inv, hψ₂_d⟩, hC₂⟩ :=
    (hPull.2.1 ι κ S₁ S₂ ρ' E₂ φ₂ ψ₂ D₂.rayHom D₂.spin).mp hD₂.1
  have hPb₁ := hAdm.2 D₁.rayHom.1 D₁.spin hψ₁_ana (Metric.ball_subset_ball hρ'le hψ₁_ball) hψ₁_inv hψ₁_d
  have hPb₂ := hAdm.2 D₂.rayHom.1 D₂.spin hψ₂_ana (Metric.ball_subset_ball hρ'le hψ₂_ball) hψ₂_inv hψ₂_d
  have hdet₁ : (jacobian D₁.rayHom.1 0).det ≠ 0 :=
    hPull.2.2.2.2.2.2.1 Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm.1 _ _ (Metric.ball_subset_ball hρ'le hψ₁_ball) hψ₁_d
  have hdet₂ : (jacobian D₂.rayHom.1 0).det ≠ 0 :=
    hPull.2.2.2.2.2.2.1 Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm.1 _ _ (Metric.ball_subset_ball hρ'le hψ₂_ball) hψ₂_d
  have hCal₁ : IsContactDualTranslation (rayBasePullback D₁.rayHom.1 S₂) D₁.V₂ D₁.Tcal₂ :=
    (hPull.2.2.1.1 Λ κ S₂ D₁.rayHom.1 D₁.V₂ D₁.Tcal₂ hψ₁_ana hdet₁ hPb₁.1).mp hD₁.2.2.1
  have hCal₂_pb2 : IsContactDualTranslation (rayBasePullback D₂.rayHom.1 S₂) D₂.V₂ D₂.Tcal₂ :=
    (hPull.2.2.1.1 Λ κ S₂ D₂.rayHom.1 D₂.V₂ D₂.Tcal₂ hψ₂_ana hdet₂ hPb₂.1).mp hD₂.2.2.1
  rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  let S₁' : RayTuple ι := (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
  let S₂' : RayTuple κ := (U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂)
  have hQ_eq : (fun x => Q₂ (D₂.rayHom.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => Q₂ (D₁.rayHom.1 x)) :=
    hψ_eq.symm.mono fun x hx => by dsimp only; rw [hx]
  have hC₂' : IsRayComparisonT S₁' (rayBasePullback D₁.rayHom.1 S₂')
      (id, D₂.rayHom.2.1, D₂.rayHom.2.2.1, D₂.rayHom.2.2.2.1, D₂.rayHom.2.2.2.2.1, D₂.rayHom.2.2.2.2.2) :=
    hPull.2.2.2.2.2.2.2.1 ι κ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁
      U₂ O₂ φ₂' α₂ c₂ _ _ G₂ H₂ I₂ Y₂ T₂ _ hQ_eq hC₂
  have hCal₂ : IsContactDualTranslation (rayBasePullback D₁.rayHom.1 S₂') D₂.V₂ D₂.Tcal₂ :=
    hPull.2.2.2.2.2.2.2.2.1 κ U₂ O₂ φ₂' α₂ c₂ _ _ G₂ H₂ I₂ Y₂ T₂ D₂.V₂ D₂.Tcal₂ hQ_eq hCal₂_pb2
  refine ⟨hRayGerm, ?_⟩
  intro a b z₀ i j hi y₀ C₁ C₂ hsrc₁ hsrc₂
  have hM₁ := (hD₁.2.2.2.2 a b z₀ i j hi).2 hsrc₁
  have hM₂ := (hD₂.2.2.2.2 a b z₀ i j hi).2 hsrc₂
  have hP₁ := (hPull.2.2.1.2 Λ ι κ S₁' S₂' D₁.V₁ D₁.Tcal₁ D₁.V₂ D₁.Tcal₂ D₁.rayHom i j C₁
    hψ₁_ana hdet₁ hPb₁.1).mp hM₁
  have hP₂_pb2 := (hPull.2.2.1.2 Λ ι κ S₁' S₂' D₂.V₁ D₂.Tcal₁ D₂.V₂ D₂.Tcal₂ D₂.rayHom i j C₂
    hψ₂_ana hdet₂ hPb₂.1).mp hM₂
  have hP₂ := hPull.2.2.2.2.2.2.2.2.2 ι κ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁
    U₂ O₂ φ₂' α₂ c₂ _ _ G₂ H₂ I₂ Y₂ T₂ D₂.V₁ D₂.Tcal₁ D₂.V₂ D₂.Tcal₂ _ i j C₂
    analyticAt_id rfl hQ_eq hP₂_pb2
  exact hP81.2.2.2.1 Λ ι κ hι hκ _ _ _ _ hS₁ hPb₁.1 hC₁ hC₂' EventuallyEq.rfl
    D₁.V₁ D₂.V₁ D₁.Tcal₁ D₂.Tcal₁ D₁.V₂ D₂.V₂ D₁.Tcal₂ D₂.Tcal₂
    hD₁.2.1 hD₂.2.1 hCal₁ hCal₂ a b z₀ i j C₁ C₂ hi hsrc₁ hsrc₂ hP₁ hP₂

private lemma ra_part2c_iii
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hReadout : T_8_3_record_flow_readout_v1)
    {Λ : ℂ} {ι κ : Type} (hι : Fintype ι) (hκ : Fintype κ)
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    {g₁ g₂ : MetricField} (hg₁ : RayRecoversT S₁ g₁) (hg₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ₂)
    (a : Point) (A : FullSpinGroup.Spin)
    (ha : a ∈ Metric.ball (0 : Point) ρ')
    (hSrc : IsSourceArrow Λ (germRecordPair Λ g₂) a A (germRecordPair Λ g₁)) :
    ∃ D : AffinePhysicalArrowData ι κ,
      IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D ∧
      D.spin = A ∧ D.rayHom.1 0 = φ₂ a ∧
      match S₁, S₂, D.rayHom with
      | (_, O₁, φ₁, _, _, Q₁, _, H₁, I₁, _, _),
        (_, O₂, φ₂', _, _, _, _, H₂, I₂, _, _),
        (_, V, V', f, _, _) =>
        ∀ (ab₁ ab₂ : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
          AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i →
          let y₀ := atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i
          y₀ ∈ V i → y₀ ∈ D.V₁ i →
          AtlasInChart O₂ (f (i, y₀)) j →
          atlasCoord φ₂' (f (i, y₀)) j ∈ V' j →
          atlasCoord φ₂' (f (i, y₀)) j ∈ D.V₂ j →
          let C := D.chartAff ab₁ ab₂ z₀ i j
          (∀ y ∈ C.ray.source,
            bundleForm (H₁ i y) (I₁ i y) (I₁ i y) = -Λ / 3 ∧
            bundleForm (H₂ j (C.ray y)) (I₂ j (C.ray y)) (I₂ j (C.ray y)) = -Λ / 3) ∧
          ∀ r₀ : ℂ, r₀ ^ 2 = C.unit y₀ →
            ∃ r : P81RayChart → ℂ, AnalyticAt ℂ r y₀ ∧ r y₀ = r₀ ∧
              (∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = C.unit z) ∧
              ∀ s : P81RayChart → ℂ, ContinuousAt s y₀ → s y₀ = r₀ →
                (∀ᶠ z in 𝓝 y₀, s z ^ 2 = C.unit z) → s =ᶠ[𝓝 y₀] r := by
  classical
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  let S₁' : RayTuple ι := (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
  let S₂' : RayTuple κ := (U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂)
  have hMark₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι hι S₁' hS₁ g₁ hg₁).1
  have hMark₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ κ hκ S₂' hS₂ g₂ hg₂).1
  obtain ⟨hNorm₂, hRad₂, hφ₂_ana, hφ₂_0, hφ₂_d, hψ₂_ana, hψ₂_0, hψ₂_d, hψφ₂, hφψ₂, hball₂⟩ := hAdm.1
  have hNorm' : IsMarkedNormalEinsteinOn Λ hN₂ ρ' :=
    ⟨hρ'pos, hNorm₂.2.1, fun x hx => hNorm₂.2.2 x (Metric.ball_subset_ball hρ'le hx)⟩
  have hRad' : IsRadialFrameOn hN₂ ρ' E₂ :=
    ⟨hRad₂.1, fun x hx => hRad₂.2 x (Metric.ball_subset_ball hρ'le hx)⟩
  have hGen2 := hGen.2.1 Λ g₁ g₂ hMark₁ hMark₂ hN₂ ρ' E₂ φ₂ ψ₂ hNorm' hRad'
    hφ₂_ana hφ₂_0 hφ₂_d hψ₂_ana hψ₂_0 hψ₂_d hψφ₂ hφψ₂
    (fun x hx => hball₂ x (Metric.ball_subset_ball hρ'le hx))
  obtain ⟨F, ⟨hF_ana, hF_ball, hF_inv, hF_d, hF_pb⟩, hF_0, _⟩ := hGen2.1 (a, A) ha hSrc
  have hPb := hAdm.2 F A hF_ana (Metric.ball_subset_ball hρ'le hF_ball) hF_inv hF_d
  have hRecEq : germRecordPair Λ g₁ = germRecordPair Λ (pullback F g₂) :=
    hReadout.2.2.2.2.2.2.2.1 Λ g₁ (pullback F g₂) hF_pb.symm
  have hPlusEq : germPlusRecord Λ g₁ = germPlusRecord Λ (pullback F g₂) := by
    funext r; exact congrArg Prod.fst (congrFun hRecEq r)
  have hMinusEq : germMinusRecord Λ g₁ = germMinusRecord Λ (pullback F g₂) := by
    funext r; exact congrArg Prod.snd (congrFun hRecEq r)
  obtain ⟨χ₁, ψ₁, χ₂, ψ₂', h_pb, V₁, Tcal₁, V₂, Tcal₂,
    _, _, _, hUniqIso, hCmp_pb, hBase_pb, hCal₁, hCal₂_pb, hP81_charts⟩ :=
    hP81.1 Λ ι κ hι hκ S₁' (rayBasePullback F S₂') hS₁ hPb.1 g₁ (pullback F g₂)
      hg₁ hPb.2 hPlusEq hMinusEq
  rcases h_pb with ⟨ψ_pb, V, V', f, f', B⟩
  have hIdIso : IsFixedMarkIsometryVia id g₁ (pullback F g₂) :=
    ⟨analyticAt_id, rfl, hasFDerivAt_id 0, (ra_pullback_id (pullback F g₂) 0).trans hF_pb⟩
  have hBase_id : ψ_pb =ᶠ[𝓝 (0 : MPt)] id := hBase_pb.trans (hUniqIso id hIdIso).symm
  have hCmp_id : IsRayComparisonT S₁' (rayBasePullback F S₂') (id, V, V', f, f', B) :=
    ra_rayComparison_congr_base hBase_id analyticAt_id hCmp_pb
  let h_mov : RayHom ι κ := (F, V, V', f, f', B)
  have hMov_cmp : IsRayPhysicalComparison S₁' S₂' ρ' E₂ φ₂ ψ₂ h_mov A :=
    (hPull.2.1 ι κ S₁' S₂' ρ' E₂ φ₂ ψ₂ h_mov A).mpr ⟨⟨hF_ana, hF_ball, hF_inv, hF_d⟩, hCmp_id⟩
  have hdetF : (jacobian F 0).det ≠ 0 :=
    hPull.2.2.2.2.2.2.1 Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm.1 F A (Metric.ball_subset_ball hρ'le hF_ball) hF_d
  have hCal₂ : IsContactDualTranslationAt S₂' (F 0) V₂ Tcal₂ :=
    (hPull.2.2.1.1 Λ κ S₂' F V₂ Tcal₂ hF_ana hdetF hPb.1).mpr hCal₂_pb
  obtain ⟨_, _, hCov, hCharts⟩ := hP81_charts
  let chartAff : Bool → Bool → (ℂ × ℂ) → ι → κ → P81SourceComparison :=
    fun ab₁ ab₂ z₀ i j =>
      if hCond : AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i ∧
          atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V i ∧
          atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V₁ i ∧
          AtlasInChart O₂ (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∧
          atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V' j ∧
          atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V₂ j then
        Classical.choose (hCharts ab₁ ab₂ z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
          hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2)
      else
        P81SourceComparison.identity ∅ isOpen_empty
  let D : AffinePhysicalArrowData ι κ :=
    { rayHom := h_mov, spin := A, V₁ := V₁, Tcal₁ := Tcal₁, V₂ := V₂, Tcal₂ := Tcal₂,
      chartAff := chartAff }
  refine ⟨D, ⟨hMov_cmp, hCal₁, hCal₂, hCov, ?_⟩, rfl, hF_0, ?_⟩
  · intro ab₁ ab₂ z₀ i j hi y₀ C
    constructor
    · intro hVi hV₁i hj hV'j hV₂j
      have hCond : AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i ∧
          atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V i ∧
          atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V₁ i ∧
          AtlasInChart O₂ (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∧
          atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V' j ∧
          atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V₂ j :=
        ⟨hi, hVi, hV₁i, hj, hV'j, hV₂j⟩
      have hC_eq : C = Classical.choose (hCharts ab₁ ab₂ z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
          hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2) := by
        dsimp only [C, D, chartAff]
        exact dite_eq_left_of_eq_true (eq_true hCond)
      rw [hC_eq]
      exact (Classical.choose_spec (hCharts ab₁ ab₂ z₀ i j hi hVi hV₁i hj hV'j hV₂j)).1
    · intro hsrc
      by_cases hCond : AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i ∧
          atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V i ∧
          atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V₁ i ∧
          AtlasInChart O₂ (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∧
          atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V' j ∧
          atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V₂ j
      · have hC_eq : C = Classical.choose (hCharts ab₁ ab₂ z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
            hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2) := by
          dsimp only [C, D, chartAff]
          exact dite_eq_left_of_eq_true (eq_true hCond)
        have hspec := Classical.choose_spec (hCharts ab₁ ab₂ z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
          hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2)
        have hP_id := ra_prop81_congr_base hBase_id hspec.2.1
        rw [hC_eq]
        exact (hPull.2.2.1.2 Λ ι κ S₁' S₂' V₁ Tcal₁ V₂ Tcal₂ h_mov i j _
          hF_ana hdetF hPb.1).mpr hP_id
      · have hC_eq : C = P81SourceComparison.identity ∅ isOpen_empty := by
          dsimp only [C, D, chartAff]
          exact dite_eq_right_of_eq_false (eq_false hCond)
        rw [hC_eq] at hsrc
        exact False.elim hsrc
  · intro ab₁ ab₂ z₀ i j hi y₀ hVi hV₁i hj hV'j hV₂j C
    have hCond : AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i ∧
        atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V i ∧
        atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i ∈ V₁ i ∧
        AtlasInChart O₂ (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∧
        atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V' j ∧
        atlasCoord φ₂' (f (i, atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i)) j ∈ V₂ j :=
      ⟨hi, hVi, hV₁i, hj, hV'j, hV₂j⟩
    have hC_eq : C = Classical.choose (hCharts ab₁ ab₂ z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
        hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2) := by
      dsimp only [C, D, chartAff]
      exact dite_eq_left_of_eq_true (eq_true hCond)
    rw [hC_eq]
    exact (Classical.choose_spec (hCharts ab₁ ab₂ z₀ i j hi hVi hV₁i hj hV'j hV₂j)).2.2

private lemma ra_part2c_iv
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hReadout : T_8_3_record_flow_readout_v1)
    {Λ : ℂ} {ι κ : Type} (hι : Fintype ι) (hκ : Fintype κ)
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    {g₁ g₂ : MetricField} (hg₁ : RayRecoversT S₁ g₁) (hg₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ₂) :
    let Src := {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρ' ∧
        IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
    let Met := {q : (Point → Point) × FullSpinGroup.Spin //
        IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
    let Ray := {q : RayHom ι κ × FullSpinGroup.Spin //
        IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
    let Aff := {D : AffinePhysicalArrowData ι κ //
        IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
    let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
    let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
    let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
    ∃ (eSrcMet : Src ≃ QMet) (eSrcRay : Src ≃ QRay) (eSrcAff : Src ≃ QAff)
      (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
      (∀ q : Met, (eSrcMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
      (∀ q : Ray, (eSrcRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
      (∀ D : Aff, (eSrcAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
      (∀ D : Aff, eRayAff.symm (Quot.mk _ D) =
        Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩) ∧
      (∀ p : Src, eMetRay (eSrcMet p) = eSrcRay p) ∧
      (∀ p : Src, eRayAff (eSrcRay p) = eSrcAff p) := by
  classical
  intro Src Met Ray Aff QMet QRay QAff
  have hMark₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι hι S₁ hS₁ g₁ hg₁).1
  have hMark₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ κ hκ S₂ hS₂ g₂ hg₂).1
  obtain ⟨hNorm₂, hRad₂, hφ₂_ana, hφ₂_0, hφ₂_d, hψ₂_ana, hψ₂_0, hψ₂_d, hψφ₂, hφψ₂, hball₂⟩ := hAdm.1
  have hNorm' : IsMarkedNormalEinsteinOn Λ hN₂ ρ' :=
    ⟨hρ'pos, hNorm₂.2.1, fun x hx => hNorm₂.2.2 x (Metric.ball_subset_ball hρ'le hx)⟩
  have hRad' : IsRadialFrameOn hN₂ ρ' E₂ :=
    ⟨hRad₂.1, fun x hx => hRad₂.2 x (Metric.ball_subset_ball hρ'le hx)⟩
  have hGen2 := hGen.2.1 Λ g₁ g₂ hMark₁ hMark₂ hN₂ ρ' E₂ φ₂ ψ₂ hNorm' hRad'
    hφ₂_ana hφ₂_0 hφ₂_d hψ₂_ana hψ₂_0 hψ₂_d hψφ₂ hφψ₂
    (fun x hx => hball₂ x (Metric.ball_subset_ball hρ'le hx))
  obtain ⟨eSrcMet, heSrcMet⟩ := hGen2.2.2
  have hRayToMet : ∀ q : Ray, IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1.1.1 q.1.2 :=
    fun q => (ra_part2c_i hPull hRec hP81 hGen hι hκ hS₁ hS₂ hg₁ hg₂ hAdm hρ'pos hρ'le q.2).1
  have hMetUniq : ∀ (q₁ q₂ : Met),
      ψ₂ (q₁.1.1 0) = ψ₂ (q₂.1.1 0) → q₁.1.2 = q₂.1.2 →
      q₁.1.1 =ᶠ[𝓝 (0 : Point)] q₂.1.1 := by
    intro q₁ q₂ hpt hsp
    let p := eSrcMet.symm (Quot.mk _ q₁)
    have hp1 : p.1 = (ψ₂ (q₁.1.1 0), q₁.1.2) := heSrcMet q₁
    obtain ⟨F, _, _, hFuniq⟩ := hGen2.1 p.1 p.2.1 p.2.2
    have hq1_0 : q₁.1.1 0 = φ₂ p.1.1 := by rw [hp1]; exact q₁.2.2.2.1.symm
    have hq2_0 : q₂.1.1 0 = φ₂ p.1.1 := by rw [hp1, hpt]; exact q₂.2.2.2.1.symm
    have hsp1 : p.1.2 = q₁.1.2 := by rw [hp1]
    have hsp2 : p.1.2 = q₂.1.2 := by rw [hp1, hsp]
    have hg1 := hFuniq q₁.1.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2.1
      (by rw [hsp1]; exact q₁.2.2.2.2.1) q₁.2.2.2.2.2 hq1_0
    have hg2 := hFuniq q₂.1.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2.1
      (by rw [hsp2]; exact q₂.2.2.2.2.1) q₂.2.2.2.2.2 hq2_0
    exact hg1.1.trans hg2.1.symm
  let liftAff (p : Src) : Aff :=
    let hex := ra_part2c_iii hPull hP81 hGen hReadout hι hκ hS₁ hS₂ hg₁ hg₂ hAdm
      hρ'pos hρ'le p.1.1 p.1.2 p.2.1 p.2.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  have hlift_spin (p : Src) : (liftAff p).1.spin = p.1.2 :=
    (Classical.choose_spec (ra_part2c_iii hPull hP81 hGen hReadout hι hκ hS₁ hS₂ hg₁ hg₂
      hAdm hρ'pos hρ'le p.1.1 p.1.2 p.2.1 p.2.2)).2.1
  have hlift_base (p : Src) : (liftAff p).1.rayHom.1 0 = φ₂ p.1.1 :=
    (Classical.choose_spec (ra_part2c_iii hPull hP81 hGen hReadout hι hκ hS₁ hS₂ hg₁ hg₂
      hAdm hρ'pos hρ'le p.1.1 p.1.2 p.2.1 p.2.2)).2.2.1
  let toSrcRay : QRay → Src :=
    Quot.lift (fun q : Ray => eSrcMet.symm (Quot.mk _ ⟨(q.1.1.1, q.1.2), hRayToMet q⟩))
      (fun q₁ q₂ hrel => congrArg eSrcMet.symm (Quot.sound ⟨hrel.1.1, hrel.2⟩))
  let fromSrcRay : Src → QRay :=
    fun p => Quot.mk _ ⟨((liftAff p).1.rayHom, (liftAff p).1.spin), (liftAff p).2.1⟩
  let toSrcAff : QAff → Src :=
    Quot.lift (fun D : Aff => toSrcRay (Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩))
      (fun D₁ D₂ hrel => congrArg toSrcRay (Quot.sound hrel.1))
  let fromSrcAff : Src → QAff := fun p => Quot.mk _ (liftAff p)
  have htoSrcRay_mk : ∀ q : Ray, (toSrcRay (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2) :=
    fun q => heSrcMet ⟨(q.1.1.1, q.1.2), hRayToMet q⟩
  have htoSrcAff_mk : ∀ D : Aff, (toSrcAff (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin) :=
    fun D => htoSrcRay_mk ⟨(D.1.rayHom, D.1.spin), D.2.1⟩
  have hLeftRay : Function.LeftInverse toSrcRay fromSrcRay := by
    intro p
    apply Subtype.ext
    rw [htoSrcRay_mk]
    apply Prod.ext
    · change ψ₂ ((liftAff p).1.rayHom.1 0) = p.1.1
      rw [hlift_base p, (hball₂ p.1.1 (Metric.ball_subset_ball hρ'le p.2.1)).2.2.1]
    · exact hlift_spin p
  have hRightRay : Function.RightInverse toSrcRay fromSrcRay := by
    refine Quot.ind fun q => ?_
    let p := toSrcRay (Quot.mk _ q)
    have hp1 : p.1 = (ψ₂ (q.1.1.1 0), q.1.2) := htoSrcRay_mk q
    have hpt : ψ₂ ((liftAff p).1.rayHom.1 0) = ψ₂ (q.1.1.1 0) := by
      rw [hlift_base p, (hball₂ p.1.1 (Metric.ball_subset_ball hρ'le p.2.1)).2.2.1, hp1]
    have hsp : (liftAff p).1.spin = q.1.2 := by rw [hlift_spin p, hp1]
    have hψ_eq := hMetUniq
      ⟨((liftAff p).1.rayHom.1, (liftAff p).1.spin),
        hRayToMet ⟨((liftAff p).1.rayHom, (liftAff p).1.spin), (liftAff p).2.1⟩⟩
      ⟨(q.1.1.1, q.1.2), hRayToMet q⟩ hpt hsp
    exact Quot.sound (ra_part2c_ii_ray hPull hRec hι hκ hS₁ hg₁ hAdm hρ'le (liftAff p).2.1 q.2 hψ_eq hsp)
  have hLeftAff : Function.LeftInverse toSrcAff fromSrcAff := by
    intro p
    apply Subtype.ext
    rw [htoSrcAff_mk]
    apply Prod.ext
    · change ψ₂ ((liftAff p).1.rayHom.1 0) = p.1.1
      rw [hlift_base p, (hball₂ p.1.1 (Metric.ball_subset_ball hρ'le p.2.1)).2.2.1]
    · exact hlift_spin p
  have hRightAff : Function.RightInverse toSrcAff fromSrcAff := by
    refine Quot.ind fun D => ?_
    let p := toSrcAff (Quot.mk _ D)
    have hp1 : p.1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin) := htoSrcAff_mk D
    have hpt : ψ₂ ((liftAff p).1.rayHom.1 0) = ψ₂ (D.1.rayHom.1 0) := by
      rw [hlift_base p, (hball₂ p.1.1 (Metric.ball_subset_ball hρ'le p.2.1)).2.2.1, hp1]
    have hsp : (liftAff p).1.spin = D.1.spin := by rw [hlift_spin p, hp1]
    have hψ_eq := hMetUniq
      ⟨((liftAff p).1.rayHom.1, (liftAff p).1.spin),
        hRayToMet ⟨((liftAff p).1.rayHom, (liftAff p).1.spin), (liftAff p).2.1⟩⟩
      ⟨(D.1.rayHom.1, D.1.spin), hRayToMet ⟨(D.1.rayHom, D.1.spin), D.2.1⟩⟩ hpt hsp
    exact Quot.sound (ra_part2c_ii_aff hPull hRec hP81 hι hκ hS₁ hg₁ hAdm hρ'le
      (liftAff p).2 D.2 hψ_eq hsp)
  let eSrcRay : Src ≃ QRay := ⟨fromSrcRay, toSrcRay, hLeftRay, hRightRay⟩
  let eSrcAff : Src ≃ QAff := ⟨fromSrcAff, toSrcAff, hLeftAff, hRightAff⟩
  let eMetRay : QMet ≃ QRay := eSrcMet.symm.trans eSrcRay
  let eRayAff : QRay ≃ QAff := eSrcRay.symm.trans eSrcAff
  refine ⟨eSrcMet, eSrcRay, eSrcAff, eMetRay, eRayAff, heSrcMet, htoSrcRay_mk, htoSrcAff_mk, ?_, ?_, ?_⟩
  · intro D
    change eSrcRay (toSrcAff (Quot.mk _ D)) = Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩
    change eSrcRay (eSrcRay.symm (Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩)) = _
    exact eSrcRay.apply_symm_apply _
  · intro p
    change eSrcRay (eSrcMet.symm (eSrcMet p)) = eSrcRay p
    rw [eSrcMet.symm_apply_apply]
  · intro p
    change eSrcAff (eSrcRay.symm (eSrcRay p)) = eSrcAff p
    rw [eSrcRay.symm_apply_apply]

private lemma ra_part2d
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {κ : Type} (hκ : Fintype κ) {S₂ : RayTuple κ} (hS₂ : IsRayObjectT Λ S₂)
    {g₂ : MetricField} (hg₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    IsRayPhysicalComparison S₂ S₂ ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂) 1 ∧
    IsRayPhysicalComparison S₂ S₂ ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂) FullSpinGroup.central ∧
    ¬ RayPhysicalComparisonGermEq S₂ S₂ (idRayHom S₂, FullSpinGroup.central) (idRayHom S₂, 1) ∧
    ∃ (D_id D_cen : AffinePhysicalArrowData κ κ),
      IsAffinePhysicalSpinArrow S₂ S₂ ρ₂ E₂ φ₂ ψ₂ D_id ∧
      IsAffinePhysicalSpinArrow S₂ S₂ ρ₂ E₂ φ₂ ψ₂ D_cen ∧
      D_id.rayHom = idRayHom S₂ ∧ D_id.spin = 1 ∧
      D_cen.rayHom = idRayHom S₂ ∧ D_cen.spin = FullSpinGroup.central ∧
      ¬ AffinePhysicalArrowGermEq S₂ S₂ D_cen D_id := by
  classical
  rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  let S₂' : RayTuple κ := (U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂)
  have hMark₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ κ hκ S₂' hS₂ g₂ hg₂).1
  obtain ⟨hNorm₂, hRad₂, hφ₂_ana, hφ₂_0, hφ₂_d, hψ₂_ana, hψ₂_0, hψ₂_d, _, _, _⟩ := hAdm.1
  have hCen := hGen.2.2.1 Λ g₂ hMark₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hNorm₂ hRad₂
    hφ₂_ana hφ₂_0 hφ₂_d hψ₂_ana hψ₂_0 hψ₂_d
  have hIdCmp : IsRayComparisonT S₂' S₂' (idRayHom S₂') := hPull.2.2.2.2.1 Λ κ S₂' hS₂
  have hIdPhys : IsRayPhysicalComparison S₂' S₂' ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂') 1 :=
    (hPull.2.1 κ κ S₂' S₂' ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂') 1).mpr
      ⟨⟨hCen.1.1, hCen.1.2.1, hCen.1.2.2.1, hCen.1.2.2.2.1⟩, hIdCmp⟩
  have hCenPhys : IsRayPhysicalComparison S₂' S₂' ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂') FullSpinGroup.central :=
    (hPull.2.1 κ κ S₂' S₂' ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂') FullSpinGroup.central).mpr
      ⟨⟨hCen.2.1.1, hCen.2.1.2.1, hCen.2.1.2.2.1, hCen.2.1.2.2.2.1⟩, hIdCmp⟩
  have hNe : ¬ RayPhysicalComparisonGermEq S₂' S₂' (idRayHom S₂', FullSpinGroup.central) (idRayHom S₂', 1) := by
    intro h
    exact hCen.2.2.2 ⟨EventuallyEq.rfl, h.2⟩
  obtain ⟨V, Tcal, hV_cal, hV_sat⟩ := (hCal.2.1 Λ κ hκ S₂' hS₂).1
  have hCharts := hCal.2.2.2 Λ κ κ hκ hκ S₂' S₂' (idRayHom S₂') hS₂ hS₂ hIdCmp
    V Tcal V Tcal hV_cal hV_cal
  have hAtlas₂ := hS₂.1.1.1
  obtain ⟨W₂, hW₂, hHol₂⟩ := hS₂.1.1.2.2.1
  have hCov : ∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (i j : κ),
      AtlasInChart O₂ (Q₂ 0 a b z₀) i ∧
      let y₀ := atlasCoord φ₂' (Q₂ 0 a b z₀) i
      y₀ ∈ U₂ i ∧ y₀ ∈ V i ∧
      AtlasInChart O₂ (i, y₀) j ∧
      atlasCoord φ₂' (i, y₀) j ∈ U₂ j ∧
      atlasCoord φ₂' (i, y₀) j ∈ V j := by
    intro a b z₀
    obtain ⟨i, hi, _⟩ := hHol₂ a b (0, z₀) ⟨mem_of_mem_nhds hW₂, mem_univ _⟩
    have hin : AtlasInChart O₂ (Q₂ 0 a b z₀) i := hi.self_of_nhds
    let y₀ := atlasCoord φ₂' (Q₂ 0 a b z₀) i
    have hyU : y₀ ∈ U₂ i := (hAtlas₂.2.1 i (Q₂ 0 a b z₀).1).2 (hAtlas₂.2.2.2.2.1 (Q₂ 0 a b z₀).1 i hin)
    have hyV : y₀ ∈ V i := hV_sat a b z₀ i hin
    have hself : AtlasInChart O₂ (i, y₀) i := by
      change y₀ ∈ O₂ i i; rw [(hAtlas₂.2.2.1 i).1]; exact hyU
    have hcoord : atlasCoord φ₂' (i, y₀) i = y₀ := (hAtlas₂.2.2.1 i).2 y₀ hyU
    exact ⟨i, i, hin, hyU, hyV, hself, by rw [hcoord]; exact hyU, by rw [hcoord]; exact hyV⟩
  let chartAff : Bool → Bool → (ℂ × ℂ) → κ → κ → P81SourceComparison :=
    fun a b z₀ i j =>
      if hCond : AtlasInChart O₂ (Q₂ 0 a b z₀) i ∧
          atlasCoord φ₂' (Q₂ 0 a b z₀) i ∈ U₂ i ∧
          atlasCoord φ₂' (Q₂ 0 a b z₀) i ∈ V i ∧
          AtlasInChart O₂ (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∧
          atlasCoord φ₂' (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∈ U₂ j ∧
          atlasCoord φ₂' (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∈ V j then
        Classical.choose (hCharts a b z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
          hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2)
      else
        P81SourceComparison.identity ∅ isOpen_empty
  have hChartProp : ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i j : κ),
      AtlasInChart O₂ (Q₂ 0 a b z₀) i →
      let y₀ := atlasCoord φ₂' (Q₂ 0 a b z₀) i
      let C := chartAff a b z₀ i j
      (y₀ ∈ U₂ i → y₀ ∈ V i → AtlasInChart O₂ (i, y₀) j →
        atlasCoord φ₂' (i, y₀) j ∈ U₂ j → atlasCoord φ₂' (i, y₀) j ∈ V j →
        y₀ ∈ C.ray.source) ∧
      (y₀ ∈ C.ray.source →
        IsMovingProp81ChartComparison S₂' S₂' V Tcal V Tcal (idRayHom S₂') i j C) := by
    intro a b z₀ i j hi y₀ C
    constructor
    · intro h1 h2 h3 h4 h5
      have hCond : AtlasInChart O₂ (Q₂ 0 a b z₀) i ∧
          atlasCoord φ₂' (Q₂ 0 a b z₀) i ∈ U₂ i ∧
          atlasCoord φ₂' (Q₂ 0 a b z₀) i ∈ V i ∧
          AtlasInChart O₂ (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∧
          atlasCoord φ₂' (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∈ U₂ j ∧
          atlasCoord φ₂' (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∈ V j :=
        ⟨hi, h1, h2, h3, h4, h5⟩
      have hC_eq : C = Classical.choose (hCharts a b z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
          hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2) := by
        dsimp only [C, chartAff]
        exact dite_eq_left_of_eq_true (eq_true hCond)
      rw [hC_eq]
      exact (Classical.choose_spec (hCharts a b z₀ i j hi h1 h2 h3 h4 h5)).1
    · intro hsrc
      by_cases hCond : AtlasInChart O₂ (Q₂ 0 a b z₀) i ∧
          atlasCoord φ₂' (Q₂ 0 a b z₀) i ∈ U₂ i ∧
          atlasCoord φ₂' (Q₂ 0 a b z₀) i ∈ V i ∧
          AtlasInChart O₂ (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∧
          atlasCoord φ₂' (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∈ U₂ j ∧
          atlasCoord φ₂' (i, atlasCoord φ₂' (Q₂ 0 a b z₀) i) j ∈ V j
      · have hC_eq : C = Classical.choose (hCharts a b z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
            hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2) := by
          dsimp only [C, chartAff]
          exact dite_eq_left_of_eq_true (eq_true hCond)
        rw [hC_eq]
        exact ra_movingP81_of_prop81_id
          (Classical.choose_spec (hCharts a b z₀ i j hCond.1 hCond.2.1 hCond.2.2.1
            hCond.2.2.2.1 hCond.2.2.2.2.1 hCond.2.2.2.2.2)).2
      · have hC_eq : C = P81SourceComparison.identity ∅ isOpen_empty := by
          dsimp only [C, chartAff]
          exact dite_eq_right_of_eq_false (eq_false hCond)
        rw [hC_eq] at hsrc
        exact False.elim hsrc
  let D_id : AffinePhysicalArrowData κ κ :=
    { rayHom := idRayHom S₂', spin := 1,
      V₁ := V, Tcal₁ := Tcal, V₂ := V, Tcal₂ := Tcal, chartAff := chartAff }
  let D_cen : AffinePhysicalArrowData κ κ :=
    { rayHom := idRayHom S₂', spin := FullSpinGroup.central,
      V₁ := V, Tcal₁ := Tcal, V₂ := V, Tcal₂ := Tcal, chartAff := chartAff }
  refine ⟨hIdPhys, hCenPhys, hNe, D_id, D_cen,
    ⟨hIdPhys, hV_cal, hV_cal, hCov, hChartProp⟩,
    ⟨hCenPhys, hV_cal, hV_cal, hCov, hChartProp⟩, rfl, rfl, rfl, rfl, ?_⟩
  intro hEq
  exact hNe hEq.1

/-! ### Part 3: Source-Dependent Composition, Inverse Law, Contact-Affine Coherence, and Exact `SL_2 × SL_2` Associativity -/

private lemma ra_pullback_congr {F₁ F₂ : Point → Point} {h : MetricField} {x : Point}
    (hF : F₁ =ᶠ[𝓝 x] F₂) : pullback F₁ h =ᶠ[𝓝 x] pullback F₂ h := by
  filter_upwards [hF, eventually_eventually_nhds.mpr hF] with y hy hy_nhds
  unfold pullback jacobian
  rw [hy, Filter.EventuallyEq.fderiv_eq hy_nhds]

private lemma ra_pullback_comp_germ {F G : Point → Point} {h g₁ g₂ : MetricField} {x : Point}
    (hF : AnalyticAt ℂ F (G x)) (hG : AnalyticAt ℂ G x)
    (hp₁ : pullback F h =ᶠ[𝓝 (G x)] g₁) (hp₂ : pullback G g₁ =ᶠ[𝓝 x] g₂) :
    pullback (fun y => F (G y)) h =ᶠ[𝓝 x] g₂ := by
  have hT : Tendsto G (𝓝 x) (𝓝 (G x)) := hG.continuousAt.tendsto
  filter_upwards [hT.eventually hF.eventually_analyticAt, hT.eventually hp₁,
    hG.eventually_analyticAt, hp₂] with y hy1 hy2 hy3 hy4
  rw [ra_pullback_comp hy1.differentiableAt hy3.differentiableAt]
  change (jacobian G y)ᵀ * pullback F h (G y) * jacobian G y = g₂ y
  rw [hy2]
  exact hy4

private lemma ra_hasFDerivAt_of_jacobian {F : Point → Point} {x : Point}
    (hF : DifferentiableAt ℂ F x) (M : RATangentMat) (hM : jacobian F x = M) :
    HasFDerivAt F (Matrix.toLin' M).toContinuousLinearMap x := by
  have hclm : (Matrix.toLin' M).toContinuousLinearMap = fderiv ℂ F x := by
    apply ContinuousLinearMap.ext; intro v
    change M.mulVec v = fderiv ℂ F x v
    rw [← hM]
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
  rw [hclm]
  exact hF.hasFDerivAt

private lemma ra_general_to_normal_iso (hPull : T_8_3_ray_affine_pullback_v1)
    {Λ : ℂ} {g₁ g₂ hN₁ hN₂ : MetricField} {ρ₁ ρ₂ : ℝ}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {φ₁ ψ₁ φ₂ ψ₂ F : Point → Point}
    {A : FullSpinGroup.Spin}
    (hNC₁ : IsCanonicalNormalChartOf Λ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁)
    (hNC₂ : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E₂ φ₂ ψ₂ F A) :
    let Ξ := fun x => ψ₂ (F (φ₁ x))
    IsPhysicalSpinIsometry hN₁ hN₂ ρ₂ E₂ Ξ A ∧
    Ξ 0 = ψ₂ (F 0) ∧
    (fun x => φ₂ (Ξ (ψ₁ x))) =ᶠ[𝓝 (0 : Point)] F := by
  intro Ξ
  obtain ⟨hF_ana, hF_ball, hF_inv, hF_d, hF_pb⟩ := hIso
  obtain ⟨hNorm₁, _, hφ₁_ana, hφ₁_0, hφ₁_d, _, _, _, _, hφψ₁, hball₁⟩ := hNC₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hball₂⟩ := hNC₂
  let x₀ := ψ₂ (F 0)
  have hbx₂ := hball₂ x₀ hF_ball
  have hψ₂_at_F0 : AnalyticAt ℂ ψ₂ (F 0) := by rw [← hF_inv]; exact hbx₂.2.1
  have hΞ_ana : AnalyticAt ℂ Ξ 0 :=
    (by rw [hφ₁_0]; exact hψ₂_at_F0.comp hF_ana : AnalyticAt ℂ (fun y => ψ₂ (F y)) (φ₁ 0)).comp hφ₁_ana
  have hΞ_0 : Ξ 0 = x₀ := by change ψ₂ (F (φ₁ 0)) = ψ₂ (F 0); rw [hφ₁_0]
  have hJψφ₂ : jacobian ψ₂ (φ₂ x₀) * jacobian φ₂ x₀ = 1 := by
    have hleft : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hF_ball] with z hz
      exact (hball₂ z hz).2.2.1
    rw [← ra_jacobian_comp hbx₂.2.1.differentiableAt hbx₂.1.differentiableAt]
    unfold jacobian
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
    exact LinearMap.toMatrix'_id
  have hJφ₁ : jacobian φ₁ 0 = 1 := by
    unfold jacobian; rw [hφ₁_d.fderiv]; exact LinearMap.toMatrix'_id
  have hJF0 : jacobian F 0 = (jacobian φ₂ x₀ * E₂ x₀) * FullSpinGroup.vectorMatrix A := by
    unfold jacobian; rw [hF_d.fderiv]; exact ra_toMatrix'_toLin' _
  have hJΞ : jacobian Ξ 0 = E₂ (Ξ 0) * FullSpinGroup.vectorMatrix A := by
    have h1 := ra_jacobian_comp (F := fun y => ψ₂ (F y)) (G := φ₁) (x := 0)
      (by rw [hφ₁_0]; exact (hψ₂_at_F0.comp hF_ana).differentiableAt) hφ₁_ana.differentiableAt
    have h2 := ra_jacobian_comp hψ₂_at_F0.differentiableAt hF_ana.differentiableAt
    change jacobian (fun x => ψ₂ (F (φ₁ x))) 0 = _
    rw [h1, hφ₁_0, hJφ₁, Matrix.mul_one, h2, ← hF_inv, hJF0, hΞ_0]
    calc
      jacobian ψ₂ (φ₂ x₀) * ((jacobian φ₂ x₀ * E₂ x₀) * FullSpinGroup.vectorMatrix A)
        = (jacobian ψ₂ (φ₂ x₀) * jacobian φ₂ x₀) * (E₂ x₀ * FullSpinGroup.vectorMatrix A) := by
          simp only [Matrix.mul_assoc]
      _ = E₂ x₀ * FullSpinGroup.vectorMatrix A := by rw [hJψφ₂, Matrix.one_mul]
  have hΞ_pb : pullback Ξ hN₂ =ᶠ[𝓝 (0 : Point)] hN₁ := by
    have h1 : pullback (fun y => ψ₂ (F y)) hN₂ =ᶠ[𝓝 (0 : Point)] g₁ :=
      ra_pullback_comp_germ (F := ψ₂) (G := F) hψ₂_at_F0 hF_ana
        (by rw [← hF_inv]; exact hbx₂.2.2.2.2) hF_pb
    exact ra_pullback_comp_germ (F := fun y => ψ₂ (F y)) (G := φ₁)
      (by rw [hφ₁_0]; exact hψ₂_at_F0.comp hF_ana) hφ₁_ana
      (by rw [hφ₁_0]; exact h1) (hball₁ 0 (Metric.mem_ball_self hNorm₁.1)).2.2.2.1
  have hφψ₂_F0 : (fun w => φ₂ (ψ₂ w)) =ᶠ[𝓝 (F 0)] id := by
    have hleft : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hF_ball] with z hz
      exact (hball₂ z hz).2.2.1
    have hri := hPull.2.2.2.2.2.1 φ₂ ψ₂ x₀ hbx₂.1 hbx₂.2.1 hleft
    rwa [hF_inv] at hri
  have hBack : (fun x => φ₂ (Ξ (ψ₁ x))) =ᶠ[𝓝 (0 : Point)] F := by
    have hT : Tendsto F (𝓝 (0 : Point)) (𝓝 (F 0)) := hF_ana.continuousAt.tendsto
    filter_upwards [hφψ₁, hT.eventually hφψ₂_F0] with x hx1 hx2
    change φ₂ (ψ₂ (F (φ₁ (ψ₁ x)))) = F x
    have hx1' : φ₁ (ψ₁ x) = x := hx1
    rw [hx1']
    exact hx2
  exact ⟨⟨hΞ_ana, by rw [hΞ_0]; exact hF_ball,
    ra_hasFDerivAt_of_jacobian hΞ_ana.differentiableAt _ hJΞ, hΞ_pb⟩, hΞ_0, hBack⟩

private lemma ra_normal_to_general_iso {Λ : ℂ} {g₁ g₂ hN₁ hN₂ : MetricField} {ρ₁ ρ₂ : ℝ}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {φ₁ ψ₁ φ₂ ψ₂ Ξ : Point → Point}
    {A : FullSpinGroup.Spin}
    (hNC₁ : IsCanonicalNormalChartOf Λ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁)
    (hNC₂ : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hIso : IsPhysicalSpinIsometry hN₁ hN₂ ρ₂ E₂ Ξ A) :
    let F := fun x => φ₂ (Ξ (ψ₁ x))
    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ₂ E₂ φ₂ ψ₂ F A ∧
    F 0 = φ₂ (Ξ 0) ∧
    ψ₂ (F 0) = Ξ 0 := by
  intro F
  obtain ⟨hΞ_ana, hΞ_ball, hΞ_d, hΞ_pb⟩ := hIso
  obtain ⟨hNorm₁, _, _, hφ₁_0, _, hψ₁_ana, hψ₁_0, hψ₁_d, _, _, hball₁⟩ := hNC₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hball₂⟩ := hNC₂
  let x₀ := Ξ 0
  have hbx₂ := hball₂ x₀ hΞ_ball
  have hF_ana : AnalyticAt ℂ F 0 :=
    (by rw [hψ₁_0]; exact hbx₂.1.comp hΞ_ana : AnalyticAt ℂ (fun y => φ₂ (Ξ y)) (ψ₁ 0)).comp hψ₁_ana
  have hF_0 : F 0 = φ₂ x₀ := by change φ₂ (Ξ (ψ₁ 0)) = φ₂ (Ξ 0); rw [hψ₁_0]
  have hψF0 : ψ₂ (F 0) = x₀ := by rw [hF_0]; exact hbx₂.2.2.1
  have hφψF0 : φ₂ (ψ₂ (F 0)) = F 0 := by rw [hψF0, hF_0]
  have hJψ₁ : jacobian ψ₁ 0 = 1 := by
    unfold jacobian; rw [hψ₁_d.fderiv]; exact LinearMap.toMatrix'_id
  have hJΞ0 : jacobian Ξ 0 = E₂ x₀ * FullSpinGroup.vectorMatrix A := by
    unfold jacobian; rw [hΞ_d.fderiv]; exact ra_toMatrix'_toLin' _
  have hJF : jacobian F 0 = (jacobian φ₂ (ψ₂ (F 0)) * E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A := by
    have h1 := ra_jacobian_comp (F := fun y => φ₂ (Ξ y)) (G := ψ₁) (x := 0)
      (by rw [hψ₁_0]; exact (hbx₂.1.comp hΞ_ana).differentiableAt) hψ₁_ana.differentiableAt
    have h2 := ra_jacobian_comp hbx₂.1.differentiableAt hΞ_ana.differentiableAt
    change jacobian (fun x => φ₂ (Ξ (ψ₁ x))) 0 = _
    rw [h1, hψ₁_0, hJψ₁, Matrix.mul_one, h2, hJΞ0, hψF0, Matrix.mul_assoc]
  have hF_pb : pullback F g₂ =ᶠ[𝓝 (0 : Point)] g₁ := by
    have h1 : pullback (fun y => φ₂ (Ξ y)) g₂ =ᶠ[𝓝 (0 : Point)] hN₁ :=
      ra_pullback_comp_germ (F := φ₂) (G := Ξ) hbx₂.1 hΞ_ana hbx₂.2.2.2.1 hΞ_pb
    have h2 := (hball₁ 0 (Metric.mem_ball_self hNorm₁.1)).2.2.2.2
    rw [hφ₁_0] at h2
    exact ra_pullback_comp_germ (F := fun y => φ₂ (Ξ y)) (G := ψ₁)
      (by rw [hψ₁_0]; exact hbx₂.1.comp hΞ_ana) hψ₁_ana
      (by rw [hψ₁_0]; exact h1) h2
  exact ⟨⟨hF_ana, by rw [hψF0]; exact hΞ_ball, hφψF0,
    ra_hasFDerivAt_of_jacobian hF_ana.differentiableAt _ hJF, hF_pb⟩, hF_0, hψF0⟩

private lemma ra_part3a_affine_coh
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    {Λ : ℂ} {ι₁ ι₂ ι₃ : Type} (hι₁ : Fintype ι₁) (hι₂ : Fintype ι₂) (hι₃ : Fintype ι₃)
    {S₁ : RayTuple ι₁} {S₂ : RayTuple ι₂} {S₃ : RayTuple ι₃}
    (hS₁ : IsRayObjectT Λ S₁)
    {g₂ g₃ : MetricField}
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {hN₃ : MetricField} {ρ₃ : ℝ} {E₃ : Point → Matrix Index Index ℂ} {φ₃ ψ₃ : Point → Point}
    (hAdm₂ : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdm₃ : IsRayPullbackAdmissible Λ S₃ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃)
    {h₁₂ : RayHom ι₁ ι₂} {h₂₃ : RayHom ι₂ ι₃} {h₁₃ : RayHom ι₁ ι₃}
    {B P : FullSpinGroup.Spin}
    (hCmp₁₂ : IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ B)
    (hCmp₂₃_pb : IsRayComparisonT S₂ (rayBasePullback h₂₃.1 S₃)
      (id, h₂₃.2.1, h₂₃.2.2.1, h₂₃.2.2.2.1, h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2))
    (hh₁₃ : IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃ P)
    (hBase₁₃ : h₁₃.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)))
    (hComp_ana : AnalyticAt ℂ (fun x => h₂₃.1 (h₁₂.1 x)) 0)
    (hComp_ball : ψ₃ (h₂₃.1 (h₁₂.1 0)) ∈ Metric.ball (0 : Point) ρ₃)
    (hComp_inv : φ₃ (ψ₃ (h₂₃.1 (h₁₂.1 0))) = h₂₃.1 (h₁₂.1 0))
    (hComp_d : HasFDerivAt (fun x => h₂₃.1 (h₁₂.1 x))
      (Matrix.toLin' ((jacobian φ₃ (ψ₃ (h₂₃.1 (h₁₂.1 0))) * E₃ (ψ₃ (h₂₃.1 (h₁₂.1 0)))) *
        FullSpinGroup.vectorMatrix P)).toContinuousLinearMap 0)
    (hNb₂_at : match S₂ with
      | (U₂, O₂, φ₂', _, _, Q₂, _, _, _, _, _) =>
        IsAtlasNbhd U₂ O₂ φ₂' h₂₃.2.1 {p | ∃ a b z, p = Q₂ (h₁₂.1 0) a b z})
    (hNb₃_at : match S₃ with
      | (U₃, O₃, φ₃', _, _, Q₃, _, _, _, _, _) =>
        IsAtlasNbhd U₃ O₃ φ₃' h₂₃.2.2.1 {q | ∃ a b z, q = Q₃ (h₂₃.1 (h₁₂.1 0)) a b z})
    (hSky_at : match S₂, S₃ with
      | (_, O₂, φ₂', _, _, Q₂, _, _, _, _, _), (_, O₃, φ₃', _, _, Q₃, _, _, _, _, _) =>
        ∀ᶠ w in 𝓝 (h₁₂.1 0), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
          AtlasMapsTo O₂ φ₂' O₃ φ₃' h₂₃.2.1 h₂₃.2.2.2.1 (Q₂ w a b z)
            (Q₃ (h₂₃.1 w) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)))
    (V₁ : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂ : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₃ : ι₃ → Set (Fin 5 → ℂ)) (Tcal₃ : ι₃ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hCal₁ : IsContactDualTranslation S₁ V₁ Tcal₁)
    (hCal₂ : IsContactDualTranslationAt S₂ (h₁₂.1 0) V₂ Tcal₂)
    (hCal₃ : IsContactDualTranslationAt S₃ (h₁₃.1 0) V₃ Tcal₃) :
    match S₁ with
    | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃)
        (C₁₂ C₂₃ C₁₃ : P81SourceComparison),
        AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
        let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
        y₀ ∈ C₁₂.ray.source → C₁₂.ray y₀ ∈ C₂₃.ray.source → y₀ ∈ C₁₃.ray.source →
        IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i₁ i₂ C₁₂ →
        IsMovingProp81ChartComparison (rayBasePullback h₁₂.1 S₂) S₃
          V₂ Tcal₂ V₃ Tcal₃
          (fun x => h₂₃.1 (h₁₂.1 x), h₂₃.2.1, h₂₃.2.2.1,
            h₂₃.2.2.2.1, h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2) i₂ i₃ C₂₃ →
        IsMovingProp81ChartComparison S₁ S₃ V₁ Tcal₁ V₃ Tcal₃ h₁₃ i₁ i₃ C₁₃ →
        ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
          U ⊆ (C₁₂.comp C₂₃).ray.source ∧ U ⊆ C₁₃.ray.source ∧
          Set.EqOn (C₁₂.comp C₂₃).ray C₁₃.ray U ∧
          Set.EqOn (C₁₂.comp C₂₃).unit C₁₃.unit U ∧
          Set.EqOn (C₁₂.comp C₂₃).shift C₁₃.shift U ∧
          Set.EqOn (C₁₂.comp C₂₃).affine C₁₃.affine (U ×ˢ Set.univ) := by
  obtain ⟨⟨hh₁₂_ana, hh₁₂_ball, hh₁₂_inv, hh₁₂_d⟩, hCmp₁₂_pb⟩ :=
    (hPull.2.1 ι₁ ι₂ S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ B).mp hCmp₁₂
  obtain ⟨⟨hh₁₃_ana, hh₁₃_ball, hh₁₃_inv, hh₁₃_d⟩, hCmp₁₃_pb⟩ :=
    (hPull.2.1 ι₁ ι₃ S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃ P).mp hh₁₃
  have hPb₁₂ := hAdm₂.2 h₁₂.1 B hh₁₂_ana hh₁₂_ball hh₁₂_inv hh₁₂_d
  have hPb₁₃_c := hAdm₃.2 (fun x => h₂₃.1 (h₁₂.1 x)) P hComp_ana hComp_ball hComp_inv hComp_d
  have hPb₁₃ := hAdm₃.2 h₁₃.1 P hh₁₃_ana hh₁₃_ball hh₁₃_inv hh₁₃_d
  have hdet₁₂ : (jacobian h₁₂.1 0).det ≠ 0 :=
    hPull.2.2.2.2.2.2.1 Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂.1 h₁₂.1 B hh₁₂_ball hh₁₂_d
  have hdet₁₃_c : (jacobian (fun x => h₂₃.1 (h₁₂.1 x)) 0).det ≠ 0 :=
    hPull.2.2.2.2.2.2.1 Λ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃ hAdm₃.1 _ P hComp_ball hComp_d
  have hdet₁₃ : (jacobian h₁₃.1 0).det ≠ 0 :=
    hPull.2.2.2.2.2.2.1 Λ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃ hAdm₃.1 h₁₃.1 P hh₁₃_ball hh₁₃_d
  have hCal₂_pb : IsContactDualTranslation (rayBasePullback h₁₂.1 S₂) V₂ Tcal₂ :=
    (hPull.2.2.1.1 Λ ι₂ S₂ h₁₂.1 V₂ Tcal₂ hh₁₂_ana hdet₁₂ hPb₁₂.1).mp hCal₂
  have hBase0 : h₁₃.1 0 = h₂₃.1 (h₁₂.1 0) := hBase₁₃.self_of_nhds
  have hCal₃_pb : IsContactDualTranslation (rayBasePullback (fun x => h₂₃.1 (h₁₂.1 x)) S₃) V₃ Tcal₃ :=
    (hPull.2.2.1.1 Λ ι₃ S₃ (fun x => h₂₃.1 (h₁₂.1 x)) V₃ Tcal₃ hComp_ana hdet₁₃_c hPb₁₃_c.1).mp
      (by rw [← hBase0]; exact hCal₃)
  have hCmp₂₃_moved : IsRayComparisonT (rayBasePullback h₁₂.1 S₂)
      (rayBasePullback (fun x => h₂₃.1 (h₁₂.1 x)) S₃)
      (id, h₂₃.2.1, h₂₃.2.2.1, h₂₃.2.2.2.1, h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2) := by
    rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
    rcases S₃ with ⟨U₃, O₃, φ₃', α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃⟩
    rcases h₂₃ with ⟨ψ₂₃, V, V', f, f', B₂₃⟩
    obtain ⟨_, _, _, _, _, h6, h7, h8, h9, h10, _, h12, h13, h14⟩ := hCmp₂₃_pb
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNb₂_at, hNb₃_at,
      h6, h7, h8, h9, h10, ?_, h12, h13, h14⟩
    exact hh₁₂_ana.continuousAt.tendsto.eventually hSky_at
  let h₂₃_mov : RayHom ι₂ ι₃ :=
    (fun x => h₂₃.1 (h₁₂.1 x), h₂₃.2.1, h₂₃.2.2.1, h₂₃.2.2.2.1, h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2)
  rcases S₃ with ⟨U₃, O₃, φ₃', α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃⟩
  let S₃' : RayTuple ι₃ := (U₃, O₃, φ₃', α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃)
  rcases S₁ with ⟨U₁, O₁, φ₁', α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  let S₁' : RayTuple ι₁ := (U₁, O₁, φ₁', α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
  have hQ₃_eq : (fun x => Q₃ (h₁₃.1 x)) =ᶠ[𝓝 (0 : MPt)] (fun x => Q₃ (h₂₃.1 (h₁₂.1 x))) :=
    hBase₁₃.mono fun x hx => by dsimp only; rw [hx]
  have hCmp₁₃_pb' := hPull.2.2.2.2.2.2.2.1 ι₁ ι₃ U₁ O₁ φ₁' α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁
    U₃ O₃ φ₃' α₃ c₃ _ _ G₃ H₃ I₃ Y₃ T₃ _ hQ₃_eq hCmp₁₃_pb
  intro a b z₀ i₁ i₂ i₃ C₁₂ C₂₃ C₁₃ hi₁ y₀ hsrc₁₂ hsrc₂₃ hsrc₁₃ hM₁₂ hM₂₃ hM₁₃
  have hP₁₂ := (hPull.2.2.1.2 Λ ι₁ ι₂ S₁' S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i₁ i₂ C₁₂
    hh₁₂_ana hdet₁₂ hPb₁₂.1).mp hM₁₂
  have hP₂₃ := (hPull.2.2.1.2 Λ ι₂ ι₃ (rayBasePullback h₁₂.1 S₂) S₃' V₂ Tcal₂ V₃ Tcal₃
    h₂₃_mov i₂ i₃ C₂₃ hComp_ana hdet₁₃_c hPb₁₃_c.1).mp hM₂₃
  have hP₁₃ := hPull.2.2.2.2.2.2.2.2.2 ι₁ ι₃ U₁ O₁ φ₁' α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁
    U₃ O₃ φ₃' α₃ c₃ _ _ G₃ H₃ I₃ Y₃ T₃ V₁ Tcal₁ V₃ Tcal₃ _ i₁ i₃ C₁₃
    analyticAt_id rfl hQ₃_eq
    ((hPull.2.2.1.2 Λ ι₁ ι₃ S₁' S₃' V₁ Tcal₁ V₃ Tcal₃ h₁₃ i₁ i₃ C₁₃
      hh₁₃_ana hdet₁₃ hPb₁₃.1).mp hM₁₃)
  exact hP81.2.2.1.1 Λ ι₁ ι₂ ι₃ hι₁ hι₂ hι₃ S₁' (rayBasePullback h₁₂.1 S₂)
    (rayBasePullback (fun x => h₂₃.1 (h₁₂.1 x)) S₃') _ _ _
    hS₁ hPb₁₂.1 hPb₁₃_c.1 hCmp₁₂_pb hCmp₂₃_moved hCmp₁₃_pb' EventuallyEq.rfl
    V₁ Tcal₁ V₂ Tcal₂ V₃ Tcal₃ hCal₁ hCal₂_pb hCal₃_pb
    a b z₀ i₁ i₂ i₃ C₁₂ C₂₃ C₁₃ hi₁ hsrc₁₂ hsrc₂₃ hsrc₁₃ hP₁₂ hP₂₃ hP₁₃

private lemma ra_part3a
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hReadout : T_8_3_record_flow_readout_v1)
    {Λ : ℂ} {ι₂ ι₃ : Type} (hι₂ : Fintype ι₂) (hι₃ : Fintype ι₃)
    {S₂ : RayTuple ι₂} {S₃ : RayTuple ι₃} (hS₂ : IsRayObjectT Λ S₂) (hS₃ : IsRayObjectT Λ S₃)
    {g₂ g₃ : MetricField} (hg₂ : RayRecoversT S₂ g₂) (hg₃ : RayRecoversT S₃ g₃)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {hN₃ : MetricField} {ρ₃ : ℝ} {E₃ : Point → Matrix Index Index ℂ} {φ₃ ψ₃ : Point → Point}
    (hAdm₂ : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdm₃ : IsRayPullbackAdmissible Λ S₃ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃)
    {h₂₃ : RayHom ι₂ ι₃} {A : FullSpinGroup.Spin}
    (hCmp₂₃ : IsRayPhysicalComparison S₂ S₃ ρ₃ E₃ φ₃ ψ₃ h₂₃ A) :
    ∃ δ > 0, δ ≤ ρ₂ ∧
      ∀ (ι₁ : Type), Fintype ι₁ → ∀ (S₁ : RayTuple ι₁), IsRayObjectT Λ S₁ →
        ∀ (g₁ : MetricField), RayRecoversT S₁ g₁ →
          ∀ (h₁₂ : RayHom ι₁ ι₂) (B : FullSpinGroup.Spin),
            IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ B →
            ψ₂ (h₁₂.1 0) ∈ Metric.ball (0 : Point) δ →
            ∃! p : Point × FullSpinGroup.Spin,
              IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A (ψ₂ (h₁₂.1 0)) B p.1 p.2 ∧
              p.1 = ψ₃ (h₂₃.1 (h₁₂.1 0)) ∧
              p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
              IsSourceArrow Λ (germRecordPair Λ g₃) p.1 p.2 (germRecordPair Λ g₁) ∧
              (∃ h₁₃ : RayHom ι₁ ι₃,
                IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃ p.2 ∧
                h₁₃.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) ∧
                ∀ h₁₃' : RayHom ι₁ ι₃,
                  IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃' p.2 →
                  h₁₃'.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) →
                  RayPhysicalComparisonGermEq S₁ S₃ (h₁₃', p.2) (h₁₃, p.2)) ∧
              ∀ (h₁₃ : RayHom ι₁ ι₃),
                IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃ p.2 →
                h₁₃.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) →
                ∀ (V₁ : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
                  (V₂ : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
                  (V₃ : ι₃ → Set (Fin 5 → ℂ)) (Tcal₃ : ι₃ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
                  IsContactDualTranslation S₁ V₁ Tcal₁ →
                  IsContactDualTranslationAt S₂ (h₁₂.1 0) V₂ Tcal₂ →
                  IsContactDualTranslationAt S₃ (h₁₃.1 0) V₃ Tcal₃ →
                  match S₁ with
                  | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
                    ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃)
                      (C₁₂ C₂₃ C₁₃ : P81SourceComparison),
                      AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
                      let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
                      y₀ ∈ C₁₂.ray.source → C₁₂.ray y₀ ∈ C₂₃.ray.source → y₀ ∈ C₁₃.ray.source →
                      IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i₁ i₂ C₁₂ →
                      IsMovingProp81ChartComparison (rayBasePullback h₁₂.1 S₂) S₃
                        V₂ Tcal₂ V₃ Tcal₃
                        (fun x => h₂₃.1 (h₁₂.1 x), h₂₃.2.1, h₂₃.2.2.1,
                          h₂₃.2.2.2.1, h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2) i₂ i₃ C₂₃ →
                      IsMovingProp81ChartComparison S₁ S₃ V₁ Tcal₁ V₃ Tcal₃ h₁₃ i₁ i₃ C₁₃ →
                      ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
                        U ⊆ (C₁₂.comp C₂₃).ray.source ∧ U ⊆ C₁₃.ray.source ∧
                        Set.EqOn (C₁₂.comp C₂₃).ray C₁₃.ray U ∧
                        Set.EqOn (C₁₂.comp C₂₃).unit C₁₃.unit U ∧
                        Set.EqOn (C₁₂.comp C₂₃).shift C₁₃.shift U ∧
                        Set.EqOn (C₁₂.comp C₂₃).affine C₁₃.affine (U ×ˢ Set.univ) := by
  obtain ⟨hNorm₂, hRad₂, hφ₂_ana, hφ₂_0, _, _, _, _, _, _, hball₂⟩ := hAdm₂.1
  obtain ⟨hNorm₃, hRad₃, hφ₃_ana, hφ₃_0, hφ₃_d, hψ₃_ana, hψ₃_0, hψ₃_d, hψφ₃, hφψ₃, hball₃⟩ := hAdm₃.1
  have hMark₃ : IsMarkedEinsteinGerm Λ g₃ := (hP81.2.2.2.2.1 Λ ι₃ hι₃ S₃ hS₃ g₃ hg₃).1
  have hIso₂₃ := (ra_part2c_i hPull hRec hP81 hGen hι₂ hι₃ hS₂ hS₃ hg₂ hg₃ hAdm₃
    hNorm₃.1 le_rfl hCmp₂₃).1
  let Ξ₂₃ := fun y => ψ₃ (h₂₃.1 (φ₂ y))
  obtain ⟨hNormIso₂₃, hΞ₂₃_0, _⟩ := ra_general_to_normal_iso hPull hAdm₂.1 hAdm₃.1 hIso₂₃
  change Ξ₂₃ 0 = ψ₃ (h₂₃.1 0) at hΞ₂₃_0
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hGrpComp⟩ := hGrp.2.2.1 Λ hN₃ hN₂ ρ₃ ρ₂ E₃ E₂ Ξ₂₃ A
    hNorm₃ hRad₃ hNorm₂ hRad₂ hNormIso₂₃
  have hPb₂₃ := hAdm₃.2 h₂₃.1 A hIso₂₃.1 hIso₂₃.2.1 hIso₂₃.2.2.1 hIso₂₃.2.2.2.1
  obtain ⟨_, hCmp₂₃_pb⟩ := (hPull.2.1 ι₂ ι₃ S₂ S₃ ρ₃ E₃ φ₃ ψ₃ h₂₃ A).mp hCmp₂₃
  have hTube₂ : ∀ᶠ y in 𝓝 (0 : MPt),
      match S₂ with
      | (U₂, O₂, φ₂', _, _, Q₂, _, _, _, _, _) =>
        IsAtlasNbhd U₂ O₂ φ₂' h₂₃.2.1 {p | ∃ a b z, p = Q₂ y a b z} := by
    rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
    exact hPull.2.2.2.1 Λ ι₂ _ hS₂ h₂₃.2.1 hCmp₂₃_pb.2.2.2.1
  have hTube₃ : ∀ᶠ y in 𝓝 (0 : MPt),
      match S₃ with
      | (U₃, O₃, φ₃', _, _, Q₃, _, _, _, _, _) =>
        IsAtlasNbhd U₃ O₃ φ₃' h₂₃.2.2.1 {q | ∃ a b z, q = Q₃ (h₂₃.1 y) a b z} := by
    rcases S₃ with ⟨U₃, O₃, φ₃', α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃⟩
    exact hPull.2.2.2.1 Λ ι₃ _ hPb₂₃.1 h₂₃.2.2.1 hCmp₂₃_pb.2.2.2.2.1
  have hSkyEv₂₃ : ∀ᶠ y in 𝓝 (0 : MPt),
      match S₂, S₃ with
      | (_, O₂, φ₂', _, _, Q₂, _, _, _, _, _), (_, O₃, φ₃', _, _, Q₃, _, _, _, _, _) =>
        ∀ᶠ w in 𝓝 y, ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
          AtlasMapsTo O₂ φ₂' O₃ φ₃' h₂₃.2.1 h₂₃.2.2.2.1 (Q₂ w a b z)
            (Q₃ (h₂₃.1 w) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) := by
    rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
    rcases S₃ with ⟨U₃, O₃, φ₃', α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃⟩
    exact eventually_eventually_nhds.mpr hCmp₂₃_pb.2.2.2.2.2.2.2.2.2.2.1
  have hψ₃_at_h230 : AnalyticAt ℂ ψ₃ (h₂₃.1 0) := by
    rw [← hIso₂₃.2.2.1]
    exact (hball₃ (ψ₃ (h₂₃.1 0)) hIso₂₃.2.1).2.1
  have hφψ₃_h230 : (fun w => φ₃ (ψ₃ w)) =ᶠ[𝓝 (h₂₃.1 0)] id := by
    have hbx₃ := hball₃ (ψ₃ (h₂₃.1 0)) hIso₂₃.2.1
    have hleft : (fun z => ψ₃ (φ₃ z)) =ᶠ[𝓝 (ψ₃ (h₂₃.1 0))] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hIso₂₃.2.1] with z hz
      exact (hball₃ z hz).2.2.1
    have hri := hPull.2.2.2.2.2.1 φ₃ ψ₃ _ hbx₃.1 hbx₃.2.1 hleft
    rwa [hIso₂₃.2.2.1] at hri
  have htend_φ₂ : Tendsto φ₂ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hφ₂_0] using hφ₂_ana.continuousAt.tendsto
  have htend_h23 : Tendsto h₂₃.1 (𝓝 (0 : Point)) (𝓝 (h₂₃.1 0)) := hIso₂₃.1.continuousAt.tendsto
  have hψ₃_ball_ev : ∀ᶠ y in 𝓝 (0 : Point), ψ₃ (h₂₃.1 y) ∈ Metric.ball (0 : Point) ρ₃ :=
    (hψ₃_at_h230.comp hIso₂₃.1).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hIso₂₃.2.1)
  have hCondY : ∀ᶠ y in 𝓝 (0 : Point),
      AnalyticAt ℂ h₂₃.1 y ∧
      ψ₃ (h₂₃.1 y) ∈ Metric.ball (0 : Point) ρ₃ ∧
      (fun w => φ₃ (ψ₃ w)) =ᶠ[𝓝 (h₂₃.1 y)] id ∧
      (match S₂ with
        | (U₂, O₂, φ₂', _, _, Q₂, _, _, _, _, _) =>
          IsAtlasNbhd U₂ O₂ φ₂' h₂₃.2.1 {p | ∃ a b z, p = Q₂ y a b z}) ∧
      (match S₃ with
        | (U₃, O₃, φ₃', _, _, Q₃, _, _, _, _, _) =>
          IsAtlasNbhd U₃ O₃ φ₃' h₂₃.2.2.1 {q | ∃ a b z, q = Q₃ (h₂₃.1 y) a b z}) ∧
      (match S₂, S₃ with
        | (_, O₂, φ₂', _, _, Q₂, _, _, _, _, _), (_, O₃, φ₃', _, _, Q₃, _, _, _, _, _) =>
          ∀ᶠ w in 𝓝 y, ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
            AtlasMapsTo O₂ φ₂' O₃ φ₃' h₂₃.2.1 h₂₃.2.2.2.1 (Q₂ w a b z)
              (Q₃ (h₂₃.1 w) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) := by
    filter_upwards [hIso₂₃.1.eventually_analyticAt, hψ₃_ball_ev,
      htend_h23.eventually (eventually_eventually_nhds.mpr hφψ₃_h230),
      hTube₂, hTube₃, hSkyEv₂₃] with y h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp (htend_φ₂.eventually hCondY)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_le : δ ≤ ρ₂ := le_trans (min_le_left _ _) hδ₁_le
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro ι₁ hι₁ S₁ hS₁ g₁ hg₁ h₁₂ B hCmp₁₂ hb_δ
  have hb_δ₁ : ψ₂ (h₁₂.1 0) ∈ Metric.ball (0 : Point) δ₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hb_δ
  have hb_δ₂ : ψ₂ (h₁₂.1 0) ∈ Metric.ball (0 : Point) δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) hb_δ
  have hMark₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι₁ hι₁ S₁ hS₁ g₁ hg₁).1
  obtain ⟨hN₁, ρ₁, E₁, φ₁, ψ₁, hNorm₁, hRad₁, hφ₁_ana, hφ₁_0, hφ₁_d,
    hψ₁_ana, hψ₁_0, hψ₁_d, hψφ₁, hφψ₁, hball₁, _, _⟩ := (hGen.1 Λ g₁ hMark₁).1
  have hNC₁ : IsCanonicalNormalChartOf Λ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁ :=
    ⟨hNorm₁, hRad₁, hφ₁_ana, hφ₁_0, hφ₁_d, hψ₁_ana, hψ₁_0, hψ₁_d, hψφ₁, hφψ₁, hball₁⟩
  have hIso₁₂ := (ra_part2c_i hPull hRec hP81 hGen hι₁ hι₂ hS₁ hS₂ hg₁ hg₂ hAdm₂
    hNorm₂.1 le_rfl hCmp₁₂).1
  let Ξ₁₂ := fun x => ψ₂ (h₁₂.1 (φ₁ x))
  obtain ⟨hNormIso₁₂, hΞ₁₂_0, _⟩ := ra_general_to_normal_iso hPull hNC₁ hAdm₂.1 hIso₁₂
  change Ξ₁₂ 0 = ψ₂ (h₁₂.1 0) at hΞ₁₂_0
  obtain ⟨p, ⟨hp_comp, hp_pt, hp_iso, _⟩, _⟩ :=
    hGrpComp hN₁ ρ₁ Ξ₁₂ B hNorm₁ hNormIso₁₂ (by rw [hΞ₁₂_0]; exact hb_δ₁)
  obtain ⟨hh23_ana_at, hh23_ball_at, hφψ₃_at, hNb₂_at, hNb₃_at, hSky_at⟩ := hδ₂_sub hb_δ₂
  rw [hIso₁₂.2.2.1] at hh23_ana_at hh23_ball_at hφψ₃_at hNb₂_at hNb₃_at hSky_at
  have hp_pt' : p.1 = ψ₃ (h₂₃.1 (h₁₂.1 0)) := by
    rw [hp_pt]
    change ψ₃ (h₂₃.1 (φ₂ (ψ₂ (h₁₂.1 (φ₁ 0))))) = _
    rw [hφ₁_0, hIso₁₂.2.2.1]
  have hCompGen_aux := ra_normal_to_general_iso hNC₁ hAdm₃.1 hp_iso
  have hComp_eq : (fun x => φ₃ (Ξ₂₃ (Ξ₁₂ (ψ₁ x)))) =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) := by
    have hφψ₂_h12 : (fun w => φ₂ (ψ₂ w)) =ᶠ[𝓝 (h₁₂.1 0)] id := by
      have hbx₂ := hball₂ (ψ₂ (h₁₂.1 0)) hIso₁₂.2.1
      have hleft : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 (ψ₂ (h₁₂.1 0))] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hIso₁₂.2.1] with z hz
        exact (hball₂ z hz).2.2.1
      have hri := hPull.2.2.2.2.2.1 φ₂ ψ₂ _ hbx₂.1 hbx₂.2.1 hleft
      rwa [hIso₁₂.2.2.1] at hri
    have hT₁₂ : Tendsto h₁₂.1 (𝓝 (0 : Point)) (𝓝 (h₁₂.1 0)) := hIso₁₂.1.continuousAt.tendsto
    have hTcomp : Tendsto (fun x => h₂₃.1 (h₁₂.1 x)) (𝓝 (0 : Point)) (𝓝 (h₂₃.1 (h₁₂.1 0))) :=
      (hh23_ana_at.comp hIso₁₂.1).continuousAt.tendsto
    filter_upwards [hφψ₁, hT₁₂.eventually hφψ₂_h12, hTcomp.eventually hφψ₃_at] with x hx1 hx2 hx3
    change φ₃ (ψ₃ (h₂₃.1 (φ₂ (ψ₂ (h₁₂.1 (φ₁ (ψ₁ x))))))) = h₂₃.1 (h₁₂.1 x)
    have hx1' : φ₁ (ψ₁ x) = x := hx1
    have hx2' : φ₂ (ψ₂ (h₁₂.1 x)) = h₁₂.1 x := hx2
    rw [hx1', hx2']
    exact hx3
  have hCompGen : IsGeneralPhysicalSpinIsometry g₁ g₃ ρ₃ E₃ φ₃ ψ₃ (fun x => h₂₃.1 (h₁₂.1 x)) p.2 := by
    have h0 : (fun x => φ₃ (Ξ₂₃ (Ξ₁₂ (ψ₁ x)))) 0 = h₂₃.1 (h₁₂.1 0) := hComp_eq.self_of_nhds
    refine ⟨hh23_ana_at.comp hIso₁₂.1,
      by dsimp only; rw [← h0]; exact hCompGen_aux.1.2.1,
      by dsimp only; rw [← h0]; exact hCompGen_aux.1.2.2.1,
      ?_, (ra_pullback_congr hComp_eq.symm).trans hCompGen_aux.1.2.2.2.2⟩
    have hd := hCompGen_aux.1.2.2.2.1.congr_of_eventuallyEq hComp_eq.symm
    simpa only [h0] using hd
  have hGen3 := hGen.2.1 Λ g₁ g₃ hMark₁ hMark₃ hN₃ ρ₃ E₃ φ₃ ψ₃
    hNorm₃ hRad₃ hφ₃_ana hφ₃_0 hφ₃_d hψ₃_ana hψ₃_0 hψ₃_d hψφ₃ hφψ₃ hball₃
  have hSrc₁₃ : IsSourceArrow Λ (germRecordPair Λ g₃) p.1 p.2 (germRecordPair Λ g₁) := by
    obtain ⟨q, ⟨hq_ball, hq_src, hq_0, hq_sp⟩, _⟩ :=
      hGen3.2.1 _ p.2 hCompGen.1 hCompGen.2.1 hCompGen.2.2.1 hCompGen.2.2.2.1 hCompGen.2.2.2.2
    have hq1 : q.1 = p.1 := by
      rw [hp_pt', hq_0]
      exact ((hball₃ q.1 hq_ball).2.2.1).symm
    rwa [hq1, hq_sp] at hq_src
  have hp_ball : p.1 ∈ Metric.ball (0 : Point) ρ₃ := by rw [hp_pt']; exact hh23_ball_at
  have hp_comp' : IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A (ψ₂ (h₁₂.1 0)) B p.1 p.2 := by
    rw [← hΞ₂₃_0, ← hΞ₁₂_0]; exact hp_comp
  refine ⟨p, ⟨hp_comp', hp_pt', hp_ball, hSrc₁₃, ?_, ?_⟩, ?_⟩
  · obtain ⟨D₁₃, hD₁₃, hD₁₃_sp, hD₁₃_0, _⟩ := ra_part2c_iii hPull hP81 hGen hReadout
      hι₁ hι₃ hS₁ hS₃ hg₁ hg₃ hAdm₃ hNorm₃.1 le_rfl p.1 p.2 hp_ball hSrc₁₃
    have hIso₁₃ := (ra_part2c_i hPull hRec hP81 hGen hι₁ hι₃ hS₁ hS₃ hg₁ hg₃ hAdm₃
      hNorm₃.1 le_rfl hD₁₃.1).1
    obtain ⟨F_ref, _, _, hF_uniq⟩ := hGen3.1 p hp_ball hSrc₁₃
    have h1 := hF_uniq D₁₃.rayHom.1 hIso₁₃.1 hIso₁₃.2.1 hIso₁₃.2.2.1
      (by rw [← hD₁₃_sp]; exact hIso₁₃.2.2.2.1) hIso₁₃.2.2.2.2 hD₁₃_0
    have h2 := hF_uniq (fun x => h₂₃.1 (h₁₂.1 x)) hCompGen.1 hCompGen.2.1 hCompGen.2.2.1
      hCompGen.2.2.2.1 hCompGen.2.2.2.2 (by rw [hp_pt']; exact hCompGen.2.2.1.symm)
    have hBaseEq : D₁₃.rayHom.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) := h1.1.trans h2.1.symm
    have hD₁₃_cmp : IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ D₁₃.rayHom p.2 := by
      rw [← hD₁₃_sp]; exact hD₁₃.1
    refine ⟨D₁₃.rayHom, hD₁₃_cmp, hBaseEq, fun h₁₃' hh₁₃' hBase' => ?_⟩
    exact ra_part2c_ii_ray hPull hRec hι₁ hι₃ hS₁ hg₁ hAdm₃ le_rfl hh₁₃'
      hD₁₃_cmp (hBase'.trans hBaseEq.symm) rfl
  · intro h₁₃ hh₁₃ hBase₁₃ V₁ Tcal₁ V₂ Tcal₂ V₃ Tcal₃ hCal₁ hCal₂ hCal₃
    exact ra_part3a_affine_coh hPull hP81 hι₁ hι₂ hι₃ hS₁ hAdm₂ hAdm₃
      hCmp₁₂ hCmp₂₃_pb hh₁₃ hBase₁₃ hCompGen.1 hCompGen.2.1 hCompGen.2.2.1 hCompGen.2.2.2.1
      hNb₂_at hNb₃_at hSky_at V₁ Tcal₁ V₂ Tcal₂ V₃ Tcal₃ hCal₁ hCal₂ hCal₃
  · rintro q ⟨hq_comp, _, _, _, _, _⟩
    have hU := (hGrp.1 Λ hN₃ ρ₃ E₃ hNorm₃ hRad₃).1
      (ψ₃ (h₂₃.1 0)) A (ψ₂ (h₁₂.1 0)) B q.1 q.2 p.1 p.2
      hq_comp hp_comp'
    exact Prod.ext hU.1 hU.2

private lemma ra_part3b
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hReadout : T_8_3_record_flow_readout_v1)
    {Λ : ℂ} {ι₂ : Type} (hι₂ : Fintype ι₂) {S₂ : RayTuple ι₂} (hS₂ : IsRayObjectT Λ S₂)
    {g₂ : MetricField} (hg₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (A : FullSpinGroup.Spin)
    (hAdm₂ : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    ∃ δ > 0, δ ≤ ρ₂ ∧
      ∀ (ι₁ : Type), Fintype ι₁ → ∀ (S₁ : RayTuple ι₁), IsRayObjectT Λ S₁ →
        ∀ (g₁ : MetricField), RayRecoversT S₁ g₁ →
          ∀ (hN₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ) (φ₁ ψ₁ : Point → Point),
            IsRayPullbackAdmissible Λ S₁ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁ →
            ∀ (h₁₂ : RayHom ι₁ ι₂),
              IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ A →
              ψ₂ (h₁₂.1 0) ∈ Metric.ball (0 : Point) δ →
              (inverseInstruction (ψ₂ (h₁₂.1 0)) A).1 ∈ Metric.ball (0 : Point) ρ₁ →
              let a := ψ₂ (h₁₂.1 0)
              IsArrowComposite hN₂ ρ₂ E₂ a A
                (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
              IsSourceArrow Λ (germRecordPair Λ g₁)
                (inverseInstruction a A).1 (inverseInstruction a A).2 (germRecordPair Λ g₂) ∧
              (∃ (h₁₂' : RayHom ι₁ ι₂) (h₂₁ : RayHom ι₂ ι₁),
                RayPhysicalComparisonGermEq S₁ S₂ (h₁₂, A) (h₁₂', A) ∧
                IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂' A ∧
                IsRayPhysicalComparison S₂ S₁ ρ₁ E₁ φ₁ ψ₁ h₂₁ A⁻¹ ∧
                h₂₁.1 0 = φ₁ (inverseInstruction a A).1 ∧
                (fun y => h₁₂'.1 (h₂₁.1 y)) =ᶠ[𝓝 (0 : Point)] id ∧
                (fun x => h₂₁.1 (h₁₂'.1 x)) =ᶠ[𝓝 (0 : Point)] id ∧
                (fun x => h₂₁.1 (h₁₂.1 x)) =ᶠ[𝓝 (0 : Point)] id) ∧
              (∃ h_rev : RayHom ι₂ ι₁,
                IsRayComparisonT (rayBasePullback h₁₂.1 S₂) S₁ h_rev ∧
                h_rev.1 =ᶠ[𝓝 (0 : Point)] id ∧
                ∀ (V₁ : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
                  (V₂ : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
                  IsContactDualTranslation S₁ V₁ Tcal₁ →
                  IsContactDualTranslationAt S₂ (h₁₂.1 0) V₂ Tcal₂ →
                  match S₁ with
                  | (_, O₁, φ₁', _, _, Q₁, _, _, _, _, _) =>
                    ∀ (ab₁ ab₂ : Bool) (z₀ : ℂ × ℂ) (i : ι₁) (j : ι₂)
                      (C₁₂ C_rev : P81SourceComparison),
                      AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i →
                      let y₀ := atlasCoord φ₁' (Q₁ 0 ab₁ ab₂ z₀) i
                      y₀ ∈ C₁₂.ray.source → C₁₂.ray y₀ ∈ C_rev.ray.source →
                      IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i j C₁₂ →
                      IsProp81ChartComparison (rayBasePullback h₁₂.1 S₂) S₁
                        V₂ Tcal₂ V₁ Tcal₁ h_rev j i C_rev →
                      ∃ W : Set P81RayChart, IsOpen W ∧ C₁₂.ray y₀ ∈ W ∧
                        W ⊆ C_rev.ray.source ∧ W ⊆ C₁₂.inverse.ray.source ∧
                        Set.EqOn C_rev.ray C₁₂.inverse.ray W ∧
                        Set.EqOn C_rev.unit C₁₂.inverse.unit W ∧
                        Set.EqOn C_rev.shift C₁₂.inverse.shift W ∧
                        Set.EqOn C_rev.affine C₁₂.inverse.affine (W ×ˢ Set.univ)) := by
  obtain ⟨hNorm₂, hRad₂, _, _, _, hψ₂_ana, hψ₂_0, _, _, hφψ₂, hball₂⟩ := hAdm₂.1
  obtain ⟨δ, hδ_pos, hδ_le, _, hM1b⟩ := hGen.2.2.2 Λ hN₂ ρ₂ E₂ A hNorm₂ hRad₂
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  intro ι₁ hι₁ S₁ hS₁ g₁ hg₁ hN₁ ρ₁ E₁ φ₁ ψ₁ hAdm₁ h₁₂ hCmp₁₂ ha_δ hinv_ball a
  obtain ⟨hNorm₁, hRad₁, hφ₁_ana, hφ₁_0, hφ₁_d, hψ₁_ana, hψ₁_0, hψ₁_d, hψφ₁, hφψ₁, hball₁⟩ := hAdm₁.1
  have ha_ball : a ∈ Metric.ball (0 : Point) ρ₂ := Metric.ball_subset_ball hδ_le ha_δ
  obtain ⟨hIso₁₂, ⟨q, ⟨hq_ball, hq_src, hq_0, hq_sp⟩, _⟩⟩ :=
    ra_part2c_i hPull hRec hP81 hGen hι₁ hι₂ hS₁ hS₂ hg₁ hg₂ hAdm₂ hNorm₂.1 le_rfl hCmp₁₂
  have hSrc12 : IsSourceArrow Λ (germRecordPair Λ g₂) a A (germRecordPair Λ g₁) := by
    have hq1 : q.1 = a := by
      change q.1 = ψ₂ (h₁₂.1 0)
      rw [hq_0]
      exact ((hball₂ q.1 hq_ball).2.2.1).symm
    rwa [hq1, hq_sp] at hq_src
  have hSrcInv : IsSourceArrow Λ (germRecordPair Λ g₁)
      (inverseInstruction a A).1 (inverseInstruction a A).2 (germRecordPair Λ g₂) :=
    hReadout.2.2.2.2.2.2.1 Λ (germRecordPair Λ g₂) (germRecordPair Λ g₁) a A hSrc12
  have hCancel : IsArrowComposite hN₂ ρ₂ E₂ a A
      (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 :=
    hGrp.2.2.2.1 Λ hN₂ ρ₂ E₂ hNorm₂ hRad₂ a ha_ball A
  refine ⟨hCancel, hSrcInv, ?_, ?_⟩
  · let Ξ₁₂ := fun x => ψ₂ (h₁₂.1 (φ₁ x))
    obtain ⟨hNormIso₁₂, hΞ₁₂_0, hBack₁₂⟩ := ra_general_to_normal_iso hPull hAdm₁.1 hAdm₂.1 hIso₁₂
    change Ξ₁₂ 0 = ψ₂ (h₁₂.1 0) at hΞ₁₂_0
    obtain ⟨Ξ₀, Ψ, hGermΞ, hΞ₀_iso, _, hΨ_iso, _, hΨ_0, hΞ₀Ψ, hΨΞ₀, _, _⟩ :=
      hM1b hN₁ ρ₁ E₁ Ξ₁₂ hNorm₁ hRad₁ hNormIso₁₂
        (by rw [hΞ₁₂_0]; exact ha_δ) (by rw [hΞ₁₂_0]; exact hinv_ball)
    let F₀ := fun x => φ₂ (Ξ₀ (ψ₁ x))
    let G₀ := fun y => φ₁ (Ψ (ψ₂ y))
    obtain ⟨hF₀_iso, _, _⟩ := ra_normal_to_general_iso hAdm₁.1 hAdm₂.1 hΞ₀_iso
    obtain ⟨hG₀_iso, hG₀_0, _⟩ := ra_normal_to_general_iso hAdm₂.1 hAdm₁.1 hΨ_iso
    change G₀ 0 = φ₁ (Ψ 0) at hG₀_0
    have hF₀_eq_h12 : F₀ =ᶠ[𝓝 (0 : Point)] h₁₂.1 := by
      have htend_ψ₁ : Tendsto ψ₁ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa only [hψ₁_0] using hψ₁_ana.continuousAt.tendsto
      filter_upwards [htend_ψ₁.eventually hGermΞ.1, hBack₁₂] with x hx1 hx2
      change φ₂ (Ξ₀ (ψ₁ x)) = h₁₂.1 x
      rw [← hx1]
      exact hx2
    let h₁₂' : RayHom ι₁ ι₂ :=
      (F₀, h₁₂.2.1, h₁₂.2.2.1, h₁₂.2.2.2.1, h₁₂.2.2.2.2.1, h₁₂.2.2.2.2.2)
    have hCmp₁₂' : IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂' A := by
      obtain ⟨_, hCmp₁₂_pb⟩ := (hPull.2.1 ι₁ ι₂ S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ A).mp hCmp₁₂
      refine (hPull.2.1 ι₁ ι₂ S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂' A).mpr
        ⟨⟨hF₀_iso.1, hF₀_iso.2.1, hF₀_iso.2.2.1, hF₀_iso.2.2.2.1⟩, ?_⟩
      rcases S₁ with ⟨U₁, O₁, φ₁', α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
      rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
      exact hPull.2.2.2.2.2.2.2.1 ι₁ ι₂ U₁ O₁ φ₁' α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁
        U₂ O₂ φ₂' α₂ c₂ _ _ G₂ H₂ I₂ Y₂ T₂ _
        (hF₀_eq_h12.symm.mono fun x hx => by dsimp only; rw [hx]) hCmp₁₂_pb
    have hGerm12 : RayPhysicalComparisonGermEq S₁ S₂ (h₁₂, A) (h₁₂', A) :=
      ra_part2c_ii_ray hPull hRec hι₁ hι₂ hS₁ hg₁ hAdm₂ le_rfl hCmp₁₂ hCmp₁₂' hF₀_eq_h12.symm rfl
    obtain ⟨D₂₁, hD₂₁, hD₂₁_sp, hD₂₁_0, _⟩ := ra_part2c_iii hPull hP81 hGen hReadout
      hι₂ hι₁ hS₂ hS₁ hg₂ hg₁ hAdm₁ hNorm₁.1 le_rfl
      (inverseInstruction a A).1 (inverseInstruction a A).2 hinv_ball hSrcInv
    have hIso₂₁_raw := (ra_part2c_i hPull hRec hP81 hGen hι₂ hι₁ hS₂ hS₁ hg₂ hg₁ hAdm₁
      hNorm₁.1 le_rfl hD₂₁.1).1
    have hMark₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι₁ hι₁ S₁ hS₁ g₁ hg₁).1
    have hMark₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ ι₂ hι₂ S₂ hS₂ g₂ hg₂).1
    have hGen1 := hGen.2.1 Λ g₂ g₁ hMark₂ hMark₁ hN₁ ρ₁ E₁ φ₁ ψ₁
      hNorm₁ hRad₁ hφ₁_ana hφ₁_0 hφ₁_d hψ₁_ana hψ₁_0 hψ₁_d hψφ₁ hφψ₁ hball₁
    obtain ⟨F_ref, _, _, hF_uniq⟩ := hGen1.1 (inverseInstruction a A) hinv_ball hSrcInv
    have hG₀_eq_D₂₁ : D₂₁.rayHom.1 =ᶠ[𝓝 (0 : Point)] G₀ := by
      have h1 := hF_uniq D₂₁.rayHom.1 hIso₂₁_raw.1 hIso₂₁_raw.2.1 hIso₂₁_raw.2.2.1
        (by rw [← hD₂₁_sp]; exact hIso₂₁_raw.2.2.2.1) hIso₂₁_raw.2.2.2.2 hD₂₁_0
      have h2 := hF_uniq G₀ hG₀_iso.1 hG₀_iso.2.1 hG₀_iso.2.2.1 hG₀_iso.2.2.2.1 hG₀_iso.2.2.2.2
        (by rw [hG₀_0, hΨ_0, hΞ₁₂_0])
      exact h1.1.trans h2.1.symm
    let h₂₁ : RayHom ι₂ ι₁ :=
      (G₀, D₂₁.rayHom.2.1, D₂₁.rayHom.2.2.1, D₂₁.rayHom.2.2.2.1, D₂₁.rayHom.2.2.2.2.1, D₂₁.rayHom.2.2.2.2.2)
    have hCmp₂₁ : IsRayPhysicalComparison S₂ S₁ ρ₁ E₁ φ₁ ψ₁ h₂₁ A⁻¹ := by
      obtain ⟨_, hCmp₂₁_pb⟩ := (hPull.2.1 ι₂ ι₁ S₂ S₁ ρ₁ E₁ φ₁ ψ₁ D₂₁.rayHom D₂₁.spin).mp hD₂₁.1
      refine (hPull.2.1 ι₂ ι₁ S₂ S₁ ρ₁ E₁ φ₁ ψ₁ h₂₁ A⁻¹).mpr
        ⟨⟨hG₀_iso.1, hG₀_iso.2.1, hG₀_iso.2.2.1, hG₀_iso.2.2.2.1⟩, ?_⟩
      rcases S₁ with ⟨U₁, O₁, φ₁', α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
      rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
      exact hPull.2.2.2.2.2.2.2.1 ι₂ ι₁ U₂ O₂ φ₂' α₂ c₂ Q₂ G₂ H₂ I₂ Y₂ T₂
        U₁ O₁ φ₁' α₁ c₁ _ _ G₁ H₁ I₁ Y₁ T₁ _
        (hG₀_eq_D₂₁.mono fun x hx => by dsimp only; rw [hx]) hCmp₂₁_pb
    have hF₀G₀ : (fun y => F₀ (G₀ y)) =ᶠ[𝓝 (0 : Point)] id := by
      have htend_ψ₂ : Tendsto ψ₂ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa only [hψ₂_0] using hψ₂_ana.continuousAt.tendsto
      have hTΨ : Tendsto (fun y => Ψ (ψ₂ y)) (𝓝 (0 : Point)) (𝓝 (Ψ 0)) :=
        hΨ_iso.1.continuousAt.tendsto.comp htend_ψ₂
      have hψφ₁_at : (fun z => ψ₁ (φ₁ z)) =ᶠ[𝓝 (Ψ 0)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by rw [hΨ_0, hΞ₁₂_0]; exact hinv_ball)] with z hz
        exact (hball₁ z hz).2.2.1
      filter_upwards [hTΨ.eventually hψφ₁_at, htend_ψ₂.eventually hΞ₀Ψ, hφψ₂] with y hy1 hy2 hy3
      change φ₂ (Ξ₀ (ψ₁ (φ₁ (Ψ (ψ₂ y))))) = y
      have hy1' : ψ₁ (φ₁ (Ψ (ψ₂ y))) = Ψ (ψ₂ y) := hy1
      have hy2' : Ξ₀ (Ψ (ψ₂ y)) = ψ₂ y := hy2
      rw [hy1', hy2']
      exact hy3
    have hG₀F₀ : (fun x => G₀ (F₀ x)) =ᶠ[𝓝 (0 : Point)] id := by
      have htend_ψ₁ : Tendsto ψ₁ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa only [hψ₁_0] using hψ₁_ana.continuousAt.tendsto
      have hTΞ₀ : Tendsto (fun x => Ξ₀ (ψ₁ x)) (𝓝 (0 : Point)) (𝓝 (Ξ₀ 0)) :=
        hΞ₀_iso.1.continuousAt.tendsto.comp htend_ψ₁
      have hψφ₂_at : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 (Ξ₀ 0)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hΞ₀_iso.2.1] with z hz
        exact (hball₂ z hz).2.2.1
      filter_upwards [hTΞ₀.eventually hψφ₂_at, htend_ψ₁.eventually hΨΞ₀, hφψ₁] with x hx1 hx2 hx3
      change φ₁ (Ψ (ψ₂ (φ₂ (Ξ₀ (ψ₁ x))))) = x
      have hx1' : ψ₂ (φ₂ (Ξ₀ (ψ₁ x))) = Ξ₀ (ψ₁ x) := hx1
      have hx2' : Ψ (Ξ₀ (ψ₁ x)) = ψ₁ x := hx2
      rw [hx1', hx2']
      exact hx3
    have hG₀h12 : (fun x => G₀ (h₁₂.1 x)) =ᶠ[𝓝 (0 : Point)] id := by
      filter_upwards [hF₀_eq_h12, hG₀F₀] with x hx1 hx2
      change G₀ (h₁₂.1 x) = x
      rw [← hx1]
      exact hx2
    exact ⟨h₁₂', h₂₁, hGerm12, hCmp₁₂', hCmp₂₁,
      by change G₀ 0 = _; rw [hG₀_0, hΨ_0, hΞ₁₂_0], hF₀G₀, hG₀F₀, hG₀h12⟩
  · have hPb₁₂ := hAdm₂.2 h₁₂.1 A hIso₁₂.1 hIso₁₂.2.1 hIso₁₂.2.2.1 hIso₁₂.2.2.2.1
    have hIdIso : IsFixedMarkIsometryVia id (pullback h₁₂.1 g₂) g₁ :=
      ⟨analyticAt_id, rfl, hasFDerivAt_id 0, (ra_pullback_id g₁ 0).trans hIso₁₂.2.2.2.2.symm⟩
    obtain ⟨h_rev, hh_rev, hh_rev_id⟩ :=
      ((hRec Λ ι₂ hι₂ (rayBasePullback h₁₂.1 S₂) hPb₁₂.1).2.2 ι₁ hι₁ S₁ hS₁
        (pullback h₁₂.1 g₂) g₁ hPb₁₂.2 hg₁).2.1 id hIdIso
    refine ⟨h_rev, hh_rev, hh_rev_id, ?_⟩
    intro V₁ Tcal₁ V₂ Tcal₂ hCal₁ hCal₂
    have hdet₁₂ : (jacobian h₁₂.1 0).det ≠ 0 :=
      hPull.2.2.2.2.2.2.1 Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂.1 h₁₂.1 A hIso₁₂.2.1 hIso₁₂.2.2.2.1
    have hCal₂_pb : IsContactDualTranslation (rayBasePullback h₁₂.1 S₂) V₂ Tcal₂ :=
      (hPull.2.2.1.1 Λ ι₂ S₂ h₁₂.1 V₂ Tcal₂ hIso₁₂.1 hdet₁₂ hPb₁₂.1).mp hCal₂
    obtain ⟨_, hCmp₁₂_pb⟩ := (hPull.2.1 ι₁ ι₂ S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ A).mp hCmp₁₂
    rcases S₁ with ⟨U₁, O₁, φ₁', α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
    let S₁' : RayTuple ι₁ := (U₁, O₁, φ₁', α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
    intro ab₁ ab₂ z₀ i j C₁₂ C_rev hi y₀ hsrc₁₂ hsrc_rev hM₁₂ hP_rev
    have hP₁₂ := (hPull.2.2.1.2 Λ ι₁ ι₂ S₁' S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i j C₁₂
      hIso₁₂.1 hdet₁₂ hPb₁₂.1).mp hM₁₂
    exact hP81.2.2.1.2.2 Λ ι₁ ι₂ hι₁ hι₂ _ _ _ h_rev hS₁ hPb₁₂.1 hCmp₁₂_pb hh_rev hh_rev_id
      V₁ Tcal₁ V₂ Tcal₂ hCal₁ hCal₂_pb ab₁ ab₂ z₀ i j C₁₂ C_rev hi hsrc₁₂ hsrc_rev hP₁₂ hP_rev

private lemma ra_part3c
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    {Λ : ℂ} {ι₂ ι₃ : Type} (hι₂ : Fintype ι₂) (hι₃ : Fintype ι₃)
    {S₂ : RayTuple ι₂} {S₃ : RayTuple ι₃} (hS₂ : IsRayObjectT Λ S₂) (hS₃ : IsRayObjectT Λ S₃)
    {g₂ g₃ : MetricField} (hg₂ : RayRecoversT S₂ g₂) (hg₃ : RayRecoversT S₃ g₃)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {hN₃ : MetricField} {ρ₃ : ℝ} {E₃ : Point → Matrix Index Index ℂ} {φ₃ ψ₃ : Point → Point}
    (hAdm₂ : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdm₃ : IsRayPullbackAdmissible Λ S₃ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃)
    {h₂₃ : RayHom ι₂ ι₃} (A B C : FullSpinGroup.Spin)
    (hCmp₂₃ : IsRayPhysicalComparison S₂ S₃ ρ₃ E₃ φ₃ ψ₃ h₂₃ A) :
    ∃ δ > 0, δ ≤ ρ₂ ∧
      ∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
        ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
          IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A b B ab AB ∧
          IsArrowComposite hN₃ ρ₃ E₃ ab AB c C dL LL ∧
          IsArrowComposite hN₂ ρ₂ E₂ b B c C bc BC ∧
          IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A bc BC dR LR ∧
          dL = dR ∧ LL = LR ∧
          ∀ (ι₀ ι₁ : Type), Fintype ι₀ → Fintype ι₁ →
            ∀ (S₀ : RayTuple ι₀) (S₁ : RayTuple ι₁),
              IsRayObjectT Λ S₀ → IsRayObjectT Λ S₁ →
              ∀ (g₀ g₁ : MetricField), RayRecoversT S₀ g₀ → RayRecoversT S₁ g₁ →
                ∀ (hN₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ)
                  (φ₁ ψ₁ : Point → Point),
                  IsRayPullbackAdmissible Λ S₁ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁ →
                  ∀ (h₁₂ : RayHom ι₁ ι₂) (h₀₁ : RayHom ι₀ ι₁)
                    (hL hR : RayHom ι₀ ι₃),
                    IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ B →
                    IsRayPhysicalComparison S₀ S₁ ρ₁ E₁ φ₁ ψ₁ h₀₁ C →
                    ψ₂ (h₁₂.1 0) = b → ψ₁ (h₀₁.1 0) = c →
                    IsRayPhysicalComparison S₀ S₃ ρ₃ E₃ φ₃ ψ₃ hL LL →
                    IsRayPhysicalComparison S₀ S₃ ρ₃ E₃ φ₃ ψ₃ hR LR →
                    hL.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 (h₀₁.1 x))) →
                    hR.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 (h₀₁.1 x))) →
                    RayPhysicalComparisonGermEq S₀ S₃ (hL, LL) (hR, LR) := by
  have hIso₂₃ := (ra_part2c_i hPull hRec hP81 hGen hι₂ hι₃ hS₂ hS₃ hg₂ hg₃ hAdm₃
    hAdm₃.1.1.1 le_rfl hCmp₂₃).1
  let Ξ₂₃ := fun y => ψ₃ (h₂₃.1 (φ₂ y))
  obtain ⟨hNormIso₂₃, hΞ₂₃_0, _⟩ := ra_general_to_normal_iso hPull hAdm₂.1 hAdm₃.1 hIso₂₃
  change Ξ₂₃ 0 = ψ₃ (h₂₃.1 0) at hΞ₂₃_0
  obtain ⟨δ, hδ_pos, hδ_le, hAssoc⟩ := hGrp.2.2.2.2.2.1 Λ hN₃ hN₂ ρ₃ ρ₂ E₃ E₂ Ξ₂₃ A B C
    hAdm₃.1.1 hAdm₃.1.2.1 hAdm₂.1.1 hAdm₂.1.2.1 hNormIso₂₃
  refine ⟨δ, hδ_pos, hδ_le, fun b hb c hc => ?_⟩
  obtain ⟨ab, bc, dL, dR, AB, BC, LL, LR, h1, h2, h3, h4, hd_eq, hL_eq⟩ := hAssoc b hb c hc
  rw [hΞ₂₃_0] at h1 h4
  refine ⟨ab, bc, dL, dR, AB, BC, LL, LR, h1, h2, h3, h4, hd_eq, hL_eq, ?_⟩
  intro ι₀ ι₁ hι₀ _ S₀ _ hS₀ _ g₀ _ hg₀ _ _ _ _ _ _ _ _ _ hL hR _ _ _ _ hCmpL hCmpR hL_ev hR_ev
  exact ra_part2c_ii_ray hPull hRec hι₀ hι₃ hS₀ hg₀ hAdm₃ le_rfl hCmpL hCmpR
    (hL_ev.trans hR_ev.symm) hL_eq

/-! ### Main Theorem Assembly -/

theorem S_8_3_ray_affine_physical_hom_v1_v1
    (hPull : T_8_3_ray_affine_pullback_v1)
    (hRec : T_4_3_ray_recognition)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hReadout : T_8_3_record_flow_readout_v1) :
    T_8_3_ray_affine_physical_hom_v1 := by
  refine ⟨⟨ra_scalePlaneGram_det, fun Λ ι S hS => ra_sixFiber_generation hS⟩,
    ?_, hPull.2.1, ?_, ⟨?_, ?_, ?_⟩⟩
  · -- (2a) Existence and shrinking of admissible canonical normal charts
    intro Λ κ hκ S₂ hS₂ g₂ hg₂
    have hMark₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ κ hκ S₂ hS₂ g₂ hg₂).1
    constructor
    · obtain ⟨hN₂, ρ₀, E₂, φ₂, ψ₂, hNorm, hRad, hφ_ana, hφ_0, hφ_d,
        hψ_ana, hψ_0, hψ_d, hψφ, hφψ, hball, _, _⟩ := (hGen.1 Λ g₂ hMark₂).1
      obtain ⟨ρ₂, _, _, hAdm⟩ := hPull.1 Λ κ hκ S₂ hS₂ g₂ hg₂ hN₂ ρ₀ E₂ φ₂ ψ₂
        ⟨hNorm, hRad, hφ_ana, hφ_0, hφ_d, hψ_ana, hψ_0, hψ_d, hψφ, hφψ, hball⟩
      exact ⟨hN₂, ρ₂, E₂, φ₂, ψ₂, hAdm⟩
    · intro hN₂ ρ₀ E₂ φ₂ ψ₂ hNC
      exact hPull.1 Λ κ hκ S₂ hS₂ g₂ hg₂ hN₂ ρ₀ E₂ φ₂ ψ₂ hNC
  · -- (2c) & (2d) All 4 physical Hom bijections, 6D vertical rigidity, Prop 8.1 lift, central arrow
    intro Λ κ hκ S₂ hS₂ g₂ hg₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
    refine ⟨?_, ra_part2d hPull hCal hP81 hGen hκ hS₂ hg₂ hAdm⟩
    intro ι hι S₁ hS₁ g₁ hg₁ ρ' hρ'pos hρ'le
    refine ⟨fun h A hCmp => ra_part2c_i hPull hRec hP81 hGen hι hκ hS₁ hS₂ hg₁ hg₂ hAdm hρ'pos hρ'le hCmp,
      fun h₁ h₂ A₁ A₂ hC₁ hC₂ hψ hA =>
        ra_part2c_ii_ray hPull hRec hι hκ hS₁ hg₁ hAdm hρ'le hC₁ hC₂ hψ hA,
      fun D₁ D₂ hD₁ hD₂ hψ hA =>
        ra_part2c_ii_aff hPull hRec hP81 hι hκ hS₁ hg₁ hAdm hρ'le hD₁ hD₂ hψ hA,
      fun a A ha hSrc =>
        ra_part2c_iii hPull hP81 hGen hReadout hι hκ hS₁ hS₂ hg₁ hg₂ hAdm hρ'pos hρ'le a A ha hSrc,
      ra_part2c_iv hPull hRec hP81 hGen hReadout hι hκ hS₁ hS₂ hg₁ hg₂ hAdm hρ'pos hρ'le⟩
  · -- (3a) Composition across source, metric, ray, and contact-affine presentations
    intro Λ ι₂ ι₃ hι₂ hι₃ S₂ S₃ hS₂ hS₃ g₂ g₃ hg₂ hg₃ hN₂ ρ₂ E₂ φ₂ ψ₂ hN₃ ρ₃ E₃ φ₃ ψ₃ hAdm₂ hAdm₃ h₂₃ A hCmp₂₃
    exact ra_part3a hPull hRec hP81 hGen hGrp hReadout
      hι₂ hι₃ hS₂ hS₃ hg₂ hg₃ hAdm₂ hAdm₃ hCmp₂₃
  · -- (3b) Inverse law (-A⁻¹ a, A⁻¹) across source, metric, ray, and contact-affine presentations
    intro Λ ι₂ hι₂ S₂ hS₂ g₂ hg₂ hN₂ ρ₂ E₂ φ₂ ψ₂ A hAdm₂
    exact ra_part3b hPull hRec hP81 hGen hGrp hReadout hι₂ hS₂ hg₂ A hAdm₂
  · -- (3c) Exact SL_2 × SL_2 associativity
    intro Λ ι₂ ι₃ hι₂ hι₃ S₂ S₃ hS₂ hS₃ g₂ g₃ hg₂ hg₃ hN₂ ρ₂ E₂ φ₂ ψ₂ hN₃ ρ₃ E₃ φ₃ ψ₃ hAdm₂ hAdm₃ h₂₃ A B C hCmp₂₃
    exact ra_part3c hPull hRec hP81 hGen hGrp hι₂ hι₃ hS₂ hS₃ hg₂ hg₃ hAdm₂ hAdm₃ A B C hCmp₂₃

end ProjectiveTwistorEinsteinGerms.Cards

end