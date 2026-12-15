module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_initialized_alpha_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_uniform_alpha_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_joint_commuting_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The algebra of the sections and the fiberwise inverse calculations are those of
the single-background short-leaf atlas. The new uniform tube is formed in the
parameter, time, spatial and angular variables together. The derivative tested
on the tube is the fiber derivative of precisely the same joint hit map.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped BigOperators Matrix Topology

/-! ### Coordinate linear maps, calculus wrappers, and norm inequalities -/

private theorem sq_fin2_eq (A : SpinIndex) : A = 0 ∨ A = 1 :=
  match A with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem convex_is_const_of_hasFDerivAt_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set E} (hsO : IsOpen s) (hsC : Convex ℝ s) {f : E → F}
    (hf : ∀ x ∈ s, HasFDerivAt f (0 : E →L[ℂ] F) x) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y :=
  hsC.is_const_of_fderivWithin_eq_zero
    (fun z hz => ((hf z hz).restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [fderivWithin_of_isOpen hsO hz, ((hf z hz).restrictScalars ℝ).fderiv]; rfl)
    hx hy

private def alphaFreeLM (a : Bool) : Point →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := alphaFree a
  map_add' x y := by cases a <;> rfl
  map_smul' c x := by cases a <;> rfl

private def alphaFreeCLM (a : Bool) : Point →L[ℂ] (Fin 2 → ℂ) :=
  (alphaFreeLM a).toContinuousLinearMap

private def alphaSectionLM (a : Bool) : (Fin 3 → ℂ) →ₗ[ℂ] (Point × ℂ) where
  toFun := alphaSection a
  map_add' z w := by
    cases a <;> apply Prod.ext
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
  map_smul' c z := by
    cases a <;> apply Prod.ext
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
    · ext ⟨A, A'⟩; rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]

private def alphaSectionCLM (a : Bool) : (Fin 3 → ℂ) →L[ℂ] (Point × ℂ) :=
  (alphaSectionLM a).toContinuousLinearMap

private def alphaProjLM (a : Bool) : (Point × ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := alphaProj a
  map_add' p q := by
    ext i; fin_cases i <;> cases a <;> simp [alphaProj, alphaTrans, alphaU, alphaV]
  map_smul' c p := by
    ext i; fin_cases i <;> cases a <;> simp [alphaProj, alphaTrans, alphaU, alphaV]

private def alphaProjCLM (a : Bool) : (Point × ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  (alphaProjLM a).toContinuousLinearMap

private theorem alphaFree_alphaSection (a : Bool) (z : Fin 3 → ℂ) :
    alphaFree a (alphaSection a z).1 = 0 := by
  ext A; cases a <;> rcases sq_fin2_eq A with rfl | rfl <;>
    simp [alphaFree, alphaSection, alphaMkPoint, alphaU, alphaV]

private theorem alphaProj_alphaSection (a : Bool) (z : Fin 3 → ℂ) :
    alphaProj a (alphaSection a z) = z := by
  ext i; fin_cases i <;> cases a <;>
    simp [alphaProj, alphaSection, alphaTrans, alphaMkPoint, alphaU, alphaV]

private theorem alphaSection_alphaProj_of_free_zero (a : Bool) (p : Point × ℂ)
    (h0 : alphaFree a p.1 = 0) :
    alphaSection a (alphaProj a p) = p := by
  apply Prod.ext
  · ext ⟨A, A'⟩
    have hA : alphaFree a p.1 A = 0 := congrFun h0 A
    cases a <;> rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
      simp_all [alphaSection, alphaProj, alphaFree, alphaTrans, alphaMkPoint, alphaU, alphaV]
  · cases a <;> simp [alphaSection, alphaProj]

private theorem alphaProj_zero (a : Bool) (ζ : ℂ) :
    alphaProj a ((0 : Point), ζ) = ![0, 0, ζ] := by
  ext i; fin_cases i <;> cases a <;> simp [alphaProj, alphaTrans, alphaU, alphaV]

private theorem norm_alphaFree_le (a : Bool) (x : Point) : ‖alphaFree a x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun A => ?_)
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem norm_alphaSection_fst_le (a : Bool) (z : Fin 3 → ℂ) :
    ‖(alphaSection a z).1‖ ≤ max ‖z 0‖ ‖z 1‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (z 0)) (le_max_left _ _))).mpr
    (fun ⟨A, A'⟩ => ?_)
  cases a <;> rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq A' with rfl | rfl <;>
    simp [alphaSection, alphaMkPoint]

private theorem alphaFieldNorm_at_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (hE0 : E 0 = 1) (hB0 : ∀ m : Index, primedSpinConn h E 0 m = 0)
    (a : Bool) (ζ : ℂ) (A : SpinIndex) :
    alphaFieldNorm h E a A ((0 : Point), ζ) =
      (fun idx =>
        if idx.1 = A then
          if a then (if idx.2 = 0 then 1 else -ζ) else (if idx.2 = 0 then -ζ else 1)
        else 0,
       0) := by
  have hPiUp : ∀ A' : SpinIndex, alphaPiUp a ζ A' =
      if a then (if A' = 0 then -1 else ζ) else (if A' = 0 then -ζ else 1) := by
    intro A'
    cases a <;> rcases sq_fin2_eq A' with rfl | rfl <;>
      simp [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]
  have hX (C : SpinIndex) : alphaSpaceVec E a C ((0 : Point), ζ) =
      fun idx => if idx.1 = C then alphaPiUp a ζ idx.2 else 0 := by
    simp only [alphaSpaceVec, hE0, Matrix.one_mulVec]
  have hMinor : alphaFreeMinor E a ((0 : Point), ζ) = if a then (-1) else (1) := by
    ext B C
    cases a <;> rcases sq_fin2_eq B with rfl | rfl <;> rcases sq_fin2_eq C with rfl | rfl <;>
      simp [alphaFreeMinor, alphaFree, alphaU, alphaV, hX, hPiUp]
  have hInv : (alphaFreeMinor E a ((0 : Point), ζ))⁻¹ = if a then (-1) else (1) := by
    rw [hMinor]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_one]
    · simp only [↓reduceIte]
      have hneg : (-1 : Matrix SpinIndex SpinIndex ℂ) * (-1) = 1 := by simp
      exact Matrix.inv_eq_right_inv hneg
  have hBdir (v : Point) : primedSpinConnDir h E 0 v = 0 := by
    simp only [primedSpinConnDir, hB0, smul_zero, Finset.sum_const_zero]
  have hL2 (C : SpinIndex) : (alphaField h E a C ((0 : Point), ζ)).2 = 0 := by
    simp only [alphaField, alphaHorizLift, hBdir, alphaSpinQuad, Matrix.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero]
  apply Prod.ext
  · ext ⟨B, B'⟩
    simp only [alphaFieldNorm, hInv]
    have hL1 (C : SpinIndex) : (alphaField h E a C ((0 : Point), ζ)).1 (B, B') =
        if B = C then alphaPiUp a ζ B' else 0 := by
      simp only [alphaField, alphaHorizLift, hX]
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL1]
    cases a <;> rcases sq_fin2_eq A with rfl | rfl <;> rcases sq_fin2_eq B with rfl | rfl <;>
      rcases sq_fin2_eq B' with rfl | rfl <;>
      simp [hPiUp]
  · simp only [alphaFieldNorm, Prod.snd_sum, Prod.smul_snd, hL2, smul_zero, Finset.sum_const_zero]

/-! ### Free-coordinate linearity, stay radius, and central differential of `H` -/

private theorem free_linearity_on_ball (a : Bool) (r_fl : ℝ) (hr_fl : 0 < r_fl)
    (E₀ E₁ : Point × ℂ → Point × ℂ) (Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (p : Point × ℂ)
    (hInit : Ψ 0 p = p)
    (hDeriv : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r_fl,
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p)))
        lam)
    (hFree0 : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r_fl, alphaFree a (E₀ (Ψ lam p)).1 = Pi.single 0 1)
    (hFree1 : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r_fl, alphaFree a (E₁ (Ψ lam p)).1 = Pi.single 1 1)
    (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl) :
    alphaFree a (Ψ lam p).1 = alphaFree a p.1 + lam := by
  let L : Point × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    (alphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ)
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun mu => L (Ψ mu p) - mu
  have hfD (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) r_fl) :
      HasFDerivAt f (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) mu := by
    have h1 := (L.hasFDerivAt.comp mu (hDeriv mu hmu)).sub (hasFDerivAt_id mu)
    have hzero : L.comp
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ mu p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ mu p))) -
        ContinuousLinearMap.id ℂ (Fin 2 → ℂ) = 0 := by
      apply ContinuousLinearMap.ext; intro v
      change L (v 0 • E₀ (Ψ mu p) + v 1 • E₁ (Ψ mu p)) - v = 0
      rw [map_add, map_smul, map_smul]
      change v 0 • alphaFree a (E₀ (Ψ mu p)).1 + v 1 • alphaFree a (E₁ (Ψ mu p)).1 - v = 0
      rw [hFree0 mu hmu, hFree1 mu hmu]
      ext i; rcases sq_fin2_eq i with rfl | rfl <;> simp
    change HasFDerivAt f _ mu at h1
    rwa [hzero] at h1
  have hconst := convex_is_const_of_hasFDerivAt_zero isOpen_ball (convex_ball (0 : Fin 2 → ℂ) r_fl)
    hfD hlam (mem_ball_self hr_fl)
  have h0 : f 0 = alphaFree a p.1 := by simp [f, L, alphaFreeCLM, alphaFreeLM, hInit]
  have heq : alphaFree a (Ψ lam p).1 - lam = alphaFree a p.1 := hconst.trans h0
  exact eq_add_of_sub_eq heq

private theorem H_deriv_at_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (hE0 : E 0 = 1) (hB0 : ∀ m : Index, primedSpinConn h E 0 m = 0)
    (a : Bool) (r_fl : ℝ) (hr_fl : 0 < r_fl)
    (Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (hΨAn : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2)
      (ball (0 : Fin 2 → ℂ) r_fl ×ˢ (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))))
    (hΨInit : ∀ p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2), Ψ 0 p = p)
    (hΨDeriv0 : ∀ p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2),
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 0 p) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm h E a 1 p))
        0)
    (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2)) (dx : Point) (dζ : ℂ) :
    fderiv ℂ (fun p : Point × ℂ => alphaProj a (Ψ (-alphaFree a p.1) p)) ((0 : Point), ζ) (dx, dζ) =
      ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ] := by
  let p₀ : Point × ℂ := ((0 : Point), ζ)
  have hp₀ : p₀ ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) := ⟨mem_ball_self hr_fl, hζ⟩
  let gCLM : Point × ℂ →L[ℂ] (Fin 2 → ℂ) × (Point × ℂ) :=
    (-((alphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ))).prod
      (ContinuousLinearMap.id ℂ (Point × ℂ))
  have hΨdiff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀) :=
    (hΨAn (0, p₀) ⟨mem_ball_self hr_fl, hp₀⟩).differentiableAt
  have hg0 : gCLM p₀ = (0, p₀) := by
    apply Prod.ext
    · ext A; cases a <;> simp [gCLM, alphaFreeCLM, alphaFreeLM, alphaFree, alphaU, alphaV, p₀]
    · rfl
  have hΨdiff' : HasFDerivAt (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2)
      (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)) (gCLM p₀) := by
    rw [hg0]; exact hΨdiff.hasFDerivAt
  have hΨcomp : HasFDerivAt (fun p : Point × ℂ => alphaProj a (Ψ (-alphaFree a p.1) p))
      ((alphaProjCLM a).comp ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)).comp
        gCLM)) p₀ :=
    (alphaProjCLM a).hasFDerivAt.comp p₀ (hΨdiff'.comp p₀ (gCLM.hasFDerivAt (x := p₀)))
  rw [hΨcomp.fderiv]
  change alphaProj a (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)
    (-alphaFree a dx, (dx, dζ))) = _
  have hsplit : (-alphaFree a dx, (dx, dζ)) =
      (-alphaFree a dx, ((0 : Point), (0 : ℂ))) + ((0 : Fin 2 → ℂ), (dx, dζ)) := by
    apply Prod.ext <;> simp
  rw [hsplit, map_add]
  have hFirst : fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)
      (-alphaFree a dx, ((0 : Point), (0 : ℂ))) =
      (-alphaFree a dx 0) • alphaFieldNorm h E a 0 p₀ +
      (-alphaFree a dx 1) • alphaFieldNorm h E a 1 p₀ := by
    have hinl : HasFDerivAt (fun mu : Fin 2 → ℂ => (mu, p₀))
        (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Point × ℂ)) 0 :=
      (hasFDerivAt_id (0 : Fin 2 → ℂ)).prodMk (hasFDerivAt_const p₀ 0)
    have hc := (hΨdiff.hasFDerivAt.comp 0 hinl).fderiv
    have hd := (hΨDeriv0 p₀ hp₀).fderiv
    exact congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point × ℂ => L (-alphaFree a dx)) (hc.symm.trans hd)
  have hSecond : fderiv ℂ (fun q : (Fin 2 → ℂ) × (Point × ℂ) => Ψ q.1 q.2) (0, p₀)
      ((0 : Fin 2 → ℂ), (dx, dζ)) = (dx, dζ) := by
    have hinr : HasFDerivAt (fun p : Point × ℂ => ((0 : Fin 2 → ℂ), p))
        (ContinuousLinearMap.inr ℂ (Fin 2 → ℂ) (Point × ℂ)) p₀ :=
      (hasFDerivAt_const (0 : Fin 2 → ℂ) p₀).prodMk (hasFDerivAt_id p₀)
    have hc := (hΨdiff.hasFDerivAt.comp p₀ hinr).fderiv
    have hEqId : (fun p : Point × ℂ => Ψ 0 p) =ᶠ[𝓝 p₀] id := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp₀] with q hq
      exact hΨInit q hq
    have hId : fderiv ℂ (fun p : Point × ℂ => Ψ 0 p) p₀ = ContinuousLinearMap.id ℂ (Point × ℂ) := by
      simpa only [(hasFDerivAt_id p₀).fderiv] using (hEqId.fderiv (𝕜 := ℂ)).self_of_nhds
    exact congrArg (fun L : Point × ℂ →L[ℂ] Point × ℂ => L (dx, dζ)) (hc.symm.trans hId)
  rw [hFirst, hSecond, alphaFieldNorm_at_zero h E hE0 hB0 a ζ 0,
    alphaFieldNorm_at_zero h E hE0 hB0 a ζ 1]
  ext i
  fin_cases i <;> cases a <;>
    simp [alphaProj, alphaTrans, alphaFree, alphaU, alphaV, alphaPiLow, Fin.sum_univ_two] <;> ring


/-- Simultaneously thicken the two zero sections over every retained angle
and parameter. This tube will control both the image and the fiber derivative. -/
private theorem joint_tube {P : Type} [NormedAddCommGroup P]
    {K : Set P} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (D : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Prop)
    (hD : ∀ b ∈ K, ∀ ζ ∈ closedBall (0 : ℂ) 2, ∀ a,
      ∀ᶠ q : P × ((Fin 2 → ℂ) × (Point × ℂ)) in 𝓝 (b, 0, 0, ζ),
        D q.1 a q.2.1 q.2.2) :
    ∃ (U : Set P) (s : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < s ∧ 4 * s ≤ r ∧
      ∀ b ∈ U, ∀ a, ∀ y ∈ closedBall (0 : Fin 2 → ℂ) (2 * s),
        ∀ p ∈ closedBall (0 : Point) s ×ˢ closedBall (0 : ℂ) 2, D b a y p := by
  let C : Set (P × (((Fin 2 → ℂ) × Point) × ℂ)) :=
    {z | ∀ a, D z.1 a z.2.1.1 (z.2.1.2, z.2.2)}
  have hC : K ×ˢ ({(0 : (Fin 2 → ℂ) × Point)} ×ˢ closedBall (0 : ℂ) 2) ⊆ interior C := by
    rintro ⟨b, v, ζ⟩ ⟨hb, hv, hζ⟩
    change v = 0 at hv
    subst v
    rw [mem_interior_iff_mem_nhds]
    let m := fun z : P × (((Fin 2 → ℂ) × Point) × ℂ) => (z.1, z.2.1.1, z.2.1.2, z.2.2)
    have hm : Continuous m := by unfold m; fun_prop
    have hd : ∀ᶠ q : P × ((Fin 2 → ℂ) × (Point × ℂ)) in 𝓝 (b, 0, 0, ζ),
        ∀ a, D q.1 a q.2.1 q.2.2 :=
      eventually_all.mpr (hD b hb ζ hζ)
    exact (hm.tendsto (b, 0, ζ)).eventually hd
  obtain ⟨U, B, hU, hB, hKU, hB0, hUB⟩ := generalized_tube_lemma hK
    (isCompact_singleton.prod (isCompact_closedBall (0 : ℂ) 2)) isOpen_interior hC
  obtain ⟨V, A, hV, -, hV0, hA, hVA⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall (0 : ℂ) 2) hB hB0
  obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (hV0 (mem_singleton (0 : (Fin 2 → ℂ) × Point))))
  let s := min (d / 4) (r / 4)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsd : s ≤ d / 4 := min_le_left _ _
  have hsr : s ≤ r / 4 := min_le_right _ _
  refine ⟨U, s, hU, hKU, hs, by linarith, ?_⟩
  intro b hb a y hy p hp
  have hv : (y, p.1) ∈ V := by
    apply hdV
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by linarith [mem_closedBall_zero_iff.mp hy], by linarith [mem_closedBall_zero_iff.mp hp.1]⟩
  exact (interior_subset (hUB (show (b, (y, p.1), p.2) ∈ U ×ˢ B from
    ⟨hb, hVA ⟨hv, hA hp.2⟩⟩))) a

private theorem joint_stay {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {K V : Set P} (hK : IsCompact K) (hKV : K ⊆ V) {r : ℝ} (hr : 0 < r)
    (Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (hΨ : ∀ a, AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
      (V ×ˢ (ball (0 : Fin 2 → ℂ) r ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2)))))
    (hInit : ∀ b ∈ V, ∀ a, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2), Ψ b a 0 p = p)
    (hH : ∀ a, AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
       (V ×ˢ (ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2))))
    (h0 : ∀ b ∈ V, ∀ a (ζ : ℂ), ζ ∈ ball (0 : ℂ) (7 / 2) →
      (fderiv ℂ (H b a) ((0 : Point), ζ) (0, 1)) 2 = 1) :
    ∃ (U : Set P) (s : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < s ∧ 4 * s ≤ r ∧
      ∀ b ∈ U, ∀ a, ∀ y ∈ closedBall (0 : Fin 2 → ℂ) (2 * s),
        ∀ p ∈ closedBall (0 : Point) s ×ˢ closedBall (0 : ℂ) 2,
          Ψ b a y p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2) ∧
          (fderiv ℂ (H b a) p (0, 1)) 2 ≠ 0 := by
  let A := ball (0 : Point) r ×ˢ ball (0 : ℂ) (7 / 2)
  have hA : IsOpen A := isOpen_ball.prod isOpen_ball
  apply joint_tube hK hr (fun b a y p => Ψ b a y p ∈ A ∧ (fderiv ℂ (H b a) p (0, 1)) 2 ≠ 0)
  intro b hb ζ hζ a
  let p : Point × ℂ := (0, ζ)
  have hz : ζ ∈ ball (0 : ℂ) (7 / 2) := closedBall_subset_ball (by norm_num) hζ
  have hp : p ∈ A := ⟨mem_ball_self hr, hz⟩
  have hi : Ψ b a 0 p ∈ A := by rw [hInit b (hKV hb) a p hp]; exact hp
  have hstay := (hΨ a (b, 0, p) ⟨hKV hb, mem_ball_self hr, hp⟩).continuousAt
  let G := fun z : P × (Point × ℂ) => H z.1 a z.2
  have hG : AnalyticAt ℂ G (b, p) := hH a _ ⟨hKV hb, hp⟩
  let f := fun z : P × (Point × ℂ) => (fderiv ℂ G z (0, 0, 1)) 2
  have hEval : Continuous (fun L : P × (Point × ℂ) →L[ℂ] (Fin 3 → ℂ) =>
      (L (0, 0, 1)) 2) :=
    (continuous_apply (2 : Fin 3)).comp
      (ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) ((0 : P), (0 : Point), (1 : ℂ))).continuous
  have hf : ContinuousAt f (b, p) := hEval.continuousAt.comp hG.fderiv.continuousAt
  have heq (z : P × (Point × ℂ)) (hz' : AnalyticAt ℂ G z) :
      (fderiv ℂ (H z.1 a) z.2 (0, 1)) 2 = f z := by
    have hi' : HasFDerivAt (fun p : Point × ℂ => (z.1, p))
        (ContinuousLinearMap.inr ℂ P (Point × ℂ)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hdG : HasFDerivAt G (fderiv ℂ G z) (z.1, z.2) :=
      hz'.differentiableAt.hasFDerivAt
    have hd := (hdG.comp (f := fun p : Point × ℂ => (z.1, p)) z.2 hi').fderiv
    exact congrArg (fun L : (Point × ℂ) →L[ℂ] (Fin 3 → ℂ) => L (0, 1) 2) hd
  have hne : f (b, p) ≠ 0 := by
    rw [← heq _ hG, h0 b (hKV hb) a ζ hz]
    exact one_ne_zero
  let j := fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => (q.1, q.2.2)
  have hj : Continuous j := by unfold j; fun_prop
  have hj0 : Tendsto j (𝓝 (b, (0 : Fin 2 → ℂ), p)) (𝓝 (b, p)) := hj.tendsto _
  refine Filter.Eventually.and (hstay (hA.mem_nhds hi)) ?_
  filter_upwards [hj0.eventually (hf.eventually_ne hne), hj0.eventually hG.eventually_analyticAt] with q hq hqa
  change (fderiv ℂ (H (j q).1 a) (j q).2 (0, 1)) 2 ≠ 0
  rw [heq (j q) hqa]
  exact hq

/-- Normalize the two fields on one parent, integrate simultaneously in each
chart, and use the group law on the common tube to invert the hits. -/
theorem S_e_2_initialized_alpha_family_v1_v1
    (hAlpha : T_e_2_uniform_alpha_family_v1)
    (hFlow : T_e_2_joint_commuting_flow_v1)
    (hInt : T_7_2_alpha_integrable) :
    T_e_2_initialized_alpha_family_v1 := by
  intro P _ _ _ W K Λ g ρ E hW hK hKne hKW hData hg hE
  obtain ⟨V, R₀, hV, hKV, hVW, hR₀pos, hR₀ρ, hAn, hFields⟩ :=
    hAlpha P W K Λ g ρ E hW hK hKne hKW hData hg hE
  have hFlowOne (a : Bool) :=
    hFlow P V K R₀ (fun b => alphaFieldNorm (g b) (E b) a 0)
      (fun b => alphaFieldNorm (g b) (E b) a 1) hV hK hKV hR₀pos
      (hAn a 0).1 (hAn a 1).1 (fun b hb p hp => (hFields b hb a p hp.1 hp.2).2.2.1)
  obtain ⟨Uf, rf, Ψf, hUf, hKUf, hUfV, hrf, hrfR, hΨfAn, hF⟩ := hFlowOne false
  obtain ⟨Ut, rt, Ψt, hUt, hKUt, -, hrt, -, hΨtAn, hG⟩ := hFlowOne true
  let U := Uf ∩ Ut
  have hUV : U ⊆ V := inter_subset_left.trans hUfV
  have hKU : K ⊆ U := subset_inter hKUf hKUt
  let r_fl : ℝ := min rf rt
  have hr_fl : 0 < r_fl := lt_min hrf hrt
  have hr_fl_R₀ : r_fl ≤ R₀ := (min_le_left _ _).trans hrfR
  let Ψ : P → Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ :=
    fun b a => if a then Ψt b else Ψf b
  have hΨAn (a : Bool) :
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Point × ℂ)) => Ψ q.1 a q.2.1 q.2.2)
        (U ×ˢ (ball (0 : Fin 2 → ℂ) r_fl ×ˢ (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)))) := by
    cases a
    · exact hΨfAn.mono (prod_mono inter_subset_left (prod_mono (ball_subset_ball (min_le_left _ _))
        (prod_mono (ball_subset_ball (min_le_left _ _)) subset_rfl)))
    · exact hΨtAn.mono (prod_mono inter_subset_right (prod_mono (ball_subset_ball (min_le_right _ _))
        (prod_mono (ball_subset_ball (min_le_right _ _)) subset_rfl)))
  have hΨInit (b : P) (hb : b ∈ U) (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :
      Ψ b a 0 p = p := by
    cases a
    · exact (hF b hb.1).1 p ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
    · exact (hG b hb.2).1 p ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
  have hΨProp (b : P) (hb : b ∈ U) (a : Bool) (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl)
      (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :
      Ψ b a lam p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ b a mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm (g b) (E b) a 0 (Ψ b a lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (alphaFieldNorm (g b) (E b) a 1 (Ψ b a lam p)))
        lam := by
    cases a
    · have h1 := (hF b hb.1).2.1 lam (ball_subset_ball (min_le_left _ _) hlam) p
        ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := (hG b hb.2).2.1 lam (ball_subset_ball (min_le_right _ _) hlam) p
        ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
      exact ⟨h1.1, h1.2.1⟩
  have hΨGrp (b : P) (hb : b ∈ U) (a : Bool) (lam mu : Fin 2 → ℂ)
      (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) r_fl)
      (hsum : lam + mu ∈ ball (0 : Fin 2 → ℂ) r_fl)
      (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))
      (hΨp : Ψ b a lam p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) :
      Ψ b a mu (Ψ b a lam p) = Ψ b a (lam + mu) p := by
    cases a
    · exact (hF b hb.1).2.2 lam mu (ball_subset_ball (min_le_left _ _) hlam)
        (ball_subset_ball (min_le_left _ _) hmu) (ball_subset_ball (min_le_left _ _) hsum)
        p ⟨ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩
        ⟨ball_subset_ball (min_le_left _ _) hΨp.1, hΨp.2⟩
    · exact (hG b hb.2).2.2 lam mu (ball_subset_ball (min_le_right _ _) hlam)
        (ball_subset_ball (min_le_right _ _) hmu) (ball_subset_ball (min_le_right _ _) hsum)
        p ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩
        ⟨ball_subset_ball (min_le_right _ _) hΨp.1, hΨp.2⟩
  have hFreeLin (b : P) (hb : b ∈ U) (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))
      (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r_fl) :
      alphaFree a (Ψ b a lam p).1 = alphaFree a p.1 + lam :=
    free_linearity_on_ball a r_fl hr_fl (alphaFieldNorm (g b) (E b) a 0) (alphaFieldNorm (g b) (E b) a 1) (Ψ b a) p
      (hΨInit b hb a p hp)
      (fun mu hmu => (hΨProp b hb a mu hmu p hp).2)
      (fun mu hmu => ((hFields b (hUV hb) a _ (hΨProp b hb a mu hmu p hp).1.1 (hΨProp b hb a mu hmu p hp).1.2).2.1 0).2.1)
      (fun mu hmu => ((hFields b (hUV hb) a _ (hΨProp b hb a mu hmu p hp).1.1 (hΨProp b hb a mu hmu p hp).1.2).2.1 1).2.1)
      lam hlam
  let H : P → Bool → Point × ℂ → Fin 3 → ℂ :=
    fun b a p => alphaProj a (Ψ b a (-alphaFree a p.1) p)
  let Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ :=
    fun b a y z => Ψ b a y (alphaSection a z)
  have hHAn (a : Bool) :
      AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => H q.1 a q.2)
        (U ×ˢ (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2))) := by
    rintro ⟨b, p⟩ ⟨hb, hp⟩
    let gCLM : Point × ℂ →L[ℂ] (Fin 2 → ℂ) × (Point × ℂ) :=
      (-((alphaFreeCLM a).comp (ContinuousLinearMap.fst ℂ Point ℂ))).prod
        (ContinuousLinearMap.id ℂ (Point × ℂ))
    have hnf : -alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) r_fl := by
      rw [mem_ball_zero_iff, norm_neg]
      exact (norm_alphaFree_le a p.1).trans_lt (mem_ball_zero_iff.mp hp.1)
    have h1 : AnalyticAt ℂ (fun q : P × (Point × ℂ) => Ψ q.1 a (-alphaFree a q.2.1) q.2) (b, p) :=
      (hΨAn a (b, -alphaFree a p.1, p) ⟨hb, hnf, hp⟩).comp
        (f := fun q : P × (Point × ℂ) => (q.1, gCLM q.2))
        (x := (b, p)) (analyticAt_fst.prod ((gCLM.analyticAt p).comp analyticAt_snd))
    exact ((alphaProjCLM a).analyticAt (Ψ b a (-alphaFree a p.1) p)).comp
      (f := fun q : P × (Point × ℂ) => Ψ q.1 a (-alphaFree a q.2.1) q.2) (x := (b, p)) h1
  have hΓAn (a : Bool) :
      AnalyticOnNhd ℂ (fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => Γ q.1 a q.2.1 q.2.2)
        (U ×ˢ (ball (0 : Fin 2 → ℂ) r_fl ×ˢ
          {z : Fin 3 → ℂ | ‖z 0‖ < r_fl ∧ ‖z 1‖ < r_fl ∧ ‖z 2‖ < 7 / 2})) := by
    rintro ⟨b, lam, z⟩ ⟨hb, hlam, hz0, hz1, hz2⟩
    let inCLM : (Fin 2 → ℂ) × (Fin 3 → ℂ) →L[ℂ] (Fin 2 → ℂ) × (Point × ℂ) :=
      ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) (alphaSectionCLM a)
    have hs1 : (alphaSection a z).1 ∈ ball (0 : Point) r_fl :=
      mem_ball_zero_iff.mpr ((norm_alphaSection_fst_le a z).trans_lt (max_lt hz0 hz1))
    have hs2 : (alphaSection a z).2 ∈ ball (0 : ℂ) (7 / 2) := by
      cases a <;> simpa [alphaSection] using hz2
    exact (hΨAn a (b, lam, alphaSection a z) ⟨hb, hlam, hs1, hs2⟩).comp
      (f := fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => (q.1, inCLM q.2))
      (x := (b, lam, z)) (analyticAt_fst.prod ((inCLM.analyticAt (lam, z)).comp
        (f := fun q : P × ((Fin 2 → ℂ) × (Fin 3 → ℂ)) => q.2) (x := (b, lam, z)) analyticAt_snd))
  have hdH0 (b : P) (hb : b ∈ U) (a : Bool) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2))
      (dx : Point) (dζ : ℂ) :
      fderiv ℂ (H b a) ((0 : Point), ζ) (dx, dζ) =
        ![∑ A', dx (0, A') * alphaPiLow a ζ A', ∑ A', dx (1, A') * alphaPiLow a ζ A', dζ] := by
    obtain ⟨hNorm, hRad, hWeyl⟩ := hData b (hVW (hUV hb))
    have hConn0 := (hInt (Λ b) (g b) ρ (E b) hNorm hRad hWeyl).2.1
    have hB0 : ∀ m : Index, primedSpinConn (g b) (E b) 0 m = 0 := fun m => (hConn0 m).2.1
    refine H_deriv_at_zero (g b) (E b) hRad.1 hB0 a r_fl hr_fl (Ψ b a) ?_ (hΨInit b hb a)
      ?_ ζ hζ dx dζ
    · intro q hq
      exact (hΨAn a (b, q) ⟨hb, hq⟩).comp (f := fun z => (b, z)) (x := q)
        (analyticAt_const.prod analyticAt_id)
    · intro p hp
      have h1 := (hΨProp b hb a 0 (mem_ball_self hr_fl) p hp).2
      rwa [hΨInit b hb a p hp] at h1
  have hdH0_2 (b : P) (hb : b ∈ U) (a : Bool) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (7 / 2)) :
      (fderiv ℂ (H b a) ((0 : Point), ζ) (0, 1)) 2 = 1 := by
    rw [hdH0 b hb a ζ hζ 0 1]; simp
  obtain ⟨B, rH, hB, hKB, hrH_pos, h4rH, hStayAll⟩ :=
    joint_stay hK hKU hr_fl Ψ H hΨAn hΨInit hHAn hdH0_2
  have hBU : B ∩ U ⊆ U := inter_subset_right
  have hBV : B ∩ U ⊆ V := hBU.trans hUV
  refine ⟨B ∩ U, R₀, r_fl, rH, Ψ, H, Γ, hB.inter (hUf.inter hUt), subset_inter hKB hKU,
    hBV.trans hVW, hrH_pos, h4rH, hr_fl_R₀, hR₀ρ, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun a A => ⟨(hAn a A).1.mono (prod_mono hBV subset_rfl),
      (hAn a A).2.mono (prod_mono hBV subset_rfl)⟩,
    fun a => (hΨAn a).mono (prod_mono hBU subset_rfl),
    fun a => (hHAn a).mono (prod_mono hBU subset_rfl),
    fun a => (hΓAn a).mono (prod_mono hBU subset_rfl),
    fun b hb => hFields b (hBV hb), ?_⟩
  intro b hb
  have hrH_lt_rfl : rH < r_fl := by linarith
  have hDomH (_a : Bool) : ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 ⊆
      ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
    prod_mono (ball_subset_ball hrH_lt_rfl.le) (ball_subset_ball (by norm_num))
  have hHAn_fl (a : Bool) : AnalyticOnNhd ℂ (H b a)
      (ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2)) := by
    intro p hp
    exact (hHAn a (b, p) ⟨hb.2, hp⟩).comp (f := fun z => (b, z)) (x := p)
      (analyticAt_const.prod analyticAt_id)
  have hStay (a : Bool) (mu : Fin 2 → ℂ) (hmu : mu ∈ closedBall (0 : Fin 2 → ℂ) (2 * rH))
      (p : Point × ℂ) (hp : p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2) :
      Ψ b a mu p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
    (hStayAll b hb.1 a mu hmu p hp).1
  -- Exact properties of H and Γ on ball 0 rH × ball 0 2
  have hH_inv_flow (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2)
      (mu : Fin 2 → ℂ) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) rH) :
      H b a (Ψ b a mu p) = H b a p := by
    have hmu2 : mu ∈ closedBall (0 : Fin 2 → ℂ) (2 * rH) :=
      mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hmu])
    have hpC : p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2 :=
      ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
    have hΨm : Ψ b a mu p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) := hStay a mu hmu2 p hpC
    have hfp : ‖alphaFree a p.1‖ < rH :=
      (norm_alphaFree_le a p.1).trans_lt (mem_ball_zero_iff.mp hp.1)
    have hlin := hFreeLin b hb.2 a p (hDomH a hp) mu (ball_subset_ball hrH_lt_rfl.le hmu)
    dsimp only [H]
    rw [hlin]
    have hsum_ball : mu + -(alphaFree a p.1 + mu) ∈ ball (0 : Fin 2 → ℂ) r_fl := by
      have heq : mu + -(alphaFree a p.1 + mu) = -alphaFree a p.1 := by abel
      rw [heq, mem_ball_zero_iff, norm_neg]; linarith
    have hneg_ball : -(alphaFree a p.1 + mu) ∈ ball (0 : Fin 2 → ℂ) r_fl := by
      rw [mem_ball_zero_iff, norm_neg]
      have htri := norm_add_le (alphaFree a p.1) mu
      linarith [mem_ball_zero_iff.mp hmu]
    have hgrp := hΨGrp b hb.2 a mu (-(alphaFree a p.1 + mu))
      (ball_subset_ball hrH_lt_rfl.le hmu) hneg_ball hsum_ball p (hDomH a hp) hΨm
    have heq : mu + -(alphaFree a p.1 + mu) = -alphaFree a p.1 := by abel
    rw [hgrp, heq]
  have hdH_kill (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2)
      (A : SpinIndex) :
      fderiv ℂ (H b a) p (alphaFieldNorm (g b) (E b) a A p) = 0 := by
    have hconst : (fun mu : Fin 2 → ℂ => H b a (Ψ b a mu p)) =ᶠ[𝓝 (0 : Fin 2 → ℂ)] (fun _ => H b a p) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrH_pos)] with mu hmu
      exact hH_inv_flow a p hp mu hmu
    have hfd0 : fderiv ℂ (fun mu : Fin 2 → ℂ => H b a (Ψ b a mu p)) 0 = 0 := by
      have h1 := (hconst.fderiv (𝕜 := ℂ)).self_of_nhds
      rw [h1, (hasFDerivAt_const (H b a p) (0 : Fin 2 → ℂ)).fderiv]
    have hDΨ := (hΨProp b hb.2 a 0 (mem_ball_self hr_fl) p (hDomH a hp)).2
    rw [hΨInit b hb.2 a p (hDomH a hp)] at hDΨ
    have hDH' : HasFDerivAt (H b a) (fderiv ℂ (H b a) p) (Ψ b a 0 p) := by
      rw [hΨInit b hb.2 a p (hDomH a hp)]
      exact (hHAn_fl a p (hDomH a hp)).differentiableAt.hasFDerivAt
    have hcomp := (hDH'.comp (0 : Fin 2 → ℂ) hDΨ).fderiv
    have hev := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single A (1 : ℂ)))
      (hcomp.symm.trans hfd0)
    change fderiv ℂ (H b a) p
      (((Pi.single A (1 : ℂ) : Fin 2 → ℂ) 0) • alphaFieldNorm (g b) (E b) a 0 p +
        ((Pi.single A (1 : ℂ) : Fin 2 → ℂ) 1) • alphaFieldNorm (g b) (E b) a 1 p) = 0 at hev
    rcases sq_fin2_eq A with rfl | rfl <;> simpa using hev
  have hGamma_H (a : Bool) (p : Point × ℂ) (hp : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2) :
      Γ b a (alphaFree a p.1) (H b a p) = p := by
    have hfp : ‖alphaFree a p.1‖ < rH :=
      (norm_alphaFree_le a p.1).trans_lt (mem_ball_zero_iff.mp hp.1)
    have hneg2 : -alphaFree a p.1 ∈ closedBall (0 : Fin 2 → ℂ) (2 * rH) :=
      mem_closedBall_zero_iff.mpr (by rw [norm_neg]; linarith)
    have hpC : p ∈ closedBall (0 : Point) rH ×ˢ closedBall (0 : ℂ) 2 :=
      ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩
    have hs_mem : Ψ b a (-alphaFree a p.1) p ∈ ball (0 : Point) r_fl ×ˢ ball (0 : ℂ) (7 / 2) :=
      hStay a _ hneg2 p hpC
    have hs_free : alphaFree a (Ψ b a (-alphaFree a p.1) p).1 = 0 := by
      rw [hFreeLin b hb.2 a p (hDomH a hp) (-alphaFree a p.1)
        (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))]
      exact add_neg_cancel _
    have hs_eq : alphaSection a (H b a p) = Ψ b a (-alphaFree a p.1) p :=
      alphaSection_alphaProj_of_free_zero a _ hs_free
    dsimp only [Γ]
    rw [hs_eq]
    have hgrp := hΨGrp b hb.2 a (-alphaFree a p.1) (alphaFree a p.1)
      (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))
      (mem_ball_zero_iff.mpr (by linarith))
      (by rw [neg_add_cancel]; exact mem_ball_self hr_fl)
      p (hDomH a hp) hs_mem
    rw [hgrp, neg_add_cancel, hΨInit b hb.2 a p (hDomH a hp)]
  intro a
  refine ⟨hΨInit b hb.2 a, ?_, hΨGrp b hb.2 a, ?_, hStay a, ?_, ?_⟩
  · intro y hy p hp
    exact ⟨(hΨProp b hb.2 a y hy p hp).1, (hΨProp b hb.2 a y hy p hp).2,
      hFreeLin b hb.2 a p hp y hy⟩
  · intro ζ hζ
    refine ⟨?_, hdH0 b hb.2 a ζ hζ⟩
    have hf0 : -alphaFree a (0 : Point) = 0 := by
      ext A; cases a <;> simp [alphaFree, alphaU, alphaV]
    dsimp only [H]
    rw [hf0, hΨInit b hb.2 a ((0 : Point), ζ) ⟨mem_ball_self hr_fl, hζ⟩, alphaProj_zero]
  · intro p hp
    have hvel := (hStayAll b hb.1 a 0 (mem_closedBall_self (by linarith)) p
      ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩).2
    exact ⟨hGamma_H a p hp, hvel, hdH_kill a p hp, hH_inv_flow a p hp⟩
  · intro z hz0 hz1 hz2
    have hs : alphaSection a z ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 := by
      refine ⟨mem_ball_zero_iff.mpr ((norm_alphaSection_fst_le a z).trans_lt (max_lt hz0 hz1)), ?_⟩
      cases a <;> simpa [alphaSection] using hz2
    have h0 := hΨInit b hb.2 a _ (hDomH a hs)
    have hsH : H b a (alphaSection a z) = z := by
      dsimp only [H]
      rw [alphaFree_alphaSection, neg_zero, h0, alphaProj_alphaSection]
    refine ⟨h0, hsH, ?_⟩
    intro y hy
    dsimp only [Γ]
    rw [hFreeLin b hb.2 a _ (hDomH a hs) y (ball_subset_ball hrH_lt_rfl.le hy),
      alphaFree_alphaSection, zero_add, hH_inv_flow a _ hs y hy, hsH]
    exact ⟨rfl, rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
