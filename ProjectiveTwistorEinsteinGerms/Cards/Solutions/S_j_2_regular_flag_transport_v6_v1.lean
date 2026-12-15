module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_flag_transport_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem j2_trace_regular (P : Matrix (Fin 2) (Fin 2) ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : SpinConnectionAlgebra.TraceFree U) (hV : SpinConnectionAlgebra.TraceFree V) :
    (j1FullSpinConn U V P θ).trace = 0 := by
  have hU0 : U 0 0 + U 1 1 = 0 := by
    simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hU
  have hV0 : V 0 0 + V 1 1 = 0 := by
    simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hV
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, j1FullSpinConn,
    j1SpinConnBlock, j1Block4, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.zero_apply]
  linear_combination hU0 - hV0

private theorem j2_spinConn_mulVec_flagVec (P : Matrix (Fin 2) (Fin 2) ℂ) (κ π : Fin 2 → ℂ) :
    (j1SpinConnBlock P (j2NullSolder κ π)).mulVec (j2FlagVec π) = 0 := by
  funext i
  fin_cases i <;>
    simp [j1SpinConnBlock, j1Block4, j2NullSolder, j2FlagVec, i3TwistorCol,
      j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

private theorem j2_flagCovec_vecMul_spinConn (P : Matrix (Fin 2) (Fin 2) ℂ) (κ π : Fin 2 → ℂ) :
    Matrix.vecMul (j2FlagCovec κ) (j1SpinConnBlock P (j2NullSolder κ π)) = 0 := by
  funext i
  fin_cases i <;>
    simp [j1SpinConnBlock, j1Block4, j2NullSolder, j2FlagCovec, i3TwistorCol,
      j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

private theorem j2_flagLinePairing_eq_rayKodModel (κ π : Fin 2 → ℂ) (v : MPt) :
    j2FlagLinePairing (j2FlagVec π) (j2FlagCovec κ) v = rayKodModel κ π v := by
  have hc0 : Fin.castAdd 2 (0 : Fin 2) = (0 : Fin 4) := rfl
  have hc1 : Fin.castAdd 2 (1 : Fin 2) = (1 : Fin 4) := rfl
  simp [j2FlagLinePairing, rayKodModel, Fintype.sum_prod_type, Fin.sum_univ_two,
    hc0, hc1, j2FlagVec, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
    FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mulVec, dotProduct]

private theorem j2_rayKodModel_eq_metricPair (κ π : Fin 2 → ℂ) (v : MPt) :
    rayKodModel κ π v = metricPair FixedTangent.metric (fun p => κ p.1 * π p.2) v := by
  simp only [rayKodModel, metricPair, Matrix.mulVec, dotProduct, FixedTangent.metric,
    FixedTangent.epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  ring

private theorem j2_flagVec_smul (a : ℂ) (π : Fin 2 → ℂ) :
    j2FlagVec (a • π) = a • j2FlagVec π := by
  funext i
  fin_cases i <;>
    simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

private theorem j2_flagCovec_smul (a : ℂ) (κ : Fin 2 → ℂ) :
    j2FlagCovec (a • κ) = a • j2FlagCovec κ := by
  funext i
  fin_cases i <;>
    simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

private theorem j2_mem_flagHyperplane_iff (κ : Fin 2 → ℂ) (v : Fin 4 → ℂ) :
    v ∈ j2FlagHyperplane κ ↔ dotProduct (j2FlagCovec κ) v = 0 := by
  simp only [j2FlagHyperplane, LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro h; simpa [j2CovecMat, Matrix.mulVec] using congrFun h ()
  · intro h; funext u; cases u; simpa [j2CovecMat, Matrix.mulVec] using h

private theorem j2_spinor_solder_factor (κ₁ π₁ κ₂ π₂ : Fin 2 → ℂ) (s : ℂ)
    (hs : s ≠ 0) (hκ₂ : κ₂ ≠ 0) (hπ₂ : π₂ ≠ 0)
    (hsol : j2NullSolder κ₁ π₁ = s • j2NullSolder κ₂ π₂) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧ κ₁ = α • κ₂ ∧ π₁ = β • π₂ := by
  have hexκ : ∃ a₀ : Fin 2, κ₂ a₀ ≠ 0 := by
    by_contra h; push Not at h; exact hκ₂ (funext h)
  have hexπ : ∃ b₀ : Fin 2, π₂ b₀ ≠ 0 := by
    by_contra h; push Not at h; exact hπ₂ (funext h)
  rcases hexκ with ⟨a₀, ha₀⟩
  rcases hexπ with ⟨b₀, hb₀⟩
  have hent : ∀ a b : Fin 2, κ₁ a * π₁ b = s * (κ₂ a * π₂ b) := fun a b =>
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) hsol
  let α : ℂ := κ₁ a₀ / κ₂ a₀
  let β : ℂ := π₁ b₀ / π₂ b₀
  have hαβ : α * β = s := by
    have h0 := hent a₀ b₀
    dsimp only [α, β]
    field_simp [ha₀, hb₀]
    linear_combination h0
  have hα_ne : α ≠ 0 := fun h0 => hs (by rw [← hαβ, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 => hs (by rw [← hαβ, h0, mul_zero])
  have hπ₁b₀ : π₁ b₀ ≠ 0 := by
    intro h0; apply hβ_ne; simp [β, h0]
  have hκ₁a₀ : κ₁ a₀ ≠ 0 := by
    intro h0; apply hα_ne; simp [α, h0]
  refine ⟨α, β, hα_ne, hβ_ne, hαβ, ?_, ?_⟩
  · funext a
    have ha := hent a b₀
    have hmul : κ₁ a * π₁ b₀ = (α * κ₂ a) * π₁ b₀ := by
      dsimp only [α]
      rw [ha, ← hαβ]
      dsimp only [α, β]
      field_simp [ha₀, hb₀]
    exact mul_right_cancel₀ hπ₁b₀ hmul
  · funext b
    have hb := hent a₀ b
    have hmul : κ₁ a₀ * π₁ b = κ₁ a₀ * (β * π₂ b) := by
      dsimp only [β]
      rw [hb, ← hαβ]
      dsimp only [α, β]
      field_simp [ha₀, hb₀]
    exact mul_left_cancel₀ hκ₁a₀ hmul

private theorem j2_regular_flag_ode
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {D : Set ℂ} {s τ : ℂ} {P U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {κ π : ℂ → Fin 2 → ℂ} {κ₀ π₀ κ₁ π₁ : Fin 2 → ℂ}
    {G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hopen : IsOpen D) (hconv : Convex ℝ D) (hτD : τ ∈ D)
    (hspin : J2IsSpinorParallelOn D U_s V_s κ π)
    (hκ0 : κ 0 = κ₀) (hπ0 : π 0 = π₀) (hs : s ≠ 0) (hκ1 : κ₁ ≠ 0) (hπ1 : π₁ ≠ 0)
    (hsol : j2NullSolder (κ τ) (π τ) = s • j2NullSolder κ₁ π₁)
    (hode : J2IsRayMatrixODEOn D
      (fun t => j1FullSpinConn (U_s t) (V_s t) (P t) (j2NullSolder (κ t) (π t))) G) :
    let M := G τ
    (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧
      M.mulVec (j2FlagVec π₀) = β • j2FlagVec π₁ ∧
      Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ = α • j2FlagCovec κ₁) ∧
    (Matrix.toLin' M '' (j2FlagLine π₀ : Set (Fin 4 → ℂ)) = (j2FlagLine π₁ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' M '' (j2FlagHyperplane κ₀ : Set (Fin 4 → ℂ)) =
      (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' (M⁻¹).transpose '' (j2FlagAnnLine κ₀ : Set (Fin 4 → ℂ)) =
      (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ))) ∧
    ∀ v : MPt,
      j2FlagLinePairing (M.mulVec (j2FlagVec π₀)) (Matrix.vecMul (j2FlagCovec κ₀) M⁻¹) v =
        s * rayKodModel κ₁ π₁ v := by
  dsimp only
  set Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun t => j1FullSpinConn (U_s t) (V_s t) (P t) (j2NullSolder (κ t) (π t))
  set M := G τ
  have htr : ∀ t ∈ D, (Γ t).trace = 0 := fun t ht =>
    j2_trace_regular (P t) (U_s t) (V_s t) (j2NullSolder (κ t) (π t))
      (hspin.1 t ht).1 (hspin.1 t ht).2
  have h1b := hj2.1.2.1 D Γ G hopen hconv hode htr
  have hMmul : M * M⁻¹ = 1 := (h1b.1 τ hτD).2.1
  have hMinv_mul : M⁻¹ * M = 1 := (h1b.1 τ hτD).2.2
  have hparV : J2IsRayParallelVec D Γ (fun t => j2FlagVec (π t)) := by
    intro t ht i
    have hVtr : V_s t 0 0 + V_s t 1 1 = 0 := by
      simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        using (hspin.1 t ht).2
    have hπ0' := (hspin.2 t ht 0).2
    have hπ1' := (hspin.2 t ht 1).2
    have hdiag_v : (Γ t).mulVec (j2FlagVec (π t)) =
        (i3DiagSpinConn (U_s t) (V_s t)).mulVec (j2FlagVec (π t)) := by
      rw [show Γ t = i3DiagSpinConn (U_s t) (V_s t) + j1SpinConnBlock (P t) (j2NullSolder (κ t) (π t)) from rfl,
        Matrix.add_mulVec, j2_spinConn_mulVec_flagVec, add_zero]
    rw [hdiag_v]
    fin_cases i
    · simpa [j2FlagVec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
    · simpa [j2FlagVec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
    · have hd : HasDerivAt (fun u => j2FlagVec (π u) 2) (-((V_s t).mulVec (π t)) 1) t := by
        have hfun : (fun u => j2FlagVec (π u) 2) = fun u => π u 1 := by
          funext u; simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hπ1'
      refine hd.congr_deriv ?_
      change -((V_s t).mulVec (π t) 1) = -((i3DiagSpinConn (U_s t) (V_s t)).mulVec (j2FlagVec (π t)) 2)
      simp [i3DiagSpinConn, i3Block4, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination -(π t 1) * hVtr
    · have hd : HasDerivAt (fun u => j2FlagVec (π u) 3) (-(-((V_s t).mulVec (π t)) 0)) t := by
        have hfun : (fun u => j2FlagVec (π u) 3) = fun u => -(π u 0) := by
          funext u; simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hπ0'.neg
      refine hd.congr_deriv ?_
      change - -((V_s t).mulVec (π t) 0) = -((i3DiagSpinConn (U_s t) (V_s t)).mulVec (j2FlagVec (π t)) 3)
      simp [i3DiagSpinConn, i3Block4, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination (π t 0) * hVtr
  have hparC : J2IsRayParallelCovec D Γ (fun t => j2FlagCovec (κ t)) := by
    intro t ht i
    have hUtr : U_s t 0 0 + U_s t 1 1 = 0 := by
      simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        using (hspin.1 t ht).1
    have hκ0' := (hspin.2 t ht 0).1
    have hκ1' := (hspin.2 t ht 1).1
    have hdiag_c : Matrix.vecMul (j2FlagCovec (κ t)) (Γ t) =
        Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U_s t) (V_s t)) := by
      rw [show Γ t = i3DiagSpinConn (U_s t) (V_s t) + j1SpinConnBlock (P t) (j2NullSolder (κ t) (π t)) from rfl,
        Matrix.vecMul_add, j2_flagCovec_vecMul_spinConn, add_zero]
    rw [hdiag_c]
    fin_cases i
    · have hd : HasDerivAt (fun u => j2FlagCovec (κ u) 0) (-((U_s t).mulVec (κ t)) 1) t := by
        have hfun : (fun u => j2FlagCovec (κ u) 0) = fun u => κ u 1 := by
          funext u; simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hκ1'
      refine hd.congr_deriv ?_
      change -((U_s t).mulVec (κ t) 1) = Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U_s t) (V_s t)) 0
      simp [i3DiagSpinConn, i3Block4, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination -(κ t 1) * hUtr
    · have hd : HasDerivAt (fun u => j2FlagCovec (κ u) 1) (-(-((U_s t).mulVec (κ t)) 0)) t := by
        have hfun : (fun u => j2FlagCovec (κ u) 1) = fun u => -(κ u 0) := by
          funext u; simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hκ0'.neg
      refine hd.congr_deriv ?_
      change - -((U_s t).mulVec (κ t) 0) = Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U_s t) (V_s t)) 1
      simp [i3DiagSpinConn, i3Block4, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination (κ t 0) * hUtr
    · simpa [j2FlagCovec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
    · simpa [j2FlagCovec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
  have hvec_τ : j2FlagVec (π τ) = M.mulVec (j2FlagVec π₀) := by
    have h := (h1b.2.2.2.2.2.1 (fun t => j2FlagVec (π t))).mp hparV τ hτD
    rwa [hπ0] at h
  have hcov_τ : j2FlagCovec (κ τ) = Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ := by
    have h := (h1b.2.2.2.2.2.2.1 (fun t => j2FlagCovec (κ t))).mp hparC τ hτD
    rwa [hκ0] at h
  obtain ⟨α, β, hα, hβ, hαβ, hκα, hπβ⟩ :=
    j2_spinor_solder_factor (κ τ) (π τ) κ₁ π₁ s hs hκ1 hπ1 hsol
  have hMvec : M.mulVec (j2FlagVec π₀) = β • j2FlagVec π₁ := by
    rw [← hvec_τ, hπβ, j2_flagVec_smul]
  have hMcov : Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ = α • j2FlagCovec κ₁ := by
    rw [← hcov_τ, hκα, j2_flagCovec_smul]
  refine ⟨⟨α, β, hα, hβ, hαβ, hMvec, hMcov⟩, ?_, ?_, ?_, ?_⟩
  · ext u
    simp only [Set.mem_image, SetLike.mem_coe, j2FlagLine, Submodule.mem_span_singleton,
      Matrix.toLin'_apply]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r * β, by rw [Matrix.mulVec_smul, hMvec, smul_smul]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(r * β⁻¹) • j2FlagVec π₀, ⟨r * β⁻¹, rfl⟩, by
        rw [Matrix.mulVec_smul, hMvec, smul_smul, mul_assoc, inv_mul_cancel₀ hβ, mul_one]⟩
  · ext u
    simp only [Set.mem_image, SetLike.mem_coe, j2_mem_flagHyperplane_iff, Matrix.toLin'_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h0 : α * dotProduct (j2FlagCovec κ₁) (M.mulVec v) = 0 := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hMcov, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hMinv_mul, Matrix.vecMul_one]
        exact hv
      exact (mul_eq_zero.mp h0).resolve_left hα
    · intro hu
      refine ⟨M⁻¹.mulVec u, ?_, by rw [Matrix.mulVec_mulVec, hMmul, Matrix.one_mulVec]⟩
      rw [Matrix.dotProduct_mulVec, hMcov, smul_dotProduct, smul_eq_mul, hu, mul_zero]
  · ext u
    simp only [Set.mem_image, SetLike.mem_coe, j2FlagAnnLine, Submodule.mem_span_singleton,
      Matrix.toLin'_apply]
    have hMT : (M⁻¹).transpose.mulVec (j2FlagCovec κ₀) = α • j2FlagCovec κ₁ := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]; exact hMcov
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r * α, by rw [Matrix.mulVec_smul, hMT, smul_smul]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(r * α⁻¹) • j2FlagCovec κ₀, ⟨r * α⁻¹, rfl⟩, by
        rw [Matrix.mulVec_smul, hMT, smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one]⟩
  · intro v
    rw [← hvec_τ, ← hcov_τ, j2_flagLinePairing_eq_rayKodModel, j2_rayKodModel_eq_metricPair,
      j2_rayKodModel_eq_metricPair]
    have hpt : (fun p : Index => κ τ p.1 * π τ p.2) = s • (fun p : Index => κ₁ p.1 * π₁ p.2) := by
      funext ⟨a, b⟩
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) hsol
    rw [hpt]
    simp [metricPair, dotProduct, Finset.mul_sum, mul_assoc]


theorem S_j_2_regular_flag_transport_v6_v1
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1) : T_j_2_regular_flag_transport_v6 := by
  exact ⟨j2_trace_regular, @j2_regular_flag_ode hj2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
