module

public import ProjectiveTwistorEinsteinGerms.Analysis.IndependentColumnPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformCoframeInverse

/-!
# Uniform native ten-coordinate Cartan family and common invertible coframe

Constructs the original actual uniform native ten-coordinate `Chart` family,
`Constructed` history, `HasCoframe` (zero-defect), `StepTransportChain`, and
common near-identity `UniformCoframeInverse` domain from raw positive `R` and
nonnegative record bound `M`, together with joint holomorphy on `Record R × Column`
(using an explicit constructed internal margin `M + 1` for open neighborhoods
around closed-bound initial centers `‖X₀‖ ≤ M`) and bounded holomorphic
input-family composition on common coordinate domains.

Downstream open gates (quotient by `ker θ`, 4-dimensional holomorphic Einstein
metric `η(θ, θ)`, Levi-Civita / curvature / Ricci / free-record recovery,
geodesic normal coordinates, radial spin parallel frames, Jacobi uniqueness,
formal parameter-ring uniqueness Proposition A.4, Proposition 4.2+, §§5–10,
root default build, transitive dependency audit, and independent review)
remain separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformNativeCartanFamily

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FiniteCurvature
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalNormalFiniteDomains
open OriginalFiniteWords OriginalFiniteWordCancellation OriginalStrictFiniteDomains
open OriginalCartanTransport OriginalCartanColumnExtension OriginalCartanNativePrimitives
open OriginalCartanNativeAnchorExtension OriginalCartanStandardExtension CartanFiniteCoordinates
open OriginalFlowPolynomialEvaluation OriginalTenNativeStageDomains OriginalFiniteSeriesInputs
open OriginalSixVerticalUniformDomains OriginalUniformVerticalColumns
open UniformNativeColumnDomain IndependentColumnPullback
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open UniformCoframeInverse DirectionalDerivatives
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinExponentialFlow
open FullSpinBoundedParameters
open scoped Topology BigOperators

/-! ### Domain, StageData, Plan, and Chart transport helpers -/

def shrinkStepDomain {B A M M' R : ℝ} (d : StepDomain B A M' R)
    (hM : 0 ≤ M) (hMM' : M ≤ M') : StepDomain B A M R where
  time := d.time
  radius := d.radius
  K := d.K
  bound := d.bound
  source_pos := d.source_pos
  input_nonneg := hM
  time_pos := d.time_pos
  radius_pos := d.radius_pos
  radius_lt := d.radius_lt
  K_one := d.K_one
  bound_nonneg := d.bound_nonneg
  spin_budget := (mul_le_mul_of_nonneg_left hMM'
    (pow_nonneg (zero_le_one.trans d.K_one) 4)).trans d.spin_budget
  admissible := d.admissible
  flow_initial := fun X a hX ha => d.flow_initial X a (hX.trans hMM') ha
  flow_bound := fun X a hX ha => d.flow_bound X a (hX.trans hMM') ha
  flow_summable := fun X a hX ha => d.flow_summable X a (hX.trans hMM') ha
  flow_analytic := fun X a hX ha => d.flow_analytic X a (hX.trans hMM') ha
  flow_derivative := fun X a hX ha => d.flow_derivative X a (hX.trans hMM') ha

theorem shrinkStepDomain_self {B A M R : ℝ} (d : StepDomain B A M R) (hM : 0 ≤ M) :
    shrinkStepDomain d hM le_rfl = d := by
  cases d
  rfl

def transportStepDomain {B A M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) (d : StepDomain B A M₂ R₂) :
    StepDomain B A M₁ R₁ := by
  subst hR
  exact shrinkStepDomain d hM₁ hMM

theorem transportStepDomain_self {B A M R : ℝ} (hR : R = R) (hM : 0 ≤ M)
    (d : StepDomain B A M R) :
    transportStepDomain hR hM le_rfl d = d :=
  shrinkStepDomain_self d hM

theorem transportStepDomain_radius {B A M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) (d : StepDomain B A M₂ R₂) :
    (transportStepDomain hR hM₁ hMM d).radius = d.radius := by
  subst hR
  rfl

theorem transportStepDomain_K {B A M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) (d : StepDomain B A M₂ R₂) :
    (transportStepDomain hR hM₁ hMM d).K = d.K := by
  subst hR
  rfl

theorem transportStepDomain_strict {B A M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) (d : StepDomain B A M₂ R₂)
    (hd : d.radius * d.K ^ 2 < R₂) :
    (transportStepDomain hR hM₁ hMM d).radius *
      (transportStepDomain hR hM₁ hMM d).K ^ 2 < R₁ := by
  subst hR
  exact hd

private theorem horizontalStep_congr_radius {B A M₁ M₂ R₁ R₂ : ℝ}
    (hR : R₁ = R₂) (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂)
    (d : StepDomain B A M₂ R₂) (a : Index) (X : Record R₂) (z : ℂ) :
    horizontalStep (transportStepDomain hR hM₁ hMM d) a X z =
      horizontalStep d a X z := by
  subst hR
  rfl

private theorem verticalStep_congr_radius {A M₁ M₂ R₁ R₂ : ℝ}
    (hR : R₁ = R₂) (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂)
    (d : StepDomain 2 A M₂ R₂) (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F)
    (X : Record R₂) (z : ℂ) :
    verticalStep (transportStepDomain hR hM₁ hMM d) D F hD hF X z =
      verticalStep d D F hD hF X z := by
  subst hR
  rfl

def shrinkStageData {M M' R : ℝ} {d : StepDomain 2 horizontalBudget M' R}
    (hM : 0 ≤ M) (hMM' : M ≤ M') (S : StageData d) :
    StageData (shrinkStepDomain d hM hMM') where
  radius := S.radius
  radius_pos := S.radius_pos
  radius_le_time := S.radius_le_time
  radius_le_vertical := S.radius_le_vertical
  equationRadius := S.equationRadius
  equationRadius_pos := S.equationRadius_pos
  equationRadius_lt := S.equationRadius_lt
  equation_cap := S.equation_cap
  horizontalMass := S.horizontalMass
  horizontalMass_nonneg := S.horizontalMass_nonneg
  horizontalK := S.horizontalK
  horizontalK_nonneg := S.horizontalK_nonneg
  horizontalPath := S.horizontalPath
  horizontalPath_fields := fun X a hX ha => S.horizontalPath_fields X a (hX.trans hMM') ha
  horizontalColumns := fun X a hX ha => S.horizontalColumns X a (hX.trans hMM') ha
  leftTrace := S.leftTrace
  rightTrace := S.rightTrace
  verticalK := S.verticalK
  verticalK_nonneg := S.verticalK_nonneg
  verticalPath := S.verticalPath
  vertical_fields := fun s =>
    ⟨(S.vertical_fields s).1,
     fun X₀ hX₀ => (S.vertical_fields s).2.1 X₀ (hX₀.trans hMM'),
     (S.vertical_fields s).2.2⟩
  horizontal_equations := fun a X hX => S.horizontal_equations a X (hX.trans hMM')

def transportStageData {M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) {d : StepDomain 2 horizontalBudget M₂ R₂}
    (S : StageData d) : StageData (transportStepDomain hR hM₁ hMM d) := by
  subst hR
  exact shrinkStageData hM₁ hMM S

theorem transportStageData_radius {M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) {d : StepDomain 2 horizontalBudget M₂ R₂}
    (S : StageData d) : (transportStageData hR hM₁ hMM S).radius = S.radius := by
  subst hR
  rfl

theorem transportStageData_horizontalK {M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) {d : StepDomain 2 horizontalBudget M₂ R₂}
    (S : StageData d) :
    (transportStageData hR hM₁ hMM S).horizontalK = S.horizontalK := by
  subst hR
  rfl

theorem transportStageData_verticalK {M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) {d : StepDomain 2 horizontalBudget M₂ R₂}
    (S : StageData d) (s : Slot) :
    (transportStageData hR hM₁ hMM S).verticalK s = S.verticalK s := by
  subst hR
  rfl

private theorem fundamental_transportStageData {M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) {d : StepDomain 2 horizontalBudget M₂ R₂}
    (S : StageData d) (label : Fin 10) (y : Parameter R₂) :
    fundamental (transportStageData hR hM₁ hMM S).horizontalPath label y =
      fundamental S.horizontalPath label y := by
  subst hR
  rfl

private theorem verticalFundamental_transportStageData {M₁ M₂ R₁ R₂ : ℝ} (hR : R₁ = R₂)
    (hM₁ : 0 ≤ M₁) (hMM : M₁ ≤ M₂) {d : StepDomain 2 horizontalBudget M₂ R₂}
    (S : StageData d) (s : Slot) (label : Fin 10) (y : Record R₂ × ℂ) :
    verticalFundamental ((transportStageData hR hM₁ hMM S).verticalPath s) label y =
      verticalFundamental (S.verticalPath s) label y := by
  subst hR
  rfl

theorem normalPlan_snocPlan {B A : ℝ} {n : ℕ} {R M : ℝ} (p : Plan B A n R M)
    (hp : NormalPlan p) (d : StepDomain B A (outputBound p) (outputRadius p))
    (hd : Normal d) : NormalPlan (snocPlan p d) := by
  induction p with
  | nil _ _ => exact ⟨hd, True.intro⟩
  | cons _ _ ih => exact ⟨hp.1, ih hp.2 d hd⟩

private theorem snocPlan_congr_transport {B A R M : ℝ} {n : ℕ}
    {p₁ p₂ : Plan B A n R M} (hp : p₁ = p₂)
    (d : StepDomain B A (outputBound p₂) (outputRadius p₂)) :
    snocPlan p₁ (transportStepDomain (congrArg outputRadius hp)
      (outputBound_nonneg p₁) (le_of_eq (congrArg outputBound hp)) d) =
    snocPlan p₂ d := by
  subst hp
  rw [transportStepDomain_self]

/-- Explicit record of all genuine stage `StepDomain` and `StageData` witnesses
along a `Plan`. -/
inductive StageHistory (R : ℝ) :
    {n : ℕ} → {N : ℝ} → Plan 2 horizontalBudget n R N → Type where
  | nil {N : ℝ} (hR : 0 < R) (hN : 0 ≤ N) : StageHistory R (.nil hR hN)
  | snoc {n : ℕ} {N : ℝ} {p : Plan 2 horizontalBudget n R N}
      (prev : StageHistory R p)
      (d : StepDomain 2 horizontalBudget (outputBound p) (outputRadius p))
      (hd : d.radius * d.K ^ 2 < outputRadius p)
      (hnorm : Normal d)
      (S : StageData d) :
      StageHistory R (snocPlan p d)

def reindexChart {n : ℕ} {A R M : ℝ} {w₁ w₂ : Fin n → Fin 10} {X₀ : Record R}
    (hw : w₁ = w₂) (C : Chart A R M w₁ X₀) : Chart A R M w₂ X₀ where
  plan := C.plan
  strict := C.strict
  radius := C.radius
  radius_pos := C.radius_pos
  radius_time := C.radius_time
  U := C.U
  columns := C.columns
  word := C.word
  coordinate_allowed := C.coordinate_allowed
  native := C.native
  analytic_record := C.analytic_record
  analytic_columns := C.analytic_columns
  mark_evaluation := C.mark_evaluation
  mark_columns := fun i => by rw [← hw]; exact C.mark_columns i
  anchor := C.anchor

theorem constructed_reindexChart {n : ℕ} {A R M : ℝ} {w₁ w₂ : Fin n → Fin 10} {X₀ : Record R}
    (hw : w₁ = w₂) (C : Chart A R M w₁ X₀) (hC : Constructed C) :
    Constructed (reindexChart hw C) := by
  cases hw
  exact hC

theorem reindexStepTransportChain {r : ℝ} {m : ℕ} {w₁ w₂ : Fin m → Fin 10}
    (hw : w₁ = w₂) {cols : (Fin m → ℂ) → Fin m → Column} {K : Fin m → ℝ}
    (h : StepTransportChain r w₁ cols K) : StepTransportChain r w₂ cols K := by
  cases hw
  exact h

private theorem stepTransportChain_congr_radius_K {r₁ r₂ : ℝ} {m : ℕ} {w : Fin m → Fin 10}
    {cols : (Fin m → ℂ) → Fin m → Column} {K₁ K₂ : Fin m → ℝ}
    (hr : r₁ = r₂) (hK : K₁ = K₂) (h : StepTransportChain r₁ w cols K₁) :
    StepTransportChain r₂ w cols K₂ := by
  subst hr hK
  exact h

theorem standardExtensionLaw_mono {m : ℕ} {n : Fin 10}
    {e : (Fin (m + 1) → ℂ) → RecordPolynomial →ₐ[ℂ] ℂ}
    {b : (Fin m → ℂ) → Fin m → Column}
    {a : (Fin (m + 1) → ℂ) → Fin (m + 1) → Column} {r s : ℝ}
    (h : StandardExtensionLaw n e b a r) (hs : s ≤ r) :
    StandardExtensionLaw n e b a s := by
  have hsub : Metric.ball (0 : Fin (m + 1) → ℂ) s ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball hs
  exact ⟨h.1.mono hsub, fun x hx => h.2.1 x (hsub hx),
    fun x hx => h.2.2.1 x (hsub hx), fun i x hx => h.2.2.2.1 i x (hsub hx),
    fun x hx => h.2.2.2.2 x (hsub hx)⟩

private theorem standardExtensionLaw_congr {m : ℕ} {n₁ n₂ : Fin 10}
    {e₁ e₂ : (Fin (m + 1) → ℂ) → RecordPolynomial →ₐ[ℂ] ℂ}
    {b₁ b₂ : (Fin m → ℂ) → Fin m → Column}
    {a₁ a₂ : (Fin (m + 1) → ℂ) → Fin (m + 1) → Column} {r₁ r₂ : ℝ}
    (hn : n₁ = n₂) (he : e₁ = e₂) (hb : b₁ = b₂) (ha : a₁ = a₂) (hr : r₁ = r₂)
    (h : StandardExtensionLaw n₁ e₁ b₁ a₁ r₁) :
    StandardExtensionLaw n₂ e₂ b₂ a₂ r₂ := by
  subst hn he hb ha hr
  exact h

/-! ### Joint Record-coordinate product geometry and vertical step bound -/

def jointSnocLinearEquiv (R : ℝ) (m : ℕ) :
    ((Record R × (Fin m → ℂ)) × ℂ) ≃ₗ[ℂ] (Record R × (Fin (m + 1) → ℂ)) where
  toFun y := (y.1.1, snocIso m (y.1.2, y.2))
  invFun y := ((y.1, ((snocIso m).symm y.2).1), ((snocIso m).symm y.2).2)
  left_inv y := by
    rcases y with ⟨⟨X, x⟩, z⟩
    dsimp only
    rw [(snocIso m).symm_apply_apply (x, z)]
  right_inv y := by
    rcases y with ⟨X, x⟩
    dsimp only
    rw [(snocIso m).apply_symm_apply x]
  map_add' y₁ y₂ :=
    Prod.ext rfl ((snocIso m).map_add (y₁.1.2, y₁.2) (y₂.1.2, y₂.2))
  map_smul' c y :=
    Prod.ext rfl ((snocIso m).map_smul c (y.1.2, y.2))

def jointSnocIso (R : ℝ) (m : ℕ) :
    ((Record R × (Fin m → ℂ)) × ℂ) ≃ₗᵢ[ℂ] (Record R × (Fin (m + 1) → ℂ)) :=
  LinearIsometryEquiv.ofBounds (jointSnocLinearEquiv R m)
    (by
      intro y
      change ‖(y.1.1, snocIso m (y.1.2, y.2))‖ ≤ ‖y‖
      rw [Prod.norm_def, (snocIso m).norm_map, Prod.norm_def]
      exact max_le ((norm_fst_le y.1).trans (norm_fst_le y))
        (max_le ((norm_snd_le y.1).trans (norm_fst_le y)) (norm_snd_le y)))
    (by
      intro y
      change ‖((y.1, ((snocIso m).symm y.2).1), ((snocIso m).symm y.2).2)‖ ≤ ‖y‖
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le (max_le (norm_fst_le y) ?_) ?_
      · exact (norm_fst_le ((snocIso m).symm y.2)).trans
          (((snocIso m).symm.norm_map y.2).le.trans (norm_snd_le y))
      · exact (norm_snd_le ((snocIso m).symm y.2)).trans
          (((snocIso m).symm.norm_map y.2).le.trans (norm_snd_le y)))

theorem jointSnocIso_apply (R : ℝ) (m : ℕ) (X : Record R) (x : Fin m → ℂ) (z : ℂ) :
    jointSnocIso R m ((X, x), z) = (X, Fin.snoc x z) := rfl

theorem jointSnocIso_symm_apply (R : ℝ) (m : ℕ) (y : Record R × (Fin (m + 1) → ℂ)) :
    (jointSnocIso R m).symm y = ((y.1, Fin.init y.2), y.2 (Fin.last m)) := rfl

theorem jointSnocIso_symm_mem_ball (R : ℝ) (m : ℕ) (X₀ : Record R) (r : ℝ)
    (y : Record R × (Fin (m + 1) → ℂ)) :
    ((jointSnocIso R m).symm y ∈ Metric.ball ((X₀, (0 : Fin m → ℂ)), (0 : ℂ)) r) ↔
      y ∈ Metric.ball (X₀, (0 : Fin (m + 1) → ℂ)) r := by
  have h0 : (jointSnocIso R m).symm (X₀, (0 : Fin (m + 1) → ℂ)) =
      ((X₀, (0 : Fin m → ℂ)), (0 : ℂ)) := by
    rw [jointSnocIso_symm_apply]
    exact Prod.ext (Prod.ext rfl (by ext i; rfl)) rfl
  rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, ← h0, ← map_sub,
    (jointSnocIso R m).symm.norm_map]

def jointDir (R : ℝ) (m : ℕ) (i : Fin m) : Record R × (Fin m → ℂ) :=
  ((0 : Record R), Pi.single i (1 : ℂ))

theorem jointSnocIso_old (R : ℝ) (m : ℕ) (i : Fin m) :
    jointSnocIso R m (jointDir R m i, (0 : ℂ)) = jointDir R (m + 1) i.castSucc := by
  change ((0 : Record R), snocIso m (Pi.single i (1 : ℂ), (0 : ℂ))) =
    jointDir R (m + 1) i.castSucc
  rw [snocIso_old m i]
  rfl

theorem jointSnocIso_new (R : ℝ) (m : ℕ) :
    jointSnocIso R m ((0 : Record R × (Fin m → ℂ)), (1 : ℂ)) =
      jointDir R (m + 1) (Fin.last m) := by
  change ((0 : Record R), snocIso m (0, (1 : ℂ))) = jointDir R (m + 1) (Fin.last m)
  rw [snocIso_new m]
  rfl

theorem jointSnocIso_symm_direction (R : ℝ) (m : ℕ) (j : Fin (m + 1)) :
    (jointSnocIso R m).symm (jointDir R (m + 1) j) =
      extendedDirections (jointDir R m) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [← jointSnocIso_new, (jointSnocIso R m).symm_apply_apply]
    simp only [extendedDirections, Fin.snoc_last]
  · rw [← jointSnocIso_old, (jointSnocIso R m).symm_apply_apply]
    simp only [extendedDirections, Fin.snoc_castSucc]

private theorem mem_ball_prod_iff {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x₀ : E) (y₀ : F) (r : ℝ) (p : E × F) :
    p ∈ Metric.ball (x₀, y₀) r ↔ p.1 ∈ Metric.ball x₀ r ∧ p.2 ∈ Metric.ball y₀ r := by
  simp only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff]

private theorem verticalStep_norm_le {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K ^ 2 < R) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F) (X : Record R) (hX : ‖X‖ ≤ M) (z : ℂ)
    (hz : EntriesBound (spinExp D F hD hF z) 2) :
    ‖verticalStep d D F hD hF X z‖ ≤ d.bound := by
  rw [← verticalStep_native d hstrict D F hD hF X z hz]
  exact evalStep_norm d (.spin (spinExp D F hD hF z)⁻¹) (entriesBound_inverse _ 2 hz) X hX

/-! ### Deterministic stage selection and recursive uniform tower -/

structure ChosenNativeStage (R₀ N₀ : ℝ) where
  domain : StepDomain 2 horizontalBudget N₀ R₀
  strict : domain.radius * domain.K ^ 2 < R₀
  normal : Normal domain
  stage : StageData domain

def chooseNativeStage (R₀ N₀ : ℝ) (hR₀ : 0 < R₀) (hN₀ : 0 ≤ N₀) :
    ChosenNativeStage R₀ N₀ :=
  let h := exists_native_stage_data R₀ N₀ hR₀ hN₀
  let d := Classical.choose h
  let spec := Classical.choose_spec h
  { domain := d
    strict := spec.1
    normal := spec.2.1
    stage := Classical.choice spec.2.2 }

def dispatchSum {α : Type*} (k : Fin 10) :
    (x : Index ⊕ Slot) → OriginalIndexSpinTenCoefficientBasisR1.tenSlotEquiv x = k →
    ((a : Index) → horizontalIndex a = k → α) →
    ((s : Slot) → verticalIndex s = k → α) → α
  | .inl a, ha, fH, _ => fH a ha
  | .inr s, hs, _, fV => fV s hs

def dispatchTenSlot {α : Type*} (k : Fin 10)
    (fH : (a : Index) → horizontalIndex a = k → α)
    (fV : (s : Slot) → verticalIndex s = k → α) : α :=
  dispatchSum k (OriginalIndexSpinTenCoefficientBasisR1.tenSlotEquiv.symm k)
    (OriginalIndexSpinTenCoefficientBasisR1.tenSlotEquiv.apply_symm_apply k) fH fV

private theorem dispatchSum_cases {α : Type*} (k : Fin 10)
    (x : Index ⊕ Slot) (hx : OriginalIndexSpinTenCoefficientBasisR1.tenSlotEquiv x = k)
    (fH : (a : Index) → horizontalIndex a = k → α)
    (fV : (s : Slot) → verticalIndex s = k → α)
    (P : α → Prop)
    (hH : ∀ a ha, P (fH a ha))
    (hV : ∀ s hs, P (fV s hs)) :
    P (dispatchSum k x hx fH fV) := by
  cases x with
  | inl a => exact hH a hx
  | inr s => exact hV s hx

private theorem dispatchTenSlot_cases {α : Type*} (k : Fin 10)
    (fH : (a : Index) → horizontalIndex a = k → α)
    (fV : (s : Slot) → verticalIndex s = k → α)
    (P : α → Prop)
    (hH : ∀ a ha, P (fH a ha))
    (hV : ∀ s hs, P (fV s hs)) :
    P (dispatchTenSlot k fH fV) :=
  dispatchSum_cases k _ _ fH fV P hH hV

/-- Recursive uniform prefix family on `Record R × (Fin n → ℂ)`, retaining
the single numeric `Plan`, all `StageData`s, common coordinate radius, joint
holomorphy around every center with `‖X₀‖ + 1 ≤ N`, pointwise `Chart`/`Constructed`,
and `StepTransportChain` for all `‖X‖ ≤ N`. -/
structure UniformTower (R N : ℝ) {n : ℕ} (w : Fin n → Fin 10) where
  plan : Plan 2 horizontalBudget n R N
  plan_strict : Strict plan
  plan_normal : NormalPlan plan
  stages : StageHistory R plan
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  radius_time : radius ≤ commonTime plan
  U : Record R × (Fin n → ℂ) → Record (outputRadius plan)
  columns : Record R × (Fin n → ℂ) → Fin n → Column
  word : (Fin n → ℂ) → Fin n → Instruction
  K : Fin n → ℝ
  K_nonneg : ∀ j, 0 ≤ K j
  joint_analytic_record : ∀ X₀ : Record R, ‖X₀‖ + 1 ≤ N →
    AnalyticOnNhd ℂ U (Metric.ball (X₀, (0 : Fin n → ℂ)) radius)
  joint_analytic_columns : ∀ X₀ : Record R, ‖X₀‖ + 1 ≤ N →
    AnalyticOnNhd ℂ columns (Metric.ball (X₀, (0 : Fin n → ℂ)) radius)
  joint_norm_bound : ∀ X₀ : Record R, ‖X₀‖ + 1 ≤ N →
    ∀ q ∈ Metric.ball (X₀, (0 : Fin n → ℂ)) radius, ‖U q‖ ≤ outputBound plan
  joint_anchor : ∀ X₀ : Record R, ‖X₀‖ + 1 ≤ N →
    ∀ (i : Fin n) (q : Record R × (Fin n → ℂ)),
      q ∈ Metric.ball (X₀, (0 : Fin n → ℂ)) radius → ∀ (p : RecordPolynomial),
        directional (jointDir R n i) (fun u => evaluation (outputRadius plan) (U u) p) q =
          ∑ k : Fin 10, columns q i k * evaluation (outputRadius plan) (U q) (direction k p)
  chart : ∀ X : Record R, ‖X‖ ≤ N → Chart horizontalBudget R N w X
  chart_constructed : ∀ (X : Record R) (hX : ‖X‖ ≤ N), Constructed (chart X hX)
  chart_plan : ∀ (X : Record R) (hX : ‖X‖ ≤ N), (chart X hX).plan = plan
  chart_radius : ∀ (X : Record R) (hX : ‖X‖ ≤ N), (chart X hX).radius = radius
  chart_U : ∀ (X : Record R) (hX : ‖X‖ ≤ N), (chart X hX).U = fun x => U (X, x)
  chart_columns : ∀ (X : Record R) (hX : ‖X‖ ≤ N), (chart X hX).columns = fun x => columns (X, x)
  chart_word : ∀ (X : Record R) (hX : ‖X‖ ≤ N), (chart X hX).word = word
  transportChain : ∀ (X : Record R) (hX : ‖X‖ ≤ N),
    StepTransportChain radius w (chart X hX).columns K

def nilTower (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) (w : Fin 0 → Fin 10) :
    UniformTower R N w where
  plan := .nil hR hN
  plan_strict := True.intro
  plan_normal := True.intro
  stages := StageHistory.nil hR hN
  radius := 1
  radius_pos := zero_lt_one
  radius_le_one := le_rfl
  radius_time := le_rfl
  U := fun q => q.1
  columns := fun _ => 0
  word := fun _ i => Fin.elim0 i
  K := Fin.elim0
  K_nonneg := fun j => Fin.elim0 j
  joint_analytic_record := fun _ _ _ _ => analyticAt_fst
  joint_analytic_columns := fun _ _ _ _ => analyticAt_const
  joint_norm_bound := fun X₀ hX₀ q hq => by
    have hn : ‖q - (X₀, (0 : Fin 0 → ℂ))‖ < 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq
    have hf : ‖q.1 - X₀‖ < 1 := (norm_fst_le (q - (X₀, (0 : Fin 0 → ℂ)))).trans_lt hn
    have hsum := norm_add_le (q.1 - X₀) X₀
    rw [sub_add_cancel] at hsum
    change ‖q.1‖ ≤ N
    linarith [hsum, hf, hX₀]
  joint_anchor := fun _ _ i _ _ _ => Fin.elim0 i
  chart := fun X _ => base_chart horizontalBudget R N w hR hN X
  chart_constructed := fun _ _ => Constructed.base w hR hN
  chart_plan := fun _ _ => rfl
  chart_radius := fun _ _ => rfl
  chart_U := fun _ _ => rfl
  chart_columns := fun _ _ => rfl
  chart_word := fun _ _ => rfl
  transportChain := fun _ _ => StepTransportChain.nil w (fun _ => 0) Fin.elim0

def buildHorizontalChart {n : ℕ} {R N : ℝ} {w : Fin n → Fin 10} {X : Record R}
    (C : Chart horizontalBudget R N w X) (hX : ‖X‖ ≤ N)
    (d : StepDomain 2 horizontalBudget (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius * d.K ^ 2 < outputRadius C.plan) (S : StageData d) (a : Index) :
    Chart horizontalBudget R N (Fin.snoc w (horizontalIndex a)) X :=
  let r := min C.radius S.radius
  have hr : 0 < r := lt_min C.radius_pos S.radius_pos
  have hrC : r ≤ C.radius := min_le_left _ _
  have hrS : r ≤ S.radius := min_le_right _ _
  let c : (Fin n → ℂ) × ℂ → Fin (n + 1) → Column :=
    extendedColumns (horizontalIndex a) (IndependentColumnPullback.horizontalOperator S a C.U)
      C.columns
  have hres := horizontal_stage_extension d S a C.radius C.radius_pos C.U C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 C.analytic_record C.analytic_columns
    (fun q hq => chart_norm_bound C hX q hq) (fun i q hq p => C.anchor q hq i p)
  have hext : ExtensionLaw (horizontalIndex a) (horizontalEvaluation d a C.U)
      C.columns (fun i : Fin n => Pi.single i (1 : ℂ)) 0 c r := hres.2.2.2.1
  have he : ∀ p, AnalyticOnNhd ℂ (fun y => horizontalEvaluation d a C.U y p)
      (Metric.ball (0, 0) r) :=
    (horizontalEvaluation_analyticOnNhd d S a C.radius C.U 0 C.analytic_record
      (fun q hq => chart_norm_bound C hX q hq)).2
  have hrec : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × ℂ => horizontalStep d a (C.U w.1) w.2)
      (Metric.ball (0, 0) r) :=
    (horizontalEvaluation_analyticOnNhd d S a C.radius C.U 0 C.analytic_record
      (fun q hq => chart_norm_bound C hX q hq)).1
  have hstd := extension_to_standard (horizontalIndex a) (horizontalEvaluation d a C.U)
    C.columns c r he hext
  let P := snocPlan C.plan d
  have hrP : r ≤ commonTime P := by
    rw [commonTime_snocPlan]
    exact le_min (hrC.trans C.radius_time) (hrS.trans S.radius_le_time)
  have hdom (x : Fin (n + 1) → ℂ) (hx : x ∈ Metric.ball 0 r) :
      (snocIso n).symm x ∈ Metric.ball ((0 : Fin n → ℂ), (0 : ℂ)) r :=
    (snocIso_symm_mem_ball n r x).mpr hx
  have hprod (y : (Fin n → ℂ) × ℂ) (hy : y ∈ Metric.ball (0, 0) r) :
      y.1 ∈ Metric.ball 0 C.radius ∧ ‖y.2‖ < d.time := by
    have h := ball_projections (0 : Fin n → ℂ) r y hy
    exact ⟨Metric.ball_subset_ball hrC h.1, h.2.trans_le (hrS.trans S.radius_le_time)⟩
  let U' : (Fin (n + 1) → ℂ) → Record (outputRadius P) :=
    fun x => horizontalStep d a (C.U (Fin.init x)) (x (Fin.last n))
  let a' : (Fin (n + 1) → ℂ) → Fin (n + 1) → Column := fun x => c ((snocIso n).symm x)
  let W : (Fin (n + 1) → ℂ) → Fin (n + 1) → Instruction := fun x =>
    Fin.snoc (C.word (Fin.init x)) (.horizontal (basisDirection a) (x (Fin.last n)))
  have hallowed : ∀ x ∈ Metric.ball (0 : Fin (n + 1) → ℂ) r,
      ∀ t : ℝ, ‖x‖ < t → WordBounded 2 horizontalBudget t (W x) := by
    intro x hx t ht i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only [W]
      rw [Fin.snoc_last]
      exact ⟨horizontalBudget_bound a, (norm_le_pi_norm x (Fin.last n)).trans_lt ht⟩
    · dsimp only [W]
      rw [Fin.snoc_castSucc]
      exact C.coordinate_allowed (Fin.init x) (hprod _ (hdom x hx)).1 t
        ((init_norm_le x).trans_lt ht) j
  { plan := P
    strict := strict_snoc C.plan C.strict d hd
    radius := r
    radius_pos := hr
    radius_time := hrP
    U := U'
    columns := a'
    word := W
    coordinate_allowed := hallowed
    native := fun x hx => by
      have hold := chart_native_eq C (Fin.init x) (hprod _ (hdom x hx)).1
      have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hB := hallowed x hx (commonTime P) (hnorm.trans_le hrP)
      change toFamily (outputRadius (snocPlan C.plan d)) (U' x) =
        toFamily (outputRadius (snocPlan C.plan d)) (eval (snocPlan C.plan d) (W x) hB X)
      rw [outputRadius_snocPlan, eval_snocPlan]
      simp only [W, Fin.init_snoc, Fin.snoc_last]
      rw [← hold]
      rfl
    analytic_record := fun x hx =>
      analyticAt_standardize
        (fun y : (Fin n → ℂ) × ℂ => horizontalStep d a (C.U y.1) y.2) x
        (hrec _ (hdom x hx))
    analytic_columns := hstd.1
    mark_evaluation := fun f => by
      change evaluation (outputRadius (snocPlan C.plan d)) (U' 0) f = _
      rw [outputRadius_snocPlan]
      change evaluation d.radius (horizontalStep d a (C.U 0) 0) f = _
      rw [horizontalStep_initial d a (C.U 0)
        (chart_norm_bound C hX 0 (Metric.mem_ball_self C.radius_pos))
        (horizontalBudget_bound a) f]
      exact C.mark_evaluation f
    mark_columns := fun i => by
      have hzero : (snocIso n).symm (0 : Fin (n + 1) → ℂ) = (0, (0 : ℂ)) := map_zero _
      have ha0 : a' 0 = Fin.snoc (C.columns 0) (Pi.single (horizontalIndex a) (1 : ℂ)) := by
        change c ((snocIso n).symm 0) = _
        rw [hzero]
        exact hext.2.1 (0, (0 : ℂ)) (Metric.mem_ball_self hr)
      rw [ha0]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa only [Fin.snoc_castSucc] using C.mark_columns j
    anchor := fun x hx i f => by
      change directional (Pi.single i (1 : ℂ))
        (fun y => evaluation (outputRadius (snocPlan C.plan d)) (U' y) f) x = _
      rw [outputRadius_snocPlan]
      change directional (Pi.single i (1 : ℂ))
        (fun y => horizontalEvaluation d a C.U ((snocIso n).symm y) f) x =
        ∑ k : Fin 10, a' x i k *
          horizontalEvaluation d a C.U ((snocIso n).symm x) (direction k f)
      exact hstd.2.2.2.2 x hx i f }

private theorem buildHorizontalChart_constructed {n : ℕ} {R N : ℝ} {w : Fin n → Fin 10}
    {X : Record R} (C : Chart horizontalBudget R N w X) (hC : Constructed C) (hX : ‖X‖ ≤ N)
    (d : StepDomain 2 horizontalBudget (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius * d.K ^ 2 < outputRadius C.plan) (S : StageData d) (a : Index) :
    Constructed (buildHorizontalChart C hX d hd S a) := by
  let r := min C.radius S.radius
  let c : (Fin n → ℂ) × ℂ → Fin (n + 1) → Column :=
    extendedColumns (horizontalIndex a) (IndependentColumnPullback.horizontalOperator S a C.U)
      C.columns
  have hres := horizontal_stage_extension d S a C.radius C.radius_pos C.U C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 C.analytic_record C.analytic_columns
    (fun q hq => chart_norm_bound C hX q hq) (fun i q hq p => C.anchor q hq i p)
  exact Constructed.horizontal C hC d hd a c r (lt_min C.radius_pos S.radius_pos)
    (min_le_left _ _) hres.2.2.2.1 (buildHorizontalChart C hX d hd S a) rfl le_rfl rfl rfl rfl

private theorem buildHorizontalChart_chain {n : ℕ} {R N : ℝ} {w : Fin n → Fin 10}
    {X : Record R} (C : Chart horizontalBudget R N w X) (hX : ‖X‖ ≤ N)
    (d : StepDomain 2 horizontalBudget (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius * d.K ^ 2 < outputRadius C.plan) (S : StageData d) (a : Index)
    {K₀ : Fin n → ℝ} (hchain : StepTransportChain C.radius w C.columns K₀) :
    StepTransportChain (min C.radius S.radius) (Fin.snoc w (horizontalIndex a))
      (buildHorizontalChart C hX d hd S a).columns (Fin.snoc K₀ S.horizontalK) := by
  let r := min C.radius S.radius
  let T : (Fin (n + 1) → ℂ) → End := fun x =>
    fundamental S.horizontalPath (horizontalIndex a)
      ((C.U (Fin.init x), basisDirection a), x (Fin.last n))
  refine (hchain.mono (min_le_left C.radius S.radius)).snoc_of_last_bound
    (horizontalIndex a) S.horizontalK S.horizontalK_nonneg
    (buildHorizontalChart C hX d hd S a).columns T ?_ ?_ ?_
  · intro _x _hx
    rfl
  · intro x hx
    have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinit : Fin.init x ∈ Metric.ball (0 : Fin n → ℂ) C.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (init_norm_le x).trans_lt (hnorm.trans_le (min_le_left _ _))
    have hu : ‖C.U (Fin.init x)‖ ≤ outputBound C.plan := chart_norm_bound C hX (Fin.init x) hinit
    have hlast : ‖x (Fin.last n)‖ < S.radius :=
      (norm_last_le x).trans_lt (hnorm.trans_le (min_le_right _ _))
    have hy : ((C.U (Fin.init x), basisDirection a), x (Fin.last n)) ∈
        Metric.ball ((C.U (Fin.init x), basisDirection a), (0 : ℂ)) S.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max ‖(C.U (Fin.init x), basisDirection a) - (C.U (Fin.init x), basisDirection a)‖
        ‖x (Fin.last n) - 0‖ < S.radius
      rw [sub_self, norm_zero, sub_zero]
      exact max_lt S.radius_pos hlast
    exact ((S.horizontalColumns (C.U (Fin.init x)) (basisDirection a) hu
      (horizontalBudget_bound a) (horizontalIndex a)).2 _ hy).1
  · intro x hx
    have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinit : Fin.init x ∈ Metric.ball (0 : Fin n → ℂ) C.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (init_norm_le x).trans_lt (hnorm.trans_le (min_le_left _ _))
    have hu : ‖C.U (Fin.init x)‖ ≤ outputBound C.plan := chart_norm_bound C hX (Fin.init x) hinit
    have hlast : ‖x (Fin.last n)‖ < S.radius :=
      (norm_last_le x).trans_lt (hnorm.trans_le (min_le_right _ _))
    have hy : ((C.U (Fin.init x), basisDirection a), x (Fin.last n)) ∈
        Metric.ball ((C.U (Fin.init x), basisDirection a), (0 : ℂ)) S.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max ‖(C.U (Fin.init x), basisDirection a) - (C.U (Fin.init x), basisDirection a)‖
        ‖x (Fin.last n) - 0‖ < S.radius
      rw [sub_self, norm_zero, sub_zero]
      exact max_lt S.radius_pos hlast
    rw [one_eq_id]
    exact ((S.horizontalColumns (C.U (Fin.init x)) (basisDirection a) hu
      (horizontalBudget_bound a) (horizontalIndex a)).2 _ hy).2.1

def buildVerticalChart {n : ℕ} {R N : ℝ} {w : Fin n → Fin 10} {X : Record R}
    (C : Chart horizontalBudget R N w X) (hX : ‖X‖ ≤ N)
    (d : StepDomain 2 horizontalBudget (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius * d.K ^ 2 < outputRadius C.plan) (S : StageData d) (s : Slot) :
    Chart horizontalBudget R N (Fin.snoc w (verticalIndex s)) X :=
  let r := min C.radius S.radius
  have hr : 0 < r := lt_min C.radius_pos S.radius_pos
  have hrC : r ≤ C.radius := min_le_left _ _
  have hrS : r ≤ S.radius := min_le_right _ _
  let D := leftGenerator s
  let F := rightGenerator s
  let hD := S.leftTrace s
  let hF := S.rightTrace s
  let c : (Fin n → ℂ) × ℂ → Fin (n + 1) → Column :=
    extendedColumns (verticalIndex s) (IndependentColumnPullback.verticalOperator S s C.U)
      C.columns
  have hres := vertical_stage_extension d hd S s C.radius C.radius_pos C.U C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 C.analytic_record C.analytic_columns
    (fun q hq => chart_norm_bound C hX q hq) (fun i q hq p => C.anchor q hq i p)
  have hext : ExtensionLaw (verticalIndex s) (verticalEvaluation d D F hD hF C.U)
      C.columns (fun i : Fin n => Pi.single i (1 : ℂ)) 0 c r := hres.2.2.2.2.1
  have he : ∀ p, AnalyticOnNhd ℂ (fun y => verticalEvaluation d D F hD hF C.U y p)
      (Metric.ball (0, 0) r) :=
    (verticalEvaluation_analyticOnNhd d hd S s C.radius C.U 0 C.analytic_record).2
  have hrec : AnalyticOnNhd ℂ
      (fun w : (Fin n → ℂ) × ℂ => verticalStep d D F hD hF (C.U w.1) w.2)
      (Metric.ball (0, 0) r) :=
    (verticalEvaluation_analyticOnNhd d hd S s C.radius C.U 0 C.analytic_record).1
  have hstd := extension_to_standard (verticalIndex s) (verticalEvaluation d D F hD hF C.U)
    C.columns c r he hext
  let P := snocPlan C.plan d
  have hrP : r ≤ commonTime P := by
    rw [commonTime_snocPlan]
    exact le_min (hrC.trans C.radius_time) (hrS.trans S.radius_le_time)
  have hdom (x : Fin (n + 1) → ℂ) (hx : x ∈ Metric.ball 0 r) :
      (snocIso n).symm x ∈ Metric.ball ((0 : Fin n → ℂ), (0 : ℂ)) r :=
    (snocIso_symm_mem_ball n r x).mpr hx
  have hprod (y : (Fin n → ℂ) × ℂ) (hy : y ∈ Metric.ball (0, 0) r) :
      y.1 ∈ Metric.ball 0 C.radius ∧ ‖y.2‖ < timeRadius verticalBudget := by
    have h := ball_projections (0 : Fin n → ℂ) r y hy
    exact ⟨Metric.ball_subset_ball hrC h.1, h.2.trans_le (hrS.trans S.radius_le_vertical)⟩
  have hentry (x : Fin (n + 1) → ℂ) (hx : x ∈ Metric.ball 0 r) :
      EntriesBound (spinExp D F hD hF (x (Fin.last n))) 2 :=
    entries_bound verticalBudget verticalBudget_nonneg D F hD hF
      (leftGenerator_bound s) (rightGenerator_bound s) (x (Fin.last n))
      (hprod _ (hdom x hx)).2.le
  let U' : (Fin (n + 1) → ℂ) → Record (outputRadius P) :=
    fun x => verticalStep d D F hD hF (C.U (Fin.init x)) (x (Fin.last n))
  let a' : (Fin (n + 1) → ℂ) → Fin (n + 1) → Column := fun x => c ((snocIso n).symm x)
  let W : (Fin (n + 1) → ℂ) → Fin (n + 1) → Instruction := fun x =>
    Fin.snoc (C.word (Fin.init x)) (.spin (spinExp D F hD hF (x (Fin.last n)))⁻¹)
  have hallowed : ∀ x ∈ Metric.ball (0 : Fin (n + 1) → ℂ) r,
      ∀ t : ℝ, ‖x‖ < t → WordBounded 2 horizontalBudget t (W x) := by
    intro x hx t ht i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only [W]
      rw [Fin.snoc_last]
      exact entriesBound_inverse _ 2 (hentry x hx)
    · dsimp only [W]
      rw [Fin.snoc_castSucc]
      exact C.coordinate_allowed (Fin.init x) (hprod _ (hdom x hx)).1 t
        ((init_norm_le x).trans_lt ht) j
  { plan := P
    strict := strict_snoc C.plan C.strict d hd
    radius := r
    radius_pos := hr
    radius_time := hrP
    U := U'
    columns := a'
    word := W
    coordinate_allowed := hallowed
    native := fun x hx => by
      have hold := chart_native_eq C (Fin.init x) (hprod _ (hdom x hx)).1
      have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hB := hallowed x hx (commonTime P) (hnorm.trans_le hrP)
      change toFamily (outputRadius (snocPlan C.plan d)) (U' x) =
        toFamily (outputRadius (snocPlan C.plan d)) (eval (snocPlan C.plan d) (W x) hB X)
      rw [outputRadius_snocPlan, eval_snocPlan]
      simp only [W, Fin.init_snoc, Fin.snoc_last]
      rw [← hold]
      exact congrArg (toFamily d.radius)
        (verticalStep_native d hd D F hD hF (C.U (Fin.init x)) (x (Fin.last n))
          (hentry x hx)).symm
    analytic_record := fun x hx =>
      analyticAt_standardize
        (fun y : (Fin n → ℂ) × ℂ => verticalStep d D F hD hF (C.U y.1) y.2) x
        (hrec _ (hdom x hx))
    analytic_columns := hstd.1
    mark_evaluation := fun f => by
      change evaluation (outputRadius (snocPlan C.plan d)) (U' 0) f = _
      rw [outputRadius_snocPlan]
      change evaluation d.radius (verticalStep d D F hD hF (C.U 0) 0) f = _
      rw [verticalStep_initial d hd D F hD hF (C.U 0) f]
      exact C.mark_evaluation f
    mark_columns := fun i => by
      have hzero : (snocIso n).symm (0 : Fin (n + 1) → ℂ) = (0, (0 : ℂ)) := map_zero _
      have ha0 : a' 0 = Fin.snoc (C.columns 0) (Pi.single (verticalIndex s) (1 : ℂ)) := by
        change c ((snocIso n).symm 0) = _
        rw [hzero]
        exact hext.2.1 (0, (0 : ℂ)) (Metric.mem_ball_self hr)
      rw [ha0]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa only [Fin.snoc_castSucc] using C.mark_columns j
    anchor := fun x hx i f => by
      change directional (Pi.single i (1 : ℂ))
        (fun y => evaluation (outputRadius (snocPlan C.plan d)) (U' y) f) x = _
      rw [outputRadius_snocPlan]
      change directional (Pi.single i (1 : ℂ))
        (fun y => verticalEvaluation d D F hD hF C.U ((snocIso n).symm y) f) x =
        ∑ k : Fin 10, a' x i k *
          verticalEvaluation d D F hD hF C.U ((snocIso n).symm x) (direction k f)
      exact hstd.2.2.2.2 x hx i f }

private theorem buildVerticalChart_constructed {n : ℕ} {R N : ℝ} {w : Fin n → Fin 10}
    {X : Record R} (C : Chart horizontalBudget R N w X) (hC : Constructed C) (hX : ‖X‖ ≤ N)
    (d : StepDomain 2 horizontalBudget (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius * d.K ^ 2 < outputRadius C.plan) (S : StageData d) (s : Slot) :
    Constructed (buildVerticalChart C hX d hd S s) := by
  let r := min C.radius S.radius
  let c : (Fin n → ℂ) × ℂ → Fin (n + 1) → Column :=
    extendedColumns (verticalIndex s) (IndependentColumnPullback.verticalOperator S s C.U)
      C.columns
  have hres := vertical_stage_extension d hd S s C.radius C.radius_pos C.U C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 C.analytic_record C.analytic_columns
    (fun q hq => chart_norm_bound C hX q hq) (fun i q hq p => C.anchor q hq i p)
  exact Constructed.vertical C hC d hd s (leftGenerator s) (rightGenerator s)
    (S.leftTrace s) (S.rightTrace s) (S.vertical_fields s).1 c r
    (lt_min C.radius_pos S.radius_pos) (min_le_left _ _) hres.2.2.2.2.1
    (buildVerticalChart C hX d hd S s) rfl le_rfl rfl rfl rfl

private theorem buildVerticalChart_chain {n : ℕ} {R N : ℝ} {w : Fin n → Fin 10}
    {X : Record R} (C : Chart horizontalBudget R N w X) (hX : ‖X‖ ≤ N)
    (d : StepDomain 2 horizontalBudget (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius * d.K ^ 2 < outputRadius C.plan) (S : StageData d) (s : Slot)
    {K₀ : Fin n → ℝ} (hchain : StepTransportChain C.radius w C.columns K₀) :
    StepTransportChain (min C.radius S.radius) (Fin.snoc w (verticalIndex s))
      (buildVerticalChart C hX d hd S s).columns (Fin.snoc K₀ (S.verticalK s)) := by
  let r := min C.radius S.radius
  let T : (Fin (n + 1) → ℂ) → End := fun x =>
    verticalFundamental (S.verticalPath s) (verticalIndex s) (C.U (Fin.init x), x (Fin.last n))
  refine (hchain.mono (min_le_left C.radius S.radius)).snoc_of_last_bound
    (verticalIndex s) (S.verticalK s) (S.verticalK_nonneg s)
    (buildVerticalChart C hX d hd S s).columns T ?_ ?_ ?_
  · intro _x _hx
    rfl
  · intro x hx
    have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinit : Fin.init x ∈ Metric.ball (0 : Fin n → ℂ) C.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (init_norm_le x).trans_lt (hnorm.trans_le (min_le_left _ _))
    have hu : ‖C.U (Fin.init x)‖ ≤ outputBound C.plan := chart_norm_bound C hX (Fin.init x) hinit
    have hlast : ‖x (Fin.last n)‖ < S.radius :=
      (norm_last_le x).trans_lt (hnorm.trans_le (min_le_right _ _))
    have hy : (C.U (Fin.init x), x (Fin.last n)) ∈
        Metric.ball (C.U (Fin.init x), (0 : ℂ)) S.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max ‖C.U (Fin.init x) - C.U (Fin.init x)‖ ‖x (Fin.last n) - 0‖ < S.radius
      rw [sub_self, norm_zero, sub_zero]
      exact max_lt S.radius_pos hlast
    have hdom := (S.vertical_fields s).2.1 (C.U (Fin.init x)) hu
    exact ((hdom.2 _ hy).2 (verticalIndex s)).2.1
  · intro x hx
    have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hinit : Fin.init x ∈ Metric.ball (0 : Fin n → ℂ) C.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (init_norm_le x).trans_lt (hnorm.trans_le (min_le_left _ _))
    have hu : ‖C.U (Fin.init x)‖ ≤ outputBound C.plan := chart_norm_bound C hX (Fin.init x) hinit
    have hlast : ‖x (Fin.last n)‖ < S.radius :=
      (norm_last_le x).trans_lt (hnorm.trans_le (min_le_right _ _))
    have hy : (C.U (Fin.init x), x (Fin.last n)) ∈
        Metric.ball (C.U (Fin.init x), (0 : ℂ)) S.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max ‖C.U (Fin.init x) - C.U (Fin.init x)‖ ‖x (Fin.last n) - 0‖ < S.radius
      rw [sub_self, norm_zero, sub_zero]
      exact max_lt S.radius_pos hlast
    have hdom := (S.vertical_fields s).2.1 (C.U (Fin.init x)) hu
    rw [one_eq_id]
    exact ((hdom.2 _ hy).2 (verticalIndex s)).2.2.1

def snocHorizontalTower (R N : ℝ) {n : ℕ}
    (w : Fin (n + 1) → Fin 10) (prev : UniformTower R N (Fin.init w))
    (a : Index) (hlabel : horizontalIndex a = w (Fin.last n)) :
    UniformTower R N w :=
  let stg := chooseNativeStage (outputRadius prev.plan) (outputBound prev.plan)
    (outputRadius_pos prev.plan) (outputBound_nonneg prev.plan)
  let d := stg.domain
  let hd := stg.strict
  let hnorm := stg.normal
  let S := stg.stage
  let plan' := snocPlan prev.plan d
  let r' := min prev.radius S.radius
  let U' : Record R × (Fin (n + 1) → ℂ) → Record (outputRadius plan') :=
    fun q => horizontalStep d a (prev.U (q.1, Fin.init q.2)) (q.2 (Fin.last n))
  let c_joint := extendedColumns (horizontalIndex a)
    (IndependentColumnPullback.horizontalOperator S a prev.U) prev.columns
  let B' : Record R × (Fin (n + 1) → ℂ) → Fin (n + 1) → Column :=
    fun q => c_joint ((jointSnocIso R n).symm q)
  let W' : (Fin (n + 1) → ℂ) → Fin (n + 1) → Instruction := fun x =>
    Fin.snoc (prev.word (Fin.init x)) (.horizontal (basisDirection a) (x (Fin.last n)))
  let K' : Fin (n + 1) → ℝ := Fin.snoc prev.K S.horizontalK
  let hw : Fin.snoc (Fin.init w) (horizontalIndex a) = w := by
    rw [hlabel]
    exact Fin.snoc_init_self w
  { plan := plan'
    plan_strict := strict_snoc prev.plan prev.plan_strict d hd
    plan_normal := normalPlan_snocPlan prev.plan prev.plan_normal d hnorm
    stages := StageHistory.snoc prev.stages d hd hnorm S
    radius := r'
    radius_pos := lt_min prev.radius_pos S.radius_pos
    radius_le_one := (min_le_left _ _).trans prev.radius_le_one
    radius_time := by
      rw [commonTime_snocPlan]
      exact le_min ((min_le_left _ _).trans prev.radius_time)
        ((min_le_right _ _).trans S.radius_le_time)
    U := U'
    columns := B'
    word := W'
    K := K'
    K_nonneg := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [K', Fin.snoc_last] using S.horizontalK_nonneg
      · simpa only [K', Fin.snoc_castSucc] using prev.K_nonneg i
    joint_analytic_record := fun X₀ hX₀ q hq => by
      have hrec := (horizontalEvaluation_analyticOnNhd d S a prev.radius prev.U
        (X₀, (0 : Fin n → ℂ)) (prev.joint_analytic_record X₀ hX₀)
        (prev.joint_norm_bound X₀ hX₀)).1
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      exact AnalyticAt.comp
        (f := fun u : Record R × (Fin (n + 1) → ℂ) => (jointSnocIso R n).symm u)
        (g := fun y : (Record R × (Fin n → ℂ)) × ℂ =>
          horizontalStep d a (prev.U y.1) y.2)
        (hrec _ hq')
        ((jointSnocIso R n).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt q)
    joint_analytic_columns := fun X₀ hX₀ q hq => by
      have hext := (horizontal_stage_extension d S a prev.radius prev.radius_pos
        prev.U prev.columns (jointDir R n) (X₀, (0 : Fin n → ℂ))
        (prev.joint_analytic_record X₀ hX₀) (prev.joint_analytic_columns X₀ hX₀)
        (prev.joint_norm_bound X₀ hX₀) (prev.joint_anchor X₀ hX₀)).2.2.2.1
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      exact AnalyticAt.comp
        (f := fun u : Record R × (Fin (n + 1) → ℂ) => (jointSnocIso R n).symm u)
        (g := c_joint)
        (hext.1 _ hq')
        ((jointSnocIso R n).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt q)
    joint_norm_bound := fun X₀ hX₀ q hq => by
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      have hp := ball_projections (X₀, (0 : Fin n → ℂ)) r' ((jointSnocIso R n).symm q) hq'
      have hy1 : (q.1, Fin.init q.2) ∈ Metric.ball (X₀, (0 : Fin n → ℂ)) prev.radius :=
        Metric.ball_subset_ball (min_le_left _ _) hp.1
      have hy2 : ‖q.2 (Fin.last n)‖ < d.time :=
        hp.2.trans_le ((min_le_right _ _).trans S.radius_le_time)
      have hUprev : ‖prev.U (q.1, Fin.init q.2)‖ ≤ outputBound prev.plan :=
        prev.joint_norm_bound X₀ hX₀ _ hy1
      rw [outputBound_snocPlan]
      exact d.flow_bound (prev.U (q.1, Fin.init q.2)) (basisDirection a)
        hUprev (horizontalBudget_bound a) (q.2 (Fin.last n)) hy2.le
    joint_anchor := fun X₀ hX₀ i q hq p => by
      have hres := horizontal_stage_extension d S a prev.radius prev.radius_pos
        prev.U prev.columns (jointDir R n) (X₀, (0 : Fin n → ℂ))
        (prev.joint_analytic_record X₀ hX₀) (prev.joint_analytic_columns X₀ hX₀)
        (prev.joint_norm_bound X₀ hX₀) (prev.joint_anchor X₀ hX₀)
      have hext := hres.2.2.2.1
      have he := (horizontalEvaluation_analyticOnNhd d S a prev.radius prev.U
        (X₀, (0 : Fin n → ℂ)) (prev.joint_analytic_record X₀ hX₀)
        (prev.joint_norm_bound X₀ hX₀)).2
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      have hcomp := directional_comp_clm
        (jointSnocIso R n).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (fun y => horizontalEvaluation d a prev.U y p) q (jointDir R (n + 1) i) (he p _ hq')
      change directional (jointDir R (n + 1) i)
          (fun u => horizontalEvaluation d a prev.U ((jointSnocIso R n).symm u) p) q =
        directional ((jointSnocIso R n).symm (jointDir R (n + 1) i))
          (fun y => horizontalEvaluation d a prev.U y p) ((jointSnocIso R n).symm q) at hcomp
      rw [jointSnocIso_symm_direction] at hcomp
      have hanc := hext.2.2.2.2 ((jointSnocIso R n).symm q) hq' i p
      rw [outputRadius_snocPlan]
      exact hcomp.trans hanc
    chart := fun X hX =>
      let C := prev.chart X hX
      let hplan := prev.chart_plan X hX
      let hRad := congrArg outputRadius hplan
      let hBnd := le_of_eq (congrArg outputBound hplan)
      let d_C := transportStepDomain hRad (outputBound_nonneg C.plan) hBnd d
      let hd_C := transportStepDomain_strict hRad (outputBound_nonneg C.plan) hBnd d hd
      let S_C := transportStageData hRad (outputBound_nonneg C.plan) hBnd S
      reindexChart hw (buildHorizontalChart C hX d_C hd_C S_C a)
    chart_constructed := fun X hX => by
      let C := prev.chart X hX
      let hplan := prev.chart_plan X hX
      let hRad := congrArg outputRadius hplan
      let hBnd := le_of_eq (congrArg outputBound hplan)
      let d_C := transportStepDomain hRad (outputBound_nonneg C.plan) hBnd d
      let hd_C := transportStepDomain_strict hRad (outputBound_nonneg C.plan) hBnd d hd
      let S_C := transportStageData hRad (outputBound_nonneg C.plan) hBnd S
      exact constructed_reindexChart hw _
        (buildHorizontalChart_constructed C (prev.chart_constructed X hX) hX d_C hd_C S_C a)
    chart_plan := fun X hX => by
      dsimp only [reindexChart, buildHorizontalChart]
      exact snocPlan_congr_transport (prev.chart_plan X hX) d
    chart_radius := fun X hX => by
      dsimp only [reindexChart, buildHorizontalChart]
      rw [prev.chart_radius X hX, transportStageData_radius]
    chart_U := fun X hX => by
      dsimp only [reindexChart, buildHorizontalChart]
      funext x
      change horizontalStep _ a ((prev.chart X hX).U (Fin.init x)) (x (Fin.last n)) =
        horizontalStep d a (prev.U (X, Fin.init x)) (x (Fin.last n))
      rw [prev.chart_U X hX]
      exact horizontalStep_congr_radius (congrArg outputRadius (prev.chart_plan X hX))
        (outputBound_nonneg (prev.chart X hX).plan)
        (le_of_eq (congrArg outputBound (prev.chart_plan X hX)))
        d a (prev.U (X, Fin.init x)) (x (Fin.last n))
    chart_columns := fun X hX => by
      dsimp only [reindexChart, buildHorizontalChart]
      funext x
      change extendedColumns (horizontalIndex a)
          (IndependentColumnPullback.horizontalOperator
            (transportStageData (congrArg outputRadius (prev.chart_plan X hX))
              (outputBound_nonneg (prev.chart X hX).plan)
              (le_of_eq (congrArg outputBound (prev.chart_plan X hX))) S)
            a (prev.chart X hX).U)
          (prev.chart X hX).columns ((snocIso n).symm x) = B' (X, x)
      dsimp only [B', c_joint, extendedColumns, IndependentColumnPullback.horizontalOperator,
        snocIso_symm_apply, jointSnocIso_symm_apply]
      rw [prev.chart_U X hX, prev.chart_columns X hX]
      dsimp only
      rw [fundamental_transportStageData]
    chart_word := fun X hX => by
      dsimp only [reindexChart, buildHorizontalChart, W']
      rw [prev.chart_word X hX]
    transportChain := fun X hX => by
      let C := prev.chart X hX
      let hplan := prev.chart_plan X hX
      let hRad := congrArg outputRadius hplan
      let hBnd := le_of_eq (congrArg outputBound hplan)
      let d_C := transportStepDomain hRad (outputBound_nonneg C.plan) hBnd d
      let hd_C := transportStepDomain_strict hRad (outputBound_nonneg C.plan) hBnd d hd
      let S_C := transportStageData hRad (outputBound_nonneg C.plan) hBnd S
      have hprev_chain : StepTransportChain C.radius (Fin.init w) C.columns prev.K := by
        rw [prev.chart_radius X hX]
        exact prev.transportChain X hX
      have hchain₀ := buildHorizontalChart_chain C hX d_C hd_C S_C a hprev_chain
      have hrEq : min C.radius S_C.radius = r' := by
        rw [prev.chart_radius X hX, transportStageData_radius]
      have hKEq : Fin.snoc prev.K S_C.horizontalK = K' := by
        rw [transportStageData_horizontalK]
      exact stepTransportChain_congr_radius_K hrEq hKEq
        (reindexStepTransportChain hw hchain₀) }

def snocVerticalTower (R N : ℝ) {n : ℕ}
    (w : Fin (n + 1) → Fin 10) (prev : UniformTower R N (Fin.init w))
    (s : Slot) (hlabel : verticalIndex s = w (Fin.last n)) :
    UniformTower R N w :=
  let stg := chooseNativeStage (outputRadius prev.plan) (outputBound prev.plan)
    (outputRadius_pos prev.plan) (outputBound_nonneg prev.plan)
  let d := stg.domain
  let hd := stg.strict
  let hnorm := stg.normal
  let S := stg.stage
  let D := leftGenerator s
  let F := rightGenerator s
  let hD := S.leftTrace s
  let hF := S.rightTrace s
  let plan' := snocPlan prev.plan d
  let r' := min prev.radius S.radius
  let U' : Record R × (Fin (n + 1) → ℂ) → Record (outputRadius plan') :=
    fun q => verticalStep d D F hD hF (prev.U (q.1, Fin.init q.2)) (q.2 (Fin.last n))
  let c_joint := extendedColumns (verticalIndex s)
    (IndependentColumnPullback.verticalOperator S s prev.U) prev.columns
  let B' : Record R × (Fin (n + 1) → ℂ) → Fin (n + 1) → Column :=
    fun q => c_joint ((jointSnocIso R n).symm q)
  let W' : (Fin (n + 1) → ℂ) → Fin (n + 1) → Instruction := fun x =>
    Fin.snoc (prev.word (Fin.init x)) (.spin (spinExp D F hD hF (x (Fin.last n)))⁻¹)
  let K' : Fin (n + 1) → ℝ := Fin.snoc prev.K (S.verticalK s)
  let hw : Fin.snoc (Fin.init w) (verticalIndex s) = w := by
    rw [hlabel]
    exact Fin.snoc_init_self w
  { plan := plan'
    plan_strict := strict_snoc prev.plan prev.plan_strict d hd
    plan_normal := normalPlan_snocPlan prev.plan prev.plan_normal d hnorm
    stages := StageHistory.snoc prev.stages d hd hnorm S
    radius := r'
    radius_pos := lt_min prev.radius_pos S.radius_pos
    radius_le_one := (min_le_left _ _).trans prev.radius_le_one
    radius_time := by
      rw [commonTime_snocPlan]
      exact le_min ((min_le_left _ _).trans prev.radius_time)
        ((min_le_right _ _).trans S.radius_le_time)
    U := U'
    columns := B'
    word := W'
    K := K'
    K_nonneg := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [K', Fin.snoc_last] using S.verticalK_nonneg s
      · simpa only [K', Fin.snoc_castSucc] using prev.K_nonneg i
    joint_analytic_record := fun X₀ hX₀ q hq => by
      have hrec := (verticalEvaluation_analyticOnNhd d hd S s prev.radius prev.U
        (X₀, (0 : Fin n → ℂ)) (prev.joint_analytic_record X₀ hX₀)).1
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      exact AnalyticAt.comp
        (f := fun u : Record R × (Fin (n + 1) → ℂ) => (jointSnocIso R n).symm u)
        (g := fun y : (Record R × (Fin n → ℂ)) × ℂ =>
          verticalStep d D F hD hF (prev.U y.1) y.2)
        (hrec _ hq')
        ((jointSnocIso R n).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt q)
    joint_analytic_columns := fun X₀ hX₀ q hq => by
      have hext := (vertical_stage_extension d hd S s prev.radius prev.radius_pos
        prev.U prev.columns (jointDir R n) (X₀, (0 : Fin n → ℂ))
        (prev.joint_analytic_record X₀ hX₀) (prev.joint_analytic_columns X₀ hX₀)
        (prev.joint_norm_bound X₀ hX₀) (prev.joint_anchor X₀ hX₀)).2.2.2.2.1
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      exact AnalyticAt.comp
        (f := fun u : Record R × (Fin (n + 1) → ℂ) => (jointSnocIso R n).symm u)
        (g := c_joint)
        (hext.1 _ hq')
        ((jointSnocIso R n).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt q)
    joint_norm_bound := fun X₀ hX₀ q hq => by
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      have hp := ball_projections (X₀, (0 : Fin n → ℂ)) r' ((jointSnocIso R n).symm q) hq'
      have hy1 : (q.1, Fin.init q.2) ∈ Metric.ball (X₀, (0 : Fin n → ℂ)) prev.radius :=
        Metric.ball_subset_ball (min_le_left _ _) hp.1
      have hy2 : ‖q.2 (Fin.last n)‖ ≤ timeRadius verticalBudget :=
        (hp.2.trans_le ((min_le_right _ _).trans S.radius_le_vertical)).le
      have hUprev : ‖prev.U (q.1, Fin.init q.2)‖ ≤ outputBound prev.plan :=
        prev.joint_norm_bound X₀ hX₀ _ hy1
      have hentry : EntriesBound (spinExp D F hD hF (q.2 (Fin.last n))) 2 :=
        entries_bound verticalBudget verticalBudget_nonneg D F hD hF
          (leftGenerator_bound s) (rightGenerator_bound s) (q.2 (Fin.last n)) hy2
      rw [outputBound_snocPlan]
      exact verticalStep_norm_le d hd D F hD hF (prev.U (q.1, Fin.init q.2)) hUprev
        (q.2 (Fin.last n)) hentry
    joint_anchor := fun X₀ hX₀ i q hq p => by
      have hres := vertical_stage_extension d hd S s prev.radius prev.radius_pos
        prev.U prev.columns (jointDir R n) (X₀, (0 : Fin n → ℂ))
        (prev.joint_analytic_record X₀ hX₀) (prev.joint_analytic_columns X₀ hX₀)
        (prev.joint_norm_bound X₀ hX₀) (prev.joint_anchor X₀ hX₀)
      have hext := hres.2.2.2.2.1
      have he := (verticalEvaluation_analyticOnNhd d hd S s prev.radius prev.U
        (X₀, (0 : Fin n → ℂ)) (prev.joint_analytic_record X₀ hX₀)).2
      have hq' := (jointSnocIso_symm_mem_ball R n X₀ r' q).mpr hq
      have hcomp := directional_comp_clm
        (jointSnocIso R n).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (fun y => verticalEvaluation d D F hD hF prev.U y p) q (jointDir R (n + 1) i) (he p _ hq')
      change directional (jointDir R (n + 1) i)
          (fun u => verticalEvaluation d D F hD hF prev.U ((jointSnocIso R n).symm u) p) q =
        directional ((jointSnocIso R n).symm (jointDir R (n + 1) i))
          (fun y => verticalEvaluation d D F hD hF prev.U y p) ((jointSnocIso R n).symm q) at hcomp
      rw [jointSnocIso_symm_direction] at hcomp
      have hanc := hext.2.2.2.2 ((jointSnocIso R n).symm q) hq' i p
      rw [outputRadius_snocPlan]
      exact hcomp.trans hanc
    chart := fun X hX =>
      let C := prev.chart X hX
      let hplan := prev.chart_plan X hX
      let hRad := congrArg outputRadius hplan
      let hBnd := le_of_eq (congrArg outputBound hplan)
      let d_C := transportStepDomain hRad (outputBound_nonneg C.plan) hBnd d
      let hd_C := transportStepDomain_strict hRad (outputBound_nonneg C.plan) hBnd d hd
      let S_C := transportStageData hRad (outputBound_nonneg C.plan) hBnd S
      reindexChart hw (buildVerticalChart C hX d_C hd_C S_C s)
    chart_constructed := fun X hX => by
      let C := prev.chart X hX
      let hplan := prev.chart_plan X hX
      let hRad := congrArg outputRadius hplan
      let hBnd := le_of_eq (congrArg outputBound hplan)
      let d_C := transportStepDomain hRad (outputBound_nonneg C.plan) hBnd d
      let hd_C := transportStepDomain_strict hRad (outputBound_nonneg C.plan) hBnd d hd
      let S_C := transportStageData hRad (outputBound_nonneg C.plan) hBnd S
      exact constructed_reindexChart hw _
        (buildVerticalChart_constructed C (prev.chart_constructed X hX) hX d_C hd_C S_C s)
    chart_plan := fun X hX => by
      dsimp only [reindexChart, buildVerticalChart]
      exact snocPlan_congr_transport (prev.chart_plan X hX) d
    chart_radius := fun X hX => by
      dsimp only [reindexChart, buildVerticalChart]
      rw [prev.chart_radius X hX, transportStageData_radius]
    chart_U := fun X hX => by
      dsimp only [reindexChart, buildVerticalChart]
      funext x
      change verticalStep _ D F hD hF ((prev.chart X hX).U (Fin.init x)) (x (Fin.last n)) =
        verticalStep d D F hD hF (prev.U (X, Fin.init x)) (x (Fin.last n))
      rw [prev.chart_U X hX]
      exact verticalStep_congr_radius (congrArg outputRadius (prev.chart_plan X hX))
        (outputBound_nonneg (prev.chart X hX).plan)
        (le_of_eq (congrArg outputBound (prev.chart_plan X hX)))
        d D F hD hF (prev.U (X, Fin.init x)) (x (Fin.last n))
    chart_columns := fun X hX => by
      dsimp only [reindexChart, buildVerticalChart]
      funext x
      change extendedColumns (verticalIndex s)
          (IndependentColumnPullback.verticalOperator
            (transportStageData (congrArg outputRadius (prev.chart_plan X hX))
              (outputBound_nonneg (prev.chart X hX).plan)
              (le_of_eq (congrArg outputBound (prev.chart_plan X hX))) S)
            s (prev.chart X hX).U)
          (prev.chart X hX).columns ((snocIso n).symm x) = B' (X, x)
      dsimp only [B', c_joint, extendedColumns, IndependentColumnPullback.verticalOperator,
        snocIso_symm_apply, jointSnocIso_symm_apply]
      rw [prev.chart_U X hX, prev.chart_columns X hX]
      dsimp only
      rw [verticalFundamental_transportStageData]
    chart_word := fun X hX => by
      dsimp only [reindexChart, buildVerticalChart, W']
      rw [prev.chart_word X hX]
    transportChain := fun X hX => by
      let C := prev.chart X hX
      let hplan := prev.chart_plan X hX
      let hRad := congrArg outputRadius hplan
      let hBnd := le_of_eq (congrArg outputBound hplan)
      let d_C := transportStepDomain hRad (outputBound_nonneg C.plan) hBnd d
      let hd_C := transportStepDomain_strict hRad (outputBound_nonneg C.plan) hBnd d hd
      let S_C := transportStageData hRad (outputBound_nonneg C.plan) hBnd S
      have hprev_chain : StepTransportChain C.radius (Fin.init w) C.columns prev.K := by
        rw [prev.chart_radius X hX]
        exact prev.transportChain X hX
      have hchain₀ := buildVerticalChart_chain C hX d_C hd_C S_C s hprev_chain
      have hrEq : min C.radius S_C.radius = r' := by
        rw [prev.chart_radius X hX, transportStageData_radius]
      have hKEq : Fin.snoc prev.K (S_C.verticalK s) = K' := by
        rw [transportStageData_verticalK]
      exact stepTransportChain_congr_radius_K hrEq hKEq
        (reindexStepTransportChain hw hchain₀) }

def snocTower (R N : ℝ) {n : ℕ} (w : Fin (n + 1) → Fin 10)
    (prev : UniformTower R N (Fin.init w)) : UniformTower R N w :=
  dispatchTenSlot (w (Fin.last n))
    (fun a ha => snocHorizontalTower R N w prev a ha)
    (fun s hs => snocVerticalTower R N w prev s hs)

private theorem snocTower_cases (R N : ℝ) {n : ℕ} (w : Fin (n + 1) → Fin 10)
    (prev : UniformTower R N (Fin.init w))
    (P : UniformTower R N w → Prop)
    (hH : ∀ a ha, P (snocHorizontalTower R N w prev a ha))
    (hV : ∀ s hs, P (snocVerticalTower R N w prev s hs)) :
    P (snocTower R N w prev) :=
  dispatchTenSlot_cases (w (Fin.last n))
    (fun a ha => snocHorizontalTower R N w prev a ha)
    (fun s hs => snocVerticalTower R N w prev s hs) P hH hV

private theorem snocTower_radius_le (R N : ℝ) {n : ℕ} (w : Fin (n + 1) → Fin 10)
    (prev : UniformTower R N (Fin.init w)) :
    (snocTower R N w prev).radius ≤ prev.radius := by
  refine snocTower_cases R N w prev (fun T => T.radius ≤ prev.radius) ?_ ?_
  · intro _a _ha
    exact min_le_left _ _
  · intro _s _hs
    exact min_le_left _ _

def uniformTower (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) :
    (n : ℕ) → (w : Fin n → Fin 10) → UniformTower R N w
  | 0, w => nilTower R N hR hN w
  | n + 1, w => snocTower R N w (uniformTower R N hR hN n (Fin.init w))

def prefixWord {n : ℕ} (w : Fin n → Fin 10) (m : ℕ) (hm : m ≤ n) : Fin m → Fin 10 :=
  fun i => w (Fin.castLE hm i)

private theorem prefixWord_init {n m : ℕ} (w : Fin n → Fin 10) (hm : m < n) :
    Fin.init (prefixWord w (m + 1) hm) = prefixWord w m (Nat.le_of_lt hm) :=
  funext fun _ => congrArg w (Fin.ext rfl)

private theorem prefixWord_last {n m : ℕ} (w : Fin n → Fin 10) (hm : m < n) :
    prefixWord w (m + 1) hm (Fin.last m) = w ⟨m, hm⟩ :=
  congrArg w (Fin.ext rfl)

private theorem prefixWord_init_word {n m : ℕ} (w : Fin (n + 1) → Fin 10)
    (hle : m ≤ n) (hm : m ≤ n + 1) :
    prefixWord (Fin.init w) m hle = prefixWord w m hm :=
  funext fun _ => congrArg w (Fin.ext rfl)

theorem prefixWord_self {n : ℕ} (w : Fin n → Fin 10) :
    prefixWord w n le_rfl = w :=
  funext fun _ => congrArg w (Fin.ext rfl)

theorem uniformTower_plan_congr {R N : ℝ} {hR : 0 < R} {hN : 0 ≤ N} {n : ℕ}
    {w₁ w₂ : Fin n → Fin 10} (hw : w₁ = w₂) :
    (uniformTower R N hR hN n w₁).plan = (uniformTower R N hR hN n w₂).plan := by
  subst hw
  rfl

theorem uniformTower_U_congr {R N : ℝ} {hR : 0 < R} {hN : 0 ≤ N} {n : ℕ}
    {w₁ w₂ : Fin n → Fin 10} (hw : w₁ = w₂) :
    (uniformTower R N hR hN n w₁).U = (uniformTower R N hR hN n w₂).U := by
  subst hw
  rfl

theorem uniformTower_columns_congr {R N : ℝ} {hR : 0 < R} {hN : 0 ≤ N} {n : ℕ}
    {w₁ w₂ : Fin n → Fin 10} (hw : w₁ = w₂) :
    (uniformTower R N hR hN n w₁).columns = (uniformTower R N hR hN n w₂).columns := by
  subst hw
  rfl

theorem uniformTower_radius_antitone (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) :
    ∀ {n m : ℕ} (hm : m ≤ n) (w : Fin n → Fin 10),
      (uniformTower R N hR hN n w).radius ≤
        (uniformTower R N hR hN m (prefixWord w m hm)).radius := by
  intro n
  induction n with
  | zero =>
    intro m hm w
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    have hw : prefixWord w 0 hm = w := by
      funext i
      exact Fin.elim0 i
    rw [hw]
  | succ k ih =>
    intro m hm w
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [← prefixWord_init_word w hle hm]
      exact (snocTower_radius_le R N w _).trans (ih hle (Fin.init w))
    · have hw : prefixWord w (k + 1) hm = w := by
        funext i
        rfl
      rw [hw]

private theorem snocHorizontalTower_standard (R N : ℝ) {n : ℕ}
    (w : Fin (n + 1) → Fin 10) (prev : UniformTower R N (Fin.init w))
    (a : Index) (hlabel : horizontalIndex a = w (Fin.last n))
    (X : Record R) (hX : ‖X‖ ≤ N) :
    let T := snocHorizontalTower R N w prev a hlabel
    StandardExtensionLaw (w (Fin.last n))
      (fun x => evaluation (outputRadius T.plan) (T.U (X, x)))
      (fun x => prev.columns (X, x))
      (fun x => T.columns (X, x))
      T.radius := by
  dsimp only
  let stg := chooseNativeStage (outputRadius prev.plan) (outputBound prev.plan)
    (outputRadius_pos prev.plan) (outputBound_nonneg prev.plan)
  let d := stg.domain
  let S := stg.stage
  have hQ : AnalyticOnNhd ℂ (fun x => prev.U (X, x)) (Metric.ball (0 : Fin n → ℂ) prev.radius) := by
    rw [← prev.chart_U X hX, ← prev.chart_radius X hX]
    exact (prev.chart X hX).analytic_record
  have hb : AnalyticOnNhd ℂ (fun x => prev.columns (X, x))
      (Metric.ball (0 : Fin n → ℂ) prev.radius) := by
    rw [← prev.chart_columns X hX, ← prev.chart_radius X hX]
    exact (prev.chart X hX).analytic_columns
  have hbound : ∀ x ∈ Metric.ball (0 : Fin n → ℂ) prev.radius,
      ‖prev.U (X, x)‖ ≤ outputBound prev.plan := by
    intro x hx
    rw [← prev.chart_plan X hX]
    change ‖(fun q => prev.U (X, q)) x‖ ≤ _
    rw [← prev.chart_U X hX]
    exact chart_norm_bound (prev.chart X hX) hX x (by rw [prev.chart_radius X hX]; exact hx)
  have hanchor : ∀ (i : Fin n) x, x ∈ Metric.ball (0 : Fin n → ℂ) prev.radius → ∀ p,
      directional (Pi.single i (1 : ℂ))
        (fun y => evaluation (outputRadius prev.plan) (prev.U (X, y)) p) x =
      ∑ k : Fin 10, prev.columns (X, x) i k *
        evaluation (outputRadius prev.plan) (prev.U (X, x)) (direction k p) := by
    intro i x hx p
    have hanc := (prev.chart X hX).anchor x (by rw [prev.chart_radius X hX]; exact hx) i p
    rw [prev.chart_plan X hX, prev.chart_U X hX, prev.chart_columns X hX] at hanc
    exact hanc
  have hres := horizontal_stage_extension d S a prev.radius prev.radius_pos
    (fun x => prev.U (X, x)) (fun x => prev.columns (X, x))
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 hQ hb hbound hanchor
  have he := (horizontalEvaluation_analyticOnNhd d S a prev.radius
    (fun x => prev.U (X, x)) 0 hQ hbound).2
  have hstd := extension_to_standard (horizontalIndex a)
    (horizontalEvaluation d a (fun x => prev.U (X, x))) (fun x => prev.columns (X, x))
    (extendedColumns (horizontalIndex a)
      (IndependentColumnPullback.horizontalOperator S a (fun x => prev.U (X, x)))
      (fun x => prev.columns (X, x)))
    (min prev.radius S.radius) he hres.2.2.2.1
  have heval_eq : (fun x => horizontalEvaluation d a (fun x => prev.U (X, x)) ((snocIso n).symm x)) =
      (fun x => evaluation (outputRadius (snocHorizontalTower R N w prev a hlabel).plan)
        ((snocHorizontalTower R N w prev a hlabel).U (X, x))) := by
    funext x
    change evaluation d.radius (horizontalStep d a (prev.U (X, Fin.init x)) (x (Fin.last n))) =
      evaluation (outputRadius (snocPlan prev.plan d))
        (horizontalStep d a (prev.U (X, Fin.init x)) (x (Fin.last n)))
    rw [outputRadius_snocPlan]
  exact standardExtensionLaw_congr hlabel heval_eq rfl rfl rfl hstd

private theorem snocVerticalTower_standard (R N : ℝ) {n : ℕ}
    (w : Fin (n + 1) → Fin 10) (prev : UniformTower R N (Fin.init w))
    (s : Slot) (hlabel : verticalIndex s = w (Fin.last n))
    (X : Record R) (hX : ‖X‖ ≤ N) :
    let T := snocVerticalTower R N w prev s hlabel
    StandardExtensionLaw (w (Fin.last n))
      (fun x => evaluation (outputRadius T.plan) (T.U (X, x)))
      (fun x => prev.columns (X, x))
      (fun x => T.columns (X, x))
      T.radius := by
  dsimp only
  let stg := chooseNativeStage (outputRadius prev.plan) (outputBound prev.plan)
    (outputRadius_pos prev.plan) (outputBound_nonneg prev.plan)
  let d := stg.domain
  let hd := stg.strict
  let S := stg.stage
  have hQ : AnalyticOnNhd ℂ (fun x => prev.U (X, x)) (Metric.ball (0 : Fin n → ℂ) prev.radius) := by
    rw [← prev.chart_U X hX, ← prev.chart_radius X hX]
    exact (prev.chart X hX).analytic_record
  have hb : AnalyticOnNhd ℂ (fun x => prev.columns (X, x))
      (Metric.ball (0 : Fin n → ℂ) prev.radius) := by
    rw [← prev.chart_columns X hX, ← prev.chart_radius X hX]
    exact (prev.chart X hX).analytic_columns
  have hbound : ∀ x ∈ Metric.ball (0 : Fin n → ℂ) prev.radius,
      ‖prev.U (X, x)‖ ≤ outputBound prev.plan := by
    intro x hx
    rw [← prev.chart_plan X hX]
    change ‖(fun q => prev.U (X, q)) x‖ ≤ _
    rw [← prev.chart_U X hX]
    exact chart_norm_bound (prev.chart X hX) hX x (by rw [prev.chart_radius X hX]; exact hx)
  have hanchor : ∀ (i : Fin n) x, x ∈ Metric.ball (0 : Fin n → ℂ) prev.radius → ∀ p,
      directional (Pi.single i (1 : ℂ))
        (fun y => evaluation (outputRadius prev.plan) (prev.U (X, y)) p) x =
      ∑ k : Fin 10, prev.columns (X, x) i k *
        evaluation (outputRadius prev.plan) (prev.U (X, x)) (direction k p) := by
    intro i x hx p
    have hanc := (prev.chart X hX).anchor x (by rw [prev.chart_radius X hX]; exact hx) i p
    rw [prev.chart_plan X hX, prev.chart_U X hX, prev.chart_columns X hX] at hanc
    exact hanc
  have hres := vertical_stage_extension d hd S s prev.radius prev.radius_pos
    (fun x => prev.U (X, x)) (fun x => prev.columns (X, x))
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 hQ hb hbound hanchor
  have he := (verticalEvaluation_analyticOnNhd d hd S s prev.radius
    (fun x => prev.U (X, x)) 0 hQ).2
  have hstd := extension_to_standard (verticalIndex s)
    (verticalEvaluation d (leftGenerator s) (rightGenerator s) (S.leftTrace s) (S.rightTrace s)
      (fun x => prev.U (X, x)))
    (fun x => prev.columns (X, x))
    (extendedColumns (verticalIndex s)
      (IndependentColumnPullback.verticalOperator S s (fun x => prev.U (X, x)))
      (fun x => prev.columns (X, x)))
    (min prev.radius S.radius) he hres.2.2.2.2.1
  have heval_eq : (fun x => verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) (fun x => prev.U (X, x)) ((snocIso n).symm x)) =
      (fun x => evaluation (outputRadius (snocVerticalTower R N w prev s hlabel).plan)
        ((snocVerticalTower R N w prev s hlabel).U (X, x))) := by
    funext x
    change evaluation d.radius (verticalStep d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) (prev.U (X, Fin.init x)) (x (Fin.last n))) =
      evaluation (outputRadius (snocPlan prev.plan d))
        (verticalStep d (leftGenerator s) (rightGenerator s)
          (S.leftTrace s) (S.rightTrace s) (prev.U (X, Fin.init x)) (x (Fin.last n)))
    rw [outputRadius_snocPlan]
  exact standardExtensionLaw_congr hlabel heval_eq rfl rfl rfl hstd

private theorem snocTower_standard (R N : ℝ) {n : ℕ}
    (w : Fin (n + 1) → Fin 10) (prev : UniformTower R N (Fin.init w))
    (X : Record R) (hX : ‖X‖ ≤ N) :
    let T := snocTower R N w prev
    StandardExtensionLaw (w (Fin.last n))
      (fun x => evaluation (outputRadius T.plan) (T.U (X, x)))
      (fun x => prev.columns (X, x))
      (fun x => T.columns (X, x))
      T.radius := by
  refine snocTower_cases R N w prev
    (fun T => StandardExtensionLaw (w (Fin.last n))
      (fun x => evaluation (outputRadius T.plan) (T.U (X, x)))
      (fun x => prev.columns (X, x))
      (fun x => T.columns (X, x))
      T.radius) ?_ ?_
  · intro a ha
    exact snocHorizontalTower_standard R N w prev a ha X hX
  · intro s hs
    exact snocVerticalTower_standard R N w prev s hs X hX

theorem uniformTower_stage_standard (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N)
    {n : ℕ} (w : Fin n → Fin 10) (m : ℕ) (hm : m < n) (X : Record R) (hX : ‖X‖ ≤ N) :
    let Tprev := uniformTower R N hR hN m (prefixWord w m (Nat.le_of_lt hm))
    let Tnext := uniformTower R N hR hN (m + 1) (prefixWord w (m + 1) hm)
    let Tfinal := uniformTower R N hR hN n w
    StandardExtensionLaw (w ⟨m, hm⟩)
      (fun x => evaluation (outputRadius Tnext.plan) (Tnext.U (X, x)))
      (fun x => Tprev.columns (X, x))
      (fun x => Tnext.columns (X, x))
      Tfinal.radius := by
  have hstep := snocTower_standard R N (prefixWord w (m + 1) hm)
    (uniformTower R N hR hN m (Fin.init (prefixWord w (m + 1) hm))) X hX
  have hmono := standardExtensionLaw_mono hstep
    (uniformTower_radius_antitone R N hR hN hm w)
  have hb : (fun x => (uniformTower R N hR hN m (Fin.init (prefixWord w (m + 1) hm))).columns
      (X, x)) =
      (fun x => (uniformTower R N hR hN m (prefixWord w m (Nat.le_of_lt hm))).columns
      (X, x)) := by
    rw [prefixWord_init w hm]
  exact standardExtensionLaw_congr (prefixWord_last w hm) rfl hb rfl rfl hmono

/-! ### Ten-coordinate uniform Cartan family, coframe inverse, and family composition -/

def jointCoframe {R : ℝ} (cols : Record R × Column → Fin 10 → Column)
    (q : Record R × Column) : End :=
  ∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight (cols q i)

def jointInverseCoframe {R : ℝ} (cols : Record R × Column → Fin 10 → Column)
    (q : Record R × Column) : End :=
  Ring.inverse (jointCoframe cols q)

/-- Complete uniform ten-coordinate native Cartan family for raw `R > 0` and
`M ≥ 0`. Every numeric `Plan` (with internal open-input budget `M + 1`), all
`StageData`, coordinate radii, inverse radius, and transport constants precede
every initial `Record R` with `‖X₀‖ ≤ M`. -/
structure UniformNativeTenSystem (R M : ℝ) where
  R_pos : 0 < R
  M_nonneg : 0 ≤ M
  plan : Plan 2 horizontalBudget 10 R (M + 1)
  plan_strict : Strict plan
  plan_normal : NormalPlan plan
  stages : StageHistory R plan
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  radius_time : radius ≤ commonTime plan
  K : Fin 10 → ℝ
  K_nonneg : ∀ j, 0 ≤ K j
  invRadius : ℝ
  invRadius_pos : 0 < invRadius
  invRadius_le_radius : invRadius ≤ radius
  invRadius_eq : invRadius = uniformInverseRadius radius K
  U : Record R × Column → Record (outputRadius plan)
  columns : Record R × Column → Fin 10 → Column
  word : Column → Fin 10 → Instruction
  stagePlan : ∀ m : ℕ, m ≤ 10 → Plan 2 horizontalBudget m R (M + 1)
  stageU : ∀ (m : ℕ) (hm : m ≤ 10),
    Record R × (Fin m → ℂ) → Record (outputRadius (stagePlan m hm))
  stageColumns : ∀ m : ℕ, m ≤ 10 → Record R × (Fin m → ℂ) → Fin m → Column
  stagePlan_ten : stagePlan 10 le_rfl = plan
  stageU_ten : stageU 10 le_rfl = U
  stageColumns_ten : stageColumns 10 le_rfl = columns
  stage_standard : ∀ (X₀ : Record R), ‖X₀‖ ≤ M → ∀ (m : ℕ) (hm : m < 10),
    StandardExtensionLaw ⟨m, hm⟩
      (fun x => evaluation (outputRadius (stagePlan (m + 1) hm))
        (stageU (m + 1) hm (X₀, x)))
      (fun x => stageColumns m (Nat.le_of_lt hm) (X₀, x))
      (fun x => stageColumns (m + 1) hm (X₀, x))
      radius
  chart : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    Chart horizontalBudget R (M + 1) (fun i : Fin 10 => i) X₀
  chart_constructed : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M), Constructed (chart X₀ hX₀)
  chart_hasCoframe : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M), HasCoframe (chart X₀ hX₀)
  chart_plan : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M), (chart X₀ hX₀).plan = plan
  chart_radius : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M), (chart X₀ hX₀).radius = radius
  chart_U : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M), (chart X₀ hX₀).U = fun x => U (X₀, x)
  chart_columns : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M),
    (chart X₀ hX₀).columns = fun x => columns (X₀, x)
  chart_word : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M), (chart X₀ hX₀).word = word
  transportChain : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M),
    StepTransportChain radius (fun i : Fin 10 => i) (chart X₀ hX₀).columns K
  uniform_inverse : ∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M),
    AnalyticOnNhd ℂ (inverseCoframe (chart X₀ hX₀)) (Metric.ball 0 invRadius) ∧
    ∀ x ∈ Metric.ball (0 : Column) invRadius,
      ‖1 - coframe (chart X₀ hX₀) x‖ < (1 / 2 : ℝ) ∧
      coframe (chart X₀ hX₀) x * inverseCoframe (chart X₀ hX₀) x = 1 ∧
      inverseCoframe (chart X₀ hX₀) x * coframe (chart X₀ hX₀) x = 1 ∧
      ‖inverseCoframe (chart X₀ hX₀) x‖ ≤ 2
  joint_analytic_record : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ U (Metric.ball (X₀, (0 : Column)) radius)
  joint_analytic_columns : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ columns (Metric.ball (X₀, (0 : Column)) radius)
  joint_analytic_coframe : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointCoframe columns) (Metric.ball (X₀, (0 : Column)) radius)
  joint_inverseCoframe_bounds : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    ∀ q ∈ Metric.ball X₀ radius ×ˢ Metric.ball (0 : Column) invRadius,
      ‖1 - jointCoframe columns q‖ < (1 / 2 : ℝ) ∧
      jointCoframe columns q * jointInverseCoframe columns q = 1 ∧
      jointInverseCoframe columns q * jointCoframe columns q = 1 ∧
      ‖jointInverseCoframe columns q‖ ≤ 2
  joint_analytic_inverseCoframe : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    AnalyticOnNhd ℂ (jointInverseCoframe columns)
      (Metric.ball X₀ radius ×ˢ Metric.ball (0 : Column) invRadius)
  joint_norm_bound : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    ∀ q ∈ Metric.ball (X₀, (0 : Column)) radius, ‖U q‖ ≤ outputBound plan
  joint_anchor : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
    ∀ (i : Fin 10) (q : Record R × Column),
      q ∈ Metric.ball (X₀, (0 : Column)) radius → ∀ (p : RecordPolynomial),
        directional (jointDir R 10 i) (fun u => evaluation (outputRadius plan) (U u) p) q =
          ∑ k : Fin 10, columns q i k * evaluation (outputRadius plan) (U q) (direction k p)

def buildUniformNativeTenSystemOfTower (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hM1 : 0 ≤ M + 1) (T : UniformTower R (M + 1) (fun i : Fin 10 => i))
    (hstage : ∀ (X₀ : Record R), ‖X₀‖ ≤ M → ∀ (m : ℕ) (hm : m < 10),
      StandardExtensionLaw ⟨m, hm⟩
        (fun x => evaluation
          (outputRadius (uniformTower R (M + 1) hR hM1 (m + 1)
            (prefixWord (fun i : Fin 10 => i) (m + 1) hm)).plan)
          ((uniformTower R (M + 1) hR hM1 (m + 1)
            (prefixWord (fun i : Fin 10 => i) (m + 1) hm)).U (X₀, x)))
        (fun x => (uniformTower R (M + 1) hR hM1 m
          (prefixWord (fun i : Fin 10 => i) m (Nat.le_of_lt hm))).columns (X₀, x))
        (fun x => (uniformTower R (M + 1) hR hM1 (m + 1)
          (prefixWord (fun i : Fin 10 => i) (m + 1) hm)).columns (X₀, x))
        T.radius)
    (hplan10 : (uniformTower R (M + 1) hR hM1 10
      (prefixWord (fun i : Fin 10 => i) 10 le_rfl)).plan = T.plan)
    (hU10 : (uniformTower R (M + 1) hR hM1 10
      (prefixWord (fun i : Fin 10 => i) 10 le_rfl)).U = T.U)
    (hcols10 : (uniformTower R (M + 1) hR hM1 10
      (prefixWord (fun i : Fin 10 => i) 10 le_rfl)).columns = T.columns) :
    UniformNativeTenSystem R M :=
  let wId : Fin 10 → Fin 10 := fun i => i
  let invR := uniformInverseRadius T.radius T.K
  have hinv_res := uniform_coframe_inverse_of_stepTransportChain
    (fun t : {X : Record R // ‖X‖ ≤ M + 1} => t.1)
    (fun t => T.chart t.1 t.2)
    T.radius T.radius_pos
    (fun t => by rw [T.chart_radius t.1 t.2])
    T.K T.K_nonneg
    (fun t => T.transportChain t.1 t.2)
  have hCoframe : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
      AnalyticOnNhd ℂ (jointCoframe T.columns) (Metric.ball (X₀, (0 : Column)) T.radius) := by
    intro X₀ hX₀ q hq
    have hcol := T.joint_analytic_columns X₀ (by linarith [hX₀]) q hq
    have hi (i : Fin 10) : AnalyticAt ℂ (fun p => T.columns p i) q :=
      analyticAt_pi_iff.mp hcol i
    have hs (i : Fin 10) : AnalyticAt ℂ
        (fun p : Record R × Column =>
          (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight (T.columns p i)) q :=
      AnalyticAt.comp (f := fun p : Record R × Column => T.columns p i)
        (g := fun v : Column =>
          (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight v)
        ((ContinuousLinearMap.smulRightL ℂ Column Column
          (ContinuousLinearMap.proj i)).analyticAt (T.columns q i))
        (hi i)
    change AnalyticAt ℂ (fun p : Record R × Column =>
      ∑ i : Fin 10, (ContinuousLinearMap.proj i : Column →L[ℂ] ℂ).smulRight (T.columns p i)) q
    exact Finset.analyticAt_fun_sum Finset.univ (fun i _ => hs i)
  have hInvBounds : ∀ X₀ : Record R, ‖X₀‖ ≤ M →
      ∀ q ∈ Metric.ball X₀ T.radius ×ˢ Metric.ball (0 : Column) invR,
        ‖1 - jointCoframe T.columns q‖ < (1 / 2 : ℝ) ∧
        jointCoframe T.columns q * jointInverseCoframe T.columns q = 1 ∧
        jointInverseCoframe T.columns q * jointCoframe T.columns q = 1 ∧
        ‖jointInverseCoframe T.columns q‖ ≤ 2 := by
    intro X₀ hX₀ q hq
    have hX_sub : ‖q.1 - X₀‖ < T.radius := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq.1
    have hsum := norm_add_le (q.1 - X₀) X₀
    rw [sub_add_cancel] at hsum
    have hq1_bound : ‖q.1‖ ≤ M + 1 := by linarith [hsum, hX_sub, T.radius_le_one, hX₀]
    have hinv_q := hinv_res.2.2.2 ⟨q.1, hq1_bound⟩ q.2 hq.2
    have hcf : coframe (T.chart q.1 hq1_bound) q.2 = jointCoframe T.columns q := by
      unfold coframe jointCoframe
      rw [T.chart_columns q.1 hq1_bound]
    have hicf : inverseCoframe (T.chart q.1 hq1_bound) q.2 =
        jointInverseCoframe T.columns q := by
      unfold inverseCoframe jointInverseCoframe
      rw [hcf]
    rw [← hcf, ← hicf]
    exact hinv_q
  { R_pos := hR
    M_nonneg := hM
    plan := T.plan
    plan_strict := T.plan_strict
    plan_normal := T.plan_normal
    stages := T.stages
    radius := T.radius
    radius_pos := T.radius_pos
    radius_le_one := T.radius_le_one
    radius_time := T.radius_time
    K := T.K
    K_nonneg := T.K_nonneg
    invRadius := invR
    invRadius_pos := hinv_res.1
    invRadius_le_radius := hinv_res.2.1
    invRadius_eq := rfl
    U := T.U
    columns := T.columns
    word := T.word
    stagePlan := fun m hm =>
      (uniformTower R (M + 1) hR hM1 m (prefixWord wId m hm)).plan
    stageU := fun m hm =>
      (uniformTower R (M + 1) hR hM1 m (prefixWord wId m hm)).U
    stageColumns := fun m hm =>
      (uniformTower R (M + 1) hR hM1 m (prefixWord wId m hm)).columns
    stagePlan_ten := hplan10
    stageU_ten := hU10
    stageColumns_ten := hcols10
    stage_standard := hstage
    chart := fun X₀ hX₀ => T.chart X₀ (by linarith [hX₀])
    chart_constructed := fun X₀ hX₀ => T.chart_constructed X₀ (by linarith [hX₀])
    chart_hasCoframe := fun X₀ hX₀ =>
      constructed_coframe (T.chart X₀ (by linarith [hX₀]))
        (T.chart_constructed X₀ (by linarith [hX₀])) (by linarith [hX₀])
    chart_plan := fun X₀ hX₀ => T.chart_plan X₀ (by linarith [hX₀])
    chart_radius := fun X₀ hX₀ => T.chart_radius X₀ (by linarith [hX₀])
    chart_U := fun X₀ hX₀ => T.chart_U X₀ (by linarith [hX₀])
    chart_columns := fun X₀ hX₀ => T.chart_columns X₀ (by linarith [hX₀])
    chart_word := fun X₀ hX₀ => T.chart_word X₀ (by linarith [hX₀])
    transportChain := fun X₀ hX₀ => T.transportChain X₀ (by linarith [hX₀])
    uniform_inverse := fun X₀ hX₀ =>
      ⟨hinv_res.2.2.1 ⟨X₀, by linarith [hX₀]⟩, hinv_res.2.2.2 ⟨X₀, by linarith [hX₀]⟩⟩
    joint_analytic_record := fun X₀ hX₀ => T.joint_analytic_record X₀ (by linarith [hX₀])
    joint_analytic_columns := fun X₀ hX₀ => T.joint_analytic_columns X₀ (by linarith [hX₀])
    joint_analytic_coframe := hCoframe
    joint_inverseCoframe_bounds := hInvBounds
    joint_analytic_inverseCoframe := fun X₀ hX₀ q hq => by
      have hq_ball : q ∈ Metric.ball (X₀, (0 : Column)) T.radius :=
        (mem_ball_prod_iff X₀ (0 : Column) T.radius q).mpr
          ⟨hq.1, Metric.ball_subset_ball hinv_res.2.1 hq.2⟩
      have hclose := (hInvBounds X₀ hX₀ q hq).1
      change AnalyticAt ℂ (fun u => Ring.inverse (jointCoframe T.columns u)) q
      exact AnalyticAt.comp (f := jointCoframe T.columns) (g := Ring.inverse)
        (analyticOnNhd_inverse (𝕜 := ℂ) (A := End) (jointCoframe T.columns q)
          (isUnit_of_near_one _ hclose))
        (hCoframe X₀ hX₀ q hq_ball)
    joint_norm_bound := fun X₀ hX₀ => T.joint_norm_bound X₀ (by linarith [hX₀])
    joint_anchor := fun X₀ hX₀ => T.joint_anchor X₀ (by linarith [hX₀]) }

def buildUniformNativeTenSystem (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    UniformNativeTenSystem R M :=
  let hM1 : 0 ≤ M + 1 := by linarith
  let wId : Fin 10 → Fin 10 := fun i => i
  let T := uniformTower R (M + 1) hR hM1 10 wId
  buildUniformNativeTenSystemOfTower R M hR hM hM1 T
    (fun X₀ hX₀ m hm =>
      uniformTower_stage_standard R (M + 1) hR hM1 wId m hm X₀ (by linarith [hX₀]))
    (uniformTower_plan_congr (prefixWord_self wId))
    (uniformTower_U_congr (prefixWord_self wId))
    (uniformTower_columns_congr (prefixWord_self wId))

theorem UniformNativeTenSystem.joint_analytic_inverseCoframe_ball
    {R M : ℝ} (S : UniformNativeTenSystem R M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    AnalyticOnNhd ℂ (jointInverseCoframe S.columns)
      (Metric.ball (X₀, (0 : Column)) S.invRadius) := by
  intro q hq
  have hprod := (mem_ball_prod_iff X₀ (0 : Column) S.invRadius q).mp hq
  exact S.joint_analytic_inverseCoframe X₀ hX₀ q
    ⟨Metric.ball_subset_ball S.invRadius_le_radius hprod.1, hprod.2⟩

theorem UniformNativeTenSystem.word_bounded
    {R M : ℝ} (S : UniformNativeTenSystem R M)
    (x : Column) (hx : x ∈ Metric.ball (0 : Column) S.radius) :
    WordBounded 2 horizontalBudget (commonTime S.plan) (S.word x) := by
  have h0 : ‖(0 : Record R)‖ ≤ M := by
    rw [norm_zero]
    exact S.M_nonneg
  let C₀ := S.chart 0 h0
  have hnorm : ‖x‖ < S.radius := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hxC : x ∈ Metric.ball (0 : Column) C₀.radius := by
    rw [S.chart_radius 0 h0]
    exact hx
  have hwt := C₀.coordinate_allowed x hxC (commonTime S.plan) (hnorm.trans_le S.radius_time)
  rwa [S.chart_word 0 h0] at hwt

theorem UniformNativeTenSystem.native_eval
    {R M : ℝ} (S : UniformNativeTenSystem R M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) (x : Column) (hx : x ∈ Metric.ball (0 : Column) S.radius) :
    toFamily (outputRadius S.plan) (S.U (X₀, x)) =
      toFamily (outputRadius S.plan) (eval S.plan (S.word x) (S.word_bounded x hx) X₀) ∧
    S.U (X₀, x) = eval S.plan (S.word x) (S.word_bounded x hx) X₀ := by
  let C := S.chart X₀ hX₀
  have h1 : toFamily (outputRadius S.plan) (S.U (X₀, x)) =
      toFamily (outputRadius C.plan) (C.U x) := by
    rw [S.chart_plan X₀ hX₀, S.chart_U X₀ hX₀]
  have h2 := C.native x (by rw [S.chart_radius X₀ hX₀]; exact hx)
  have h3 : ∀ (p₁ p₂ : Plan 2 horizontalBudget 10 R (M + 1)) (hp : p₁ = p₂)
      (w₁ w₂ : Fin 10 → Instruction) (hw : w₁ = w₂) h₁ h₂,
      toFamily (outputRadius p₁) (eval p₁ w₁ h₁ X₀) =
        toFamily (outputRadius p₂) (eval p₂ w₂ h₂ X₀) := by
    intro p₁ p₂ hp w₁ w₂ hw h₁ h₂
    subst hp hw
    rfl
  have hEq := h1.trans (h2.trans (h3 C.plan S.plan (S.chart_plan X₀ hX₀)
    (C.word x) (S.word x) (congrFun (S.chart_word X₀ hX₀) x) _ (S.word_bounded x hx)))
  exact ⟨hEq, FiniteSpinRecordAction.record_toFamily_injective _ (outputRadius_pos S.plan) hEq⟩

universe u

/-- Bounded holomorphic input-family composition on common coordinate domains
for any complex normed parameter space `E` and holomorphic family `X : E → Record R`
bounded in original norm by `M`. -/
theorem UniformNativeTenSystem.family_composition
    {R M : ℝ} (S : UniformNativeTenSystem R M)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (X : E → Record R)
    (hX : AnalyticOnNhd ℂ X Ω) (hXM : ∀ y ∈ Ω, ‖X y‖ ≤ M) :
    AnalyticOnNhd ℂ (fun p : E × Column => S.U (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
    AnalyticOnNhd ℂ (fun p : E × Column => S.columns (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
    AnalyticOnNhd ℂ (fun p : E × Column => jointCoframe S.columns (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
    AnalyticOnNhd ℂ (fun p : E × Column => jointInverseCoframe S.columns (X p.1, p.2))
      (Ω ×ˢ Metric.ball (0 : Column) S.invRadius) ∧
    (∀ (y : E) (hy : y ∈ Ω) (x : Column) (hx : x ∈ Metric.ball (0 : Column) S.radius),
      let C := S.chart (X y) (hXM y hy)
      S.U (X y, x) = C.U x ∧
      S.columns (X y, x) = C.columns x ∧
      ‖S.U (X y, x)‖ ≤ outputBound S.plan ∧
      S.U (X y, x) = eval S.plan (S.word x) (S.word_bounded x hx) (X y)) ∧
    (∀ (y : E) (_hy : y ∈ Ω) (x : Column) (_hx : x ∈ Metric.ball (0 : Column) S.invRadius),
      ‖1 - jointCoframe S.columns (X y, x)‖ < (1 / 2 : ℝ) ∧
      jointCoframe S.columns (X y, x) * jointInverseCoframe S.columns (X y, x) = 1 ∧
      jointInverseCoframe S.columns (X y, x) * jointCoframe S.columns (X y, x) = 1 ∧
      ‖jointInverseCoframe S.columns (X y, x)‖ ≤ 2) := by
  have hMap : ∀ (p : E × Column), p.1 ∈ Ω →
      AnalyticAt ℂ (fun q : E × Column => (X q.1, q.2)) p := fun p hp =>
    ((hX p.1 hp).comp analyticAt_fst).prod analyticAt_snd
  have hBall : ∀ (y : E) (_hy : y ∈ Ω) (x : Column), x ∈ Metric.ball (0 : Column) S.radius →
      (X y, x) ∈ Metric.ball (X y, (0 : Column)) S.radius := fun y _ x hx =>
    (mem_ball_prod_iff (X y) (0 : Column) S.radius (X y, x)).mpr
      ⟨Metric.mem_ball_self S.radius_pos, hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Column => (X q.1, q.2)) (g := S.U)
      (S.joint_analytic_record (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBall p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Column => (X q.1, q.2)) (g := S.columns)
      (S.joint_analytic_columns (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBall p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Column => (X q.1, q.2))
        (g := jointCoframe S.columns)
      (S.joint_analytic_coframe (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        (hBall p.1 hp.1 p.2 hp.2))
      (hMap p hp.1)
  · intro p hp
    exact AnalyticAt.comp (f := fun q : E × Column => (X q.1, q.2))
        (g := jointInverseCoframe S.columns)
      (S.joint_analytic_inverseCoframe (X p.1) (hXM p.1 hp.1) (X p.1, p.2)
        ⟨Metric.mem_ball_self S.radius_pos, hp.2⟩)
      (hMap p hp.1)
  · intro y hy x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [S.chart_U (X y) (hXM y hy)]
    · rw [S.chart_columns (X y) (hXM y hy)]
    · exact S.joint_norm_bound (X y) (hXM y hy) (X y, x) (hBall y hy x hx)
    · exact (S.native_eval (X y) (hXM y hy) x hx).2
  · intro y hy x hx
    exact S.joint_inverseCoframe_bounds (X y) (hXM y hy) (X y, x)
      ⟨Metric.mem_ball_self S.radius_pos, hx⟩

theorem UniformNativeTenSystem.section_composition
    {R M : ℝ} (S : UniformNativeTenSystem R M)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (X : E → Record R) (x : E → Column)
    (hX : AnalyticOnNhd ℂ X Ω) (hx : AnalyticOnNhd ℂ x Ω)
    (hXM : ∀ y ∈ Ω, ‖X y‖ ≤ M) :
    ((∀ y ∈ Ω, x y ∈ Metric.ball (0 : Column) S.radius) →
      AnalyticOnNhd ℂ (fun y => S.U (X y, x y)) Ω ∧
      AnalyticOnNhd ℂ (fun y => S.columns (X y, x y)) Ω ∧
      AnalyticOnNhd ℂ (fun y => jointCoframe S.columns (X y, x y)) Ω) ∧
    ((∀ y ∈ Ω, x y ∈ Metric.ball (0 : Column) S.invRadius) →
      AnalyticOnNhd ℂ (fun y => jointInverseCoframe S.columns (X y, x y)) Ω) := by
  have hPair : ∀ y ∈ Ω, AnalyticAt ℂ (fun w => (X w, x w)) y := fun y hy =>
    (hX y hy).prod (hx y hy)
  refine ⟨fun hxr => ⟨?_, ?_, ?_⟩, fun hxi => ?_⟩
  · intro y hy
    have hmem : (X y, x y) ∈ Metric.ball (X y, (0 : Column)) S.radius :=
      (mem_ball_prod_iff (X y) (0 : Column) S.radius (X y, x y)).mpr
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := S.U)
      (S.joint_analytic_record (X y) (hXM y hy) _ hmem) (hPair y hy)
  · intro y hy
    have hmem : (X y, x y) ∈ Metric.ball (X y, (0 : Column)) S.radius :=
      (mem_ball_prod_iff (X y) (0 : Column) S.radius (X y, x y)).mpr
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := S.columns)
      (S.joint_analytic_columns (X y) (hXM y hy) _ hmem) (hPair y hy)
  · intro y hy
    have hmem : (X y, x y) ∈ Metric.ball (X y, (0 : Column)) S.radius :=
      (mem_ball_prod_iff (X y) (0 : Column) S.radius (X y, x y)).mpr
        ⟨Metric.mem_ball_self S.radius_pos, hxr y hy⟩
    exact AnalyticAt.comp (f := fun w : E => (X w, x w)) (g := jointCoframe S.columns)
      (S.joint_analytic_coframe (X y) (hXM y hy) _ hmem) (hPair y hy)
  · intro y hy
    exact AnalyticAt.comp (f := fun w : E => (X w, x w))
      (g := jointInverseCoframe S.columns)
      (S.joint_analytic_inverseCoframe (X y) (hXM y hy) (X y, x y)
        ⟨Metric.mem_ball_self S.radius_pos, hxi y hy⟩)
      (hPair y hy)

/-- Source-only endpoint for Proposition 4.1 (uniform finite transport, anchors,
zero-defect coframe, `StepTransportChain`, quantitative inverse domain, joint
`Record R × Column` holomorphy, and bounded holomorphic input-family composition)
for raw `R > 0`, `M ≥ 0`, and fixed identity `Fin 10` labels. -/
theorem uniform_native_ten_cartan_family (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ S : UniformNativeTenSystem R M,
      (∀ (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M),
        let C := S.chart X₀ hX₀
        Constructed C ∧ HasCoframe C ∧ C.plan = S.plan ∧ C.radius = S.radius ∧
        C.U = (fun x => S.U (X₀, x)) ∧ C.columns = (fun x => S.columns (X₀, x)) ∧
        C.word = S.word ∧ coframe C 0 = 1 ∧
        StepTransportChain S.radius (fun i : Fin 10 => i) C.columns S.K ∧
        (∀ (x : Column) (hx : x ∈ Metric.ball (0 : Column) S.radius),
          toFamily (outputRadius S.plan) (S.U (X₀, x)) =
            toFamily (outputRadius S.plan)
              (eval S.plan (S.word x) (S.word_bounded x hx) X₀) ∧
          S.U (X₀, x) = eval S.plan (S.word x) (S.word_bounded x hx) X₀) ∧
        AnalyticOnNhd ℂ (inverseCoframe C) (Metric.ball 0 S.invRadius) ∧
        (∀ x ∈ Metric.ball (0 : Column) S.invRadius,
          ‖1 - coframe C x‖ < (1 / 2 : ℝ) ∧
          coframe C x * inverseCoframe C x = 1 ∧
          inverseCoframe C x * coframe C x = 1 ∧
          ‖inverseCoframe C x‖ ≤ 2) ∧
        AnalyticOnNhd ℂ S.U (Metric.ball (X₀, (0 : Column)) S.radius) ∧
        AnalyticOnNhd ℂ S.columns (Metric.ball (X₀, (0 : Column)) S.radius) ∧
        AnalyticOnNhd ℂ (jointCoframe S.columns) (Metric.ball (X₀, (0 : Column)) S.radius) ∧
        AnalyticOnNhd ℂ (jointInverseCoframe S.columns)
          (Metric.ball (X₀, (0 : Column)) S.invRadius)) ∧
      (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
        (Ω : Set E) (X : E → Record R),
        AnalyticOnNhd ℂ X Ω → (∀ y ∈ Ω, ‖X y‖ ≤ M) →
        AnalyticOnNhd ℂ (fun p : E × Column => S.U (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
        AnalyticOnNhd ℂ (fun p : E × Column => S.columns (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
        AnalyticOnNhd ℂ (fun p : E × Column => jointCoframe S.columns (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
        AnalyticOnNhd ℂ (fun p : E × Column => jointInverseCoframe S.columns (X p.1, p.2))
          (Ω ×ˢ Metric.ball (0 : Column) S.invRadius)) := by
  let S := buildUniformNativeTenSystem R M hR hM
  refine ⟨S, ?_, ?_⟩
  · intro X₀ hX₀
    refine ⟨S.chart_constructed X₀ hX₀, S.chart_hasCoframe X₀ hX₀,
      S.chart_plan X₀ hX₀, S.chart_radius X₀ hX₀, S.chart_U X₀ hX₀,
      S.chart_columns X₀ hX₀, S.chart_word X₀ hX₀, coframe_mark (S.chart X₀ hX₀),
      S.transportChain X₀ hX₀, fun x hx => S.native_eval X₀ hX₀ x hx,
      (S.uniform_inverse X₀ hX₀).1, (S.uniform_inverse X₀ hX₀).2,
      S.joint_analytic_record X₀ hX₀, S.joint_analytic_columns X₀ hX₀,
      S.joint_analytic_coframe X₀ hX₀, S.joint_analytic_inverseCoframe_ball X₀ hX₀⟩
  · intro E _ _ Ω X hX hXM
    have hcomp := S.family_composition Ω X hX hXM
    exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.UniformNativeCartanFamily
