module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinGeneratorReadout
public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalSpinExponentialBound

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinExponentialFlow

open FixedTangent PlaneWaves Spinor SpinConnectionAlgebra FullSpinGroup
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction
open FullSpinRecordCompatibility FullSpinBoundedParameters FullSpinRecordJointAnalytic
open SpinRankTransportIdentification OriginalSpinGeneratorHilbert OriginalSpinRecordDerivative
open OriginalSpinGeneratorReadout OriginalSpinExponential OriginalSpinExponentialBound
open OriginalSpinInfinitesimalTangentAction
open Filter Topology
open scoped BigOperators

/-- Only numerical radii and bounds,constructed before ALL generators and inputs. -/
structure Domains (R : ℝ) where
  source_pos : 0 < R
  radius : ℝ
  lower : ℝ
  K : ℝ
  J : ℝ
  radius_pos : 0 < radius
  lower_pos : 0 < lower
  lower_lt_radius : lower < radius
  radius_lt_source : radius < R
  K_one : 1 ≤ K
  J_one : 1 ≤ J
  source_strict : radius*K^2 < R
  lower_strict : lower*J^2 < radius
  source_cert : ∀ q : Spin, EntriesBound q 2 →
    Admissible q R radius K ∧ Admissible q⁻¹ R radius K
  lower_cert : ∀ q : Spin, EntriesBound q 2 →
    Admissible q radius lower J ∧ Admissible q⁻¹ radius lower J

theorem domains_exist (R : ℝ) (hR : 0 < R) : Nonempty (Domains R) := by
  obtain ⟨t,K,ht,htR,hK,hstrict,hall⟩ := uniform_strict_spin_parent 2 R (by norm_num) hR
  obtain ⟨u,J,hu,hut,hJ,hstrict',hall'⟩ := uniform_strict_spin_parent 2 t (by norm_num) ht
  exact ⟨⟨hR,t,u,K,J,ht,hu,hut,htR,hK,hJ,hstrict,hstrict',hall,hall'⟩⟩

/-- The existing actual normal-series map,with the ORIGINAL positive frame label. -/
def flow (R : ℝ) (P : Domains R) (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) : ℂ → Record P.radius :=
  recordCurve R P.radius (spinExp D E hD hE) X

def lowerFlow (R : ℝ) (P : Domains R) (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z : ℂ) : Record P.lower :=
  restrict P.lower P.radius P.lower_pos P.radius_pos P.lower_lt_radius.le
    (flow R P D E hD hE X z)

/-- The actual existing Record derivative at the CURRENT Record value. -/
def velocity (R : ℝ) (P : Domains R) (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z : ℂ) : Record P.lower :=
  recordDerivative P.radius P.lower (spinExp D E hD hE) (flow R P D E hD hE X z)

theorem entries_bound (M : ℝ) (hM : 0 ≤ M) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (hd : ∀ i j, ‖D i j‖ ≤ M)
    (he : ∀ i j, ‖E i j‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ timeRadius M) :
    EntriesBound (spinExp D E hD hE z) 2 :=
  fun i j => spinExp_entries_bound M hM D E hD hE hd he z hz i j

theorem flow_eq_transport (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    flow R P D E hD hE X z = transport (spinExp D E hD hE z)⁻¹ R P.radius P.K
      (P.source_cert _ hz).2 X :=
  spinRecordMap_eq_transport _ R P.radius P.K (P.source_cert _ hz).2 P.source_strict X

theorem flow_toFamily (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    toFamily P.radius (flow R P D E hD hE X z) =
      familyAction (spinExp D E hD hE z)⁻¹ (toFamily R X) := by
  rw [flow_eq_transport R P D E hD hE X z hz,transport_toFamily]

theorem flow_norm_bound (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    ‖flow R P D E hD hE X z‖ ≤ P.K^4*‖X‖ := by
  rw [flow_eq_transport R P D E hD hE X z hz]
  exact ((transport _ R P.radius P.K (P.source_cert _ hz).2).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (transport_norm_bound _ R P.radius P.K
      (P.source_cert _ hz).2) (norm_nonneg X))

theorem flow_analytic (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) (z : ℂ)
    (hz : EntriesBound (spinExp D E hD hE z) 2) :
    AnalyticAt ℂ (flow R P D E hD hE X) z := by
  exact AnalyticAt.comp
    (f := fun w : ℂ => (w,X))
    (g := fun p : ℂ × Record R => spinRecordMap R P.radius
      (spinExp D E hD hE p.1)⁻¹ p.2)
    (changed_frame_family_joint_analytic (spinExp D E hD hE) z
      (spinExp_entry_analytic D E hD hE z) R P.radius P.K
      (P.source_cert _ hz).2 P.source_strict X)
    (analyticAt_id.prod analyticAt_const)

theorem initial_law (R : ℝ) (P : Domains R) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (X : Record R) :
    Law R P.radius P.source_pos P.radius_pos P.radius_lt_source
      (spinExp D E hD hE) D E X :=
  curve_law R P.radius P.K P.source_pos P.radius_pos P.radius_lt_source
    P.source_strict P.source_cert (spinExp D E hD hE) D E
    (spinExp_zero D E hD hE) (spinExp_entry_analytic D E hD hE 0)
    (fun i j => (spinExp_entry_tangent D E hD hE i j).1)
    (fun i j => (spinExp_entry_tangent D E hD hE i j).2) X

/-- Actual shifted transports agree in ONE lower original Record space.
The reversed changed-frame order follows the proved exponential group law. -/
theorem shifted_flow (R : ℝ) (P : Domains R) (M : ℝ) (hM : 0 ≤ M)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ M) (he : ∀ i j, ‖E i j‖ ≤ M)
    (X : Record R) (z : ℂ) (hz : ‖z‖ < timeRadius M) :
    (fun w => lowerFlow R P D E hD hE X (z+w)) =ᶠ[𝓝 (0 : ℂ)]
      recordCurve P.radius P.lower (spinExp D E hD hE) (flow R P D E hD hE X z) := by
  have hz' := entries_bound M hM D E hD hE hd he z hz.le
  have hnear := eventually_entries_bound (spinExp D E hD hE)
    (spinExp_zero D E hD hE) (spinExp_entry_analytic D E hD hE 0)
  have hc : ContinuousAt (fun w : ℂ => ‖z+w‖) 0 := by fun_prop
  have hzero : ‖z+(0 : ℂ)‖ < timeRadius M := by simpa only [add_zero] using hz
  filter_upwards [hnear,hc.eventually (gt_mem_nhds hzero)] with w hw hzw
  have hzw' := entries_bound M hM D E hD hE hd he (z+w) hzw.le
  apply record_toFamily_injective P.lower P.lower_pos
  change toFamily P.lower
    (restrict P.lower P.radius P.lower_pos P.radius_pos P.lower_lt_radius.le
      (flow R P D E hD hE X (z+w))) =
    toFamily P.lower (spinRecordMap P.radius P.lower (spinExp D E hD hE w)⁻¹
      (flow R P D E hD hE X z))
  rw [restrict_toFamily,flow_toFamily R P D E hD hE X (z+w) hzw',
    spinRecordMap_eq_transport _ P.radius P.lower P.J (P.lower_cert _ hw).2 P.lower_strict,
    transport_toFamily,flow_toFamily R P D E hD hE X z hz',
    spinExp_add,mul_inv_rev,familyAction_mul]

def currentFree (Y : Family) := fun r => (Y r).1

def currentScalar (Y : Family) : ℂ := (Y 0).2 scalarZero

/-- Every original grouped family has its genuine free lists and unique scalar. -/
theorem originalGrouped_current (Y : Family) : originalGrouped (currentFree Y) (currentScalar Y) = Y := by
  funext r
  apply Prod.ext
  · rfl
  · funext k
    by_cases hr : r = 0
    · subst r
      change (Y 0).2 scalarZero = (Y 0).2 k
      have heq : scalarZero = k := by
        apply Fin.ext
        change 0 = k.val
        have hk := k.isLt
        change k.val < 1 at hk
        omega
      exact congrArg ((Y 0).2) heq
    · have hk : k.val < 0 := by simpa only [ScalarIndex,ite_eq_right hr] using k.isLt
      exact (Nat.not_lt_zero _ hk).elim

theorem current_generator_readout (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (Y : Family) : VariableReadoutFor (tangentAction D E) (currentFree Y) (currentScalar Y)
      (fun r => groupedGenerator D E r (Y r)) := by
  intro r
  have h := original_V_grouped_readout (currentFree Y) (currentScalar Y) D E hD hE r
  rw [originalGrouped_current] at h
  exact h

/-- SAME actual derivative,original physical family/convergence/norm and literal
VRecord at the CURRENT value;existence and summability are conclusions. -/
def ODE (R : ℝ) (P : Domains R) (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (X : Record R) (z : ℂ) : Prop :=
  HasDerivAt (lowerFlow R P D E hD hE X) (velocity R P D E hD hE X z) z ∧
  toFamily P.lower (velocity R P D E hD hE X z) =
    (fun r => groupedGenerator D E r (toFamily P.radius (flow R P D E hD hE X z) r)) ∧
  SummableFamily P.lower
    (fun r => groupedGenerator D E r (toFamily P.radius (flow R P D E hD hE X z) r)) ∧
  ‖velocity R P D E hD hE X z‖ = familyNorm P.lower
    (fun r => groupedGenerator D E r (toFamily P.radius (flow R P D E hD hE X z) r)) ∧
  VariableReadoutFor (tangentAction D E)
    (currentFree (toFamily P.radius (flow R P D E hD hE X z)))
    (currentScalar (toFamily P.radius (flow R P D E hD hE X z)))
    (toFamily P.lower (velocity R P D E hD hE X z))

theorem at_time (R : ℝ) (P : Domains R) (M : ℝ) (hM : 0 ≤ M)
    (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ M) (he : ∀ i j, ‖E i j‖ ≤ M)
    (X : Record R) (z : ℂ) (hz : ‖z‖ < timeRadius M) : ODE R P D E hD hE X z := by
  have law := curve_law P.radius P.lower P.J P.radius_pos P.lower_pos P.lower_lt_radius
    P.lower_strict P.lower_cert (spinExp D E hD hE) D E
    (spinExp_zero D E hD hE) (spinExp_entry_analytic D E hD hE 0)
    (fun i j => (spinExp_entry_tangent D E hD hE i j).1)
    (fun i j => (spinExp_entry_tangent D E hD hE i j).2) (flow R P D E hD hE X z)
  have hshift := law.2.1.congr_of_eventuallyEq (shifted_flow R P M hM D E hD hE hd he X z hz)
  have h0 : HasDerivAt (fun w : ℂ => lowerFlow R P D E hD hE X (z+w))
      (recordDerivative P.radius P.lower (spinExp D E hD hE) (flow R P D E hD hE X z))
      ((fun w : ℂ => w-z) z) := by
    simpa only [sub_self] using! hshift
  have ht : HasDerivAt (lowerFlow R P D E hD hE X) (velocity R P D E hD hE X z) z := by
    simpa only [Function.comp_def,one_smul,← add_sub_assoc,add_sub_cancel_left,velocity] using!
      h0.scomp (h := fun w : ℂ => w-z) z ((hasDerivAt_id' z).sub_const z)
  refine ⟨ht,law.2.2.2.2.1,law.2.2.2.2.2.1,law.2.2.2.2.2.2,?_⟩
  change VariableReadoutFor _ _ _
    (toFamily P.lower (recordDerivative P.radius P.lower (spinExp D E hD hE)
      (flow R P D E hD hE X z)))
  rw [law.2.2.2.2.1]
  exact current_generator_readout D E hD hE _

/-- Radii precede ALL generators and inputs. The explicit positive time is
common after M,before ALL entry-bounded D/E and ALL original Records/times. -/
theorem uniform_original_exponential_record_ODE (R : ℝ) (hR : 0 < R) :
    ∃ P : Domains R, ∀ (M : ℝ), 0 ≤ M → ∀ (D E : SpinMatrix)
      (hD : TraceFree D) (hE : TraceFree E),
      (∀ i j, ‖D i j‖ ≤ M) → (∀ i j, ‖E i j‖ ≤ M) →
      ∀ (X : Record R) (z : ℂ), ‖z‖ < timeRadius M → ODE R P D E hD hE X z := by
  obtain ⟨P⟩ := domains_exist R hR
  exact ⟨P,fun M hM D E hD hE hd he X z hz => at_time R P M hM D E hD hE hd he X z hz⟩

/-- The original eta-skew frame B has its specified factors,not an assumed
factorization witness. Its literal CURRENT VRecord is the SAME actual velocity. -/
theorem uniform_original_frame_exponential_ODE (R : ℝ) (hR : 0 < R) :
    ∃ P : Domains R, ∀ (M : ℝ), 0 ≤ M → ∀ B : Point →ₗ[ℂ] Point,
      (∀ i j : Index,
        (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
          (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0) →
      let D := alpha (LinearMap.toMatrix' B)
      let E := beta (LinearMap.toMatrix' B)
      (∀ i j, ‖D i j‖ ≤ M) → (∀ i j, ‖E i j‖ ≤ M) →
      ∃ hD : TraceFree D, ∃ hE : TraceFree E, tangentAction D E = B ∧
        ∀ (X : Record R) (z : ℂ), ‖z‖ < timeRadius M →
          ODE R P D E hD hE X z ∧
          VariableReadoutFor B
            (currentFree (toFamily P.radius (flow R P D E hD hE X z)))
            (currentScalar (toFamily P.radius (flow R P D E hD hE X z)))
            (toFamily P.lower (velocity R P D E hD hE X z)) := by
  obtain ⟨P,hall⟩ := uniform_original_exponential_record_ODE R hR
  refine ⟨P,?_⟩
  intro M hM B hB
  dsimp only
  intro hd he
  obtain ⟨hD,hE,hDE⟩ := recover_original_frame_generator B hB
  refine ⟨hD,hE,hDE,?_⟩
  intro X z hz
  have hode := hall M hM _ _ hD hE hd he X z hz
  refine ⟨hode,?_⟩
  have hread := hode.2.2.2.2
  rw [hDE] at hread
  exact hread

end ProjectiveTwistorEinsteinGerms.OriginalSpinExponentialFlow
