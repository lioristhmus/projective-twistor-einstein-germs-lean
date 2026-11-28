module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinTensorDerivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinRecordDerivative

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction
open FiniteSpinCovariantAction FiniteSpinOriginalHilbert FullTensorHermitianNorm OriginalSpinGeneratorHilbert
open HighestSpinPolynomialAction JetSpinProjection
open FullSpinRecordCompatibility FullSpinBoundedParameters FullSpinRecordJointAnalytic
open WeightedRecordRankMaps SpinRankTransportIdentification OriginalSpinTensorDerivative
open OriginalSpinInfinitesimalGroupCurve
open Filter Topology

/-- A single ORIGINAL weighted coordinate,not an unbounded physical decoder. -/
def fiberCoordinate (r : ℕ) (i : GroupedIndex r) : Fiber r →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp (groupedTensor r).range.subtypeL

theorem fiberCoordinate_fiberEquiv (r : ℕ) (i : GroupedIndex r) (Y : GroupedInput r) :
    fiberCoordinate r i (fiberEquiv r Y) = groupedTensor r Y i := rfl

def recordCoordinate (t : ℝ) (r : ℕ) (i : GroupedIndex r) : Record t →L[ℂ] ℂ :=
  (fiberCoordinate r i).comp (rankRead t r)

theorem factorCurve_entry_analytic (A : SpinMatrix) (z : ℂ) (i j : SpinIndex) :
    AnalyticAt ℂ (fun w : ℂ => factorCurve A w i j) z := by
  fin_cases i <;> fin_cases j <;> dsimp [factorCurve,factorMatrix] <;> fun_prop

theorem spinCurve_entries_analytic (D E : SpinMatrix) (z : ℂ) :
    AnalyticEntries (spinCurve D E) z := by
  intro i j
  exact ⟨factorCurve_entry_analytic D z i j,factorCurve_entry_analytic E z i j⟩

theorem identity_entries_bound : EntriesBound (1 : Spin) 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The actual curve stays in ONE previously chosen bounded parent near zero. -/
theorem eventually_entries_bound (g : ℂ → Spin) (hg : g 0 = 1) (he : AnalyticEntries g 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), EntriesBound (g z) 2 := by
  change ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j : SpinIndex, ‖(g z).1 i j‖ ≤ 2 ∧ ‖(g z).2 i j‖ ≤ 2
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  have hleft : ‖(g 0).1 i j‖ < 2 := by
    rw [hg]
    fin_cases i <;> fin_cases j <;> norm_num
  have hright : ‖(g 0).2 i j‖ < 2 := by
    rw [hg]
    fin_cases i <;> fin_cases j <;> norm_num
  filter_upwards [(he i j).1.continuousAt.norm.eventually (gt_mem_nhds hleft),
    (he i j).2.continuousAt.norm.eventually (gt_mem_nhds hright)] with z hz hz'
  exact ⟨hz.le,hz'.le⟩

/-- Both native blocks and the unchanged scalar in the ORIGINAL orthogonal
coordinates. No additional swap is made in the negative sector. -/
theorem grouped_changed_frame_hasDerivAt (g : ℂ → Spin) (D E : SpinMatrix) (hg : g 0 = 1)
    (hD : ∀ i j, HasDerivAt (fun z => (g z).1 i j) (D i j) 0)
    (hE : ∀ i j, HasDerivAt (fun z => (g z).2 i j) (E i j) 0)
    (r : ℕ) (Y : GroupedInput r) (i : GroupedIndex r) :
    HasDerivAt (fun z => groupedTensor r (groupedAction (g z)⁻¹ r Y) i)
      (groupedTensor r (groupedGenerator D E r Y) i) 0 := by
  rcases i with p | (p | k)
  · rcases p with ⟨s,t⟩
    simp only [groupedAction,active,inv_inv]
    change HasDerivAt
      (fun z => fullTensor (r+4) r (changedFrame (g z) (r+4) r Y.1.1) (s,t))
      (fullTensor (r+4) r (plusInputAction D E r Y.1.1) (s,t)) 0
    rw [plusInputAction_averaged]
    exact changedFrame_original_generator g D E hg hD hE (r+4) r Y.1.1 s t
  · rcases p with ⟨s,t⟩
    simp only [groupedAction,active,inv_inv]
    change HasDerivAt
      (fun z => fullTensor r (r+4) (changedFrame (g z) r (r+4) Y.1.2) (s,t))
      (fullTensor r (r+4) (minusInputAction D E r Y.1.2) (s,t)) 0
    rw [minusInputAction_averaged]
    exact changedFrame_original_generator g D E hg hD hE r (r+4) Y.1.2 s t
  · change HasDerivAt (fun _ : ℂ => Y.2 k) 0 0
    exact hasDerivAt_const _ _

def recordCurve (R t : ℝ) (g : ℂ → Spin) (X : Record R) (z : ℂ) : Record t :=
  spinRecordMap R t (g z)⁻¹ X

/-- A TRUE Record derivative,obtained from actual Banach analyticity below. -/
def recordDerivative (R t : ℝ) (g : ℂ → Spin) (X : Record R) : Record t :=
  deriv (recordCurve R t g X) 0

def Law (R t : ℝ) (hR : 0 < R) (ht : 0 < t) (htR : t < R)
    (g : ℂ → Spin) (D E : SpinMatrix) (X : Record R) : Prop :=
  AnalyticAt ℂ (recordCurve R t g X) 0 ∧
  HasDerivAt (recordCurve R t g X) (recordDerivative R t g X) 0 ∧
  recordCurve R t g X 0 = restrict t R ht hR htR.le X ∧
  (∀ r, rankRead t r (recordDerivative R t g X) =
    (weight t r : ℂ) • fiberEquiv r (groupedGenerator D E r (toFamily R X r))) ∧
  toFamily t (recordDerivative R t g X) = (fun r => groupedGenerator D E r (toFamily R X r)) ∧
  SummableFamily t (fun r => groupedGenerator D E r (toFamily R X r)) ∧
  ‖recordDerivative R t g X‖ = familyNorm t (fun r => groupedGenerator D E r (toFamily R X r))

theorem curve_law (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (htR : t < R)
    (hstrict : t*K^2 < R)
    (hall : ∀ q : Spin, EntriesBound q 2 → Admissible q R t K ∧ Admissible q⁻¹ R t K)
    (g : ℂ → Spin) (D E : SpinMatrix) (hg : g 0 = 1) (he : AnalyticEntries g 0)
    (hD : ∀ i j, HasDerivAt (fun z => (g z).1 i j) (D i j) 0)
    (hE : ∀ i j, HasDerivAt (fun z => (g z).2 i j) (E i j) 0) (X : Record R) :
    Law R t hR ht htR g D E X := by
  have hzero : EntriesBound (g 0) 2 := by rw [hg]; exact identity_entries_bound
  have ha : AnalyticAt ℂ (recordCurve R t g X) 0 := by
    exact AnalyticAt.comp
      (f := fun z : ℂ => (z,X))
      (g := fun p : ℂ × Record R => spinRecordMap R t (g p.1)⁻¹ p.2)
      (changed_frame_family_joint_analytic g 0 he R t K (hall (g 0) hzero).2 hstrict X)
      (analyticAt_id.prod analyticAt_const)
  have hd : HasDerivAt (recordCurve R t g X) (recordDerivative R t g X) 0 :=
    ha.differentiableAt.hasDerivAt
  have hnear := eventually_entries_bound g hg he
  have hrank (r : ℕ) : rankRead t r (recordDerivative R t g X) =
      (weight t r : ℂ) • fiberEquiv r (groupedGenerator D E r (toFamily R X r)) := by
    apply Subtype.ext
    ext i
    change recordCoordinate t r i (recordDerivative R t g X) =
      (weight t r : ℂ) * groupedTensor r (groupedGenerator D E r (toFamily R X r)) i
    have hc := (recordCoordinate t r i).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun z => recordCoordinate t r i (recordCurve R t g X z))
      (recordCoordinate t r i (recordDerivative R t g X)) 0 at hc
    have heq : (fun z => recordCoordinate t r i (recordCurve R t g X z)) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => (weight t r : ℂ) * groupedTensor r
          (groupedAction (g z)⁻¹ r (toFamily R X r)) i) := by
      filter_upwards [hnear] with z hz
      change fiberCoordinate r i (rankRead t r (spinRecordMap R t (g z)⁻¹ X)) = _
      rw [spinRecordMap_rankRead (g z)⁻¹ R t K (hall (g z) hz).2 hstrict X r]
      simp only [map_smul,fiberCoordinate_fiberEquiv,smul_eq_mul]
    have hm := (grouped_changed_frame_hasDerivAt g D E hg hD hE r (toFamily R X r) i).const_mul
      (weight t r : ℂ)
    exact (hc.congr_of_eventuallyEq heq.symm).unique hm
  have hfamily : toFamily t (recordDerivative R t g X) =
      (fun r => groupedGenerator D E r (toFamily R X r)) := by
    funext r
    apply (fiberEquiv r).injective
    have h := hrank r
    rw [rankRead_toFamily t ht] at h
    have h' := congrArg (fun V : Fiber r => (weight t r : ℂ)⁻¹ • V) h
    simpa only [smul_smul,inv_mul_cancel₀ (weight_complex_ne_zero t ht r),one_smul] using h'
  have hinitial : recordCurve R t g X 0 = restrict t R ht hR htR.le X := by
    change spinRecordMap R t (g 0)⁻¹ X = _
    rw [hg,inv_one,spinRecordMap_eq_transport 1 R t K (hall 1 identity_entries_bound).1 hstrict X,
      transport_identity]
  refine ⟨ha,hd,hinitial,hrank,hfamily,?_,?_⟩
  · rw [← hfamily]
    exact toFamily_summable t ht _
  · rw [norm_eq_original t ht,hfamily]

/-- ONE positive strict radius and numerical bound precede ALL curves,tangents,
original inputs and ranks. All identities describe the SAME true Record derivative. -/
theorem uniform_curve_record_derivative (R : ℝ) (hR : 0 < R) :
    ∃ t K : ℝ, ∃ ht : 0 < t, ∃ htR : t < R, 1 ≤ K ∧ t*K^2 < R ∧
      ∀ (g : ℂ → Spin) (D E : SpinMatrix), g 0 = 1 → AnalyticEntries g 0 →
        (∀ i j, HasDerivAt (fun z => (g z).1 i j) (D i j) 0) →
        (∀ i j, HasDerivAt (fun z => (g z).2 i j) (E i j) 0) →
        ∀ X : Record R, Law R t hR ht htR g D E X := by
  obtain ⟨t,K,ht,htR,hK,hstrict,hall⟩ := uniform_strict_spin_parent 2 R (by norm_num) hR
  exact ⟨t,K,ht,htR,hK,hstrict,fun g D E hg he hD hE X =>
    curve_law R t K hR ht htR hstrict hall g D E hg he hD hE X⟩

/-- ALL original infinitesimal factors and ALL original analytic records.
Curve existence,analyticity and tangent are PROVED,no extra witness is supplied. -/
theorem uniform_specified_spin_record_derivative (R : ℝ) (hR : 0 < R) :
    ∃ t K : ℝ, ∃ ht : 0 < t, ∃ htR : t < R, 1 ≤ K ∧ t*K^2 < R ∧
      ∀ (D E : SpinMatrix), TraceFree D → TraceFree E → ∀ X : Record R,
        Law R t hR ht htR (spinCurve D E) D E X := by
  obtain ⟨t,K,ht,htR,hK,hstrict,hall⟩ := uniform_curve_record_derivative R hR
  refine ⟨t,K,ht,htR,hK,hstrict,?_⟩
  intro D E hD hE X
  exact hall (spinCurve D E) D E (spinCurve_zero D E) (spinCurve_entries_analytic D E 0)
    (factorCurve_entry_hasDerivAt D hD) (factorCurve_entry_hasDerivAt E hE) X

end ProjectiveTwistorEinsteinGerms.OriginalSpinRecordDerivative
