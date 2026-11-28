module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_physical_launch_round_trip
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

open scoped Topology

/-- Jointly near the mark, the stored inverse four-evaluation composed
after the forward map fixes the original physical point.  The stored laws
give the opposite composition; the marked Jacobian rules out other local
branches. -/
private theorem leftInverseAtPhysicalLaunch
    (A I : ℂ × MPt → MPt) (ha : AnalyticAt ℂ A (0,0)) (hi : ContinuousAt I (0,0))
    (az : A (0,0) = 0) (iz : I (0,0) = 0)
    (spatial : HasFDerivAt (fun x : MPt => A (0,x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (right : ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), A (z.1,I z) = z.2) :
    ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), I (z.1,A z) = z.2 := by
  let p : ℂ × MPt := (0,0)
  let a := fun z : ℂ × MPt => (z.1,A z)
  let v := fun z : ℂ × MPt => (z.1,I z)
  let L := (ContinuousLinearMap.fst ℂ ℂ MPt).prod (fderiv ℂ A p)
  have da : HasFDerivAt a L p := hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt
  have dr := ha.differentiableAt.hasFDerivAt.comp (0 : MPt)
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : ℂ) (0 : MPt))
  have fixed (w) : fderiv ℂ A p (0,w) = w :=
    congrArg (fun l : MPt →L[ℂ] MPt => l w) (dr.unique spatial)
  have inj : Function.Injective L := by
    intro x y h
    have diff : L (x-y) = 0 := by rw [map_sub,h,sub_self]
    have l : (x-y).1 = 0 := congrArg Prod.fst diff
    have r : fderiv ℂ A p (x-y) = 0 := congrArg Prod.snd diff
    rw [← (show (0,(x-y).2) = x-y from Prod.ext l.symm rfl),fixed] at r
    exact sub_eq_zero.mp (Prod.ext l r)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp inj
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have di : HasFDerivAt a (iso : _ →L[ℂ] _) p := da
  have an : AnalyticAt ℂ a p := analyticAt_fst.prod ha
  have ds : HasStrictFDerivAt a (iso : _ →L[ℂ] _) p := di.fderiv ▸ an.hasStrictFDerivAt
  let e := ds.toOpenPartialHomeomorph a
  have em : p ∈ e.source := ds.mem_toOpenPartialHomeomorph_source
  have av : a p = p := Prod.ext rfl az
  have iv : v p = p := Prod.ext rfl iz
  have at0 : Tendsto a (𝓝 p) (𝓝 p) := by simpa only [av] using an.continuousAt.tendsto
  have vc : ContinuousAt v p := continuous_fst.continuousAt.prodMk hi
  have vt : Tendsto v (𝓝 p) (𝓝 p) := by simpa only [iv] using vc.tendsto
  filter_upwards [e.open_source.mem_nhds em,(vt.comp at0).eventually (e.open_source.mem_nhds em),
    at0.eventually right] with z h1 h2 h3
  have eq : a (v (a z)) = a z := Prod.ext rfl h3
  exact congrArg Prod.snd (e.injOn h2 h1 eq)

/-- The reverse round trip on the original physical launch germ follows from
the actual normalization and its marked derivative, uniformly before
fixing the amplitude. -/
private theorem storedPhysicalLaunchRoundTrip
    (P : GenerationPresentation) (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (physical normalized : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D) (center : IsActualCentralStorage D (Y 0) (normalized 0))
    (charts : ∀ᶠ s in 𝓝 (0:ℂ), IsLaunchChartNormalization P D (Y s) (physical s) (normalized s))
    (af : AnalyticAt ℂ (fun z : ℂ × MPt => storedEval (Y z.1) false z.2) (0,0))
    (ai : ContinuousAt (fun z : ℂ × MPt => storedEval (Y z.1) true z.2) (0,0)) :
    ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), storedEval (Y z.1) true (storedEval (Y z.1) false z.2) = z.2 := by
  have zero := center
  generalize normalized 0 = S at zero
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  apply leftInverseAtPhysicalLaunch _ _ af ai zero.1 zero.2.1 zero.2.2.1
  have ball := Metric.ball_mem_nhds (0:MPt) dom.1
  filter_upwards [(continuous_fst.continuousAt (x := ((0:ℂ),(0:MPt)))).tendsto.eventually charts,
    (continuous_snd.continuousAt (x := ((0:ℂ),(0:MPt)))).tendsto.eventually ball] with z h hz
  generalize physical z.1 = Q at h
  generalize normalized z.1 = S at h
  rcases Q with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact (h.2.2 z.2 hz).1

/-- The card `T_6_3_stored_physical_launch_round_trip`. -/
theorem S_6_3_stored_physical_launch_round_trip_v1 :
    T_6_3_stored_physical_launch_round_trip := by
  unfold T_6_3_stored_physical_launch_round_trip
  intro P D Y physical normalized dom center charts af ai
  exact @storedPhysicalLaunchRoundTrip P D Y physical normalized dom center charts af ai

end ProjectiveTwistorEinsteinGerms.Cards
