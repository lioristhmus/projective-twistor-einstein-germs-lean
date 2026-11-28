module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_north_physical_continuous
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

private theorem northStoredMarkReadout
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (R T : ℝ) (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (q : K5Dir) (hq : ‖q‖ < D.directionRadius) :
    let e := P.physicalChart
    let i := storedNorthChart
    let c := e i
    let a := storedNorthOldAngle Y 0 q
    AtlasInChart (fun j l => hitOverlap F γ T R (e j) (e l))
      (skyFamily F γ T R e 0 c.1 c.2 a) i := by
  obtain ⟨U, O, φ, α, c, Q, G, H, I, X, T₀⟩ := S
  obtain ⟨_, _, atPoint⟩ := stored
  obtain ⟨_, eval0, _, _, _, _, _⟩ := center
  obtain ⟨_, _, _, _, chart⟩ := atPoint 0 (Metric.mem_ball_self dom.1)
  obtain ⟨old, _, _, _, _, _, _⟩ := chart storedNorthChart q hq
  simpa only [eval0, storedNorthOldAngle] using old

/-- The actual old sky point, read in the prescribed target chart, is
continuous in the spatial variable. This uses only the physical atlas and
the stored direction inverse, including at the angle-selection boundary. -/
private theorem centralStoredNorthPhysicalContinuous
    (sky : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core) (changeChart : T_4_2_ray_atlas_chart)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (reg : IsNorthStorageAnalytic D Y)
    (q : K5Dir) (hq : ‖q‖ < D.directionRadius) :
    ContinuousAt (fun x => storedNorthPhysicalPoint P Y F γ R T x q) 0 := by
  let e := P.physicalChart
  let i := storedNorthChart
  let c := e i
  let φ := hitTransition F γ T R e
  let O := fun j l => hitOverlap F γ T R (e j) (e l)
  let X := storedEval Y true
  let U := fun x : MPt => storedNorthOldAngle Y x q
  let Q := fun z : MPt × (ℂ × ℂ) => skyFamily F γ T R e z.1 c.1 c.2 z.2
  have hread := northStoredMarkReadout P D Y S Λ g F γ A R T dom stored center q hq
  obtain ⟨rpos, _, _, _, _, _, _, pointCores, _, _, parents⟩ := dom
  rcases S with ⟨US, OS, fS, aS, cS, QS, GS, HS, IS, YS, TS⟩
  obtain ⟨_, X0, _, dX, _, _, _⟩ := center
  change X 0 = 0 at X0
  change HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0 at dX
  have uqCore := ((pointCores 0 (Metric.mem_ball_self rpos)).2.2 i q hq).2.2
  have dU : DifferentiableAt ℂ U 0 := by
    have da (s : Fin 2) : DifferentiableAt ℂ
        (fun x : MPt => Y (.graphDirectionInverse i s) (x, q)) 0 :=
      DifferentiableAt.comp (g := Y (.graphDirectionInverse i s)) (f := fun x : MPt => (x, q))
        (0 : MPt) (reg.2.1 s (0, q) ((parents _).2.2.1 (uqCore s))).differentiableAt
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt
    exact (da 0).prodMk (da 1)
  have hR := data.1
  have hzero : ‖(0 : MPt)‖ < R / 5 := by rw [norm_zero]; linarith
  obtain ⟨j, hj⟩ := (sky g F γ ρ R K T R T K5Chart e φ data hR le_rfl data.2.1 le_rfl tr).1
    c.1 c.2 (0, U 0) ⟨hzero, Set.mem_univ _⟩
  have atlas' := atlas g F γ ρ R K T R T K5Chart e φ data hR le_rfl data.2.1 le_rfl tr
  have hi := (changeChart (MPt × (ℂ × ℂ)) K5Chart 5 (fun j => canonChart R (e j))
    O φ Q (0, U 0) i j atlas' hj hread).1.2
  have hD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p) i) (X 0, U 0) := by
    rw [X0]
    exact hi
  exact (DifferentiableAt.comp (g := fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p) i)
    (f := fun x : MPt => (X x, U x)) 0 hD (dX.differentiableAt.prodMk dU)).continuousAt

/-- The card `T_6_3_central_stored_north_physical_continuous`. -/
theorem S_6_3_central_stored_north_physical_continuous_v1
    (h1 : T_4_2_sky_basic)
    (h2 : T_4_2_hit_atlas_core)
    (h3 : T_4_2_ray_atlas_chart) :
    T_6_3_central_stored_north_physical_continuous := by
  unfold T_6_3_central_stored_north_physical_continuous
  intro P D Y S Λ g F γ A ρ R K T data tr dom stored center reg q hq
  exact @centralStoredNorthPhysicalContinuous h1 h2 h3 P D Y S Λ g F γ A ρ R K T data tr dom stored center reg q hq

end ProjectiveTwistorEinsteinGerms.Cards
