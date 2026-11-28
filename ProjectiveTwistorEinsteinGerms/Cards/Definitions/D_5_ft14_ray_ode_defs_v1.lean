module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy

/-!
# Ray ODE, eikonal, canonical selection, hit-bridge, and stage-ray-core definitions (Section 5, v1)

Pure definition card consolidating the non-colliding transparent definitions for the FT8–FT14
ray-ODE, eikonal, time-zero incidence, hit-time/landing bridge, and stage-ray-core formal cards:
* `FT8RayHyp`, `ft8DirFill`, `ft8LabelRate`, `ft8Ell`, `ft8Eik`;
* `ft9RayFieldOf`;
* `ft11Reg`, `FT11IsSol`, `ft11Sel`, `ft11RayField`, `FT11RayStartHyp`;
* `ft14IsMinZero`, `ft14MinZero`, `ft14tFlatShift`, `ft14FlatBase`, `ft14IncidenceResidual`,
  `ft14InitPoint`, `ft14HitTimeResidual`, `ft14HitTimeSel`;
* `FT11RayBuildHyp`, `FT14RayBuildHyp`, `FT14RayStartHyp`, `ft14AbstractRayFn`,
  `ft14AbstractHitTime`, `FT14HitBridgeSpec`;
* `ft14CoreRaw`, `FT14StageRayCoreSpec`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Amplitude Metric Matrix
open scoped Topology

/-! ## Trial ray hypotheses and eikonal (`FT8`) -/

/-- The named hypotheses of the trial ray (direction `(z₂, z₄)`, disc of radius `ρ i z`). -/
def FT8RayHyp {M : ℕ} (C : GenerationStage M) (L : RawSourceOpticalLift)
    (ρ : K5Chart → P9Pt → ℝ) : Prop :=
  ∀ i j, ∀ z ∈ C.overlap i j,
    0 < ρ i z ∧ ‖L.hitTime 0 i j z‖ < ρ i z ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ Metric.ball (0 : ℂ) (ρ i z), ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) (ρ i z), ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) ∧
    (∀ b : Index, jetTrunc M (fun ε => L.rayPoint ε i z (L.hitTime ε i j z) b) =
      jetTrunc M (fun ε => match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) => L.rayPoint ε j (φ i j z) 0 b)) ∧
    ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableOn ℂ
      (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (L.auxMetric ε) (L.rayPoint ε i z t) a b *
          deriv (L.rayPoint ε i z) t a * deriv (L.rayPoint ε i z) t b)
      (Metric.ball (0 : ℂ) (ρ i z))

/-- The lift with the constant ray direction `(z₂, z₄)`. -/
def ft8DirFill (L : RawSourceOpticalLift) : RawSourceOpticalLift :=
  { L with rayDir := fun _ _ z _ => (z 2, z 4) }

/-- The rates of the five labels `k5Jet1 (g y) q` along a velocity `w` at the point `y`. -/
def ft8LabelRate (g : MPt → K5Dir → ℂ) (q : K5Dir) (y w : MPt) : Fin 5 → ℂ :=
  ![fderiv ℂ (fun y' => g y' q) y w -
      q 0 * fderiv ℂ (fun y' => fderiv ℂ (g y') q (Pi.single 0 1)) y w,
    fderiv ℂ (fun y' => fderiv ℂ (g y') q (Pi.single 0 1)) y w, 0,
    -fderiv ℂ (fun y' => fderiv ℂ (g y') q (Pi.single 1 1)) y w, 0]

/-- The covector `ℓ_j = ∂_{y_j} G(y, q')`. -/
def ft8Ell (G : MPt × K5Dir → ℂ) (y : MPt) (q' : K5Dir) : MPt :=
  fun j => fderiv ℂ (fun y' => G (y', q')) y (Pi.single j 1)

/-- The eikonal `Σ_i ℓ_i Σ_j A_ij ℓ_j` in the direction `q'`. -/
def ft8Eik (G : MPt × K5Dir → ℂ) (A : Matrix Index Index ℂ) (y : MPt) (q' : K5Dir) : ℂ :=
  ∑ i : Index, ft8Ell G y q' i * ∑ j : Index, A i j * ft8Ell G y q' j

/-! ## Hilbert velocity field and canonical ODE selection (`FT9`, `FT11`) -/

/-- The Hilbert velocity field `aux⁻¹ · d_y g(·, θ)`. -/
def ft9RayFieldOf (aux : CoordinateFields.MetricField) (g : MPt → K5Dir → ℂ) (θ : K5Dir) :
    MPt → MPt :=
  fun y => (aux y)⁻¹ *ᵥ fun j => fderiv ℂ (fun y' => g y' θ) y (Pi.single j 1)

/-- The open set of points near which `G` is complex differentiable. -/
def ft11Reg {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) : Set (ι → ℂ) :=
  {y | ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ G y'}

/-- `x` solves `x' = G x` on `ball 0 ρ`, starts at `x0` and stays in `ft11Reg G`. -/
def FT11IsSol {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) (x0 : ι → ℂ) (ρ : ℝ)
    (x : ℂ → ι → ℂ) : Prop :=
  x 0 = x0 ∧ ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt x (G (x t)) t ∧ x t ∈ ft11Reg G

/-- The canonical selected ODE solution. -/
def ft11Sel {ι : Type} [Fintype ι] (G : (ι → ℂ) → ι → ℂ) (x0 : ι → ℂ) (ρ : ℝ) :
    ℂ → ι → ℂ :=
  Classical.epsilon (FT11IsSol G x0 ρ)

/-- The Hilbert velocity field of chart `i` in the direction `(z₂, z₄)`, with parameter `(ε, z)`. -/
def ft11RayField (L : RawSourceOpticalLift) (i : K5Chart) (q : ℂ × P9Pt) : MPt → MPt :=
  ft9RayFieldOf (L.auxMetric q.1) (L.graph q.1 i) ![q.2 2, q.2 4]

/-- Hypotheses for joint analyticity of the selected rays of chart `i` at the start near `z₀`. -/
def FT11RayStartHyp (L : RawSourceOpticalLift) (i : K5Chart) (x0 : ℂ × P9Pt → MPt)
    (ρ : P9Pt → ℝ) (z0 : P9Pt) : Prop :=
  ∃ (c : MPt) (m0 : Matrix Index Index ℂ) (R0 r0 r ρbar ρlow : ℝ),
    0 < R0 ∧ r < r0 ∧ 0 < ρlow ∧
    DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) ∧
    (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => L.auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2).det ≠ 0) ∧
    (∀ y ∈ ball c r0, L.auxMetric 0 y = m0) ∧
    (∀ z ∈ ball z0 R0, ∀ y ∈ ball c r0,
      fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) y =
        fderiv ℂ (fun y' => L.graph 0 i y' ![z 2, z 4]) c) ∧
    DifferentiableOn ℂ x0 (ball (0 : ℂ) R0 ×ˢ ball z0 R0) ∧
    ‖x0 (0, z0) - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ < r ∧
    ∀ z ∈ ball z0 R0, ρlow ≤ ρ z ∧ ρ z ≤ ρbar

/-! ## Canonical time-zero incidence and hit-time selection (`FT14`) -/

/-- `s` is a zero of `F` of minimal norm. -/
def ft14IsMinZero {ι : Type} [Fintype ι] (F : (ι → ℂ) → ι → ℂ) (s : ι → ℂ) : Prop :=
  F s = 0 ∧ ∀ s' : ι → ℂ, F s' = 0 → ‖s‖ ≤ ‖s'‖

/-- Canonical selection of a minimal-norm zero of `F`. -/
def ft14MinZero {ι : Type} [Fintype ι] (F : (ι → ℂ) → ι → ℂ) : ι → ℂ :=
  Classical.epsilon (ft14IsMinZero F)

/-- Three-coordinate shift of `x` along the chart-`i` coordinates `(ĥ,ĥ), (ō,ĥ), (ĥ,ō)`. -/
def ft14tFlatShift (i : K5Chart) (x : MPt) (s : Fin 3 → ℂ) : MPt :=
  x + s 0 • Pi.single (p1Hat i.2, p1Hat i.1) 1 + s 1 • Pi.single (p1Other i.2, p1Hat i.1) 1 +
    s 2 • Pi.single (p1Hat i.2, p1Other i.1) 1

/-- The canonical flat time-zero initial point for chart `i` and label `z`. -/
def ft14FlatBase (i : K5Chart) (z : P9Pt) : MPt :=
  ft14tFlatShift i 0 ![z 0 + z 4 * z 3, z 1, -z 3]

/-- The three non-trivial time-zero incidence residuals for graph `f` of chart `i`. -/
def ft14IncidenceResidual (f : MPt → K5Dir → ℂ) (i : K5Chart) (z : P9Pt) (s : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  ![k5Jet1 (f (ft14tFlatShift i (ft14FlatBase i z) s)) ![z 2, z 4] 0 - z 0,
    k5Jet1 (f (ft14tFlatShift i (ft14FlatBase i z) s)) ![z 2, z 4] 1 - z 1,
    k5Jet1 (f (ft14tFlatShift i (ft14FlatBase i z) s)) ![z 2, z 4] 3 - z 3]

/-- Canonical time-zero initial point for graph `f` of chart `i` and label `z`. -/
def ft14InitPoint (f : MPt → K5Dir → ℂ) (i : K5Chart) (z : P9Pt) : MPt :=
  ft14tFlatShift i (ft14FlatBase i z) (ft14MinZero (ft14IncidenceResidual f i z))

/-- Scalar chart-`j` fourth-coordinate landing residual (encoded on `Fin 1 → ℂ`). -/
def ft14HitTimeResidual (j : K5Chart) (x : ℂ → MPt) (y : MPt) (t0 : ℂ) (s : Fin 1 → ℂ) :
    Fin 1 → ℂ :=
  fun _ => x (t0 + s 0) (p1Other j.2, p1Other j.1) - y (p1Other j.2, p1Other j.1)

/-- Canonical minimal-shift hit time matching the chart-`j` fourth coordinate of `x` to `y`. -/
def ft14HitTimeSel (j : K5Chart) (x : ℂ → MPt) (y : MPt) (t0 : ℂ) : ℂ :=
  t0 + ft14MinZero (ft14HitTimeResidual j x y t0) 0

/-! ## Hit-bridge and stage-ray-core contracts (`FT14`) -/

def FT11RayBuildHyp (M : ℕ) (aux : ℂ → CoordinateFields.MetricField)
    (g : ℂ → MPt → K5Dir → ℂ) (θ : K5Dir) (x0 : ℂ → MPt) (ρ : ℝ) : Prop :=
  ∃ (c : MPt) (m0 : Matrix Index Index ℂ) (ℓ : MPt →L[ℂ] ℂ) (R0 r0 r sθ : ℝ),
    0 < R0 ∧ r < r0 ∧ 0 < ρ ∧ 0 < sθ ∧
    DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball θ sθ)) ∧
    (∀ a b : Index,
      DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0) ∧
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2) ∧
    (∀ y ∈ ball c r0, aux 0 y = m0) ∧
    (∀ y ∈ ball c r0, fderiv ℂ (fun y' => g 0 y' θ) y = ℓ) ∧
    DifferentiableOn ℂ x0 (ball (0 : ℂ) R0) ∧
    ‖x0 0 - c‖ + ρ * ‖m0⁻¹ *ᵥ fun j => ℓ (Pi.single j 1)‖ < r ∧
    (∀ y ∈ ball c r0, ∀ q ∈ ball θ sθ,
      jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => g ε p.1 p.2) (aux ε y)⁻¹ y q) =
        jetTrunc M (fun _ => (0 : ℂ)))

def FT14RayBuildHyp (M : ℕ) (i : K5Chart) (aux : ℂ → CoordinateFields.MetricField)
    (g : ℂ → MPt → K5Dir → ℂ) (z : P9Pt) (ρ : ℝ) : Prop :=
  ∃ (c : MPt) (R0 r0 r sθ : ℝ),
    0 < R0 ∧ r < r0 ∧ 0 < ρ ∧ 0 < sθ ∧
    DifferentiableOn ℂ (fun p : ℂ × MPt × K5Dir => g p.1 p.2.1 p.2.2)
      (ball (0 : ℂ) R0 ×ˢ (ball c r0 ×ˢ ball (![z 2, z 4] : K5Dir) sθ)) ∧
    (∀ a b : Index,
      DifferentiableOn ℂ (fun q : ℂ × MPt => aux q.1 q.2 a b) (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2).det ≠ 0) ∧
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (aux q.1 q.2)ᵀ = aux q.1 q.2) ∧
    (∀ y ∈ ball c r0, aux 0 y = FixedTangent.metric) ∧
    (∀ y ∈ ball c r0, ∀ q : K5Dir, g 0 y q = ft2FlatScalar i y q) ∧
    ‖ft14FlatBase i z - c‖ + ρ * ‖ft2RayDir i z‖ < r ∧
    (∀ y ∈ ball c r0, ∀ q ∈ ball (![z 2, z 4] : K5Dir) sθ,
      jetTrunc M (fun ε => ft8Eik (fun p : MPt × K5Dir => g ε p.1 p.2) (aux ε y)⁻¹ y q) =
        jetTrunc M (fun _ => (0 : ℂ)))

def FT14RayStartHyp (L : RawSourceOpticalLift) (i : K5Chart) (ρ : P9Pt → ℝ) (z0 : P9Pt) : Prop :=
  ∃ (c : MPt) (m0 : Matrix Index Index ℂ) (R0 r0 r ρbar ρlow : ℝ),
    0 < R0 ∧ r < r0 ∧ 0 < ρlow ∧
    DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => L.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      ((ball (0 : ℂ) R0 ×ˢ ball z0 R0) ×ˢ ball c r0) ∧
    (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => L.auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) R0 ×ˢ ball c r0)) ∧
    (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball c r0, (L.auxMetric q.1 q.2).det ≠ 0) ∧
    (∀ y ∈ ball c r0, L.auxMetric 0 y = m0) ∧
    (∀ y ∈ ball c r0, ∀ q : K5Dir, L.graph 0 i y q = ft2FlatScalar i y q) ∧
    ‖ft14FlatBase i z0 - c‖ + ρbar * ‖ft11RayField L i (0, z0) c‖ < r ∧
    ∀ z ∈ ball z0 R0, ρlow ≤ ρ z ∧ ρ z ≤ ρbar

def ft14AbstractRayFn (L : RawSourceOpticalLift) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) : ℂ → MPt :=
  ft11Sel (ft11RayField L i (ε, z)) (ft14InitPoint (L.graph ε i) i z) (2 * ρ i z)

def ft14AbstractHitTime {M : ℕ} (L : RawSourceOpticalLift)
    (pt : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra M) (ρ : K5Chart → P9Pt → ℝ)
    (ε : ℂ) (i j : K5Chart) (z : P9Pt) : ℂ :=
  ft14HitTimeSel j (ft14AbstractRayFn L ρ ε i z)
    (ft14AbstractRayFn L ρ ε j (ft4PolyTransition pt ε i j z) 0) (ft2HitTime i j z)

def FT14HitBridgeSpec : Prop :=
  (∀ {M : ℕ} {i : K5Chart} {aux : ℂ → CoordinateFields.MetricField}
      {g : ℂ → MPt → K5Dir → ℂ} {z : P9Pt} {ρ : ℝ},
    FT14RayBuildHyp M i aux g z ρ →
    FT11RayBuildHyp M aux g ![z 2, z 4] (fun ε => ft14InitPoint (g ε) i z) ρ ∧
      ft14InitPoint (g 0) i z = ft14FlatBase i z ∧
      ∀ m : Fin 5, jetTrunc M (fun ε => k5Jet1 (g ε (ft14InitPoint (g ε) i z)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) ∧
  (∀ {L : RawSourceOpticalLift} {i : K5Chart} {ρ : P9Pt → ℝ} {z0 : P9Pt},
    FT14RayStartHyp L i ρ z0 →
    FT11RayStartHyp L i (fun q => ft14InitPoint (L.graph q.1 i) i q.2) ρ z0 ∧
      ft14InitPoint (L.graph 0 i) i z0 = ft14FlatBase i z0) ∧
  (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r : ℝ},
    IsGenerationPresentation P → IsFiniteContactStage C →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q) →
    1 < r → FT4OverlapInAnnulus C r →
    (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z) ∧
  (∀ (M : ℕ) (L : RawSourceOpticalLift) (i : K5Chart) (z : P9Pt) (x0 : ℂ → MPt) (ρ : ℝ),
    FT11RayBuildHyp M L.auxMetric (fun e => L.graph e i) ![z 2, z 4] x0 (2 * ρ) →
    (∀ ε, L.rayPoint ε i z =
      ft11Sel (ft9RayFieldOf (L.auxMetric ε) (L.graph ε i) ![z 2, z 4]) (x0 ε) (2 * ρ)) →
    (∀ m : Fin 5, jetTrunc M (fun ε => k5Jet1 (L.graph ε i (x0 ε)) ![z 2, z 4] m) =
      jetTrunc M (fun _ => z m)) →
    0 < ρ ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ, ∀ v : MPt,
      metricPair (L.auxMetric ε (L.rayPoint ε i z t)) (deriv (L.rayPoint ε i z) t) v =
      fderiv ℂ (fun y => L.graph ε i y ![z 2, z 4]) (L.rayPoint ε i z t) v) ∧
    (∀ t ∈ ball (0 : ℂ) ρ, ∀ m : Fin 5,
      jetTrunc M (fun ε => k5Jet1 (L.graph ε i (L.rayPoint ε i z t)) ![z 2, z 4] m) =
        jetTrunc M (fun _ => z m)) ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableOn ℂ
      (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
        generationRicci (L.auxMetric ε) (L.rayPoint ε i z t) a b *
          deriv (L.rayPoint ε i z) t a * deriv (L.rayPoint ε i z) t b)
      (ball (0 : ℂ) ρ))) ∧
  (∀ {N : ℕ} (C : GenerationStage (N + 1)) (L : RawSourceOpticalLift)
      (r_pt r_dir : ℝ) (ρ : K5Chart → P9Pt → ℝ) (i j : K5Chart) (z : P9Pt),
    L.graph = ft4GraphLift C.graph →
    z ∈ C.overlap i j →
    (∀ a b, IsOpen (C.overlap a b)) →
    (∀ a b q, JetHolomorphicOn (N + 1) (fun w => C.point a b w q) (C.overlap a b)) →
    z ∈ k5Overlap i j →
    ft4PolyTransition C.point 0 i j z = k5Transition i j z →
    FT4FiveCoordinateLaw C C.graph (Metric.ball (0 : MPt) r_pt) r_dir →
    FT4OverlapInAnnulus C r_dir →
    FT14RayBuildHyp (N + 1) i L.auxMetric (fun e => L.graph e i) z (2 * ρ i z) →
    ‖ft2HitTime i j z‖ < ρ i z →
    ‖z 2‖ < r_dir → ‖z 4‖ < r_dir →
    FT14RayStartHyp L j (fun w => 2 * ρ j w) (ft4PolyTransition C.point 0 i j z) →
    ft14FlatBase j (ft4PolyTransition C.point 0 i j z) ∈ Metric.ball (0 : MPt) r_pt →
    ft14AbstractHitTime L C.point ρ 0 i j z = ft2HitTime i j z ∧
    AnalyticAt ℂ (fun ε => ft14AbstractHitTime L C.point ρ ε i j z) 0 ∧
    ∀ b : Index,
      jetTrunc (N + 1) (fun ε =>
        ft14AbstractRayFn L ρ ε i z (ft14AbstractHitTime L C.point ρ ε i j z) b) =
      jetTrunc (N + 1) (fun ε =>
        ft14AbstractRayFn L ρ ε j (ft4PolyTransition C.point ε i j z) 0 b))

def ft14CoreRaw
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ℂ → K5Chart → P9Pt → Fin 6 → ℂ)
    (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt) (ε : ℂ) : RayTuple K5Chart :=
  (fun _ => Set.univ, k5Overlap, φ ε, fun _ z => k5AlphaCLM z, c ε,
    fun _ _ _ _ => ((false, false), 0), G ε, H ε, I ε, Y ε, T ε)

def FT14StageRayCoreSpec : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ}
    (auxMetric rawMetric : ℂ → MetricField)
    (d : ℂ → MPt → ℂ)
    (c : ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ℂ → K5Chart → P9Pt → Fin 6 → ℂ),
    IsGenerationPresentation P →
    IsFiniteContactStage C →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q) →
    0 < r_pt → 1 < r_dir →
    FT4FiveCoordinateLaw C C.graph (ball (0 : MPt) r_pt) r_dir →
    FT4OverlapInAnnulus C r_dir →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => C.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q) →
    (∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε =>
        ∑ a : Index, fderiv ℂ (fun y' => ft4GraphLift C.graph ε i y' q) y (Pi.single a 1) *
          ∑ b : Index, (auxMetric ε y)⁻¹ a b *
            fderiv ℂ (fun y' => ft4GraphLift C.graph ε i y' q) y (Pi.single b 1)) = 0) →
    (0 < ρ₀ ∧
      (∀ i, ∀ z ∈ C.chart i,
        ‖z 2‖ < r_dir ∧ ‖z 4‖ < r_dir ∧
        ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ < r_pt) ∧
      ∀ i j, ∀ z ∈ C.overlap i j, ‖ft2HitTime i j z‖ < ρ₀) →
    (∀ x ∈ ball (0 : MPt) r_pt,
      AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, x) ∧
      d 0 x ≠ 0 ∧
      C.density x = jetTrunc (N + 1) (fun ε => d ε x)) →
    ((∀ i j, ∀ z ∈ C.overlap i j,
        AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧
        ∀ q r : Fin 6, AnalyticAt ℂ (fun v : ℂ × P9Pt => G v.1 i j v.2 q r) (0, z)) ∧
      ∀ i, ∀ z ∈ C.chart i, ∀ q : Fin 6,
        (∀ r : Fin 6, AnalyticAt ℂ (fun v : ℂ × P9Pt => H v.1 i v.2 q r) (0, z)) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => I v.1 i v.2 q) (0, z) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 i v.2 q) (0, z) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => T v.1 i v.2 q) (0, z)) →
    (∀ r0 : ℝ, 0 < r0 → r0 < r_pt →
      ∃ R0 : ℝ, 0 < R0 ∧
        (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
          (ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0)) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (auxMetric q.1 q.2).det ≠ 0) ∧
        (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (auxMetric q.1 q.2)ᵀ = auxMetric q.1 q.2) ∧
        ∀ y ∈ ball (0 : MPt) r0, auxMetric 0 y = FixedTangent.metric) →
    (∀ x ∈ ball (0 : MPt) r_pt,
      (auxMetric 0 x).det ≠ 0 ∧
      (∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => auxMetric p.1 p.2 a b) (0, x)) ∧
      (∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => rawMetric p.1 p.2 a b) (0, x)) ∧
      jetTrunc (N + 1) (fun ε => ∑ a : Index, ∑ b : Index,
        FixedTangent.metric a b * (auxMetric ε x)⁻¹ a b) = jetTrunc (N + 1) (fun _ => (4 : ℂ)) ∧
      (∀ (u v : ℂ), u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
        jetTrunc (N + 1) (fun ε =>
          dotProduct
            (fun b => fderiv ℂ (fun y => ft4GraphLift C.graph ε (false, false) y ![u, v]) x
              (Pi.single b 1))
            ((auxMetric ε x)⁻¹.mulVec
              (fun b => fderiv ℂ (fun y => ft4GraphLift C.graph ε (false, false) y ![u, v]) x
                (Pi.single b 1)))) = 0) ∧
      ∀ a b : Index, jetTrunc (N + 1) (fun ε => auxMetric ε x a b) =
        jetTrunc (N + 1) (fun ε => d ε x ^ 2 * rawMetric ε x a b)) →
    (∀ ε x a b, rawMetric ε x a b = rawMetric ε x b a) →
    (∀ x ∈ ball (0 : MPt) r_pt, d 0 x ^ 2 = 1 → rawMetric 0 x = FixedTangent.metric) →
    ∃ R : SourceStageReadout,
      R.pointRadius = r_pt ∧ R.directionRadius = r_dir ∧
      R.rayDomain = (fun _ _ => ball (0 : ℂ) ρ₀) ∧
      R.lift.graph = ft4GraphLift C.graph ∧
      R.lift.density = d ∧
      R.lift.auxMetric = auxMetric ∧
      R.lift.rawMetric = rawMetric ∧
      R.lift.raw = ft14CoreRaw c G H I Y T (ft4PolyTransition C.point) ∧
      R.lift.rayDir = (fun _ _ z _ => (z 2, z 4)) ∧
      IsSourceStageReadout
        { C with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R.lift ε i z q) }
        R ∧
      IsAnalyticSourceReadout C R ∧
      (∀ ε x a b, R.lift.rawMetric ε x a b = R.lift.rawMetric ε x b a) ∧
      (∀ x ∈ ball (0 : MPt) r_pt, d 0 x ^ 2 = 1 → R.lift.rawMetric 0 x = FixedTangent.metric) ∧
      (∀ i j, ∀ z ∈ C.overlap i j, R.lift.hitTime 0 i j z = ft2HitTime i j z) ∧
      (∀ i, ∀ z ∈ C.chart i, R.lift.rayPoint 0 i z 0 = ft2RayBase i z) ∧
      (∀ i, ∀ z ∈ C.chart i, ∀ᶠ ε in 𝓝 (0 : ℂ),
        IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀)
          (fun t => (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
            generationRicci (R.lift.auxMetric ε) (R.lift.rayPoint ε i z t) a b *
              deriv (R.lift.rayPoint ε i z) t a * deriv (R.lift.rayPoint ε i z) t b)
          (fun t => R.lift.fundamental ε i t z))

end ProjectiveTwistorEinsteinGerms.Cards
