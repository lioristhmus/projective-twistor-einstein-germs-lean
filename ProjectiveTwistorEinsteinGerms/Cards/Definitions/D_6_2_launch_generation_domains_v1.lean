module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Common domains of the analytic normalization (Section 6.2, block AN-2d)

* `launchPhysicalTube`: the physical tube around the physical central sky `(0, 0, 0, u₁, u₂)`.
* `launchOverlapCore`: the model overlap core of charts `i, j`.
* `launchDomainCore`: the cores of the stored components.
* `launchDomains`: the explicit `GenerationDomains` with fixed model charts `k5Tube δ Rd` and
  open `m`-thickenings as parents.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240, L1249–1264.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- The physical tube around the physical central sky `(0,0,0,u₁,u₂)`:
`|w₀|, |w₁|, |w₂| < δ` and `|w₃|, |w₄| < R`. -/
def launchPhysicalTube (δ R : ℝ) : Set P9Pt :=
  {x | ‖x 0‖ < δ ∧ ‖x 1‖ < δ ∧ ‖x 2‖ < δ ∧ ‖x 3‖ < R ∧ ‖x 4‖ < R}

/-- The model overlap core of the charts `i, j`: the chart tube, with the direction
coordinates that the transition inverts of norm `> η`. -/
def launchOverlapCore (δ R η : ℝ) (i j : K5Chart) : Set P9Pt :=
  {x | x ∈ k5Tube δ R ∧ (i.2 ≠ j.2 → η < ‖x 2‖) ∧ (i.1 ≠ j.1 → η < ‖x 4‖)}

/-- The cores of the stored components. -/
def launchDomainCore (δ Rd r a δ₁ R₁ η : ℝ) :
    (s : StoredRayComponent) → Set (StoredRayArgument s)
  | .moser _ false _ | .moserMultiplier _ _ | .cauchy _ _ => k5Tube δ Rd
  | .moser _ true _ => launchPhysicalTube δ₁ R₁
  | .contact i j _ | .multiplier i j _ | .hit i j _ | .hitTime i j | .optical i j _ _ _ =>
      launchOverlapCore δ Rd η i j
  | .graph _ | .graphBeforeEvaluation _ | .graphDirectionInverse _ _ =>
      ball (0 : MPt) r ×ˢ ball (0 : K5Dir) Rd
  | .evaluation _ _ | .density _ => ball (0 : MPt) r
  | .affine i j _ => launchOverlapCore δ Rd η i j ×ˢ ball (0 : ℂ) a

/-- The common domains: fixed model charts `k5Tube δ Rd`, the cores above and their open
`m`-thickenings as parents. -/
def launchDomains (δ Rd r a δ₁ R₁ η m : ℝ) : GenerationDomains where
  chart := fun _ => k5Tube δ Rd
  pointRadius := r
  directionRadius := Rd
  affineRadius := a
  parent := fun s => thickening m (launchDomainCore δ Rd r a δ₁ R₁ η s)
  core := launchDomainCore δ Rd r a δ₁ R₁ η

end ProjectiveTwistorEinsteinGerms.Cards
