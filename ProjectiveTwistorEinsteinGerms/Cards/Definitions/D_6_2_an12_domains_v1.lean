module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1

/-!
# Corrected common domains `an11Domains` (Section 6.2, block AN12)

`an11Domains δ Rd r rg a δ₁ R₁ η m` coincides with `launchDomains δ Rd r a δ₁ R₁ η m` except
that the core of `.graphBeforeEvaluation i` has point radius `rg` (allowing `rg ≥ r`).

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240, L1249–1264.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- The cores: those of `launchDomainCore`, with the pre-evaluation graph core of radius `rg`. -/
def an11DomainCore (δ Rd r rg a δ₁ R₁ η : ℝ) :
    (s : StoredRayComponent) → Set (StoredRayArgument s)
  | .moser _ false _ | .moserMultiplier _ _ | .cauchy _ _ => k5Tube δ Rd
  | .moser _ true _ => launchPhysicalTube δ₁ R₁
  | .contact i j _ | .multiplier i j _ | .hit i j _ | .hitTime i j | .optical i j _ _ _ =>
      launchOverlapCore δ Rd η i j
  | .graph _ | .graphDirectionInverse _ _ => ball (0 : MPt) r ×ˢ ball (0 : K5Dir) Rd
  | .graphBeforeEvaluation _ => ball (0 : MPt) rg ×ˢ ball (0 : K5Dir) Rd
  | .evaluation _ _ | .density _ => ball (0 : MPt) r
  | .affine i j _ => launchOverlapCore δ Rd η i j ×ˢ ball (0 : ℂ) a

/-- **The corrected common domains.** -/
def an11Domains (δ Rd r rg a δ₁ R₁ η m : ℝ) : GenerationDomains where
  chart := fun _ => k5Tube δ Rd
  pointRadius := r
  directionRadius := Rd
  affineRadius := a
  parent := fun s => thickening m (an11DomainCore δ Rd r rg a δ₁ R₁ η s)
  core := an11DomainCore δ Rd r rg a δ₁ R₁ η

end ProjectiveTwistorEinsteinGerms.Cards
