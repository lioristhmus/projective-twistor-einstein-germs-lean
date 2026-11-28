module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

/-!
# Optics fields of the analytic normalizer and analytic fresh-optics predicate (Section 6.2, block AN17)

`an17State`, `an17Jet`, `an17OpticalMatrix`, `an17AffineValue`, `an17Optics`, and
`AN17OpticsAnalyticFacts`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243, L1266–1275.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields

/-- A Cauchy state from a stored jet: the value as a unit (when nonzero) and the slope. -/
def an17State (v : Fin 2 → ℂ) : P57State ℂ :=
  (if h : v 0 = 0 then 1 else Units.mk0 (v 0) h, v 1)

/-- The stored Cauchy jet `(σ ∘ X i z, (σ ∘ X i z)')(0)`. -/
def an17Jet (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt) (i : K5Chart) (z : P9Pt) :
    Fin 2 → ℂ :=
  opticalCauchyJet (Y (.density false) ∘ X i z) 0

/-- The optical matrix `diag(1, c) · F(τ)` of the overlap `(i, j)` at `z`. -/
def an17OpticalMatrix (τ : K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ) (cu : K5Chart → K5Chart → P9Pt → ℂˣ)
    (i j : K5Chart) (z : P9Pt) : P57Matrix ℂ :=
  !![1, 0; 0, (cu i j z : ℂ)] * Fm i j z (τ i j z)

/-- The affine readout: coordinates of `p57AffineMap` with the translation read from the adapted
optical matrix of the same Cauchy states. -/
def an17AffineValue (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6) (p : P9Pt × ℂ) : ℂ :=
  let M := p57Adapt (storedPoint Y i j) (fun z => an17State (an17Jet Y X j z))
    (fun z => an17State (an17Jet Y X i z)) (an17OpticalMatrix τ Fm cu i j) p.1
  let affine := p57AffineMap (storedPoint Y i j) (fun _ => cu i j p.1)
    (fun _ => p57Translation (M 0 1) (cu i j p.1)) p
  if h : (q : ℕ) < 5 then affine.1 ⟨q, h⟩ else affine.2

/-- **The optics fields (AN17).** The other components are those of `Y`. -/
def an17Optics (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) : StoredRayTuple ℂ
  | .cauchy i q => fun (z : P9Pt) => an17Jet Y X i z q
  | .hit i j q => fun (z : P9Pt) => Y (.contact i j q) z
  | .hitTime i j => fun (z : P9Pt) => τ i j z
  | .optical i j false b c => fun (z : P9Pt) => an17OpticalMatrix τ Fm cu i j z b c
  | .optical i j true b c => fun (z : P9Pt) => (an17OpticalMatrix τ Fm cu i j z)⁻¹ b c
  | .affine i j q => fun (p : P9Pt × ℂ) => an17AffineValue Y X τ Fm cu i j q p
  | s => Y s

/-- The analytic part of `IsLaunchFreshStoredOptics` for the fields `an17Optics Y X τ Fm cu`. -/
def AN17OpticsAnalyticFacts (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (S : RayTuple K5Chart) (g : MetricField) : Prop :=
  match S with
  | (_, O, φ, α, c, Q, _, _, _, _, _) =>
    ∀ i j, ∀ z ∈ O i j,
      ∃ (A B : Bool) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt) (U : Set ℂ)
        (G : ℂ → Fin 2 → Fin 2 → ℂ),
        IsTangentSkyGraph O φ α Q i z A B (X i z) w e f U G ∧
        τ i j z ∈ U ∧ IsPreconnected U ∧ IsOpticalFundamentalOn U (opticalPotential G) (Fm i j z) ∧
        storedEval Y true (X i z 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
        storedEval Y true (X i z (τ i j z)) =
          hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
        (∀ t ∈ U, ∀ v : MPt,
          metricPair (generationAuxMetric Y g (X i z t)) (deriv (X i z) t) v =
            skyKod φ α Q (X i z t) v A B (w t) i) ∧
        (cu i j z : ℂ) = c i j z ∧
        (∀ s, Y (.contact i j s) z =
          atlasCoord φ (Q (X i z (τ i j z)) A B (w (τ i j z))) j s) ∧
        φ i j z = storedPoint Y i j z ∧
        Y (.density false) (X i z 0) ≠ 0 ∧ Y (.density false) (X j (φ i j z) 0) ≠ 0 ∧
        (‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
            D.pointRadius / 2 →
          ‖storedEval Y false (hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)))‖ <
            D.pointRadius / 2 →
          Convex ℝ U ∧ ∀ u ∈ U, X i z u ∈ Metric.ball (0 : MPt) D.pointRadius)

end ProjectiveTwistorEinsteinGerms.Cards
