module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_obs_and_i1_v1
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Lemma I.1: Pre-Admission Calibrated Reduction and Exact D.9 Defect (`T_i_1_preadmission_reduction_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing Lemma I.1
(manuscript L4801–4826):
1. Exact D.9 defect identity (`eq:gg-preadmission-actual-states`, `eq:gg-preadmission-exact-defect`):
   for unit-valued provisional states `s_i, s_j` with `G_i = p57Frame s_i` (`det G_i = 1`),
   `(G_i ∘ Φ_{ij})^{-1} r_{ij} = e_1 - T_{ij} e_1 = ![1 - T_{11}, -T_{21}]`, vanishing iff `r_{ij} = 0`.
2. Exact iff characterization: under `det B_{ij} = c_{ij}`, `r_{ij} = 0` holds iff `T_{ij}` gives
   the calibrated affine reduction `IsPI1CalibratedAffineReduction`.
3. Triple-overlap affine cocycle with all moving arguments when pairwise defects vanish.
4. Persistence of fixed unit margins under nilpotent finite-stage lifts (`IsNilpotent n`) and
   equivalence on topological germs near a marked point `o`.
5. Explicit non-selection witnesses (general nontrivial ring with arbitrary `c : Rˣ`, complex
   upper-triangular wrong-slope matrix with `det = c`, and highest-order nilpotent lift of the
   identity over `P92DualRing = ℂ[t, s]/(t^2, s^2)`): carrying the same `𝓛^{-1}` translation
   sheaf does not select a calibrated affine torsor before defect vanishing.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Lemma I.1 (manuscript L4801–4826): pre-admission exact D.9 defect identity, calibrated
affine reduction iff, triple-overlap affine cocycle, finite-stage/germ persistence, and explicit
non-selection witnesses showing `𝒰_1 ≃ 𝓛^{-1}` alone does not select a torsor before defect
vanishing. -/
def T_i_1_preadmission_reduction_v1 : Prop :=
  -- (1) Exact D.9 defect identity (`eq:gg-preadmission-actual-states`, `eq:gg-preadmission-exact-defect`)
  (∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R)
    (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj),
    let T := p57Adapt phi si sj B z
    (p57Frame (si (phi z))).det = 1 ∧
    (p57Frame (sj z)).det = 1 ∧
    pI1AdaptedDefect phi si sj B z = ![1, 0] - T.mulVec ![1, 0] ∧
    pI1AdaptedDefect phi si sj B z = ![1 - T 0 0, -T 1 0] ∧
    (pI1TrialDefect phi si sj B z = 0 ↔ pI1AdaptedDefect phi si sj B z = 0)) ∧
  -- (2) Exact iff for calibrated affine reduction
  (∀ (R Zi Zj : Type) [CommRing R] (phi : Zj → Zi) (si : Zi → P57State R)
    (sj : Zj → P57State R) (B : Zj → P57Matrix R) (c : Zj → Rˣ) (z : Zj),
    (B z).det = (c z : R) →
      (pI1TrialDefect phi si sj B z = 0 ↔
        IsPI1CalibratedAffineReduction phi si sj B c z)) ∧
  -- (3) Triple-overlap affine cocycle with moving arguments
  (∀ (R Zi Zj Zk : Type) [CommRing R] (phi : Zj → Zi) (psi : Zk → Zj)
    (si : Zi → P57State R) (sj : Zj → P57State R) (sk : Zk → P57State R)
    (Bij : Zj → P57Matrix R) (Bjk Bik : Zk → P57Matrix R)
    (cij : Zj → Rˣ) (cjk : Zk → Rˣ) (z : Zk),
    let w := psi z
    let cik : Zk → Rˣ := fun u => cij (psi u) * cjk u
    Bik z = Bij w * Bjk z →
    pI1TrialDefect phi si sj Bij w = 0 →
    pI1TrialDefect psi sj sk Bjk z = 0 →
    (Bij w).det = (cij w : R) →
    (Bjk z).det = (cjk z : R) →
    pI1TrialDefect (phi ∘ psi) si sk Bik z = 0 ∧
    (Bik z).det = (cik z : R) ∧
    IsPI1CalibratedAffineReduction (phi ∘ psi) si sk Bik cik z ∧
    pI1AffineShift (phi ∘ psi) si sk Bik cik z =
      pI1AffineShift phi si sj Bij cij w +
        (↑(cij w)⁻¹ : R) * pI1AffineShift psi sj sk Bjk cjk z ∧
    ∀ tau : R,
      p57AffineMap phi cij (pI1AffineShift phi si sj Bij cij)
        (p57AffineMap psi cjk (pI1AffineShift psi sj sk Bjk cjk) (z, tau)) =
      p57AffineMap (phi ∘ psi) cik (pI1AffineShift (phi ∘ psi) si sk Bik cik) (z, tau)) ∧
  -- (4) Persistence of unit margins under nilpotent lifts & germ equivalence
  ((∀ (R : Type) [CommRing R] (u0 : Rˣ) (n : R),
      IsNilpotent n → IsUnit ((u0 : R) + n)) ∧
   (∀ (Zi Zj : Type) [TopologicalSpace Zj] (o : Zj) (phi : Zj → Zi)
      (si : Zi → P57State ℂ) (sj : Zj → P57State ℂ) (B : Zj → P57Matrix ℂ) (c : Zj → ℂˣ),
      ((∀ᶠ z in 𝓝 o, (B z).det = (c z : ℂ) ∧ pI1TrialDefect phi si sj B z = 0) →
        ∀ᶠ z in 𝓝 o, IsPI1CalibratedAffineReduction phi si sj B c z) ∧
      (ContinuousAt (fun z => p57Adapt phi si sj B z 0 0) o →
        p57Adapt phi si sj B o 0 0 = 1 →
        (∀ᶠ z in 𝓝 o, (B z).det = (c z : ℂ) ∧
          p57PreservesInfinity (p57Adapt phi si sj B z) ∧
          p57HasCalibratedSlope (p57Adapt phi si sj B z) (c z)) →
        ∀ᶠ z in 𝓝 o, pI1TrialDefect phi si sj B z = 0 ∧
          IsPI1CalibratedAffineReduction phi si sj B c z))) ∧
  -- (5) Explicit non-selection witnesses before defect vanishing
  ((∀ (R : Type) [CommRing R] [Nontrivial R] (c : Rˣ),
      ∃ B : Unit → P57Matrix R,
        let s0 : Unit → P57State R := fun _ => (1, 0)
        (B ()).det = (c : R) ∧
        pI1AdaptedDefect id s0 s0 B () ≠ 0 ∧
        ¬ p57PreservesInfinity (p57Adapt id s0 s0 B ()) ∧
        ¬ p57HasCalibratedSlope (p57Adapt id s0 s0 B ()) c ∧
        ¬ IsPI1CalibratedAffineReduction id s0 s0 B (fun _ => c) ()) ∧
   (∀ c : ℂˣ,
      ∃ B : Unit → P57Matrix ℂ,
        let s0 : Unit → P57State ℂ := fun _ => (1, 0)
        (B ()).det = (c : ℂ) ∧
        p57PreservesInfinity (p57Adapt id s0 s0 B ()) ∧
        pI1AdaptedDefect id s0 s0 B () ≠ 0 ∧
        ¬ p57HasCalibratedSlope (p57Adapt id s0 s0 B ()) c ∧
        ¬ IsPI1CalibratedAffineReduction id s0 s0 B (fun _ => c) ()) ∧
   (∃ B : Unit → P57Matrix P92DualRing,
      let s0 : Unit → P57State P92DualRing := fun _ => (1, 0)
      (B ()).det = 1 ∧
      B () = (1 : P57Matrix P92DualRing) + !![0, 0; p92T * p92S, 0] ∧
      pI1AdaptedDefect id s0 s0 B () ≠ 0 ∧
      ¬ p57PreservesInfinity (p57Adapt id s0 s0 B ()) ∧
      ¬ p57HasCalibratedSlope (p57Adapt id s0 s0 B ()) 1 ∧
      ¬ IsPI1CalibratedAffineReduction id s0 s0 B (fun _ => 1) ()))

end ProjectiveTwistorEinsteinGerms.Cards
