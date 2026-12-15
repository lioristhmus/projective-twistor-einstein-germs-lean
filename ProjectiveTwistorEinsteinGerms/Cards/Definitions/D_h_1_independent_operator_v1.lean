module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_conditioned_diagram_v1

/-!
# Appendix H.1–H.3 Pure Definitions: Independent Operator Domain `𝔒_Λ`, Local Contact Quantization,
and Complete 4D Support / Module Family Primitives (`D_h_1_independent_operator_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) formalizing:

1. **Standard local order-zero simple module `ℳ_0` & tangent transport primitives** (definitionally
   compatible with Appendix G.1–G.3 for downstream Wave 3B discharge of `H3TangentModContract`
   from `T_g_2`, and used directly to link `OpIsLocallyStandardModule` to `ℳ_0` supported on `Q`).
2. **Definition H.1 (`𝔒_Λ`, manuscript L4546–4570)**:
   - `IndependentOperatorTuple ι` and `IsIndependentOperatorObject Lam O` with ZERO metric,
     rank-6 tractor bundle, Einstein equation, dual-twistor, or generated-image input:
     local half-density operator algebroid `(phiOp, COp)` obeying `eq:gg-independent-op-algebroid`,
     non-empty phase-space sky coverage of `O.Q 0`, separated contact germ `(UY, OY, phiY, alphaY, cY)`,
     intrinsic `𝒰₁`-torsor `u1Torsor` linked via `f1UnitLog` to `u1Shift` giving `opToCalibratedAffine O`
     (admitted via `IsCalibratedAffineObject Lam`), locally standard order-zero simple module family
     `(modAct, tauMod)` locally isomorphic to `ℳ_0` with invertible `ℂ`-linear filtered `tauMod`,
     exact associator descent `tauMod i j (tauMod j k m) = modAct i (COp i j k) (tauMod i k m)`,
     4-chart relative half-canonical root `R^2 = K_{F/S}` (`rootTrans`, `rootSquareId`) with
     `K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}` (`totalCanonCocycle`, `baseCanonFactor`), whole-parameter
     cone local system & framing on `𝒬̂`, and uniform Gevrey-1 / root / frame margins.
   - `IsOpBoundedFamily` (linking `D : ConditionedDiagramData` directly to `O p eps`, with joint
     holomorphy, uniform Gevrey-1 bounds, and D.7–D.9 incidence/projective inverse margins),
     `IsOpFiniteRefinement` (`[Fintype κ]`, preserving `Q x` and `tau x` near `0` and phase-space
     sky coverage), `OpPhysicalComparison`, `IsOpPhysicalComparison`, `OpNormalizedCompIso`,
     `OpPhysicalHomEquiv` (proper overlap domains `Dtgt`/`Dov`/`D3`, invertible framed `FMod`,
     explicit full spin lift `A ∈ SL_2 × SL_2`), and antiholomorphic conjugation / Real structure
     `conjOpTuple` (with ruling-swapped `conjConeCoverIdx`), `IsOpRealStructure` (correct direction
     `conjCalibratedAffineHom J_aff`, chart-pair involution `chartSwap`, overlap descent, and framing).
3. **Lemma H.2 primitives & Wave 2A contracts (manuscript L4577–4640)**:
   - Contact translation `h2ContactTrans` (`eq:gg-qct-contact-translation`), exact half-density lift
     `h2ContactTransOpLift`, and parameter-dependent translation generator `h2ContactTransGen`;
   - Weighted dilation `h2WeightDil`, conformal symplectic group `h2IsCSp4`, symplectic
     transvections `h2SympTransv`, weighted leading map `h2WeightedLeading`
     (`eq:gg-qct-weighted-leading`), and nonlinear weighted path `h2WeightedPath`
     (`eq:gg-qct-weighted-path`);
   - Exact `T_f_4` classical tube-flow transport contract `H2QuantTransportContract` and exact
     `T_f_8` relative normalized inner-unit contract `H2RelInnerContract`, controlled left quotient
     `h2LeftQuot` (`eq:gg-qct-controlled-left-quotient`), passive parameter generator
     `h2PassiveGenerator` (`eq:gg-qct-passive-generator`), and given-comparison generator
     `h2GivenCompGenerator` (`eq:gg-qct-given-generator`).
4. **Proposition H.3 primitives & Wave 2B contract (manuscript L4647–4696)**:
   - Contact normal sequence `H3ContactNormalExt` and parameterized total normal sequence
     `H3TotalNormalExt`, Segre 3×4 first-jet matrix `h3SegreJetMatrix`, nondegenerate Segre quadric,
     relative/total incidence differentials, 4-grid-point evaluation `h3GridEvalMatrix`/`h3GridEval4`,
     moving-sky graph flattener `h3GraphSet`/`h3FlattenPhase`/`h3FlattenGen`, flattened tangent
     generator `h3FlattenedGen`, and exact `T_g_2` tangent evolution contract `H3TangentModContract`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### 1. Standard Local Order-Zero Module `ℳ_0` and Tangent Flow Primitives -/

/-- Legendrian base coordinates `q = (q¹, q²) ∈ ℂ²`. -/
abbrev H3ModQ := Fin 2 → ℂ

/-- Punctured cone coordinates `(q, t) ∈ ℂ² × ℂ` along the reference Legendrian `Λ_0` (`t ≠ 0`). -/
abbrev H3ModPt := H3ModQ × ℂ

/-- Drop-indexed normal form `r ↦ f_r(q, t)` representing `∑_{r ≥ 0} f_r(q, t) u_0` in `ℳ_0`. -/
abbrev H3ModForm := ℕ → H3ModQ → ℂ → ℂ

/-- Extract the Legendrian base coordinate `q = (q¹, q²)` from a phase-space point. -/
def h3BaseQ (pt : F1PhasePt) : H3ModQ :=
  ![pt.1 1, pt.1 2]

/-- Reference Legendrian cone `Λ_0 = {(z, q; t, ξ) : z = ξ₁ = ξ₂ = 0, t ≠ 0}`. -/
def h3Lambda0Set : Set F1PhasePt :=
  {pt | pt.1 0 = 0 ∧ pt.2 1 = 0 ∧ pt.2 2 = 0 ∧ pt.2 0 ≠ 0}

/-- Conic coordinate tube around `Λ_0|_V`: `t ≠ 0`, `q ∈ V`, `‖z‖ < rZ`, `‖ξ_i / t‖ < rTheta`. -/
def h3Tube (V : Set H3ModQ) (rZ rTheta : ℝ) : Set F1PhasePt :=
  {pt | pt.2 0 ≠ 0 ∧ h3BaseQ pt ∈ V ∧ ‖pt.1 0‖ < rZ ∧
    ‖pt.2 1 / pt.2 0‖ < rTheta ∧ ‖pt.2 2 / pt.2 0‖ < rTheta}

/-- Punctured cone domain `V × ℂ^×` on `Λ_0`. -/
def h3ConeDom (V : Set H3ModQ) : Set H3ModPt :=
  {qt | qt.1 ∈ V ∧ qt.2 ≠ 0}

/-- Conicity of a subset `W ⊆ H3ModPt` under nonzero scaling of `t`. -/
def h3ModIsConic (W : Set H3ModPt) : Prop :=
  ∀ qt ∈ W, ∀ c : ℂ, c ≠ 0 → (qt.1, c * qt.2) ∈ W

/-- Homogeneity of integer degree `d` in `t` on `W ⊆ H3ModPt`. -/
def h3ModIsHomog (d : ℤ) (W : Set H3ModPt) (f : H3ModPt → ℂ) : Prop :=
  ∀ qt ∈ W, ∀ c : ℂ, c ≠ 0 → f (qt.1, c * qt.2) = c ^ d * f qt

/-- Partial derivative `∂_{q^i}` on `H3ModPt`. -/
def h3ModDq (i : Fin 2) (f : H3ModPt → ℂ) : H3ModPt → ℂ :=
  fun qt => fderiv ℂ f qt (Pi.single i 1, 0)

/-- Partial derivative `∂_t` on `H3ModPt`. -/
def h3ModDt (f : H3ModPt → ℂ) : H3ModPt → ℂ :=
  fun qt => fderiv ℂ f qt (0, 1)

/-- Iterated `q`-multiindex partial derivative `∂_{q¹}^{β₀} ∂_{q²}^{β₁}` on `H3ModPt`. -/
def h3ModIterQ (β : Fin 2 → ℕ) (f : H3ModPt → ℂ) : H3ModPt → ℂ :=
  (h3ModDq 1)^[β 1] ((h3ModDq 0)^[β 0] f)

/-- Standard Weyl action of `z = Z = -∂_t + 1 / (2 t)` on `ℳ_0`. -/
def h3WeylZ (f : H3ModPt → ℂ) : H3ModPt → ℂ :=
  fun qt => -h3ModDt f qt + (1 / (2 * qt.2)) * f qt

/-- Uncurried `r`-th drop piece `qt ↦ f r qt.1 qt.2` of a normal form. -/
def h3ModPiece (f : H3ModForm) (r : ℕ) : H3ModPt → ℂ :=
  fun qt => f r qt.1 qt.2

/-- Pointwise agreement of normal forms on `W ⊆ H3ModPt`. -/
def h3ModEqOn (W : Set H3ModPt) (f g : H3ModForm) : Prop :=
  ∀ r : ℕ, ∀ qt ∈ W, f r qt.1 qt.2 = g r qt.1 qt.2

/-- Standard order-zero cyclic generator `u_0` (`f_0 = 1`, `f_{r ≥ 1} = 0`) of `ℳ_0`. -/
def h3ModGen : H3ModForm :=
  fun r _ _ => if r = 0 then 1 else 0

/-- Pointwise sum of normal forms. -/
def h3ModAdd (f g : H3ModForm) : H3ModForm :=
  fun r q t => f r q t + g r q t

/-- Scalar multiple of a normal form. -/
def h3ModSmul (c : ℂ) (f : H3ModForm) : H3ModForm :=
  fun r q t => c * f r q t

/-- Drop shift `r ↦ f (r + 1)` for tangent order-1 actions whose leading drop vanishes. -/
def h3ShiftDrop (f : H3ModForm) : H3ModForm :=
  fun r q t => f (r + 1) q t

/-- Gevrey-1 factorial bound `‖f_r(q, t)‖ ≤ M * A^r * r!` on a compact set `K ⊆ H3ModPt`. -/
def h3ModHasGevrey (K : Set H3ModPt) (f : H3ModForm) (M A : ℝ) : Prop :=
  0 ≤ M ∧ 0 < A ∧ ∀ r : ℕ, ∀ qt ∈ K, ‖f r qt.1 qt.2‖ ≤ M * A ^ r * (r.factorial : ℝ)

/-- Uniform Gevrey-1 factorial bound across a parameter set `S`. -/
def h3ModHasUniformGevrey {ι : Type} (S : Set ι) (K : Set H3ModPt)
    (f : ι → H3ModForm) (M A : ℝ) : Prop :=
  0 ≤ M ∧ 0 < A ∧ ∀ μ ∈ S, h3ModHasGevrey K (f μ) M A

/-- Analytic normal form of order `d` on a conic open subset `W ⊆ H3ModPt` (`t ≠ 0`). -/
def h3ModIsAnalytic (d : ℤ) (W : Set H3ModPt) (f : H3ModForm) : Prop :=
  IsOpen W ∧ h3ModIsConic W ∧ (∀ qt ∈ W, qt.2 ≠ 0) ∧
  (∀ r : ℕ, AnalyticOnNhd ℂ (h3ModPiece f r) W ∧ h3ModIsHomog (d - r) W (h3ModPiece f r)) ∧
  ∀ K : Set H3ModPt, IsCompact K → K ⊆ W → ∃ M A : ℝ, h3ModHasGevrey K f M A

/-- Transverse `(z, θ)`-Taylor coefficient `a_{l, h, β}(q)` at `(z = 0, t = 1, ξ = 0)`
for an order-`m` symbol `P`. -/
def h3SymTaylorCoeff (m : ℤ) (P : F1ZSym) (l h : ℕ) (β : Fin 2 → ℕ) (q : H3ModQ) : ℂ :=
  ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
    ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
      (![0, q 0, q 1], ![1, 0, 0])

/-- Full analytic operator action `P · f` of an order-`m` symbol `P : F1ZSym` on a normal form
`f : H3ModForm`, producing an order-`(m + d)` normal form (definitionally identical to `g1Act`). -/
def h3Act (m : ℤ) (P : F1ZSym) (f : H3ModForm) : H3ModForm :=
  fun r q t =>
    ∑ r0 ∈ Finset.range (r + 1),
      ∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            let b1 : ℕ := r - r0 - l - h - b0
            let β : Fin 2 → ℕ := ![b0, b1]
            let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
            h3SymTaylorCoeff m P l h β q *
              (h3WeylZ^[h] (fun qt => qt.2 ^ s * h3ModIterQ β (h3ModPiece f r0) qt)) (q, t)

/-- Order-preserving action `f ↦ (B · f)_{r + 1}` of a tangent order-1 symbol `B` vanishing on `Λ_0`. -/
def h3TangentAct (B : F1ZSym) (f : H3ModForm) : H3ModForm :=
  h3ShiftDrop (h3Act 1 B f)

/-- Standard defining operator `P_0 = z D_z + 1/2` of `ℳ_0`. -/
def h3OpP0 : F1ZSym :=
  f1ZAdd (f1ZProd 0 1 (f1ZCoordY 0) (f1ZCoordP 0)) (f1ZSmul (1 / 2 : ℂ) f1ZOne)

/-- Standard defining derivative operator `D_{q^i}` (`i : Fin 2`) of `ℳ_0`. -/
def h3OpDq (i : Fin 2) : F1ZSym :=
  f1ZCoordP i.succ

/-- Embed a normal form `f(q, t)` of order `m` as a `(z, ξ)`-independent symbol `f(q, D_z)`. -/
def h3FormToSym (m : ℤ) (f : H3ModForm) : F1ZSym :=
  f1OfDrop m fun r y p => f r ![y 1, y 2] (p 0)

/-- `ℰ`-linear filtered analytic endomorphism predicate on `ℳ_0` over `(U, W)`. -/
def h3IsModEndOn (U : Set F1PhasePt) (W : Set H3ModPt) (T : H3ModForm → H3ModForm) : Prop :=
  (∀ f g, h3ModEqOn W f g → h3ModEqOn W (T f) (T g)) ∧
  (∀ f g, h3ModEqOn W (T (h3ModAdd f g)) (h3ModAdd (T f) (T g))) ∧
  (∀ c f, h3ModEqOn W (T (h3ModSmul c f)) (h3ModSmul c (T f))) ∧
  (∀ d f, h3ModIsAnalytic d W f → h3ModIsAnalytic d W (T f)) ∧
  (∀ m d P f, f1ZIsAnalytic m U P → h3ModIsAnalytic d W f →
    h3ModEqOn W (T (h3Act m P f)) (h3Act m P (T f)))

/-- Transverse `z`-linear coefficient `b(q) = ∂_z H|_{Λ_0}` of an order-1 symbol `B`. -/
def h3CoeffB (B : F1ZSym) (q : H3ModQ) : ℂ :=
  h3SymTaylorCoeff 1 B 0 1 ![0, 0] q

/-- Transverse `ξ_i`-linear coefficient `v^i(q) = ∂_{ξ_i} H|_{Λ_0}` of an order-1 symbol `B`. -/
def h3CoeffV (B : F1ZSym) (i : Fin 2) (q : H3ModQ) : ℂ :=
  h3SymTaylorCoeff 1 B 0 0 (Pi.single i 1) q

/-- Base divergence `div_q v = ∂_{q¹} v¹ + ∂_{q²} v²` on `Λ_0`. -/
def h3DivV (B : F1ZSym) (q : H3ModQ) : ℂ :=
  h3ModDq 0 (fun qt => h3CoeffV B 0 qt.1) (q, 1) +
    h3ModDq 1 (fun qt => h3CoeffV B 1 qt.1) (q, 1)

/-- Tangent skew-adjoint order-1 operator predicate: analytic of order `1`, skew-adjoint
`B^* = -B`, and principal symbol vanishing on `Λ_0` (definitionally identical to `g2IsTangentSkewOp`). -/
def h3IsTangentSkewOp (U : Set F1PhasePt) (B : F1ZSym) : Prop :=
  f1ZIsAnalytic 1 U B ∧
  f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B) ∧
  ∀ pt ∈ U ∩ h3Lambda0Set, f1Principal 1 B pt = 0

/-- Half-form pullback `(U f)(q, t) = J(q) f(χ(q), λ(q) t)` along a tangent cone map. -/
def h3HalfFormPull (χ : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ) (f : H3ModPt → ℂ) : H3ModPt → ℂ :=
  fun qt => J qt.1 * f (χ qt.1, lam qt.1 * qt.2)

/-- `2 × 2` Jacobian matrix `∂χ / ∂q` of a map `χ : H3ModQ → H3ModQ`. -/
def h3JacQ (χ : H3ModQ → H3ModQ) (q : H3ModQ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => fderiv ℂ (fun x => χ x i) q (Pi.single j 1)

/-- Holomorphic tangent cone flow `(χ_a, χInv_a, λ_a, J_a)` for `B(a)` on nested open tubes
`V_0 ⊆ V_1 ⊆ V_2 ⊆ V_B` over a star-shaped open time disk `D_a` containing `0`
(definitionally identical to `g2IsTangentConeFlow`). -/
def h3IsTangentConeFlow (D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set H3ModQ)
    (B : ℂ → F1ZSym) (χ χInv : ℂ → H3ModQ → H3ModQ) (lam J : ℂ → H3ModQ → ℂ) : Prop :=
  IsOpen D_a ∧ (0 : ℂ) ∈ D_a ∧ (∀ a ∈ D_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_a) ∧
  IsOpen V_0 ∧ IsOpen V_1 ∧ IsOpen V_2 ∧ IsOpen V_B ∧
  V_0 ⊆ V_1 ∧ V_1 ⊆ V_2 ∧ V_2 ⊆ V_B ∧
  (∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × H3ModQ => χ aq.1 aq.2 i) (D_a ×ˢ V_B)) ∧
  (∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × H3ModQ => χInv aq.1 aq.2 i) (D_a ×ˢ V_B)) ∧
  AnalyticOnNhd ℂ (fun aq : ℂ × H3ModQ => lam aq.1 aq.2) (D_a ×ˢ V_B) ∧
  AnalyticOnNhd ℂ (fun aq : ℂ × H3ModQ => J aq.1 aq.2) (D_a ×ˢ V_B) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_0, χ a q ∈ V_1 ∧ χInv a q ∈ V_1) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_1, χ a q ∈ V_2 ∧ χInv a q ∈ V_2) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_2, χ a q ∈ V_B ∧ χInv a q ∈ V_B ∧
    χInv a (χ a q) = q ∧ χ a (χInv a q) = q) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_B, lam a q ≠ 0 ∧ J a q ≠ 0 ∧ (J a q) ^ 2 = (h3JacQ (χ a) q).det) ∧
  (∀ q ∈ V_B, χ 0 q = q ∧ lam 0 q = 1 ∧ J 0 q = 1) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_B,
    (∀ k : Fin 2,
      deriv (fun u => χ u q k) a =
        h3CoeffV (B a) 0 q * fderiv ℂ (fun x => χ a x k) q (Pi.single 0 1) +
        h3CoeffV (B a) 1 q * fderiv ℂ (fun x => χ a x k) q (Pi.single 1 1)) ∧
    deriv (fun u => lam u q) a =
      h3CoeffV (B a) 0 q * fderiv ℂ (lam a) q (Pi.single 0 1) +
      h3CoeffV (B a) 1 q * fderiv ℂ (lam a) q (Pi.single 1 1) -
      h3CoeffB (B a) q * lam a q ∧
    deriv (fun u => J u q) a =
      h3CoeffV (B a) 0 q * fderiv ℂ (J a) q (Pi.single 0 1) +
      h3CoeffV (B a) 1 q * fderiv ℂ (J a) q (Pi.single 1 1) +
      (1 / 2 : ℂ) * h3DivV (B a) q * J a q)

/-- Moving sky Legendrian graph `Λ_f = {z = f(q), ξ_k = -t ∂_{q^k} f(q), t ≠ 0}`. -/
def h3GraphSet (V : Set H3ModQ) (f : H3ModQ → ℂ) : Set F1PhasePt :=
  {pt | pt.2 0 ≠ 0 ∧ h3BaseQ pt ∈ V ∧
    pt.1 0 = f (h3BaseQ pt) ∧
    pt.2 1 = -pt.2 0 * h3ModDq 0 (fun qt => f qt.1) (h3BaseQ pt, 1) ∧
    pt.2 2 = -pt.2 0 * h3ModDq 1 (fun qt => f qt.1) (h3BaseQ pt, 1)}

/-- Classical cotangent graph flattener `(z, q; t, ξ) ↦ (z - f(q), q; t, ξ + t ∇f(q))`. -/
def h3FlattenPhase (f : H3ModQ → ℂ) (pt : F1PhasePt) : F1PhasePt :=
  let q := h3BaseQ pt
  (![pt.1 0 - f q, q 0, q 1],
   ![pt.2 0,
     pt.2 1 + pt.2 0 * h3ModDq 0 (fun qt => f qt.1) (q, 1),
     pt.2 2 + pt.2 0 * h3ModDq 1 (fun qt => f qt.1) (q, 1)])

/-- Exact skew order-1 flattening generator `A = -(∂_a f_a(q)) D_z` for a moving graph `z = f_a(q)`. -/
def h3FlattenGen (df_da : H3ModQ → ℂ) : F1ZSym :=
  f1OfDrop 1 (f1DropQ0 fun pt => -df_da (h3BaseQ pt) * pt.2 0)

/-! ### 2. Definition H.1: Independent Operator Domain `𝔒_Λ` -/

/-- Local order-indexed normal-form section `d ↦ m_d(q, t)` of a locally standard order-zero
simple module over a chart `q ∈ ℂ × ℂ`, `t ∈ ℂ^\times`. -/
abbrev OpModSec := ℤ → (ℂ × ℂ) → ℂ → ℂ

/-- Pointwise agreement of module sections on a domain `W ⊆ (ℂ × ℂ) × ℂ`. -/
def opModEqOn (W : Set ((ℂ × ℂ) × ℂ)) (m1 m2 : OpModSec) : Prop :=
  ∀ d : ℤ, ∀ x ∈ W, m1 d x.1 x.2 = m2 d x.1 x.2

/-- Order filtration `F_k` on local module sections. -/
def opModInFiltration (k : ℤ) (W : Set ((ℂ × ℂ) × ℂ)) (m : OpModSec) : Prop :=
  ∀ d : ℤ, k < d → ∀ x ∈ W, m d x.1 x.2 = 0

/-- Principal symbol `σ_k(m)` of a local module section at order `k`. -/
def opModPrincipal (k : ℤ) (m : OpModSec) (q : ℂ × ℂ) (t : ℂ) : ℂ :=
  m k q t

/-- Pointwise sum of local module sections. -/
def opModAdd (m1 m2 : OpModSec) : OpModSec :=
  fun d q t => m1 d q t + m2 d q t

/-- Complex scalar multiple of a local module section. -/
def opModSmul (c : ℂ) (m : OpModSec) : OpModSec :=
  fun d q t => c * m d q t

/-- Standard order-zero cyclic generator `u_0` of the local model `ℳ_0`. -/
def opModGen0 : OpModSec :=
  fun d _ _ => if d = 0 then 1 else 0

/-- Embed a drop-indexed `ℳ_0` normal form of order `d` into `OpModSec`. -/
def opModOfH3Form (d : ℤ) (f : H3ModForm) : OpModSec :=
  fun k q t => if k ≤ d then f (d - k).toNat ![q.1, q.2] t else 0

/-- Read an `OpModSec` of order `≤ d` as a drop-indexed `ℳ_0` normal form. -/
def opModToH3Form (d : ℤ) (m : OpModSec) : H3ModForm :=
  fun r q t => m (d - (r : ℤ)) (q 0, q 1) t

/-- Standard `ℳ_0` operator action on `OpModSec` of order `≤ d`. -/
def opStdModAct (m d : ℤ) (P : F1ZSym) (v : OpModSec) : OpModSec :=
  opModOfH3Form (m + d) (h3Act m P (opModToH3Form d v))

/-- Classical principal-symbol pullback `E_{ij}(f)(q) = f(Φ_{ij}^#(q))` induced by a contact
atlas `(phiY, cY)` via `f1ContactSymplect`. -/
def opClassicalSymbolMap {ι : Type}
    (phiY : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (cY : ι → ι → (Fin 5 → ℂ) → ℂ)
    (i j : ι) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => f (f1ContactSymplect (phiY i j) (cY i j) q)

/-- Jointly holomorphic, homogeneous formal-analytic family of `ℤ`-graded symbols of order `≤ m`
on `Ω × U` (definitionally identical to `f4FamilyIsFormalAnalytic`). -/
def h2FamilyIsFormalAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym) : Prop :=
  IsOpen Ω ∧ IsOpen U ∧ f1IsConic U ∧
  (∀ μ ∈ Ω, f1InFiltration m U (P μ)) ∧
  (∀ r : ℕ,
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 (m - r) x.2.1 x.2.2) (Ω ×ˢ U) ∧
    ∀ μ ∈ Ω, f1IsHomog (m - r) U (f1ZPiece (P μ) (m - r)))

/-- Jointly analytic family of `ℤ`-graded symbols of order `≤ m` on `Ω × U` with uniform
Gevrey-1 factorial bounds on all compact product subsets `S × K ⊆ Ω × U`
(definitionally identical to `f4FamilyIsAnalytic`). -/
def h2FamilyIsAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym) : Prop :=
  h2FamilyIsFormalAnalytic m Ω U P ∧
  ∀ (S : Set E) (K : Set F1PhasePt), IsCompact S → S ⊆ Ω → IsCompact K → K ⊆ U →
    ∃ M A : ℝ, f1DropHasUniformGevrey S K (fun μ => f1ToDrop m (P μ)) M A

/-- Raw data tuple of an independently admitted operator object `O` of `𝔒_Λ` (Definition H.1,
manuscript L4546–4570). Contains strictly local half-density operator algebroid data, separated
contact germ and intrinsic `𝒰₁`-torsor `u1Torsor` (with affine log `u1Shift`), compact Legendrian
characteristic with derived 4D support family and optical root pair `(e0, beta0)`, and locally
standard order-zero simple module family with 4-chart relative half-canonical root `R^2 = K_{F/S}`,
canonical-line comparison `K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}`, and whole-parameter cone local system
& framing on `𝒬̂`. No metric, rank-6 tractor bundle, Einstein equation, or dual-twistor input. -/
structure IndependentOperatorTuple (ι : Type) where
  UOp : ι → Set F1PhasePt
  OOp : ι → ι → Set F1PhasePt
  O3Op : ι → ι → ι → Set F1PhasePt
  O4Op : ι → ι → ι → ι → Set F1PhasePt
  phiOp : ι → ι → F1ZSym → F1ZSym
  COp : ι → ι → ι → F1ZSym
  UY : ι → Set (Fin 5 → ℂ)
  OY : ι → ι → Set (Fin 5 → ℂ)
  phiY : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)
  alphaY : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)
  cY : ι → ι → (Fin 5 → ℂ) → ℂ
  u1Torsor : ι → ι → F1ZSym
  u1Shift : ι → ι → (Fin 5 → ℂ) → ℂ
  Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)
  tau : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ
  e0 : ℂ
  beta0 : ℂ
  modPatch : ι → P1P1Chart
  modDom : MPt → ι → Set ((ℂ × ℂ) × ℂ)
  modAct : MPt → ι → F1ZSym → OpModSec → OpModSec
  tauMod : MPt → ι → ι → OpModSec → OpModSec
  rootTrans : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ
  rootSquareId : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ
  baseCanonFactor : ι → ι → MPt → ℂ
  totalCanonCocycle : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ
  coneLocSys : MPt → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ
  coneFrame : MPt → ℂ
  skyFrame : MPt → ι → ℂ × ℂ → ℂ

/-- Forgetful map `F : 𝔒_Λ → ℭ_Λ` reading the separated contact germ, derived 4D support family,
intrinsic `𝒰₁`-torsor affine shifts, lifted skies, and optical root pair from an operator tuple. -/
def opToCalibratedAffine {ι : Type} (O : IndependentOperatorTuple ι) :
    CalibratedAffineTuple ι where
  U := O.UY
  O := O.OY
  phi := O.phiY
  alpha := O.alphaY
  c := O.cY
  Q := O.Q
  a := O.u1Shift
  tau := O.tau
  e0 := O.e0
  beta0 := O.beta0

/-- Pairwise module overlap domain on chart `i` over sky parameter `x` for `tauMod x i j`:
conic sky points `(q, t)` in `O.modDom x i` (in patch `σ = O.modPatch i`) covered by both charts
`i` and `j`, with phase-space lift in `O.OOp i j` and well-defined `τ = O.modPatch j` coordinates
in `O.modDom x j`. -/
def opModDomOv {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i j : ι) :
    Set ((ℂ × ℂ) × ℂ) :=
  let σ := O.modPatch i
  let τ := O.modPatch j
  {pt ∈ O.modDom x i |
    (σ.1 ≠ τ.1 → pt.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → pt.1.2 ≠ 0) ∧
    AtlasInChart O.OY (O.Q x σ.1 σ.2 pt.1) i ∧
    AtlasInChart O.OY (O.Q x σ.1 σ.2 pt.1) j ∧
    f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2 ∈ O.OOp i j ∧
    (p1p1Coord σ τ pt.1, pt.2) ∈ O.modDom x j}

/-- Triple module overlap domain on chart `i` over sky parameter `x` for the associator descent
equation `tauMod x i j (tauMod x j k v) = modAct x i (COp i j k) (tauMod x i k v)`. -/
def opModDom3 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i j k : ι) :
    Set ((ℂ × ℂ) × ℂ) :=
  let σ := O.modPatch i
  let τ := O.modPatch j
  let υ := O.modPatch k
  {pt ∈ opModDomOv O x i j ∩ opModDomOv O x i k |
    (σ.1 ≠ υ.1 → pt.1.1 ≠ 0) ∧ (σ.2 ≠ υ.2 → pt.1.2 ≠ 0) ∧
    (τ.1 ≠ υ.1 → (p1p1Coord σ τ pt.1).1 ≠ 0) ∧ (τ.2 ≠ υ.2 → (p1p1Coord σ τ pt.1).2 ≠ 0) ∧
    AtlasInChart O.OY (O.Q x σ.1 σ.2 pt.1) k ∧
    f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2 ∈ O.O3Op i j k ∧
    (p1p1Coord σ τ pt.1, pt.2) ∈ opModDomOv O x j k}

/-- Fiberwise locally standard order-zero simple module predicate at sky parameter `x : MPt`:
non-empty conic patch-aligned sky-covering `O.modDom x`, full `ℰ`-module action `O.modAct x`
locally isomorphic to `ℳ_0` via a homogeneous contact symplectomorphism `φ_st` carrying `Λ_0`
onto the lift of `O.Q x`, invertible `ℂ`-linear filtered `phiOp`-semilinear descent `O.tauMod x`
on `opModDomOv O x` with exact degree-0 symbol `O.rootTrans i j x` and triple law on
`opModDom3 O x`, and chart-indexed local sky half-form frame `O.skyFrame x : 𝓛⁻¹|_{Q_x} ≃ R_x`. -/
def OpIsLocallyStandardModuleAt {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) : Prop :=
  (∀ i, IsOpen (O.modDom x i) ∧
    (∀ pt ∈ O.modDom x i, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ O.modDom x i)) ∧
  (∀ (i : ι) (q : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i →
    (q, t) ∈ O.modDom x i) ∧
  (∀ (ab1 ab2 : Bool) (q : ℂ × ℂ),
    ∃ i : ι,
      let τ := O.modPatch i
      (ab1 ≠ τ.1 → q.1 ≠ 0) ∧ (ab2 ≠ τ.2 → q.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ q)) i) ∧
  (∀ i P1 P2 m1 m2, f1ZEqOn (O.UOp i) P1 P2 → opModEqOn (O.modDom x i) m1 m2 →
    opModEqOn (O.modDom x i) (O.modAct x i P1 m1) (O.modAct x i P2 m2)) ∧
  (∀ i (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) P1 P2 m1 m2,
    IsOpen U → U ⊆ O.UOp i → W ⊆ O.modDom x i →
    (∀ pt ∈ W, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i ∧
      f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ U) →
    f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
    opModEqOn W (O.modAct x i P1 m1) (O.modAct x i P2 m2)) ∧
  (∀ i m, opModEqOn (O.modDom x i) (O.modAct x i f1ZOne m) m) ∧
  (∀ i m1 m2 P Q v, f1ZIsAnalytic m1 (O.UOp i) P → f1ZIsAnalytic m2 (O.UOp i) Q →
    opModEqOn (O.modDom x i)
      (O.modAct x i (f1ZProd m1 m2 P Q) v)
      (O.modAct x i P (O.modAct x i Q v))) ∧
  (∀ i P1 P2 v,
    opModEqOn (O.modDom x i) (O.modAct x i (f1ZAdd P1 P2) v)
      (opModAdd (O.modAct x i P1 v) (O.modAct x i P2 v))) ∧
  (∀ i (c : ℂ) P v,
    opModEqOn (O.modDom x i) (O.modAct x i (f1ZSmul c P) v)
      (opModSmul c (O.modAct x i P v))) ∧
  (∀ i P m1 m2,
    opModEqOn (O.modDom x i) (O.modAct x i P (opModAdd m1 m2))
      (opModAdd (O.modAct x i P m1) (O.modAct x i P m2))) ∧
  (∀ i (c : ℂ) P v,
    opModEqOn (O.modDom x i) (O.modAct x i P (opModSmul c v)) (opModSmul c (O.modAct x i P v))) ∧
  (∀ i (m k : ℤ) P v, f1ZIsAnalytic m (O.UOp i) P → opModInFiltration k (O.modDom x i) v →
    opModInFiltration (m + k) (O.modDom x i) (O.modAct x i P v)) ∧
  (∀ i (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) P v,
    IsOpen U → U ⊆ O.UOp i → W ⊆ O.modDom x i →
    (∀ pt ∈ W, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i ∧
      f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ U) →
    f1ZIsAnalytic 0 U P → f1FirstUnitClass U P →
    opModInFiltration 0 W v →
    ∀ pt ∈ W, opModPrincipal 0 (O.modAct x i P v) pt.1 pt.2 = opModPrincipal 0 v pt.1 pt.2) ∧
  -- Local isomorphism to the standard order-zero simple module ℳ_0 supported on Q_x via a
  -- homogeneous contact symplectomorphism φ_st carrying h3Lambda0Set onto the lift of O.Q x.
  (∀ i, ∃ (V : Set H3ModQ) (rZ rTheta : ℝ) (φ_st : F1PhasePt → F1PhasePt)
      (straight : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec),
      IsOpen V ∧ 0 < rZ ∧ 0 < rTheta ∧
      (∀ pt ∈ O.modDom x i, (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) ∧
      AnalyticOnNhd ℂ φ_st (h3Tube V rZ rTheta) ∧
      Set.MapsTo φ_st (h3Tube V rZ rTheta) (O.UOp i) ∧
      (∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
        φ_st (q.1, c • q.2) = ((φ_st q).1, c • (φ_st q).2)) ∧
      (∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (φ_st q).2 a * (fderiv ℂ φ_st q v).1 a =
          ∑ a : Fin 3, q.2 a * v.1 a) ∧
      (∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i →
        ∃ t' : ℂ, t' ≠ 0 ∧
          φ_st q = f1ContactToPhase
            (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') ∧
      f1IsLocalOpMap (O.UOp i) (h3Tube V rZ rTheta) straight (fun f q => f (φ_st q)) ∧
      (∀ m1 m2, opModEqOn (O.modDom x i) m1 m2 →
        opModEqOn (O.modDom x i) (iso m1) (iso m2) ∧
        opModEqOn (O.modDom x i) (isoInv m1) (isoInv m2)) ∧
      (∀ m1 m2,
        opModEqOn (O.modDom x i) (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
        opModEqOn (O.modDom x i) (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
      (∀ (c : ℂ) v,
        opModEqOn (O.modDom x i) (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
        opModEqOn (O.modDom x i) (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
      (∀ (k : ℤ) v, opModInFiltration k (O.modDom x i) v →
        opModInFiltration k (O.modDom x i) (iso v) ∧
        opModInFiltration k (O.modDom x i) (isoInv v)) ∧
      (∀ v, opModEqOn (O.modDom x i) (isoInv (iso v)) v ∧
        opModEqOn (O.modDom x i) (iso (isoInv v)) v) ∧
      (∀ (m d : ℤ) P v, f1ZIsAnalytic m (O.UOp i) P → opModInFiltration d (O.modDom x i) v →
        opModEqOn (O.modDom x i) (iso (O.modAct x i P v))
          (opStdModAct m d (straight P) (iso v)))) ∧
  -- Invertible ℂ-linear filtered phiOp-semilinear module descent tauMod x on proper overlap domains.
  (∀ i j m1 m2, opModEqOn (opModDomOv O x j i) m1 m2 →
    opModEqOn (opModDomOv O x i j) (O.tauMod x i j m1) (O.tauMod x i j m2)) ∧
  (∀ i j m1 m2,
    opModEqOn (opModDomOv O x i j) (O.tauMod x i j (opModAdd m1 m2))
      (opModAdd (O.tauMod x i j m1) (O.tauMod x i j m2))) ∧
  (∀ i j (c : ℂ) v,
    opModEqOn (opModDomOv O x i j) (O.tauMod x i j (opModSmul c v)) (opModSmul c (O.tauMod x i j v))) ∧
  (∀ i j k v, opModInFiltration k (opModDomOv O x j i) v →
    opModInFiltration k (opModDomOv O x i j) (O.tauMod x i j v)) ∧
  (∀ i j, ∃ inv : OpModSec → OpModSec,
    (∀ m1 m2, opModEqOn (opModDomOv O x i j) m1 m2 → opModEqOn (opModDomOv O x j i) (inv m1) (inv m2)) ∧
    (∀ m1 m2, opModEqOn (opModDomOv O x j i) (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
    (∀ (c : ℂ) v, opModEqOn (opModDomOv O x j i) (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
    (∀ k v, opModInFiltration k (opModDomOv O x i j) v → opModInFiltration k (opModDomOv O x j i) (inv v)) ∧
    (∀ v, opModEqOn (opModDomOv O x j i) (inv (O.tauMod x i j v)) v) ∧
    (∀ v, opModEqOn (opModDomOv O x i j) (O.tauMod x i j (inv v)) v)) ∧
  (∀ i j m P v, f1ZIsAnalytic m (O.UOp j) P →
    opModEqOn (opModDomOv O x i j)
      (O.tauMod x i j (O.modAct x j P v))
      (O.modAct x i (O.phiOp i j P) (O.tauMod x i j v))) ∧
  (∀ i v, opModEqOn (O.modDom x i) (O.tauMod x i i v) v) ∧
  (∀ i j k v,
    opModEqOn (opModDom3 O x i j k)
      (O.tauMod x i j (O.tauMod x j k v))
      (O.modAct x i (O.COp i j k) (O.tauMod x i k v))) ∧
  (∀ i j (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O x i j →
    opModPrincipal 0 (O.tauMod x i j opModGen0) q t =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 q) ∧
  -- Chart-indexed local sky half-form frame `skyFrame x : 𝓛⁻¹|_{Q_x} ≃ R_x`, holomorphic and
  -- nowhere-vanishing on each `modDom x i`, transforming by `cY i j * skyFrame x i = rootTrans i j x * skyFrame x j`.
  (∀ i, ∀ pt ∈ O.modDom x i, AnalyticAt ℂ (O.skyFrame x i) pt.1 ∧ O.skyFrame x i pt.1 ≠ 0) ∧
  (∀ i j, ∀ pt ∈ opModDomOv O x i j,
    let σ := O.modPatch i
    let τ := O.modPatch j
    O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 =
      O.rootTrans i j x σ.1 σ.2 pt.1 * O.skyFrame x j (p1p1Coord σ τ pt.1))

/-- Locally standard order-zero simple module family predicate for an independent operator object
over an open neighborhood `W ∈ 𝓝 (0 : MPt)`: fiberwise locally standard simple module family
`OpIsLocallyStandardModuleAt O x` on `Q_x` for all `x ∈ W`, joint holomorphy of `skyFrame`,
4-chart relative half-canonical root `R^2 = K_{F/S}` with canonical-line comparison
`K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}` (`eq:gg-module-relative-canonical-base`), and whole-parameter
holomorphic cone local system & nonzero framing on `𝒬̂`. -/
def OpIsLocallyStandardModule {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧
    (∀ x ∈ W, OpIsLocallyStandardModuleAt O x) ∧
    (∀ i, ∀ x ∈ W, ∀ pt ∈ O.modDom x i,
      AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
    (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
      O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
      (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
      O.totalCanonCocycle i j x ab1 ab2 p =
        O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
    (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
      O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
    (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
      O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
      O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
        O.rootSquareId i k x ab1 ab2 p) ∧
    (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ W →
      (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
      AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
      O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
      O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
    (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) W ∧
      ∀ x ∈ W, O.baseCanonFactor i j x ≠ 0) ∧
    (∀ i, ∀ x ∈ W, O.baseCanonFactor i i x = 1) ∧
    (∀ i j k, ∀ x ∈ W,
      O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
    (∀ x ∈ W, f1IsConeLocalSystem (O.coneLocSys x)) ∧
    (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
      AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) W) ∧
    AnalyticOnNhd ℂ O.coneFrame W ∧
    (∀ x ∈ W, O.coneFrame x ≠ 0) ∧
    (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
      (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) W) ∧
      ∀ x ∈ W, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x)

/-- Uniform Gevrey-1 factorial bounds on operator coordinate images, together with
strictly positive upper and lower root and cone-frame margins (Definition H.1, L4565). -/
def OpHasSymbolAndRootMargins {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  (∀ i j, ∀ K : Set F1PhasePt, IsCompact K → K ⊆ O.OOp i j →
    ∃ M A : ℝ,
      (∀ a : Fin 3, f1DropHasGevrey K (f1ToDrop 0 (O.phiOp i j (f1ZCoordY a))) M A) ∧
      (∀ a : Fin 3, f1DropHasGevrey K (f1ToDrop 1 (O.phiOp i j (f1ZCoordP a))) M A)) ∧
  ∃ W ∈ 𝓝 (0 : MPt), ∃ rLo rHi fLo fHi : ℝ,
    0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧
    (∀ x ∈ W, fLo ≤ ‖O.coneFrame x‖ ∧ ‖O.coneFrame x‖ ≤ fHi) ∧
    (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      rLo ≤ ‖O.rootTrans i j x ab1 ab2 p‖ ∧ ‖O.rootTrans i j x ab1 ab2 p‖ ≤ rHi)

/-- Independent admission predicate for an operator object `O` of `𝔒_Λ` (Definition H.1,
manuscript L4546–4570). Inputs NO metric, NO rank-6 tractor bundle, NO Einstein equation,
and NO dual-twistor class; forbids empty phase-space or module domains and ties `u1Torsor`
directly to `(phiOp, u1Shift)`. -/
def IsIndependentOperatorObject {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι) : Prop :=
  f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    (opClassicalSymbolMap O.phiY O.cY) ∧
  (∀ i, O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i)) ∧
  (∀ i j, Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.UOp j)) ∧
  -- Phase-space sky coverage of the symplectization lift of O.Q x near 0 (forbids empty domains).
  (∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
    (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
    (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
    (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
  -- Intrinsic 𝒰₁-torsor cocycle linked directly to phiOp and affine shift u1Shift.
  (∀ i j,
    f1ZIsAnalytic 0 (O.OOp i j) (O.u1Torsor i j) ∧
    f1FirstUnitClass (O.OOp i j) (O.u1Torsor i j) ∧
    ∀ q ∈ O.OOp i j,
      f1UnitLog (O.u1Torsor i j) q =
        O.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift i j (f1PhaseToContact q)) ∧
  (∀ i, f1ModFNeg2 (O.OOp i i) (O.u1Torsor i i) f1ZOne) ∧
  (∀ i j k,
    f1ModFNeg2 (O.O3Op i j k) (O.u1Torsor i k)
      (f1ZProd 0 0 (O.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j))) ∧
  IsCalibratedAffineObject Lam (opToCalibratedAffine O) ∧
  OpIsLocallyStandardModule O ∧
  OpHasSymbolAndRootMargins O

/-- Bounded holomorphic family of independently admitted operator objects over a `GenerationInput k`
with conditioned finite-diagram margins (`D_2_1_conditioned_diagram_v1`) explicitly tied to `O`,
joint holomorphy in `(p, eps)`, uniform Gevrey-1 coordinate-image bounds, uniform root/frame
margins, and D.7–D.9 intrinsic incidence & projective-extension inverse margins (Definition H.1, L4565). -/
def IsOpBoundedFamily {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin : ℝ) (D : ConditionedDiagramData k V E U C)
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι) : Prop :=
  let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  IsConditionedFiniteDiagram a Tin D ∧
  (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
    IsIndependentOperatorObject (a.label p) (O p eps)) ∧
  -- Direct non-vacuous structural linkage of ConditionedDiagramData D to the operator family O.
  (∃ (chartVert : ι → V) (overlapEdge : ι → ι → Option E)
      (multUnit : ι → ι → Option U) (frameUnit : U),
      (∀ i, (D.parent (chartVert i)).Nonempty ∧
        ∃ hdim : D.dim (chartVert i) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            ∀ y : Fin (D.dim (chartVert i)) → ℂ, y ∈ D.parent (chartVert i) →
              (fun r : Fin 5 => y (r.cast hdim.symm)) ∈ (O p eps).UY i) ∧
      (∀ i j,
        (∃ p ∈ a.base, ∃ eps ∈ Metric.ball (0 : ℂ) Tin, ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasInChart (O p eps).OY ((O p eps).Q 0 ab1 ab2 z) i ∧
          AtlasInChart (O p eps).OY ((O p eps).Q 0 ab1 ab2 z) j) →
        (overlapEdge i j).isSome ∧ (multUnit i j).isSome) ∧
      (∀ i j e, overlapEdge i j = some e →
        (D.parent (D.src e)).Nonempty ∧ (D.parent (D.tgt e)).Nonempty ∧
        ∃ hsrc : D.dim (D.src e) = 5, ∃ htgt : D.dim (D.tgt e) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            (∀ y : Fin (D.dim (D.src e)) → ℂ, y ∈ D.parent (D.src e) →
              (fun r : Fin 5 => y (r.cast hsrc.symm)) ∈ (O p eps).OY i j ∧
              (fun r : Fin 5 => D.edgeMap e p eps y (r.cast htgt.symm)) =
                (O p eps).phiY i j (fun r : Fin 5 => y (r.cast hsrc.symm))) ∧
            (∀ w : Fin (D.dim (D.tgt e)) → ℂ, w ∈ D.parent (D.tgt e) →
              (fun r : Fin 5 => w (r.cast htgt.symm)) ∈ (O p eps).OY j i)) ∧
      (∀ i j u, multUnit i j = some u →
        D.unitKind u = .contactMultiplier ∧ (D.parent (D.unitVertex u)).Nonempty ∧
        ∃ hdim : D.dim (D.unitVertex u) = 5,
          ∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
            ∀ y : Fin (D.dim (D.unitVertex u)) → ℂ, y ∈ D.parent (D.unitVertex u) →
              (fun r : Fin 5 => y (r.cast hdim.symm)) ∈ (O p eps).OY i j ∧
              D.unitVal u p eps y = (O p eps).cY i j (fun r : Fin 5 => y (r.cast hdim.symm))) ∧
      D.unitKind frameUnit = .frameCoefficient ∧
      (D.parent (D.unitVertex frameUnit)).Nonempty ∧
      (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin,
        ∀ z ∈ D.parent (D.unitVertex frameUnit), D.unitVal frameUnit p eps z = (O p eps).coneFrame 0)) ∧
  -- Joint holomorphy and uniform Gevrey-1 bounds for operator coordinate images.
  (∀ i j (U_com : Set F1PhasePt), IsOpen U_com → f1IsConic U_com →
    (∀ p ∈ a.base, ∀ eps ∈ Metric.ball (0 : ℂ) Tin, U_com ⊆ (O p eps).OOp i j) →
    (∀ c : Fin 3,
      h2FamilyIsAnalytic 0 Ω U_com (fun z => (O z.1 z.2).phiOp i j (f1ZCoordY c))) ∧
    (∀ c : Fin 3,
      h2FamilyIsAnalytic 1 Ω U_com (fun z => (O z.1 z.2).phiOp i j (f1ZCoordP c)))) ∧
  (∀ i j, ∀ K : Set F1PhasePt, IsCompact K →
    (∀ p ∈ a.retained, ∀ eps ∈ Metric.closedBall (0 : ℂ) 1, K ⊆ (O p eps).OOp i j) →
    ∃ M A : ℝ,
      (∀ c : Fin 3,
        f1DropHasUniformGevrey (a.retained ×ˢ Metric.closedBall (0 : ℂ) 1) K
          (fun z => f1ToDrop 0 ((O z.1 z.2).phiOp i j (f1ZCoordY c))) M A) ∧
      (∀ c : Fin 3,
        f1DropHasUniformGevrey (a.retained ×ˢ Metric.closedBall (0 : ℂ) 1) K
          (fun z => f1ToDrop 1 ((O z.1 z.2).phiOp i j (f1ZCoordP c))) M A)) ∧
  -- Uniform root, frame, and D.7-D.9 incidence vertical-derivative margins.
  ∃ W ∈ 𝓝 (0 : MPt), ∃ rLo rHi fLo fHi mInc : ℝ,
    0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧ 0 < mInc ∧
    (∀ p ∈ a.retained, ∀ eps ∈ Metric.closedBall (0 : ℂ) 1,
      (∀ x ∈ W, fLo ≤ ‖(O p eps).coneFrame x‖ ∧ ‖(O p eps).coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) i →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) j →
        rLo ≤ ‖(O p eps).rootTrans i j x ab1 ab2 w‖ ∧
        ‖(O p eps).rootTrans i j x ab1 ab2 w‖ ≤ rHi) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ w : ℂ × ℂ, ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        AtlasInChart (O p eps).OY ((O p eps).Q x ab1 ab2 w) i →
        ∀ (v : MPt) (dw : ℂ × ℂ), ‖(v, dw)‖ = 1 →
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            atlasCoord (O p eps).phiY ((O p eps).Q y.1 ab1 ab2 y.2) i) (x, w) (v, dw) = 0 →
          mInc ≤ ‖fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
            (O p eps).tau y.1 ab1 ab2 y.2 i) (x, w) (v, dw)‖))

/-- Finite-refinement restriction equivalence between operator presentations `O` and `O'` via
index map `ref : κ → ι` (`[Fintype κ]`): restricts all charts, overlaps, algebra maps, associators,
`𝒰₁`-torsor cochains, lifted skies `Q x` and `tau x` near `0`, phase-space sky coverage, module
actions & descent maps, 4-chart root/canonical cocycles, and calibrated frames together
(Definition H.1, L4557). -/
def IsOpFiniteRefinement {ι κ : Type} [Fintype κ]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple κ) (ref : κ → ι) : Prop :=
  (∀ a, O'.modPatch a = O.modPatch (ref a) ∧
    O'.UY a ⊆ O.UY (ref a) ∧ O'.UOp a ⊆ O.UOp (ref a)) ∧
  (∀ a b, O'.OY a b ⊆ O.OY (ref a) (ref b) ∧ O'.OOp a b ⊆ O.OOp (ref a) (ref b)) ∧
  (∀ a b c, O'.O3Op a b c ⊆ O.O3Op (ref a) (ref b) (ref c)) ∧
  (∀ a b c d, O'.O4Op a b c d ⊆ O.O4Op (ref a) (ref b) (ref c) (ref d)) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧
      AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
    (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
      AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
      O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a))) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
      f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
    (∀ a b : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
      AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
      f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b)) ∧
  (∀ a b, ∀ y ∈ O'.OY a b,
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧
    O'.cY a b y = O.cY (ref a) (ref b) y ∧
    O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y) ∧
  (∀ a, ∀ y ∈ O'.UY a, O'.alphaY a y = O.alphaY (ref a) y) ∧
  (∀ a b, f1ZEqOn (O'.OOp a b) (O'.u1Torsor a b) (O.u1Torsor (ref a) (ref b))) ∧
  (∀ a b m P, f1ZIsAnalytic m (O.UOp (ref b)) P →
    f1ZEqOn (O'.OOp a b) (O'.phiOp a b P) (O.phiOp (ref a) (ref b) P)) ∧
  (∀ a b c, f1ZEqOn (O'.O3Op a b c) (O'.COp a b c) (O.COp (ref a) (ref b) (ref c))) ∧
  (∀ᶠ x in 𝓝 (0 : MPt),
    (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
    (∀ a P v, opModEqOn (O'.modDom x a) (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
    (∀ a b v, opModEqOn (opModDomOv O' x a b) (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
    (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q)) ∧
  (∀ a b x ab1 ab2 p, O'.rootTrans a b x ab1 ab2 p = O.rootTrans (ref a) (ref b) x ab1 ab2 p) ∧
  (∀ a b x ab1 ab2 p,
    O'.rootSquareId a b x ab1 ab2 p = O.rootSquareId (ref a) (ref b) x ab1 ab2 p) ∧
  (∀ a b x, O'.baseCanonFactor a b x = O.baseCanonFactor (ref a) (ref b) x) ∧
  (∀ a b x ab1 ab2 p,
    O'.totalCanonCocycle a b x ab1 ab2 p = O.totalCanonCocycle (ref a) (ref b) x ab1 ab2 p) ∧
  O'.e0 = O.e0 ∧ O'.beta0 = O.beta0 ∧
  O'.coneLocSys = O.coneLocSys ∧ O'.coneFrame = O.coneFrame

/-- Data of a physical operator comparison `(affHom, spin, kOp, TOp, FMod)` from `O1` to `O2`
(Definition H.1, L4567; Theorem H.4, L4729–4746), retaining an explicit full spin lift
`spin ∈ SL_2 × SL_2`. -/
structure OpPhysicalComparison (ι κ : Type) where
  affHom : CalibratedAffineHom ι κ
  spin : FullSpinGroup.Spin
  kOp : ι → κ → F1ZSym → F1ZSym
  TOp : ι → ι → κ → κ → F1ZSym
  FMod : ι → κ → OpModSec → OpModSec

/-- Phase-space inverse-pullback map `(K^{-1})^\#(q)` corresponding to a calibrated affine
comparison `h` from chart `i` of `O1` to chart `j` of the target. -/
def opCompPhaseMap {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) : F1PhasePt :=
  let y' := f1PhaseToContact q
  let y := atlasCoord O1.phiY (h.fInv (j, y')) i
  f1ContactToPhase y (h.unit i j y * q.2 0)

/-- Classical inverse-pullback symbol map `(K^{-1})^*` along a calibrated affine comparison `h`
from chart `i` of `O1` to chart `j` of the target. -/
def opCompSymbolMap {ι κ : Type}
    (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ)
    (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => f (opCompPhaseMap O1 h i j q)

/-- Proper chartwise target phase-space domain `Dtgt` for `kOp i j`. -/
def opCompDtgt {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ O2.UOp j |
    f1PhaseToContact q ∈ h.Vtgt j ∧
    AtlasInChart O1.OY (h.fInv (j, f1PhaseToContact q)) i ∧
    opCompPhaseMap O1 h i j q ∈ O1.UOp i}

/-- Proper pairwise overlap domain `Dov` for `TOp i1 i2 j1 j2`, constraining BOTH `(i1, j1)` and
`(i2, j2)` so `O1.phiOp i1 i2` and `O2.phiOp j1 j2` are strictly evaluated inside their domains. -/
def opCompDov {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i1 i2 : ι) (j1 j2 : κ) : Set F1PhasePt :=
  {q ∈ O2.OOp j1 j2 |
    let y1' := f1PhaseToContact q
    let y2' := O2.phiY j1 j2 y1'
    y1' ∈ h.Vtgt j1 ∧ y2' ∈ h.Vtgt j2 ∧
    AtlasInChart O1.OY (h.fInv (j1, y1')) i1 ∧
    AtlasInChart O1.OY (h.fInv (j2, y2')) i2 ∧
    opCompPhaseMap O1 h i1 j1 q ∈ O1.OOp i1 i2 ∧
    opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) ∈ O1.UOp i2}

/-- Proper triple overlap domain `D3` for the associator descent equation on `(i1, i2, i3; j1, j2, j3)`. -/
def opCompD3 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i1 i2 i3 : ι) (j1 j2 j3 : κ) : Set F1PhasePt :=
  {q ∈ O2.O3Op j1 j2 j3 |
    let y1' := f1PhaseToContact q
    let y2' := O2.phiY j1 j2 y1'
    let y3' := O2.phiY j1 j3 y1'
    y1' ∈ h.Vtgt j1 ∧ y2' ∈ h.Vtgt j2 ∧ y3' ∈ h.Vtgt j3 ∧
    AtlasInChart O1.OY (h.fInv (j1, y1')) i1 ∧
    AtlasInChart O1.OY (h.fInv (j2, y2')) i2 ∧
    AtlasInChart O1.OY (h.fInv (j3, y3')) i3 ∧
    opCompPhaseMap O1 h i1 j1 q ∈ O1.O3Op i1 i2 i3}

/-- Proper chartwise target module domain `Dmod_tgt ⊆ O2.modDom (h.base 0) j` for `FMod i j` along `h`,
where `(q', t') ∈ O2.modDom (h.base 0) j` corresponds to a target sky point `O2.Q (h.base 0)` in chart `j`
whose lift lies in `opCompDtgt O1 O2 h i j`. -/
def opCompModDtgt {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let τ := O2.modPatch j
  {pt ∈ O2.modDom (h.base 0) j |
    let p' := O2.Q (h.base 0) τ.1 τ.2 pt.1
    AtlasInChart O2.OY p' j ∧
    f1ContactToPhase (atlasCoord O2.phiY p' j) pt.2 ∈ opCompDtgt O1 O2 h i j}

/-- Proper chartwise source module domain `Dmod_src ⊆ O1.modDom 0 i` for `FMod i j` along `h`,
where `(q, t) ∈ O1.modDom 0 i` corresponds to a central sky point `O1.Q 0` in chart `i` mapping
into chart `j` with target lift in `opCompDtgt O1 O2 h i j`. -/
def opCompModDsrc {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let σ := O1.modPatch i
  {pt ∈ O1.modDom 0 i |
    let p := O1.Q 0 σ.1 σ.2 pt.1
    AtlasInChart O1.OY p i ∧
    let y := atlasCoord O1.phiY p i
    y ∈ h.Vsrc i ∧
    AtlasInChart O2.OY (h.f (i, y)) j ∧
    f1ContactToPhase (atlasCoord O2.phiY (h.f (i, y)) j) ((h.unit i j y)⁻¹ * pt.2) ∈
      opCompDtgt O1 O2 h i j}

/-- Proper pairwise overlap module domain `Dmod_ov ⊆ O2.modDom j1` for the module overlap
descent equation `F_{i1,j1} ∘ τ^s_{i1,i2} = T_{i1,i2,j1,j2} · τ^t_{j1,j2} ∘ F_{i2,j2}`. -/
def opCompModDov {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i1 i2 : ι) (j1 j2 : κ) : Set ((ℂ × ℂ) × ℂ) :=
  let τ1 := O2.modPatch j1
  let τ2 := O2.modPatch j2
  {x ∈ opCompModDtgt O1 O2 h i1 j1 |
    let p' := O2.Q (h.base 0) τ1.1 τ1.2 x.1
    (τ1.1 ≠ τ2.1 → x.1.1 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → x.1.2 ≠ 0) ∧
    AtlasInChart O2.OY p' j2 ∧
    (p1p1Coord τ1 τ2 x.1, x.2) ∈ opCompModDtgt O1 O2 h i2 j2 ∧
    f1ContactToPhase (atlasCoord O2.phiY p' j1) x.2 ∈ opCompDov O1 O2 h i1 i2 j1 j2}

/-- Predicate that `comp : OpPhysicalComparison ι κ` is a valid physical operator comparison from
`O1` to `O2` relative to target normal-chart radial frame data `(rho2, E2, phi2, psi2)`:
- underlying `(affHom, spin)` is a moving calibrated affine physical full-spin arrow (`D_5_6`);
- `kOp i j` are filtered adjoint-preserving local operator maps on `opCompDtgt` with symbol `(K^{-1})^*`;
- `TOp` are normalized unitary order-0 units on `opCompDov` obeying exact algebroid descent
  `k_i φ^s_{ij} = Ad(T_{ij}) φ^t_{ij} k_j` and
  `T_{ij} φ^t_{ij}(T_{jk}) C^t_{ijk} = k_i(C^s_{ijk}) T_{ik}` (`eq:gg-independent-op-two-inverse-descent`);
- `FMod i j` are invertible `ℂ`-linear filtered `kOp i j`-semilinear module isomorphisms obeying
  `F_i τ^s_{ij} = T_{ij} τ^t_{ij} F_j` (`eq:gg-independent-op-module-counit`) and explicitly
  carrying `O1.coneFrame` to `O2.coneFrame` on degree-0 symbols (forbidding `0` and `2 • FMod`). -/
def IsOpPhysicalComparison {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (comp : OpPhysicalComparison ι κ) : Prop :=
  let x2 : MPt := comp.affHom.base 0
  IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
    rho2 E2 phi2 psi2 comp.affHom comp.spin ∧
  OpIsLocallyStandardModuleAt O2 x2 ∧
  (∀ i j,
    f1IsLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 comp.affHom i j) (comp.kOp i j)
      (opCompSymbolMap O1 comp.affHom i j)) ∧
  (∀ i1 i2 j1 j2,
    let Dov := opCompDov O1 O2 comp.affHom i1 i2 j1 j2
    f1ZIsAnalytic 0 Dov (comp.TOp i1 i2 j1 j2) ∧
    f1FirstUnitClass Dov (comp.TOp i1 i2 j1 j2) ∧
    f1ZEqOn Dov
      (f1ZProd 0 0 (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2)) (comp.TOp i1 i2 j1 j2)) f1ZOne ∧
    f1ZEqOn Dov
      (f1ZProd 0 0 (comp.TOp i1 i2 j1 j2) (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2))) f1ZOne ∧
    ∀ m P, f1ZIsAnalytic m (O1.UOp i2) P →
      f1ZEqOn Dov
        (comp.kOp i1 j1 (O1.phiOp i1 i2 P))
        (f1ZProd m 0
          (f1ZProd 0 m (comp.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (comp.kOp i2 j2 P)))
          (f1ZAdjoint 0 (comp.TOp i1 i2 j1 j2)))) ∧
  (∀ i1 i2 i3 j1 j2 j3,
    let D3 := opCompD3 O1 O2 comp.affHom i1 i2 i3 j1 j2 j3
    f1ZEqOn D3
      (f1ZProd 0 0
        (f1ZProd 0 0 (comp.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (comp.TOp i2 i3 j2 j3)))
        (O2.COp j1 j2 j3))
      (f1ZProd 0 0 (comp.kOp i1 j1 (O1.COp i1 i2 i3)) (comp.TOp i1 i3 j1 j3))) ∧
  -- Invertible ℂ-linear filtered kOp-semilinear module isomorphisms FMod i j on proper
  -- comparison domains opCompModDsrc / opCompModDtgt / opCompModDov.
  (∀ i j,
    let Dsrc := opCompModDsrc O1 O2 comp.affHom i j
    let Dtgt := opCompModDtgt O1 O2 comp.affHom i j
    (∀ m1 m2, opModEqOn Dsrc m1 m2 →
      opModEqOn Dtgt (comp.FMod i j m1) (comp.FMod i j m2)) ∧
    (∀ m1 m2, opModEqOn Dtgt (comp.FMod i j (opModAdd m1 m2))
      (opModAdd (comp.FMod i j m1) (comp.FMod i j m2))) ∧
    (∀ (c : ℂ) v, opModEqOn Dtgt (comp.FMod i j (opModSmul c v))
      (opModSmul c (comp.FMod i j v))) ∧
    (∀ k v, opModInFiltration k Dsrc v →
      opModInFiltration k Dtgt (comp.FMod i j v)) ∧
    (∃ inv : OpModSec → OpModSec,
      (∀ m1 m2, opModEqOn Dtgt m1 m2 → opModEqOn Dsrc (inv m1) (inv m2)) ∧
      (∀ m1 m2, opModEqOn Dsrc (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
      (∀ (c : ℂ) v, opModEqOn Dsrc (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
      (∀ k v, opModInFiltration k Dtgt v → opModInFiltration k Dsrc (inv v)) ∧
      (∀ v, opModEqOn Dsrc (inv (comp.FMod i j v)) v) ∧
      (∀ v, opModEqOn Dtgt (comp.FMod i j (inv v)) v)) ∧
    (∀ m P v, f1ZIsAnalytic m (O1.UOp i) P →
      opModEqOn Dtgt
        (comp.FMod i j (O1.modAct 0 i P v))
        (O2.modAct x2 j (comp.kOp i j P) (comp.FMod i j v)))) ∧
  (∀ i1 i2 j1 j2 v,
    opModEqOn (opCompModDov O1 O2 comp.affHom i1 i2 j1 j2)
      (comp.FMod i1 j1 (O1.tauMod 0 i1 i2 v))
      (O2.modAct x2 j1 (comp.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (comp.FMod i2 j2 v)))) ∧
  -- Whole-parameter cone framing explicitly linked to comp.FMod universally across ALL
  -- chart pairs (i, j) covering corresponding sky points p ↦ p' (at 0 and x2 = comp.affHom.base 0),
  -- with exact linearly signed inverse half-form Jacobian (comp.affHom.unit i j y)⁻¹ (consistent
  -- with comp = id, point displacements x2 ≠ 0, arbitrary spin ∈ SL_2 × SL_2 boosts/rotations/
  -- inversions, arbitrary PGL_2 × PGL_2 sky parametrizations, and nontrivial rootTrans; strictly
  -- forbids 0, 2 • FMod, and -FMod with zero chart-switching).
  (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
    (∀ᶠ x in 𝓝 (0 : MPt),
      O1.coneFrame x ≠ 0 ∧ O2.coneFrame (comp.affHom.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O2.coneLocSys (comp.affHom.base x)) (O1.coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x =
        O2.coneFrame (comp.affHom.base x)) ∧
    (∃ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ),
      let σ := O1.modPatch i
      let τ := O2.modPatch j
      let p := O1.Q 0 σ.1 σ.2 q0
      let p' := O2.Q x2 τ.1 τ.2 q0'
      AtlasInChart O1.OY p i ∧
      atlasCoord O1.phiY p i ∈ comp.affHom.Vsrc i ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f p p' ∧
      (q0', (1 : ℂ)) ∈ opCompModDtgt O1 O2 comp.affHom i j) ∧
    (∀ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ),
      let σ := O1.modPatch i
      let τ := O2.modPatch j
      let p := O1.Q 0 σ.1 σ.2 q0
      let p' := O2.Q x2 τ.1 τ.2 q0'
      AtlasInChart O1.OY p i →
      atlasCoord O1.phiY p i ∈ comp.affHom.Vsrc i →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY comp.affHom.Vsrc comp.affHom.f p p' →
      (q0', (1 : ℂ)) ∈ opCompModDtgt O1 O2 comp.affHom i j →
      opModPrincipal 0
        (comp.FMod i j (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0)) q0' 1 =
        (comp.affHom.unit i j (atlasCoord O1.phiY p i))⁻¹ *
          ((hF 0 ((false, false), false) f1CalibratedConePt * O1.coneFrame 0) *
            O2.skyFrame x2 j q0')))

/-- Normalized comparison isomorphism `P` between two physical operator comparisons `c1, c2`
over the same physical affine germ and the same full spin label (`eq:gg-independent-op-counit-uniqueness`,
L4567, L4750–4755): `k'_i = Ad(P_i) k_i`, `T'_{ij} φ^t_{ij}(P_j) = P_i T_{ij}`, `F'_i = P_i F_i`. -/
def OpNormalizedCompIso {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (c1 c2 : OpPhysicalComparison ι κ) (P : ι → κ → F1ZSym) : Prop :=
  CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
    (c1.affHom, c1.spin) (c2.affHom, c2.spin) ∧
  (∀ i j,
    let Dtgt : Set F1PhasePt :=
      opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j
    let Dmod : Set ((ℂ × ℂ) × ℂ) :=
      opCompModDtgt O1 O2 c1.affHom i j ∩ opCompModDtgt O1 O2 c2.affHom i j
    f1ZIsAnalytic 0 Dtgt (P i j) ∧
    f1FirstUnitClass Dtgt (P i j) ∧
    f1ZEqOn Dtgt (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne ∧
    f1ZEqOn Dtgt (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne ∧
    (∀ m A, f1ZIsAnalytic m (O1.UOp i) A →
      f1ZEqOn Dtgt (c2.kOp i j A)
        (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j)))) ∧
    (∀ v, opModEqOn Dmod (c2.FMod i j v)
      (O2.modAct (c1.affHom.base 0) j (P i j) (c1.FMod i j v)))) ∧
  (∀ i1 i2 j1 j2,
    let Dov : Set F1PhasePt :=
      opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2
    f1ZEqOn Dov
      (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
      (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)))

/-- Equivalence relation on physical operator comparisons in `𝔒_Λ`: existence of a normalized
comparison isomorphism over the same physical germ and full spin label (`(-1, -1) ≠ (1, 1)`). -/
def OpPhysicalHomEquiv {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (c1 c2 : OpPhysicalComparison ι κ) : Prop :=
  ∃ P : ι → κ → F1ZSym, OpNormalizedCompIso O1 O2 c1 c2 P

/-- Antilinear conjugation of a `ℤ`-graded total symbol `(y, p) ↦ star (P d (conjVec y) (conjVec p))`,
distinct from the complex-linear formal adjoint `f1ZAdjoint`. -/
def f1ZConj (P : F1ZSym) : F1ZSym :=
  fun d y p => star (P d (conjVec y) (conjVec p))

/-- Antilinear conjugation of a local module normal-form section, swapping the two `ℙ¹` rulings
with conjugation (matching `conjAngular` in `D_8_4_ray_affine_reality_v1`). -/
def opModSecConj (m : OpModSec) : OpModSec :=
  fun d q t => star (m d (conjAngular q) (star t))

/-- Conjugated phase-space set `{(y, p) : (conjVec y, conjVec p) ∈ S}`. -/
def f1ConjPhaseSet (S : Set F1PhasePt) : Set F1PhasePt :=
  {q | (conjVec q.1, conjVec q.2) ∈ S}

/-- Conjugated module domain `{(q, t) : (conjAngular q, star t) ∈ W}`. -/
def opConjModDom (W : Set ((ℂ × ℂ) × ℂ)) : Set ((ℂ × ℂ) × ℂ) :=
  {x | (conjAngular x.1, star x.2) ∈ W}

/-- Ruling-swapping involution on the 8-chart slit cover index `F1ConeCoverIdx = (Bool × Bool) × Bool`
of `𝒬̂`, matching the `b ↔ c` swap under Lorentz conjugation. -/
def conjConeCoverIdx (I : F1ConeCoverIdx) : F1ConeCoverIdx :=
  ((I.1.2, I.1.1), I.2)

/-- Antilinear involution on ambient quadric coordinates `(a, b, c, d) ↦ (ā, c̄, b̄, d̄)` of `𝒬̂`,
carrying `f1SkyConeSlitDom I` bijectively onto `f1SkyConeSlitDom (conjConeCoverIdx I)`. -/
def conjQuadricPt (x : F1QuadricPt) : F1QuadricPt :=
  (star x.1, star x.2.2.1, star x.2.1, star x.2.2.2)

/-- Antiholomorphic conjugate operator tuple `conjOpTuple O` whose classical forgetful image is
`conjCalibratedAffineTuple (opToCalibratedAffine O)`. Strictly involutive and preserves
`f1IsConeLocalSystem` via `conjConeCoverIdx` / `conjQuadricPt`. -/
def conjOpTuple {ι : Type} (O : IndependentOperatorTuple ι) : IndependentOperatorTuple ι where
  UOp := fun i => f1ConjPhaseSet (O.UOp i)
  OOp := fun i j => f1ConjPhaseSet (O.OOp i j)
  O3Op := fun i j k => f1ConjPhaseSet (O.O3Op i j k)
  O4Op := fun i j k l => f1ConjPhaseSet (O.O4Op i j k l)
  phiOp := fun i j P => f1ZConj (O.phiOp i j (f1ZConj P))
  COp := fun i j k => f1ZConj (O.COp i j k)
  UY := (conjCalibratedAffineTuple (opToCalibratedAffine O)).U
  OY := (conjCalibratedAffineTuple (opToCalibratedAffine O)).O
  phiY := (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
  alphaY := (conjCalibratedAffineTuple (opToCalibratedAffine O)).alpha
  cY := (conjCalibratedAffineTuple (opToCalibratedAffine O)).c
  u1Torsor := fun i j => f1ZConj (O.u1Torsor i j)
  u1Shift := (conjCalibratedAffineTuple (opToCalibratedAffine O)).a
  Q := (conjCalibratedAffineTuple (opToCalibratedAffine O)).Q
  tau := (conjCalibratedAffineTuple (opToCalibratedAffine O)).tau
  e0 := star O.e0
  beta0 := star O.beta0
  modPatch := fun i => ((O.modPatch i).2, (O.modPatch i).1)
  modDom := fun x i => opConjModDom (O.modDom (LorentzWavePair.sigma x) i)
  modAct := fun x i P m =>
    opModSecConj (O.modAct (LorentzWavePair.sigma x) i (f1ZConj P) (opModSecConj m))
  tauMod := fun x i j m =>
    opModSecConj (O.tauMod (LorentzWavePair.sigma x) i j (opModSecConj m))
  rootTrans := fun i j x ab1 ab2 p =>
    star (O.rootTrans i j (LorentzWavePair.sigma x) ab2 ab1 (conjAngular p))
  rootSquareId := fun i j x ab1 ab2 p =>
    star (O.rootSquareId i j (LorentzWavePair.sigma x) ab2 ab1 (conjAngular p))
  baseCanonFactor := fun i j x => star (O.baseCanonFactor i j (LorentzWavePair.sigma x))
  totalCanonCocycle := fun i j x ab1 ab2 p =>
    star (O.totalCanonCocycle i j (LorentzWavePair.sigma x) ab2 ab1 (conjAngular p))
  coneLocSys := fun x I J q =>
    star (O.coneLocSys (LorentzWavePair.sigma x) (conjConeCoverIdx I) (conjConeCoverIdx J)
      (conjQuadricPt q))
  coneFrame := fun x => star (O.coneFrame (LorentzWavePair.sigma x))
  skyFrame := fun x i q => star (O.skyFrame (LorentzWavePair.sigma x) i (conjAngular q))

/-- Real structure `(J_aff, chartSwap, JOp, TOp, ZOp, jMod)` on an independent operator object `O`
(Definition H.1, Theorem G.5 `eq:gg-op-real-square` & `eq:gg-op-real-module-square`):
uses `J_rev = conjCalibratedAffineHom J_aff : conjOpTuple O → O` with involutive chart-pairing
`chartSwap`, overlap descent `(JOp, phiOp, TOp, COp)` & `(jMod, tauMod, TOp)`, normalized unitary
square associator `ZOp` obeying `J_{cU} J̄_U = Ad(Z_U)` and `J_U(Z̄_U) = Z_{cU}`, and invertible
framed module comparison `jMod` obeying `j_{cU} j̄_U = Z_U ⋅ (-)`. -/
def IsOpRealStructure {ι : Type} (O : IndependentOperatorTuple ι)
    (J_aff : CalibratedAffineHom ι ι)
    (chartSwap : ι → ι)
    (JOp : ι → F1ZSym → F1ZSym)
    (TOp : ι → ι → F1ZSym)
    (ZOp : ι → F1ZSym)
    (jMod : ι → OpModSec → OpModSec) : Prop :=
  let Obar := conjOpTuple O
  let J_rev := conjCalibratedAffineHom J_aff
  let Dtgt : ι → Set F1PhasePt := fun i => opCompDtgt Obar O J_rev i (chartSwap i)
  let Dsq : ι → Set F1PhasePt := fun i =>
    {q ∈ opCompDtgt Obar O J_rev (chartSwap i) i |
      opCompPhaseMap Obar J_rev (chartSwap i) i q ∈ f1ConjPhaseSet (Dtgt i)}
  let DmodSq : ι → Set ((ℂ × ℂ) × ℂ) := fun i =>
    let σ := O.modPatch i
    {x ∈ opCompModDtgt Obar O J_rev (chartSwap i) i |
      let p := O.Q (J_rev.base 0) σ.1 σ.2 x.1
      AtlasInChart O.OY p i ∧
      f1ContactToPhase (atlasCoord O.phiY p i) x.2 ∈ Dsq i}
  IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff ∧
  (∀ i, chartSwap (chartSwap i) = i) ∧
  (∀ i,
    f1IsLocalOpMap (Obar.UOp i) (Dtgt i) (JOp i) (opCompSymbolMap Obar J_rev i (chartSwap i)) ∧
    f1ZIsAnalytic 0 (Dsq i) (ZOp i) ∧
    f1FirstUnitClass (Dsq i) (ZOp i) ∧
    f1ZEqOn (Dsq i) (f1ZProd 0 0 (f1ZAdjoint 0 (ZOp i)) (ZOp i)) f1ZOne ∧
    f1ZEqOn (Dsq i) (f1ZProd 0 0 (ZOp i) (f1ZAdjoint 0 (ZOp i))) f1ZOne ∧
    (∀ m P, f1ZIsAnalytic m (O.UOp i) P →
      f1ZEqOn (Dsq i)
        (JOp (chartSwap i) (f1ZConj (JOp i (f1ZConj P))))
        (f1ZProd m 0 (f1ZProd 0 m (ZOp i) P) (f1ZAdjoint 0 (ZOp i)))) ∧
    f1ZEqOn (Dsq (chartSwap i)) (JOp i (f1ZConj (ZOp i))) (ZOp (chartSwap i))) ∧
  -- Overlap descent relating (JOp, phiOp, TOp, COp).
  (∀ i j,
    let Dov := opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)
    f1ZIsAnalytic 0 Dov (TOp i j) ∧
    f1FirstUnitClass Dov (TOp i j) ∧
    f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i j)) (TOp i j)) f1ZOne ∧
    f1ZEqOn Dov (f1ZProd 0 0 (TOp i j) (f1ZAdjoint 0 (TOp i j))) f1ZOne ∧
    ∀ m P, f1ZIsAnalytic m (Obar.UOp j) P →
      f1ZEqOn Dov
        (JOp i (Obar.phiOp i j P))
        (f1ZProd m 0
          (f1ZProd 0 m (TOp i j) (O.phiOp (chartSwap i) (chartSwap j) (JOp j P)))
          (f1ZAdjoint 0 (TOp i j)))) ∧
  (∀ i j k,
    let D3 := opCompD3 Obar O J_rev i j k (chartSwap i) (chartSwap j) (chartSwap k)
    f1ZEqOn D3
      (f1ZProd 0 0
        (f1ZProd 0 0 (TOp i j) (O.phiOp (chartSwap i) (chartSwap j) (TOp j k)))
        (O.COp (chartSwap i) (chartSwap j) (chartSwap k)))
      (f1ZProd 0 0 (JOp i (Obar.COp i j k)) (TOp i k))) ∧
  -- Invertible ℂ-linear filtered framed module real structure jMod on proper comparison domains.
  (∀ i,
    let Dsrc := opCompModDsrc Obar O J_rev i (chartSwap i)
    let DtgtM := opCompModDtgt Obar O J_rev i (chartSwap i)
    (∀ m1 m2, opModEqOn Dsrc m1 m2 →
      opModEqOn DtgtM (jMod i m1) (jMod i m2)) ∧
    (∀ m1 m2, opModEqOn DtgtM (jMod i (opModAdd m1 m2))
      (opModAdd (jMod i m1) (jMod i m2))) ∧
    (∀ (c : ℂ) v, opModEqOn DtgtM (jMod i (opModSmul c v))
      (opModSmul c (jMod i v))) ∧
    (∀ k v, opModInFiltration k Dsrc v →
      opModInFiltration k DtgtM (jMod i v)) ∧
    (∃ inv : OpModSec → OpModSec,
      (∀ m1 m2, opModEqOn DtgtM m1 m2 → opModEqOn Dsrc (inv m1) (inv m2)) ∧
      (∀ m1 m2, opModEqOn Dsrc (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
      (∀ (c : ℂ) v, opModEqOn Dsrc (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
      (∀ k v, opModInFiltration k DtgtM v → opModInFiltration k Dsrc (inv v)) ∧
      (∀ v, opModEqOn Dsrc (inv (jMod i v)) v) ∧
      (∀ v, opModEqOn DtgtM (jMod i (inv v)) v)) ∧
    (∀ m P v, f1ZIsAnalytic m (Obar.UOp i) P →
      opModEqOn DtgtM
        (jMod i (Obar.modAct 0 i P v))
        (O.modAct 0 (chartSwap i) (JOp i P) (jMod i v))) ∧
    (∀ v, opModEqOn (DmodSq i)
      (jMod (chartSwap i) (opModSecConj (jMod i (opModSecConj v))))
      (O.modAct 0 i (ZOp i) v))) ∧
  (∀ i j v,
    opModEqOn (opCompModDov Obar O J_rev i j (chartSwap i) (chartSwap j))
      (jMod i (Obar.tauMod 0 i j v))
      (O.modAct 0 (chartSwap i) (TOp i j) (O.tauMod 0 (chartSwap i) (chartSwap j) (jMod j v)))) ∧
  -- Universal real framing across ALL charts (consistent with arbitrary involutive J_aff,
  -- arbitrary chartSwap, and arbitrary non-real/nontrivial rootTrans, satisfying the exact
  -- square law via J_rev ∘ J_aff = id; strictly forbids 0, 2 • jMod, and -jMod).
  (∃ (i : ι) (q q' : ℂ × ℂ),
    let σbar := Obar.modPatch i
    let σ' := O.modPatch (chartSwap i)
    let p := Obar.Q 0 σbar.1 σbar.2 q
    let p' := O.Q 0 σ'.1 σ'.2 q'
    AtlasInChart Obar.OY p i ∧
    atlasCoord Obar.phiY p i ∈ J_rev.Vsrc i ∧
    AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f p p' ∧
    (q', (1 : ℂ)) ∈ opCompModDtgt Obar O J_rev i (chartSwap i)) ∧
  (∀ (i : ι) (q q' : ℂ × ℂ),
    let σbar := Obar.modPatch i
    let σ' := O.modPatch (chartSwap i)
    let p := Obar.Q 0 σbar.1 σbar.2 q
    let p' := O.Q 0 σ'.1 σ'.2 q'
    AtlasInChart Obar.OY p i →
    atlasCoord Obar.phiY p i ∈ J_rev.Vsrc i →
    AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev.Vsrc J_rev.f p p' →
    (q', (1 : ℂ)) ∈ opCompModDtgt Obar O J_rev i (chartSwap i) →
    opModPrincipal 0
      (jMod i (opModSmul (Obar.coneFrame 0 * Obar.skyFrame 0 i q) opModGen0)) q' 1 =
      (J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY p i))⁻¹ *
        (O.coneFrame 0 * O.skyFrame 0 (chartSwap i) q'))

/-! ### 3. Lemma H.2 Primitives: Local Contact Quantization, Wave 2A Contracts, & Generators -/

/-- Darboux contact coordinates `(z, q, p)` with `z ∈ ℂ`, `q = (q^1, q^2) ∈ ℂ²`, `p = (p_1, p_2) ∈ ℂ²`
and contact 1-form `α = dz + p_1 dq^1 + p_2 dq^2` (Lemma H.2, L4581). -/
abbrev H2ContactPt := ℂ × (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- Coordinate identification `H2ContactPt → P9Pt` sending `(z, q, p)` to `(z, q^1, p_1, p_2, q^2)`. -/
def h2ToP9Pt (x : H2ContactPt) : P9Pt :=
  ![x.1, x.2.1 0, x.2.2 0, x.2.2 1, x.2.1 1]

/-- Inverse identification `P9Pt → H2ContactPt` sending `(a, b, r, s, ζ)` to `(a, (b, ζ), (r, s))`. -/
def p9ToH2Pt (x : P9Pt) : H2ContactPt :=
  (x 0, ![x 1, x 4], ![x 2, x 3])

/-- Conic phase-space tube around contact center `a0` of radius `r` inside `f1ConicSector`. -/
def h2ConicTube (a0 : H2ContactPt) (r : ℝ) : Set F1PhasePt :=
  {q ∈ f1ConicSector | ‖p9ToH2Pt (f1PhaseToContact q) - a0‖ < r}

/-- Standard Darboux contact 1-form `α_x(v) = v_z + p_1 v_{q^1} + p_2 v_{q^2}`. -/
def h2Alpha (x v : H2ContactPt) : ℂ :=
  v.1 + x.2.2 0 * v.2.1 0 + x.2.2 1 * v.2.1 1

/-- Pack `(q, p) ∈ ℂ² × ℂ²` into a 4-vector `u = (q^1, q^2, p_1, p_2) : Fin 4 → ℂ`. -/
def h2ToSymp (qp : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : Fin 4 → ℂ :=
  ![qp.1 0, qp.1 1, qp.2 0, qp.2 1]

/-- Unpack a 4-vector `u : Fin 4 → ℂ` into `(q, p) = ((u 0, u 1), (u 2, u 3))`. -/
def h2FromSymp (u : Fin 4 → ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (![u 0, u 1], ![u 2, u 3])

/-- Contact translation `T_a(z, q, p) = (z + z_0 - p_0 · q, q + q_0, p + p_0)`
(`eq:gg-qct-contact-translation`, L4584). -/
def h2ContactTrans (a x : H2ContactPt) : H2ContactPt :=
  (x.1 + a.1 - (a.2.2 0 * x.2.1 0 + a.2.2 1 * x.2.1 1),
    fun i => x.2.1 i + a.2.1 i,
    fun i => x.2.2 i + a.2.2 i)

/-- Underlying unimodular affine base substitution `(z, q^1, q^2) ↦ (z + z_0 - p_0 · q, q + q_0)`
in `F1Coord = Fin 3 → ℂ` (ordered `(z, q^1, q^2)` matching `D_f_1`'s `(w^0, w^1, ζ)`). -/
def h2ContactTransBase (a : H2ContactPt) (y : F1Coord) : F1Coord :=
  ![y 0 + a.1 - (a.2.2 0 * y 1 + a.2.2 1 * y 2), y 1 + a.2.1 0, y 2 + a.2.1 1]

/-- Exact cotangent lift of `h2ContactTransBase a` on `F1PhasePt`:
`(y, ξ) ↦ (f_a(y), (ξ_0, ξ_1 + p_{0,1} ξ_0, ξ_2 + p_{0,2} ξ_0))`. -/
def h2ContactTransPhase (a : H2ContactPt) (q : F1PhasePt) : F1PhasePt :=
  (h2ContactTransBase a q.1,
    ![q.2 0, q.2 1 + a.2.2 0 * q.2 0, q.2 2 + a.2.2 1 * q.2 0])

/-- Exact half-density operator pullback of `h2ContactTrans a` on `ℤ`-graded total symbols. -/
def h2ContactTransOpLift (a : H2ContactPt) (P : F1ZSym) : F1ZSym :=
  fun d y p =>
    let q' := h2ContactTransPhase a (y, p)
    P d q'.1 q'.2

/-- Exact skew order-1 logarithmic generator of a parameter-dependent contact translation `a(s)`
with velocity `a'(s)` (manuscript L4632): pure degree-1 symbol
`((z_0' + p_0 · q_0' - p_0' · q) p_0 + q_0' · p)`. -/
def h2ContactTransGen (a a' : H2ContactPt) : F1ZSym :=
  f1OfDrop 1 (f1DropQ0 fun q =>
    (a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
      a'.2.2 0 * q.1 1 - a'.2.2 1 * q.1 2) * q.2 0 +
      a'.2.1 0 * q.2 1 + a'.2.1 1 * q.2 2)

/-- Weighted contact dilation `δ_s(z, q, p) = (s^2 z, s q, s p)` (Lemma H.2, L4590). -/
def h2WeightDil (s : ℂ) (x : H2ContactPt) : H2ContactPt :=
  (s ^ 2 * x.1, fun i => s * x.2.1 i, fun i => s * x.2.2 i)

/-- Standard symplectic matrix `J_4 = [[0, -I_2], [I_2, 0]]` representing `d(p · dq)`. -/
def h2J4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -1, 0;
     0, 0, 0, -1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Membership in `Sp_4(ℂ)`: `L^T J_4 L = J_4`. -/
def h2IsSp4 (L : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  L.transpose * h2J4 * L = h2J4

/-- Membership in `CSp_4(ℂ)` with multiplier `lam ≠ 0`: `L^T J_4 L = lam • J_4`. -/
def h2IsCSp4 (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  lam ≠ 0 ∧ L.transpose * h2J4 * L = lam • h2J4

/-- Conformal scaling diagonal matrix `diag(lam, lam, 1, 1) ∈ CSp_4(ℂ)` with multiplier `lam`. -/
def h2SympDil (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![lam, 0, 0, 0;
     0, lam, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Rank-1 nilpotent symplectic generator `N_v = v (J_4 v)^T ∈ sp_4(ℂ)` satisfying `N_v^2 = 0`. -/
def h2SympTransvGen (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => v i * (h2J4.mulVec v) j

/-- Symplectic transvection `T_{c,v} = I_4 + c v (J_4 v)^T = exp(c N_v) ∈ Sp_4(ℂ)`. -/
def h2SympTransv (c : ℂ) (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) + c • h2SympTransvGen v

/-- Unique zero-constant quadratic primitive `Q(q, p) = ½ (lam p · q - L_p · L_q)` solving
`dQ = lam p dq - L^*(p dq)` (`eq:gg-qct-weighted-leading`, L4594–4599). -/
def h2LeadingQuad (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (lam * (u 2 * u 0 + u 3 * u 1) -
      ((L.mulVec u) 2 * (L.mulVec u) 0 + (L.mulVec u) 3 * (L.mulVec u) 1))

/-- Weighted leading conformal symplectic contact map `S(z, q, p) = (lam z + Q(q, p), L(q, p))`
(`eq:gg-qct-weighted-leading`, L4594). -/
def h2WeightedLeading (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ) (x : H2ContactPt) : H2ContactPt :=
  let u := h2ToSymp x.2
  (lam * x.1 + h2LeadingQuad lam L u, h2FromSymp (L.mulVec u))

/-- Nonlinear weighted path `R_s = δ_s^{-1} R δ_s` with `R_0 = id`
(`eq:gg-qct-weighted-path`, L4606). -/
def h2WeightedPath (R : H2ContactPt → H2ContactPt) (s : ℂ) (x : H2ContactPt) : H2ContactPt :=
  if s = 0 then x else h2WeightDil s⁻¹ (R (h2WeightDil s x))

/-- Weighted leading identity condition on a contact germ `R` fixing `0`. -/
def h2HasWeightedLeadingId (R : H2ContactPt → H2ContactPt) : Prop :=
  AnalyticAt ℂ R 0 ∧
  R 0 = 0 ∧
  (∀ u : (Fin 2 → ℂ) × (Fin 2 → ℂ),
    (fderiv ℂ (fun x => (R x).2) 0 (0, u)) = u) ∧
  (fderiv ℂ (fun x => (R x).1) 0 (1, 0, 0) = 1) ∧
  (∀ u : (Fin 2 → ℂ) × (Fin 2 → ℂ),
    fderiv ℂ (fun x => (R x).1) 0 (0, u) = 0) ∧
  (∀ u : (Fin 2 → ℂ) × (Fin 2 → ℂ),
    iteratedDeriv 2 (fun s : ℂ => (R (0, fun i => s * u.1 i, fun i => s * u.2 i)).1) 0 = 0)

/-- Controlled left quotient `ψ = k^{-1} ∘ φ` (`eq:gg-qct-controlled-left-quotient`, L4616). -/
def h2LeftQuot (kInv phi : F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  kInv (phi P)

/-- Open complex time domain containing `0` and star-shaped around `0`
(definitionally identical to `f4IsStarTimeDom`). -/
def h2IsStarTimeDom (D_t : Set ℂ) : Prop :=
  IsOpen D_t ∧ (0 : ℂ) ∈ D_t ∧
  ∀ t ∈ D_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ D_t

/-- Holomorphic classical tube flow `(Φ, Ψ)` on star-shaped time domain `D_t`, passive parameter
domain `Ω_μ`, source tube `U_src`, target tube `U_tgt`, and ambient generator tube `U_big`
solving `T_0 = id` and `Ṫ_t = X_H T_t` (definitionally identical to `f4IsClassicalTubeFlow`). -/
def h2IsClassicalTubeFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt) : Prop :=
  h2IsStarTimeDom D_t ∧ IsOpen Ω_μ ∧
  IsOpen U_src ∧ f1IsConic U_src ∧
  IsOpen U_tgt ∧ f1IsConic U_tgt ∧
  IsOpen U_big ∧ f1IsConic U_big ∧
  U_tgt ⊆ U_big ∧
  AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => H x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1IsHomog 1 U_big (H t μ)) ∧
  AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) ∧
  AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_tgt, Φ t μ q ∈ U_src ∧ Ψ t μ (Φ t μ q) = q) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, Ψ t μ z ∈ U_big ∧ Φ t μ (Ψ t μ z) = z) ∧
  (∀ μ ∈ Ω_μ, ∀ q ∈ U_big, Φ 0 μ q = q) ∧
  (∀ μ ∈ Ω_μ, ∀ z ∈ U_src, Ψ 0 μ z = z) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ c : ℂ, c ≠ 0 →
    Φ t μ (q.1, c • q.2) = ((Φ t μ q).1, c • (Φ t μ q).2)) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, ∀ c : ℂ, c ≠ 0 →
    Ψ t μ (z.1, c • z.2) = ((Ψ t μ z).1, c • (Ψ t μ z).2)) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ i : Fin 3,
    HasDerivAt (fun τ => (Φ τ μ q).1 i) (f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q) t ∧
    HasDerivAt (fun τ => (Φ τ μ q).2 i) (f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q) t)

/-- Reverse-evolution classical pullback map `Φ^{rev}_{t0}(s) = Ψ(t0) ∘ Φ(t0 - s)`
(definitionally identical to `f4RevPhi`). -/
def h2RevPhi (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (t0 s : ℂ) (q : F1PhasePt) : F1PhasePt :=
  Ψ t0 (Φ (t0 - s) q)

/-- Reverse-evolution classical inverse map `Ψ^{rev}_{t0}(s) = Ψ(t0 - s) ∘ Φ(t0)`
(definitionally identical to `f4RevPsi`). -/
def h2RevPsi (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (t0 s : ℂ) (z : F1PhasePt) : F1PhasePt :=
  Ψ (t0 - s) (Φ t0 z)

/-- Sound Theorem F.4 pathwise Hamiltonian tube-flow transport contract, matching
`T_f_4_analytic_transport_and_unit_v1` Part (6) verbatim (discharged in Wave 3B in 3 lines
by instantiating `Q := f4NormalTransportZ`). -/
def H2QuantTransportContract : Prop :=
  ∃ (Q : (ℂ → F1ZSym) → (ℂ → F1PhasePt → F1PhasePt) → (ℂ → F1PhasePt → F1PhasePt) →
      ℤ → F1ZSym → ℂ → F1ZSym),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1ZSym),
      h2IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      h2FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) →
      let Qt : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        Q (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
      -- Sheaf locality
      (∀ (m : ℤ) (t : ℂ) (μ : E) (P P' : F1ZSym) (W : Set F1PhasePt) (q : F1PhasePt),
        t ∈ D_t → μ ∈ Ω_μ → IsOpen W → W ⊆ U_src → q ∈ U_tgt → Φ t μ q ∈ W →
        f1ZIsAnalytic m W P → f1ZIsAnalytic m W P' → f1ZEqOn W P P' →
        ∀ d : ℤ, Qt m μ P t d q.1 q.2 = Qt m μ P' t d q.1 q.2) ∧
      -- Joint holomorphy, uniform Gevrey-1 bounds, initial value, principal symbol, ODE
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ U_src P →
        h2FamilyIsAnalytic m (D_t ×ˢ Ω_μ) U_tgt (fun x : ℂ × E => Qt m x.2 (P x.2) x.1) ∧
        (∀ μ ∈ Ω_μ, U_tgt ⊆ U_src → f1ZEqOn U_tgt (Qt m μ (P μ) 0) (P μ)) ∧
        (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_tgt,
          f1Principal m (Qt m μ (P μ) t) q = f1Principal m (P μ) (Φ t μ q)) ∧
        (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ m → ∀ q ∈ U_tgt,
          HasDerivAt (fun τ => Qt m μ (P μ) τ d q.1 q.2)
            (f1ZComm 1 m (B t μ) (Qt m μ (P μ) t) d q.1 q.2) t)) ∧
      -- Filtration consistency, unitality, linearity, multiplicativity, adjoint preservation
      (∀ (m m' : ℤ) (t : ℂ) (μ : E) (P : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → m ≤ m' → f1ZIsAnalytic m U_src P →
        f1ZEqOn U_tgt (Qt m' μ P t) (Qt m μ P t)) ∧
      (∀ (t : ℂ) (μ : E), t ∈ D_t → μ ∈ Ω_μ → f1ZEqOn U_tgt (Qt 0 μ f1ZOne t) f1ZOne) ∧
      (∀ (m : ℤ) (t : ℂ) (μ : E) (c : ℂ) (P1 P2 : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic m U_src P2 →
        f1ZEqOn U_tgt (Qt m μ (f1ZAdd P1 P2) t) (f1ZAdd (Qt m μ P1 t) (Qt m μ P2 t)) ∧
        f1ZEqOn U_tgt (Qt m μ (f1ZSmul c P1) t) (f1ZSmul c (Qt m μ P1 t))) ∧
      (∀ (m n : ℤ) (t : ℂ) (μ : E) (P1 P2 : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic n U_src P2 →
        f1ZEqOn U_tgt (Qt (m + n) μ (f1ZProd m n P1 P2) t)
          (f1ZProd m n (Qt m μ P1 t) (Qt n μ P2 t))) ∧
      (∀ (m : ℤ) (t : ℂ) (μ : E) (P : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → f1ZIsAnalytic m U_src P →
        (∀ τ ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B τ μ)) (f1ZSmul (-1) (B τ μ))) →
        f1ZEqOn U_tgt (Qt m μ (f1ZAdjoint m P) t) (f1ZAdjoint m (Qt m μ P t))) ∧
      -- Drop-recursive uniqueness on the tube
      (∀ (m : ℤ) (μ : E) (P : F1ZSym) (A : ℂ → F1ZSym),
        μ ∈ Ω_μ → f1ZIsAnalytic m U_src P →
        h2FamilyIsFormalAnalytic m D_t U_big A →
        f1ZEqOn U_src (A 0) P →
        (∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ U_big,
          HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B t μ) (A t) d q.1 q.2) t) →
        ∀ t ∈ D_t, f1ZEqOn U_tgt (A t) (Qt m μ P t)) ∧
      -- Reverse-evolution two-sided inverse
      (∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ ∈ Ω_μ →
        IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
        (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
        f1ZIsAnalytic m U_src P →
        f1ZEqOn U_rev
          (Q (fun s => f1ZSmul (-1) (B (t0 - s) μ))
            (h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            (h2RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            m (Qt m μ P t0) t0)
          P) ∧
      (∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev U_inv : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ ∈ Ω_μ →
        IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
        IsOpen U_inv → f1IsConic U_inv → U_inv ⊆ U_tgt →
        (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
        (∀ q ∈ U_inv, Φ t0 μ q ∈ U_rev) →
        f1ZIsAnalytic m U_tgt P →
        f1ZEqOn U_inv
          (Qt m μ
            (Q (fun s => f1ZSmul (-1) (B (t0 - s) μ))
              (h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
              (h2RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
              m P t0)
            t0)
          P)

/-- Sound Lemma F.8 relative normalized inner comparison contract, matching
`T_f_8_relative_normalized_inner_v1` Parts (4a–4b) and (5a) verbatim (discharged in Wave 3B
directly by projection from `T_f_8`). -/
def H2RelInnerContract : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (U : Set F1PhasePt) (ψ : E → F1ZSym → F1ZSym),
      IsOpen Ω_μ → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
        f1IsStructuredLocalAuto V (ψ μ)) →
      (∀ i : Fin 3,
        h2FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZSub (ψ μ (f1ZCoordY i)) (f1ZCoordY i))) →
      let P : E → F1ZSym := fun μ =>
        f1EulerInnerUnit (fun i => f1ZSub (ψ μ (f1ZCoordY i)) (f1ZCoordY i))
      h2FamilyIsAnalytic 0 Ω_μ U P ∧
      h2FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) ∧
      (∀ μ ∈ Ω_μ,
        f1FirstUnitClass U (P μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
        f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
        (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsFormalAnalytic m U A →
          f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
        (∀ P' : F1ZSym, f1ZIsFormalAnalytic 0 U P' → f1FirstUnitClass U P' →
          (∀ i : Fin 3,
            f1ZEqOn U (ψ μ (f1ZCoordY i))
              (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
          f1ZEqOn U P' (P μ)))) ∧
  (∀ (U : Set F1PhasePt) (Q : F1ZSym),
      f1ZIsFormalAnalytic 0 U Q → f1FirstUnitClass U Q →
      (∀ i : Fin 3, f1ZEqOn U (f1ZComm 0 0 Q (f1ZCoordY i)) f1ZZero) →
      f1ZEqOn U Q f1ZOne)

/-- Holomorphic Duhamel primitive `I(t) = ∫_0^t k_u^{-1}(∂_μ B_u) du` on a complex path domain `D`
containing `0` (`eq:gg-qct-passive-generator`, L4629). -/
def h2IsDuhamelPrim (D : Set ℂ) (U : Set F1PhasePt)
    (kInv : ℂ → F1ZSym → F1ZSym) (dB I : ℂ → F1ZSym) : Prop :=
  f1ZEqOn U (I 0) f1ZZero ∧
  ∀ t ∈ D, ∀ d : ℤ, ∀ q ∈ U,
    HasDerivAt (fun u => I u d q.1 q.2) (kInv t (dB t) d q.1 q.2) t

/-- Passive parameter generator `A_μ(t) = k_t(I(t)) = k_t ∫_0^t k_u^{-1}(∂_μ B_u) du`
(`eq:gg-qct-passive-generator`, L4629). -/
def h2PassiveGenerator (k : ℂ → F1ZSym → F1ZSym) (I : ℂ → F1ZSym) (t : ℂ) : F1ZSym :=
  k t (I t)

/-- Given-comparison logarithmic generator `A_s^φ = P_s' P_s^{-1} + Ad(P_s) A_s^k`
(`eq:gg-qct-given-generator`, L4635). -/
def h2GivenCompGenerator (P Pinv Pderiv Ak : F1ZSym) : F1ZSym :=
  f1ZAdd (f1ZProd 0 0 Pderiv Pinv) (f1ZProd 1 0 (f1ZProd 0 1 P Ak) Pinv)

/-! ### 4. Proposition H.3 Primitives: Contact Normal Sequence, Segre Jet Matrix,
4-Grid Uniqueness, Flattened Tangent Generator, and Wave 2B Contract -/

/-- Čech 4-chart presentation of an arbitrary holomorphic contact normal extension
`0 → (𝒪(-1,1) ⊕ 𝒪(1,-1)) → N_{Q/Y} → 𝒪(1,1) → 0` on `Q = ℙ¹ × ℙ¹`
(`eq:gg-independent-op-normal-sequence`, L4654–4659). -/
structure H3ContactNormalExt where
  ext1 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ
  ext2 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ

/-- Cocycle condition for a holomorphic extension `E : H3ContactNormalExt`. -/
def IsH3ContactNormalExt (R : ℝ) (E : H3ContactNormalExt) : Prop :=
  IsP1P1Cochain1 R E.ext1 ∧ IsP1P1Cochain1 R E.ext2 ∧
  (∀ σ τ υ, ∀ p ∈ p1p1Overlap3 R σ τ υ,
    p1p1Mult (-1) 1 σ τ p * E.ext1 τ υ (p1p1Coord σ τ p) +
      E.ext1 σ τ p * p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) = E.ext1 σ υ p ∧
    p1p1Mult 1 (-1) σ τ p * E.ext2 τ υ (p1p1Coord σ τ p) +
      E.ext2 σ τ p * p1p1Mult 1 1 τ υ (p1p1Coord σ τ p) = E.ext2 σ υ p)

/-- Global holomorphic section (`0`-cocycle) of the contact normal extension `N_{Q/Y}`. -/
def IsH3NormalSection (R : ℝ) (E : H3ContactNormalExt)
    (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  IsP1P1Cochain0 R v1 ∧ IsP1P1Cochain0 R v2 ∧ IsP1P1Cochain0 R v3 ∧
  ∀ σ τ, ∀ p ∈ p1p1Overlap R σ τ,
    v1 σ p = p1p1Read (-1) 1 σ τ (v1 τ) p + E.ext1 σ τ p * v3 τ (p1p1Coord σ τ p) ∧
    v2 σ p = p1p1Read 1 (-1) σ τ (v2 τ) p + E.ext2 σ τ p * v3 τ (p1p1Coord σ τ p) ∧
    v3 σ p = p1p1Read 1 1 σ τ (v3 τ) p

/-- Holomorphic `1`-cocycle `(c₁, c₂, c₃)` of the contact normal extension `N_{Q/Y}`. -/
def IsH3NormalCocycle1 (R : ℝ) (E : H3ContactNormalExt)
    (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  IsP1P1Cochain1 R c1 ∧ IsP1P1Cochain1 R c2 ∧ IsP1P1Cochain1 R c3 ∧
  ∀ σ τ υ, ∀ p ∈ p1p1Overlap3 R σ τ υ,
    p1p1Read (-1) 1 σ τ (c1 τ υ) p + E.ext1 σ τ p * c3 τ υ (p1p1Coord σ τ p) -
      c1 σ υ p + c1 σ τ p = 0 ∧
    p1p1Read 1 (-1) σ τ (c2 τ υ) p + E.ext2 σ τ p * c3 τ υ (p1p1Coord σ τ p) -
      c2 σ υ p + c2 σ τ p = 0 ∧
    p1p1CechDelta1 1 1 c3 σ τ υ p = 0

/-- Holomorphic `1`-coboundary condition for `(c₁, c₂, c₃)` in `N_{Q/Y}` on radius `R'`. -/
def IsH3NormalCoboundary1 (R' : ℝ) (E : H3ContactNormalExt)
    (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∃ f1 f2 f3 : P1P1Chart → ℂ × ℂ → ℂ,
    IsP1P1Cochain0 R' f1 ∧ IsP1P1Cochain0 R' f2 ∧ IsP1P1Cochain0 R' f3 ∧
    ∀ σ τ, ∀ p ∈ p1p1Overlap R' σ τ,
      c1 σ τ p = p1p1Read (-1) 1 σ τ (f1 τ) p + E.ext1 σ τ p * f3 τ (p1p1Coord σ τ p) - f1 σ p ∧
      c2 σ τ p = p1p1Read 1 (-1) σ τ (f2 τ) p + E.ext2 σ τ p * f3 τ (p1p1Coord σ τ p) - f2 σ p ∧
      c3 σ τ p = p1p1CechDelta0 1 1 f3 σ τ p

/-- Čech 4-chart presentation of a parameterized total normal extension
`0 → N_{Q/Y_0} → N_{Q/Y_tot} → 𝒪_Q^d → 0` over a smooth `d`-dimensional parameter base `B`
(Proposition H.3, L4665). -/
structure H3TotalNormalExt (d : ℕ) where
  base : H3ContactNormalExt
  paramExt1 : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ
  paramExt2 : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ
  paramExt3 : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ

/-- Cocycle condition for `ET : H3TotalNormalExt d`. -/
def IsH3TotalNormalExt (d : ℕ) (R : ℝ) (ET : H3TotalNormalExt d) : Prop :=
  IsH3ContactNormalExt R ET.base ∧
  (∀ k : Fin d, IsP1P1Cochain1 R (ET.paramExt1 k) ∧
    IsP1P1Cochain1 R (ET.paramExt2 k) ∧ IsP1P1Cochain1 R (ET.paramExt3 k)) ∧
  ∀ k : Fin d, ∀ σ τ υ, ∀ p ∈ p1p1Overlap3 R σ τ υ,
    p1p1Read (-1) 1 σ τ (ET.paramExt1 k τ υ) p +
      ET.base.ext1 σ τ p * ET.paramExt3 k τ υ (p1p1Coord σ τ p) +
      ET.paramExt1 k σ τ p = ET.paramExt1 k σ υ p ∧
    p1p1Read 1 (-1) σ τ (ET.paramExt2 k τ υ) p +
      ET.base.ext2 σ τ p * ET.paramExt3 k τ υ (p1p1Coord σ τ p) +
      ET.paramExt2 k σ τ p = ET.paramExt2 k σ υ p ∧
    p1p1Read 1 1 σ τ (ET.paramExt3 k τ υ) p + ET.paramExt3 k σ τ p = ET.paramExt3 k σ υ p

/-- Global holomorphic section `(v₁, v₂, v₃, w)` of `N_{Q/Y_tot}` with base projection `w`. -/
def IsH3TotalNormalSection (d : ℕ) (R : ℝ) (ET : H3TotalNormalExt d)
    (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  IsP1P1Cochain0 R v1 ∧ IsP1P1Cochain0 R v2 ∧ IsP1P1Cochain0 R v3 ∧
  (∀ k : Fin d, IsP1P1Cochain0 R (w k)) ∧
  ∀ σ τ, ∀ p ∈ p1p1Overlap R σ τ,
    v1 σ p = p1p1Read (-1) 1 σ τ (v1 τ) p + ET.base.ext1 σ τ p * v3 τ (p1p1Coord σ τ p) +
      ∑ k : Fin d, ET.paramExt1 k σ τ p * w k τ (p1p1Coord σ τ p) ∧
    v2 σ p = p1p1Read 1 (-1) σ τ (v2 τ) p + ET.base.ext2 σ τ p * v3 τ (p1p1Coord σ τ p) +
      ∑ k : Fin d, ET.paramExt2 k σ τ p * w k τ (p1p1Coord σ τ p) ∧
    v3 σ p = p1p1Read 1 1 σ τ (v3 τ) p +
      ∑ k : Fin d, ET.paramExt3 k σ τ p * w k τ (p1p1Coord σ τ p) ∧
    ∀ k : Fin d, w k σ p = p1p1Read 0 0 σ τ (w k τ) p

/-- Holomorphic `1`-cocycle `(c₁, c₂, c₃, cw)` of `N_{Q/Y_tot}`. -/
def IsH3TotalNormalCocycle1 (d : ℕ) (R : ℝ) (ET : H3TotalNormalExt d)
    (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  IsP1P1Cochain1 R c1 ∧ IsP1P1Cochain1 R c2 ∧ IsP1P1Cochain1 R c3 ∧
  (∀ k : Fin d, IsP1P1Cochain1 R (cw k)) ∧
  ∀ σ τ υ, ∀ p ∈ p1p1Overlap3 R σ τ υ,
    p1p1Read (-1) 1 σ τ (c1 τ υ) p + ET.base.ext1 σ τ p * c3 τ υ (p1p1Coord σ τ p) +
      (∑ k : Fin d, ET.paramExt1 k σ τ p * cw k τ υ (p1p1Coord σ τ p)) -
      c1 σ υ p + c1 σ τ p = 0 ∧
    p1p1Read 1 (-1) σ τ (c2 τ υ) p + ET.base.ext2 σ τ p * c3 τ υ (p1p1Coord σ τ p) +
      (∑ k : Fin d, ET.paramExt2 k σ τ p * cw k τ υ (p1p1Coord σ τ p)) -
      c2 σ υ p + c2 σ τ p = 0 ∧
    p1p1CechDelta1 1 1 c3 σ τ υ p +
      ∑ k : Fin d, ET.paramExt3 k σ τ p * cw k τ υ (p1p1Coord σ τ p) = 0 ∧
    ∀ k : Fin d, p1p1CechDelta1 0 0 (cw k) σ τ υ p = 0

/-- Holomorphic `1`-coboundary condition for `(c₁, c₂, c₃, cw)` in `N_{Q/Y_tot}` on radius `R'`. -/
def IsH3TotalNormalCoboundary1 (d : ℕ) (R' : ℝ) (ET : H3TotalNormalExt d)
    (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∃ (f1 f2 f3 : P1P1Chart → ℂ × ℂ → ℂ) (fw : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
    IsP1P1Cochain0 R' f1 ∧ IsP1P1Cochain0 R' f2 ∧ IsP1P1Cochain0 R' f3 ∧
    (∀ k : Fin d, IsP1P1Cochain0 R' (fw k)) ∧
    ∀ σ τ, ∀ p ∈ p1p1Overlap R' σ τ,
      c1 σ τ p = p1p1Read (-1) 1 σ τ (f1 τ) p + ET.base.ext1 σ τ p * f3 τ (p1p1Coord σ τ p) +
        (∑ k : Fin d, ET.paramExt1 k σ τ p * fw k τ (p1p1Coord σ τ p)) - f1 σ p ∧
      c2 σ τ p = p1p1Read 1 (-1) σ τ (f2 τ) p + ET.base.ext2 σ τ p * f3 τ (p1p1Coord σ τ p) +
        (∑ k : Fin d, ET.paramExt2 k σ τ p * fw k τ (p1p1Coord σ τ p)) - f2 σ p ∧
      c3 σ τ p = p1p1CechDelta0 1 1 f3 σ τ p +
        ∑ k : Fin d, ET.paramExt3 k σ τ p * fw k τ (p1p1Coord σ τ p) ∧
      ∀ k : Fin d, cw k σ τ p = p1p1CechDelta0 0 0 (fw k) σ τ p

/-- Exact `3 × 4` first-jet evaluation matrix of `H⁰(𝒪(1,1))` at affine sky coordinates `(rho, zeta)`
(`eq:gg-independent-op-jet-evaluation`, L4670). -/
def h3SegreJetMatrix (rho zeta : ℂ) : Matrix (Fin 3) (Fin 4) ℂ :=
  !![1, rho, zeta, rho * zeta;
     0, 1,   0,    zeta;
     0, 0,   1,    rho]

/-- Exact kernel generator `(rho * zeta, -zeta, -rho, 1)` of `h3SegreJetMatrix rho zeta`
(`eq:gg-independent-op-jet-evaluation`, L4675). -/
def h3SegreKernelVec (rho zeta : ℂ) : Fin 4 → ℂ :=
  ![rho * zeta, -zeta, -rho, 1]

/-- Nondegenerate Segre quadric quadratic form `v_0 v_3 - v_1 v_2` on `ℂ⁴`. -/
def h3SegreQuadricForm (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 3 - v 1 * v 2

/-- Symmetric matrix of the nondegenerate Segre quadric form `v_0 v_3 - v_1 v_2`. -/
def h3SegreQuadricMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1 / 2;
     0, 0, -(1 / 2), 0;
     0, -(1 / 2), 0, 0;
     1 / 2, 0, 0, 0]

/-- Relative incidence evaluation differential `dq_rel : ℂ⁴ × ℂ² → ℂ³ × ℂ²` at `(rho, zeta)`. -/
def h3RelIncidenceDiff (rho zeta : ℂ) (v : (Fin 4 → ℂ) × (ℂ × ℂ)) : (Fin 3 → ℂ) × (ℂ × ℂ) :=
  ((h3SegreJetMatrix rho zeta).mulVec v.1, v.2)

/-- Total incidence evaluation differential `dq_tot : (Fin d → ℂ) × ℂ⁴ × ℂ² → (Fin d → ℂ) × ℂ³ × ℂ²`. -/
def h3TotIncidenceDiff {d : ℕ} (rho zeta : ℂ)
    (v : (Fin d → ℂ) × (Fin 4 → ℂ) × (ℂ × ℂ)) : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ) :=
  (v.1, h3RelIncidenceDiff rho zeta v.2)

/-- `4 × 4` evaluation matrix of the basis `(1, ϱ, ζ, ϱζ)` of `H⁰(𝒪(1,1))` on the four grid
points `(rho0, zeta0), (rho0, zeta1), (rho1, zeta0), (rho1, zeta1)` (Proposition H.3, L4691). -/
def h3GridEvalMatrix (rho0 rho1 zeta0 zeta1 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, rho0, zeta0, rho0 * zeta0;
     1, rho0, zeta1, rho0 * zeta1;
     1, rho1, zeta0, rho1 * zeta0;
     1, rho1, zeta1, rho1 * zeta1]

/-- Evaluate a sky graph family `G : ℂ⁴ → (ℂ × ℂ → ℂ)` at the four grid points. -/
def h3GridEval4 (G : (Fin 4 → ℂ) → (ℂ × ℂ) → ℂ) (rho0 rho1 zeta0 zeta1 : ℂ)
    (x : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![G x (rho0, zeta0), G x (rho0, zeta1), G x (rho1, zeta0), G x (rho1, zeta1)]

/-- Flattened overlap comparison `ψ_{ij} = L_i ∘ φ_{ij} ∘ L_j^{-1}` (Proposition H.3, L4681). -/
def h3FlattenedComp (Li LjInv phiij : F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  Li (phiij (LjInv P))

/-- Flattened tangent generator `B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j)`
(`eq:gg-module-actual-flat-generator`, L4407, L4686). -/
def h3FlattenedGen (Li psiij : F1ZSym → F1ZSym) (Ai Aj Bij : F1ZSym) : F1ZSym :=
  f1ZSub (f1ZAdd Ai (Li Bij)) (psiij Aj)

/-- Reverse-time skew operator family `B^{rev}(u) = -B(a₀ - u)` (definitionally identical to `g2RevOp`). -/
def h3RevOp (B : ℂ → F1ZSym) (a0 : ℂ) : ℂ → F1ZSym :=
  fun u => f1ZSmul (-1) (B (a0 - u))

/-- Reverse-time tangent flow map `χ^{rev}_u = χ_{a₀}^{-1} ∘ χ_{a₀ - u}` (identical to `g2RevChi`). -/
def h3RevChi (χ χInv : ℂ → H3ModQ → H3ModQ) (a0 : ℂ) : ℂ → H3ModQ → H3ModQ :=
  fun u q => χInv a0 (χ (a0 - u) q)

/-- Inverse of reverse-time tangent flow map `χ_{a₀ - u}^{-1} ∘ χ_{a₀}` (identical to `g2RevChiInv`). -/
def h3RevChiInv (χ χInv : ℂ → H3ModQ → H3ModQ) (a0 : ℂ) : ℂ → H3ModQ → H3ModQ :=
  fun u q => χInv (a0 - u) (χ a0 q)

/-- Reverse-time radial multiplier (identical to `g2RevLam`). -/
def h3RevLam (χ χInv : ℂ → H3ModQ → H3ModQ) (lam : ℂ → H3ModQ → ℂ) (a0 : ℂ) : ℂ → H3ModQ → ℂ :=
  fun u q => (lam a0 (χInv a0 (χ (a0 - u) q)))⁻¹ * lam (a0 - u) q

/-- Reverse-time half-form Jacobian amplitude (identical to `g2RevJ`). -/
def h3RevJ (χ χInv : ℂ → H3ModQ → H3ModQ) (J : ℂ → H3ModQ → ℂ) (a0 : ℂ) : ℂ → H3ModQ → ℂ :=
  fun u q => (J a0 (χInv a0 (χ (a0 - u) q)))⁻¹ * J (a0 - u) q

/-- Sound Lemma G.1/G.2 local module action and tangent evolution contract, matching
`T_g_1_local_model_v1` Part (4) and `T_g_2_tangent_transport_v1` Part (3a–3f) verbatim
(discharged in Wave 3B in 5 lines from `(T_g_1, T_g_2)` by instantiating
`S := g2TangentEvol`, where reverse evolution is definitionally `g2TangentEvolInv`). -/
def H3TangentModContract : Prop :=
  (∀ (V : Set H3ModQ) (rZ rTheta : ℝ),
      IsOpen V → 0 < rZ → 0 < rTheta →
      let U := h3Tube V rZ rTheta
      let W := h3ConeDom V
      (∀ m d P f, f1ZIsAnalytic m U P → h3ModIsAnalytic d W f →
        h3ModIsAnalytic (m + d) W (h3Act m P f)) ∧
      (∀ m P P' f f', f1ZEqOn U P P' → h3ModEqOn W f f' →
        h3ModEqOn W (h3Act m P f) (h3Act m P' f')) ∧
      (∀ d f, h3ModIsAnalytic d W f → h3ModEqOn W (h3Act 0 f1ZOne f) f) ∧
      (∀ m d P Q f, f1ZIsAnalytic m U P → f1ZIsAnalytic m U Q → h3ModIsAnalytic d W f →
        h3ModEqOn W (h3Act m (f1ZAdd P Q) f) (h3ModAdd (h3Act m P f) (h3Act m Q f))) ∧
      (∀ m d c P f, f1ZIsAnalytic m U P → h3ModIsAnalytic d W f →
        h3ModEqOn W (h3Act m (f1ZSmul c P) f) (h3ModSmul c (h3Act m P f))) ∧
      (∀ m d P f g, f1ZIsAnalytic m U P → h3ModIsAnalytic d W f → h3ModIsAnalytic d W g →
        h3ModEqOn W (h3Act m P (h3ModAdd f g)) (h3ModAdd (h3Act m P f) (h3Act m P g))) ∧
      (∀ m d c P f, f1ZIsAnalytic m U P → h3ModIsAnalytic d W f →
        h3ModEqOn W (h3Act m P (h3ModSmul c f)) (h3ModSmul c (h3Act m P f))) ∧
      (∀ m n d P Q f, f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q → h3ModIsAnalytic d W f →
        h3ModEqOn W (h3Act (m + n) (f1ZProd m n P Q) f) (h3Act m P (h3Act n Q f)))) ∧
  ∃ (S : (ℂ → F1ZSym) → (ℂ → H3ModQ → H3ModQ) → (ℂ → H3ModQ → H3ModQ) →
      (ℂ → H3ModQ → ℂ) → (ℂ → H3ModQ → ℂ) → H3ModForm → ℂ → H3ModForm),
    ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set H3ModQ) (rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym)
      (χ χInv : E_μ → ℂ → H3ModQ → H3ModQ) (lam J : E_μ → ℂ → H3ModQ → ℂ),
      IsOpen S_μ → Convex ℝ D_a → 0 < rZ → 0 < rTheta →
      let U_B := h3Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, h3IsTangentSkewOp U_B (B μ a)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ U_B →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
      (∀ μ ∈ S_μ, h3IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × H3ModQ => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × H3ModQ => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × H3ModQ => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × H3ModQ => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      let St : E_μ → ℂ → H3ModForm → H3ModForm :=
        fun μ a m => S (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a
      let SInvt : E_μ → ℂ → H3ModForm → H3ModForm :=
        fun μ a m => S (h3RevOp (B μ) a) (h3RevChi (χ μ) (χInv μ) a)
          (h3RevChiInv (χ μ) (χInv μ) a) (h3RevLam (χ μ) (χInv μ) (lam μ) a)
          (h3RevJ (χ μ) (χInv μ) (J μ) a) m a
      -- Initial value, ODE S' = B S, leading half-form transport, and uniqueness
      (∀ μ ∈ S_μ, ∀ (d : ℤ) (m : H3ModForm), h3ModIsAnalytic d (h3ConeDom V_2) m →
        h3ModEqOn (h3ConeDom V_1) (St μ 0 m) m ∧
        (∀ a ∈ D_a,
          h3ModIsAnalytic d (h3ConeDom V_1) (St μ a m) ∧
          (∀ qt ∈ h3ConeDom V_1,
            St μ a m 0 qt.1 qt.2 = h3HalfFormPull (χ μ a) (lam μ a) (J μ a) (h3ModPiece m 0) qt) ∧
          (∀ r : ℕ, ∀ qt ∈ h3ConeDom V_1,
            deriv (fun u => St μ u m r qt.1 qt.2) a =
              h3TangentAct (B μ a) (St μ a m) r qt.1 qt.2)) ∧
        (∀ F : ℂ → H3ModForm,
          (∀ r : ℕ, ∀ qt ∈ h3ConeDom V_1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
          (∀ a ∈ D_a, h3ModIsAnalytic d (h3ConeDom V_1) (F a)) →
          h3ModEqOn (h3ConeDom V_1) (F 0) m →
          (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ h3ConeDom V_1,
            deriv (fun u => F u r qt.1 qt.2) a = h3TangentAct (B μ a) (F a) r qt.1 qt.2) →
          ∀ a ∈ D_a, h3ModEqOn (h3ConeDom V_1) (F a) (St μ a m))) ∧
      -- Linearity of S_a
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (c : ℂ) (m₁ m₂ : H3ModForm),
        h3ModIsAnalytic d (h3ConeDom V_2) m₁ → h3ModIsAnalytic d (h3ConeDom V_2) m₂ →
        h3ModEqOn (h3ConeDom V_1) (St μ a (h3ModAdd m₁ m₂)) (h3ModAdd (St μ a m₁) (St μ a m₂)) ∧
        h3ModEqOn (h3ConeDom V_1) (St μ a (h3ModSmul c m₁)) (h3ModSmul c (St μ a m₁))) ∧
      -- Joint passive/time holomorphy and uniform Gevrey-1 factorial bounds
      (∀ (d : ℤ) (m : E_μ → H3ModForm),
        (∀ μ ∈ S_μ, h3ModIsAnalytic d (h3ConeDom V_2) (m μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × H3ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ h3ConeDom V_2)) →
        (∀ (K_μ : Set E_μ) (K_W2 : Set H3ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ h3ConeDom V_2 →
          ∃ M A : ℝ, h3ModHasUniformGevrey K_μ K_W2 m M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModPt => St p.1.1 p.1.2 (m p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ h3ConeDom V_1)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set H3ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
          IsCompact K_W1 → K_W1 ⊆ h3ConeDom V_1 →
          ∃ M' A' : ℝ, h3ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1 (fun p => St p.1 p.2 (m p.1)) M' A')) ∧
      -- Two-sided analytic reverse inverse S_a^{-1}
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (n : H3ModForm),
        h3ModIsAnalytic d (h3ConeDom V_1) n →
        h3ModIsAnalytic d (h3ConeDom V_0) (SInvt μ a n)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (m : H3ModForm),
        h3ModIsAnalytic d (h3ConeDom V_2) m →
        h3ModIsAnalytic d (h3ConeDom V_1) (SInvt μ a m) ∧
        h3ModEqOn (h3ConeDom V_0) (SInvt μ a (St μ a m)) m ∧
        h3ModEqOn (h3ConeDom V_0) (St μ a (SInvt μ a m)) m) ∧
      -- Exact semilinearity S_a(P · m) = φ_a(P) · S_a(m)
      (∀ μ ∈ S_μ, ∀ (mOp d : ℤ) (P : F1ZSym) (φ : ℂ → F1ZSym → F1ZSym) (m : H3ModForm),
        f1ZIsAnalytic mOp (h3Tube V_2 rZ rTheta) P →
        h3ModIsAnalytic d (h3ConeDom V_2) m →
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (h3Tube V_1 rZ rTheta) (φ a P)) →
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => φ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ h3Tube V_1 rZ rTheta)) →
        f1ZEqOn (h3Tube V_1 rZ rTheta) (φ 0 P) P →
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ h3Tube V_1 rZ rTheta,
          deriv (fun u => φ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (B μ a) (φ a P) (mOp - (l : ℤ)) pt.1 pt.2) →
        ∀ a ∈ D_a,
          h3ModEqOn (h3ConeDom V_1) (St μ a (h3Act mOp P m)) (h3Act mOp (φ a P) (St μ a m))) ∧
      -- Locality
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (V_loc : Set H3ModQ) (m₁ m₂ : H3ModForm),
        IsOpen V_loc → V_loc ⊆ V_2 →
        h3ModEqOn (h3ConeDom V_loc) m₁ m₂ →
        ∀ qt ∈ h3ConeDom V_1, χ μ a qt.1 ∈ V_loc →
          ∀ r : ℕ, St μ a m₁ r qt.1 qt.2 = St μ a m₂ r qt.1 qt.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
