module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Selected arrows on a moving atlas give actual germ arrows at
each covered incidence. Independent tile choices in a triangle give
the same leading coefficient of the product. -/
def T_h_3_selected_tile_germs_v5 : Prop :=
  ∀ {D ι β : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (back : D → ι → ι → F1ZSym → F1ZSym)
    (N' : β → H3JointVertexV5 (D × MPt)) (ref : β → ι)
    (U : β → Set ((D × MPt) × H3ModQ)) (g : β → (D × MPt) → H3ModQ → ℂ),
    let Germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
        (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) :=
      ∃ (Ω : Set F) (S U : Set F1PhasePt)
        (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
        let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
        IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
        IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
        (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
        (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
        (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
        ∀ μ ∈ Ω, ∀ z ∈ U,
          let y := f1PhaseToContact z
          ∃ (B : Set F) (r : ℝ),
            IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
            AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
            AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
            AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
            c μ y ≠ 0 ∧
            (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
              p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
            (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
            (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)
    let lift := fun a => (N' a).up
    let lower := fun a => (N' a).down
    ∀ (I : Type)
              (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
              (zs ts zt tt : I → ℝ),
              let send := fun a b (μ : D × MPt) P =>
                lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
              let rev := fun a b (μ : D × MPt) P =>
                lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
              let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let s := (O μ.1).modPatch (ref a)
                let t := (O μ.1).modPatch (ref b)
                let u := p1p1Coord s t (q 0, q 1)
                (![u.1, u.2] : H3ModQ)
              let Φ := fun e (μ : D × MPt) z => (N' (k e)).r μ
                (f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e))) ((N' (i e)).f μ z))
              let ΦInv := fun e (μ : D × MPt) z => (N' (i e)).r μ
                (f1ContactSymplect ((O μ.1).phiY (ref (k e)) (ref (i e))) ((O μ.1).cY (ref (k e)) (ref (i e))) ((N' (k e)).f μ z))
              let χInv := fun e => move (k e) (i e)
              let scale := fun e μ (q : H3ModQ) => (Φ e μ (![0,q 0,q 1], ![1,0,0])).2 0
              let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let A := O μ.1
                let s := A.modPatch (ref a)
                A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
                  g a μ q / g b μ (move a b μ q)
              let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
                ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
                ((D × MPt) → OpModSec → OpModSec)
              let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
                let Ω' := c.1
                let V_t' := c.2.1
                let V_s' := c.2.2.1
                let V₀ := c.2.2.2.1
                let rZ' := c.2.2.2.2.1
                let rTh' := c.2.2.2.2.2.1
                let sZ := c.2.2.2.2.2.2.1
                let sTh := c.2.2.2.2.2.2.2.1
                let ρ := c.2.2.2.2.2.2.2.2.1
                let τ := c.2.2.2.2.2.2.2.2.2.1
                let τInv := c.2.2.2.2.2.2.2.2.2.2
                IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
                IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
                IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
                0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
                0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
                IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
                0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
                (∀ μ ∈ Ω',
                  Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
                  (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
                  Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
                  (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
                  Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
                  Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
                  (∀ pt ∈ h1SymbolCone V_t',
                    opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
                  (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
                    opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
                  (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
                    opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
                    Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                      h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((χInv e) μ) V1 V2 →
                    Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                      h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
                    (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
                  (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
                    IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
                    Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                    ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                      opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
                (∀ B, IsOpen B → B ⊆ Ω' →
                  ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
                      (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                      ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                        h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
                    ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
                      (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                      ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                        h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
                (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
                  h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
                (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
                  h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
                (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
                  let Y := O μ.1
                  let ia := ref (i e)
                  let kc := ref (k e)
                  let Ui := h3Tube V₀ ρ ρ
                  let Uk := h3Tube V_s' sZ sTh
                  IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
                  IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                  MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                  f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                  f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
                  f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
                  (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
                  h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
                    (fun P => h4GermStdModAct (lift (k e) μ P))
                    (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
                (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
                  (q : H3ModQ),
                  let Ui := h3Tube Vi zi ti
                  let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                  let Uk := h3Tube Vk zk tk
                  let Wi₀ := h1SymbolCone Vi₀
                  let Wi := h1SymbolCone Vi
                  let Wk := h1SymbolCone Vk
                  Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
                  zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
                  zk ≤ (zs e) → tk ≤ (ts e) →
                  MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                  MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                  0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
                  IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                  Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                  0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                  MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
                  (∀ F : OpModSec → OpModSec,
                    h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
                    opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
                    ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
                  (∀ (j : β) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
                    (τij τjk : OpModSec → OpModSec)
                    (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
                    let Y := O μ.1
                    let ia := ref (i e)
                    let jb := ref j
                    let kc := ref (k e)
                    let χij := move (i e) j μ
                    let σ := Y.modPatch ia
                    let π := Y.modPatch jb
                    let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
                    let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
                    let ψij := send (i e) j μ
                    let ψjk := send j (k e) μ
                    let Jij := value (i e) j μ
                    let Jjk := value j (k e) μ
                    let Uj := h3Tube Vj zj tj
                    let Wj := h1SymbolCone Vj
                    IsOpen Vj → 0 < zj → 0 < tj →
                    MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
                    f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
                    IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                    IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                    IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                    MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                    MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                    MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                    MapsTo pa Ui A →
                    f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                    f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                    f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                    f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
                    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                    h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
                    h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
                    Φij (![0, q 0, q 1], ![1, 0, 0]) =
                      (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
                    opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
                    opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
                    AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
                    (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
                    g j μ (χij q) ≠ 0 →
                    g5IsNormalizedUnitary Ui C ∧
                    opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
                    ∀ d v, opModIsAnalytic d Wk v →
                      opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
              (∀ e, ∀ p ∈ (Ω e) ×ˢ (Vt e), value (i e) (k e) p.1 p.2 ≠ 0) →
              (∀ e,
                IsOpen (Ω e) ∧
                IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
                IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
                0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
                MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
                (∀ p ∈ (Ω e) ×ˢ (Vt e), ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref (i e)) (ref (k e))) ∧
                (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
                  (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
                (∀ μ ∈ (Ω e),
                  Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
                    (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
                    ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
                      ∑ a : Fin 3, pt.2 a * v.1 a) ∧
                  (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
                    (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
                (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                  Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
                  (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
                  (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
                (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vt e) (zt e) (tt e),
                  Φ e μ q ∈ h3Tube (Vs e) (zs e) (ts e) →
                  ∃ y x, Germ μ q y (lift (i e)) ∧
                    Germ μ.1 y x (fun b => (O b).phiOp (ref (i e)) (ref (k e))) ∧
                    Germ μ x (Φ e μ q) (lower (k e))) ∧
                (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vs e) (zs e) (ts e),
                  ΦInv e μ q ∈ h3Tube (Vt e) (zt e) (tt e) →
                  ∃ y x, Germ μ q y (lift (k e)) ∧
                    Germ μ.1 y x (fun b => back b (ref (i e)) (ref (k e))) ∧
                    Germ μ x (ΦInv e μ q) (lower (i e)))) →
              (∀ e, h3Tube (Vt e) (zt e) (tt e) ⊆ h3Tube (N' (i e)).V (N' (i e)).z (N' (i e)).θ ∧
                h3Tube (Vs e) (zs e) (ts e) ⊆ h3Tube (N' (k e)).V (N' (k e)).z (N' (k e)).θ ∧
                ∀ μ ∈ Ω e, μ ∈ (N' (i e)).W ∧ μ ∈ (N' (k e)).W ∧
                ∀ z ∈ h3Tube (Vt e) (zt e) (tt e), (N' (i e)).f μ z ∈ (O μ.1).OOp (ref (i e)) (ref (k e)) ∧
                f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e)))
                  ((N' (i e)).f μ z) = (N' (k e)).f μ (Φ e μ z)) →
              ∀ (J : Type) (l : J → I) (L : J → Set ((D × MPt) × H3ModQ))
                (keep : ∀ e, Finset ↥(L e)) (atlas : ∀ e, ↥(L e) → Tile),
                let left := i ∘ l
                let right := k ∘ l
                (∀ e, ∀ a ∈ keep e, Good (l e) a.1 (atlas e a)) →
                (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                  a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                  left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                  let z := atlas e a
                  let z₁ := atlas e₁ b
                  let z₂ := atlas e₂ c
                  let j := right e₁
                  let τik := z.2.2.2.2.2.2.2.2.2.1
                  let τij := z₁.2.2.2.2.2.2.2.2.2.1
                  let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                  ∀ μ₀ ∈ z.1, μ₀ ∈ z₁.1 → μ₀ ∈ z₂.1 →
                  ∀ q₀ ∈ z.2.2.2.1, q₀ ∈ z₁.2.2.2.1 →
                  let qj := move (left e) j μ₀ q₀
                  let qk := move (left e) (right e) μ₀ q₀
                  qj ∈ z₂.2.2.2.1 →
                  move j (right e) μ₀ qj = qk ∧
                  let Di := h3Tube (Vt (l e)) (zt (l e)) (tt (l e)) ∩ h3Tube (Vt (l e₁)) (zt (l e₁)) (tt (l e₁))
                  let Dj := h3Tube (Vt (l e₂)) (zt (l e₂)) (tt (l e₂))
                  let Dk := h3Tube (Vs (l e)) (zs (l e)) (ts (l e))
                  ∃ (N : Set (D × MPt)) (ri₀ ri rj rk₀ rk : ℝ),
                    let Vi₀ := ball q₀ ri₀
                    let Vi := ball q₀ ri
                    let Vj := ball qj rj
                    let Vk₀ := ball qk rk₀
                    let Vk := ball qk rk
                    let Ui₀ := h3Tube Vi₀ ri₀ ri₀
                    let Ui := h3Tube Vi ri ri
                    let Uj := h3Tube Vj rj rj
                    let Uk₀ := h3Tube Vk₀ rk₀ rk₀
                    let Uk := h3Tube Vk rk rk
                    IsOpen N ∧ μ₀ ∈ N ∧ N ⊆ z.1 ∩ z₁.1 ∩ z₂.1 ∧
                    0 < ri₀ ∧ ri₀ ≤ ri ∧ 0 < ri ∧ 0 < rj ∧ 0 < rk₀ ∧ rk₀ ≤ rk ∧ 0 < rk ∧
                    Vi ⊆ z.2.1 ∧ Vi ⊆ z₁.2.1 ∧ Vj ⊆ z₂.2.1 ∧ Vj ⊆ Vs (l e₁) ∧
                    Vk ⊆ z.2.2.1 ∧ Vk ⊆ Vs (l e) ∧ Vk ⊆ Vs (l e₂) ∧
                    ri ≤ z.2.2.2.2.1 ∧ ri ≤ z.2.2.2.2.2.1 ∧
                    ri ≤ z₁.2.2.2.2.1 ∧ ri ≤ z₁.2.2.2.2.2.1 ∧
                    rj ≤ z₂.2.2.2.2.1 ∧ rj ≤ z₂.2.2.2.2.2.1 ∧
                    rj ≤ zs (l e₁) ∧ rj ≤ ts (l e₁) ∧
                    rk ≤ z.2.2.2.2.2.2.1 ∧ rk ≤ z.2.2.2.2.2.2.2.1 ∧
                    rk ≤ zs (l e) ∧ rk ≤ ts (l e) ∧ rk ≤ zs (l e₂) ∧ rk ≤ ts (l e₂) ∧
                    Ui ⊆ Di ∧ Uj ⊆ Dj ∧ Uk ⊆ Dk ∧
                    ∀ μ ∈ N,
                    let Y := O μ.1
                    let ia := ref (left e)
                    let jb := ref j
                    let kc := ref (right e)
                    let C := lift (left e) μ (Y.COp ia jb kc)
                    MapsTo (move (left e) j μ) Vi Vj ∧ MapsTo (move j (right e) μ) Vj Vk ∧
                    MapsTo (move (left e) (right e) μ) Vi Vk ∧
                    MapsTo (χInv (l e) μ) Vk₀ Vi ∧ MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ ∧
                    MapsTo (Φ (l e₁) μ) Ui Uj ∧ MapsTo (Φ (l e₂) μ) Uj Uk ∧
                    MapsTo (Φ (l e) μ) Ui Uk ∧ MapsTo (ΦInv (l e) μ) Uk₀ Ui ∧
                    MapsTo (Φ (l e) μ) Ui₀ Uk₀ ∧
                      g5IsNormalizedUnitary Ui C ∧
                      (∀ q ∈ Vi₀, opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                        value (left e) (right e) μ q) ∧
                      ∀ d v, opModIsAnalytic d (h1SymbolCone Vk) v →
                        opModEqOn (h1SymbolCone Vi₀) (τij μ (τjk μ v))
                          (h4GermStdModAct C (τik μ v))) →
                ∀ (M : ℕ) (index : Fin M → β) (core : Fin M → Set ((D × MPt) × H3ModQ))
                  (p : D × MPt),
                let Y := O p.1
                let lab := fun t => ref (index t)
                let N := fun t => N' (index t)
                let ang := fun t => Y.modPatch (lab t)
                let val := fun t s => value (index t) (index s) p
                let meet := fun i j (u v : H3ModQ) =>
                  (p,u) ∈ core i ∧ (p,v) ∈ core j ∧
                  P1P1Same (ang i).1 (ang i).2 (u 0,u 1) (ang j).1 (ang j).2 (v 0,v 1)
                let hit := fun i j (u : H3ModQ) (Q : OpModSec → OpModSec) =>
                  ∃ e, ∃ v ∈ keep e, left e = index i ∧ right e = index j ∧
                    p ∈ (atlas e v).1 ∧ u ∈ (atlas e v).2.2.2.1 ∧
                    Q = (atlas e v).2.2.2.2.2.2.2.2.2.1 p
                (∀ i j u Q, hit i j u Q → H3FibreEdgeV5 O p (lab i) (lab j) (N i) (N j) u Q (val i j)) ∧
                (∀ i j k u v w, meet i j u v → meet j k v w → meet i k u w →
                  ∀ Q₁ Q₂ Q₃, hit i j u Q₁ → hit j k v Q₂ → hit i k u Q₃ →
                  opModPrincipal 0 (Q₁ (Q₂ opModGen0)) (u 0,u 1) 1 = val i k u)

end ProjectiveTwistorEinsteinGerms.Cards
end
