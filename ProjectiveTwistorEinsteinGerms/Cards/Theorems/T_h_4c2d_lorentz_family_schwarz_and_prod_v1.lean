module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a0: Schwarz Reflection for Operator/Module Families,
`opStdModAct` Conjugation, and `f1ZProd` Family Analyticity Closure
(`T_h_4c2d_lorentz_family_schwarz_and_prod_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):
1. Schwarz reflection closure for `f4FamilyIsAnalytic` under `f1ZConj` AND under the
   ruling-swapping conjugation `h4LinearBaseOp swapM ∘ f1ZConj` on arbitrary open conic domains;
2. Schwarz reflection closure for `h4JointModuleFamilyV1` under `opModSecConj`;
3. Pointwise `opStdModAct` conjugation identity:
   `opModSecConj (opStdModAct m d P (opModSecConj v)) = opStdModAct m d (h4LinearBaseOp swapM (f1ZConj P)) v`;
4. Joint `f4FamilyIsAnalytic` closure for `f1ZProd`, plus local-to-global gluing of
   `f4FamilyIsAnalytic` over open conic product covers.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a0: Schwarz reflection for `f4FamilyIsAnalytic` and `h4JointModuleFamilyV1`,
pointwise `opStdModAct` conjugation, and `f1ZProd` / local-to-global `f4FamilyIsAnalytic` closure. -/
def T_h_4c2d_lorentz_family_schwarz_and_prod_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  -- (1) Schwarz reflection for `f4FamilyIsAnalytic` (`f1ZConj` and ruling-swapped `swapConjZSym`).
  ((∀ {k : ℕ} (d : ℤ) (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
      (A : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω →
      f4FamilyIsAnalytic d (h4ConjParamV1 ⁻¹' Ω) U A →
      f4FamilyIsAnalytic d Ω (f1ConjPhaseSet U)
        (fun p : H1PassiveParameterV1 k => f1ZConj (A (h4ConjParamV1 p)))) ∧
   (∀ {k : ℕ} (d : ℤ) (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
      (A : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω →
      f4FamilyIsAnalytic d (h4ConjParamV1 ⁻¹' Ω) U A →
      f4FamilyIsAnalytic d Ω (swapConjPhase ⁻¹' U)
        (fun p : H1PassiveParameterV1 k => h4LinearBaseOp swapM (f1ZConj (A (h4ConjParamV1 p)))))) ∧
  -- (2) Schwarz reflection for `h4JointModuleFamilyV1` under `opModSecConj`.
  (∀ {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (V : Set H3ModQ) (d : ℤ)
      (w : H1PassiveParameterV1 k → OpModSec),
      IsOpen Ω → IsOpen V →
      h4JointModuleFamilyV1 (h4ConjParamV1 ⁻¹' Ω) V d w →
      h4JointModuleFamilyV1 Ω {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V} d
        (fun p : H1PassiveParameterV1 k => opModSecConj (w (h4ConjParamV1 p)))) ∧
  -- (3) Pointwise `opStdModAct` conjugation by `opModSecConj` and `h4LinearBaseOp swapM ∘ f1ZConj`.
  (∀ (V : Set H3ModQ) (rZ rTh : ℝ) (m d : ℤ) (P : F1ZSym) (v : OpModSec),
      IsOpen V → 0 < rZ → 0 < rTh →
      f1ZIsAnalytic m (h3Tube V rZ rTh) P →
      opModIsAnalytic d (h1SymbolCone {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V}) v →
      opModEqOn (h1SymbolCone {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V})
        (opModSecConj (opStdModAct m d P (opModSecConj v)))
        (opStdModAct m d (h4LinearBaseOp swapM (f1ZConj P)) v)) ∧
  -- (4) `f1ZProd` closure and local-to-global gluing for `f4FamilyIsAnalytic`.
  ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m n : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P Q : E → F1ZSym),
      f4FamilyIsAnalytic m Ω U P → f4FamilyIsAnalytic n Ω U Q →
      f4FamilyIsAnalytic (m + n) Ω U (fun μ => f1ZProd m n (P μ) (Q μ))) ∧
   (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym),
      IsOpen Ω → IsOpen U → f1IsConic U →
      (∀ μ ∈ Ω, f1InFiltration m U (P μ)) →
      (∀ μ ∈ Ω, ∀ q ∈ U, ∃ (Ω_loc : Set E) (U_loc : Set F1PhasePt),
        IsOpen Ω_loc ∧ μ ∈ Ω_loc ∧ Ω_loc ⊆ Ω ∧
        IsOpen U_loc ∧ f1IsConic U_loc ∧ q ∈ U_loc ∧ U_loc ⊆ U ∧
        f4FamilyIsAnalytic m Ω_loc U_loc P) →
      f4FamilyIsAnalytic m Ω U P))

end ProjectiveTwistorEinsteinGerms.Cards

end
