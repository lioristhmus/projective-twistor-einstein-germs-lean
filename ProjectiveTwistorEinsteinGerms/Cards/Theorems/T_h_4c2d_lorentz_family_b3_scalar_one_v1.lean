module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4a1m2b: B3 Root-Atlas Anchoring & `J_rev` Unit Cocycle ⇒ `c = 1`
(`T_h_4c2d_lorentz_family_b3_scalar_one_v1`)

Pure statement card (imports ONLY `D_h_4c2d_lorentz_real_family_v1`; single public `Prop`)
isolating the B3 root-atlas anchoring scalar-rigidity step of S3.4a1m2:
given two paired chart comparisons `(comp₁, comp₂)` preserving the original root atlas `A_orig`
at `(p, 0)` and `(h4ConjParamV1 p, 0)`, two glued slice windows `(W₁, W₂)` covering the same target
sky point `(q_t1, q_t2)`, normalized unitary prefixes `(U₁, U₂)` (`f1FirstUnitClass`) relating
`τ_{b₁'b₂'} ∘ FMod₂(i₂', j₂') ∘ τ̄_{a₂'a₁'}` to `c • (U₁ · FMod₁(i₁', j₁'))` on `h1SymbolCone V_t'`,
and the pointwise `J_rev` contact-multiplier cocycle at `(q_t1, q_t2)`:
concludes `c = 1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4a1m2b: B3 root-atlas anchoring + `A_orig.angular` + `skyFrame` transition laws +
pointwise `J_rev` contact-multiplier cocycle force the local module-gluing scalar `c` to be `1`. -/
def T_h_4c2d_lorentz_family_b3_scalar_one_v1 : Prop :=
  ∀ {k : ℕ} {ι α : Type} [Fintype α] {Lam : ℂ}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (p : H1PassiveParameterV1 k)
    (ret : (H1PassiveParameterV1 k × MPt) → ι → H3ModQ → Prop)
    (A_orig : H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun s : H1PassiveParameterV1 k × MPt => O s.1.1 s.1.2) (fun s => s.2) ret)
    {n₁ n₂ : ℕ}
    (ref₁ ref₁_bar : Fin n₁ → ι) (ref₂ ref₂_bar : Fin n₂ → ι)
    (R₁ R₁_bar : IndependentOperatorTuple (Fin n₁))
    (R₂ R₂_bar : IndependentOperatorTuple (Fin n₂))
    (J_aff₁_bar : CalibratedAffineHom (Fin n₁) (Fin n₁))
    (J_aff₂_bar : CalibratedAffineHom (Fin n₂) (Fin n₂))
    (comp₁ : OpPhysicalComparison (Fin n₁) (Fin n₁))
    (comp₂ : OpPhysicalComparison (Fin n₂) (Fin n₂))
    (K_ep1 : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (K_epBar1 : H4OriginalRootAtEndpointV1 (α := α) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0)
    (K_ep2 : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (K_epBar2 : H4OriginalRootAtEndpointV1 (α := α) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0)
    {γ₁ γBar₁ γ₂ γBar₂ : Type} [Fintype γ₁] [Fintype γBar₁] [Fintype γ₂] [Fintype γBar₂]
    (C₁ : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => R₁)
      (fun _ : MPt => (conjCalibratedAffineHom J_aff₁_bar).base 0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₁.modDom 0 c))
    (Cbar₁ : H1SlitProjectiveCalibrationAtlasV1 (α := γBar₁) (fun _ : MPt => conjOpTuple R₁_bar)
      (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R₁_bar).modDom 0 c))
    (C₂ : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => R₂)
      (fun _ : MPt => (conjCalibratedAffineHom J_aff₂_bar).base 0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₂.modDom 0 c))
    (Cbar₂ : H1SlitProjectiveCalibrationAtlasV1 (α := γBar₂) (fun _ : MPt => conjOpTuple R₂_bar)
      (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R₂_bar).modDom 0 c))
    (old₁ : γ₁ → α) (oldBar₁ : γBar₁ → α)
    (old₂ : γ₂ → α) (oldBar₂ : γBar₂ → α)
    (hComp1_aff : comp₁.affHom = conjCalibratedAffineHom J_aff₁_bar)
    (hComp2_aff : comp₂.affHom = conjCalibratedAffineHom J_aff₂_bar),
    (conjCalibratedAffineHom J_aff₁_bar).base 0 = 0 →
    (conjCalibratedAffineHom J_aff₂_bar).base 0 = 0 →
    IsIndependentOperatorObjectV2 Lam (O p.1 p.2) →
    IsIndependentOperatorObjectV2 (star Lam) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) →
    IsIndependentOperatorObjectV2 Lam (conjOpTuple (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)) →
    IsOpFiniteRefinementV2 (O p.1 p.2) R₁ ref₁ →
    IsOpFiniteRefinementV2 (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) R₁_bar ref₁_bar →
    IsOpFiniteRefinementV2 (O p.1 p.2) R₂ ref₂ →
    IsOpFiniteRefinementV2 (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) R₂_bar ref₂_bar →
    h4EndpointKeepsRootAtlasV1 A_orig (p, 0) K_ep1 →
    h4EndpointKeepsRootAtlasV1 A_orig (h4ConjParamV1 p, 0) K_epBar1 →
    h4RootSliceStandardAtV1 C₁ → h4RootSliceStandardAtV1 Cbar₁ →
    (∀ c, A_orig.index (old₁ c) = ref₁ (C₁.index c) ∧ (p, (0 : MPt)) ∈ A_orig.X (old₁ c)) →
    h4SameOriginalRootSliceV1 K_ep1.atlas C₁ old₁ →
    (∀ c s q, (C₁.line c).frame.line (s, q) = (K_ep1.atlas.line (old₁ c)).frame.line (0, q)) →
    (∀ c, A_orig.index (oldBar₁ c) = ref₁_bar (Cbar₁.index c) ∧
      (h4ConjParamV1 p, (0 : MPt)) ∈ A_orig.X (oldBar₁ c) ∧ (0 : MPt) ∈ Cbar₁.X c ∧
      Cbar₁.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar1.atlas.V (oldBar₁ c)}) →
    (∀ (c : γBar₁) (s : MPt) (hs : s ∈ Cbar₁.X c) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar₁.V c))
      (v : H1RootGermRepV1 (conjOpTuple R₁_bar) 0 (Cbar₁.index c) pt),
      v.W ⊆ h1SymbolCone (Cbar₁.V c) →
      h1GermAngularReadV1 (Cbar₁.line c) s hs pt hp (Quot.mk _ v) =
        star ((K_epBar1.atlas.line (oldBar₁ c)).frame.line
          (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (K_epBar1.atlas.standard (oldBar₁ c) 0 (opModSecConj v.rep.val))
            (conjAngular pt.1) (star pt.2))) →
    h4EndpointKeepsRootAtlasV1 A_orig (p, 0) K_ep2 →
    h4EndpointKeepsRootAtlasV1 A_orig (h4ConjParamV1 p, 0) K_epBar2 →
    h4RootSliceStandardAtV1 C₂ → h4RootSliceStandardAtV1 Cbar₂ →
    (∀ c, A_orig.index (old₂ c) = ref₂ (C₂.index c) ∧ (p, (0 : MPt)) ∈ A_orig.X (old₂ c)) →
    h4SameOriginalRootSliceV1 K_ep2.atlas C₂ old₂ →
    (∀ c s q, (C₂.line c).frame.line (s, q) = (K_ep2.atlas.line (old₂ c)).frame.line (0, q)) →
    (∀ c, A_orig.index (oldBar₂ c) = ref₂_bar (Cbar₂.index c) ∧
      (h4ConjParamV1 p, (0 : MPt)) ∈ A_orig.X (oldBar₂ c) ∧ (0 : MPt) ∈ Cbar₂.X c ∧
      Cbar₂.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar2.atlas.V (oldBar₂ c)}) →
    (∀ (c : γBar₂) (s : MPt) (hs : s ∈ Cbar₂.X c) (pt : (ℂ × ℂ) × ℂ)
      (hp : pt ∈ h1SymbolCone (Cbar₂.V c))
      (v : H1RootGermRepV1 (conjOpTuple R₂_bar) 0 (Cbar₂.index c) pt),
      v.W ⊆ h1SymbolCone (Cbar₂.V c) →
      h1GermAngularReadV1 (Cbar₂.line c) s hs pt hp (Quot.mk _ v) =
        star ((K_epBar2.atlas.line (oldBar₂ c)).frame.line
          (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
          opModPrincipal 0 (K_epBar2.atlas.standard (oldBar₂ c) 0 (opModSecConj v.rep.val))
            (conjAngular pt.1) (star pt.2))) →
    ∀ (W₁ : H4RootedPhysicalSliceWindowV1 (h := comp₁.affHom) (k := comp₁.kOp) Cbar₁
        (Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => R₁)
          (fun _ => x0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₁.modDom 0 c))
          C₁ (congrArg (·.base 0) hComp1_aff).symm))
      (W₂ : H4RootedPhysicalSliceWindowV1 (h := comp₂.affHom) (k := comp₂.kOp) Cbar₂
        (Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => R₂)
          (fun _ => x0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R₂.modDom 0 c))
          C₂ (congrArg (·.base 0) hComp2_aff).symm)),
      h4GluedSliceWindowSlitMarkComparisonV1 W₁ comp₁.FMod →
      h4GluedSliceWindowSlitMarkComparisonV1 W₂ comp₂.FMod →
      ∀ (q_t1 q_t2 : ℂ × ℂ),
        (![q_t1.1, q_t1.2] : H3ModQ) ∈ W₁.window →
        (![q_t2.1, q_t2.2] : H3ModQ) ∈ W₂.window →
        P1P1Same (R₁.modPatch W₁.P.j).1 (R₁.modPatch W₁.P.j).2 q_t1
          (R₂.modPatch W₂.P.j).1 (R₂.modPatch W₂.P.j).2 q_t2 →
        ∀ (V_t' : Set H3ModQ) (U_t' : Set F1PhasePt) (U₁ U₂ : F1ZSym) (c : ℂ),
          IsOpen V_t' → (![q_t1.1, q_t1.2] : H3ModQ) ∈ V_t' →
          IsOpen (W₁.P.angle '' V_t') → W₁.P.angle '' V_t' ⊆ W₁.P.source →
          OpModDomLiftsInto (O p.1 p.2) 0 (ref₁ W₁.P.j) U_t' (h1SymbolCone V_t') →
          f1ZIsAnalytic 0 U_t' U₁ → f1FirstUnitClass U_t' U₁ →
          f1ZIsAnalytic 0 U_t' U₂ → f1FirstUnitClass U_t' U₂ →
          (∀ u : OpModSec, opModIsAnalytic 0 (h1SymbolCone (W₁.P.angle '' V_t')) u →
            opModEqOn (h1SymbolCone V_t')
              ((O p.1 p.2).modAct 0 (ref₁ W₁.P.j) U₂
                ((O p.1 p.2).tauMod 0 (ref₁ W₁.P.j) (ref₂ W₂.P.j)
                  (comp₂.FMod W₂.P.i W₂.P.j
                    ((conjOpTuple (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)).tauMod 0
                      (ref₂_bar W₂.P.i) (ref₁_bar W₁.P.i) u))))
              (opModSmul c ((O p.1 p.2).modAct 0 (ref₁ W₁.P.j) U₁ (comp₁.FMod W₁.P.i W₁.P.j u)))) →
          (let O_p := O p.1 p.2
           let Obar_p := conjOpTuple (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
           let y₁' := atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch (ref₁ W₁.P.j)).1 (O_p.modPatch (ref₁ W₁.P.j)).2 q_t1) (ref₁ W₁.P.j)
           let y₁ := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₁_bar W₁.P.i)).1 (Obar_p.modPatch (ref₁_bar W₁.P.i)).2
             (W₁.P.angle ![q_t1.1, q_t1.2] 0, W₁.P.angle ![q_t1.1, q_t1.2] 1)) (ref₁_bar W₁.P.i)
           let y₂ := atlasCoord Obar_p.phiY (Obar_p.Q 0 (Obar_p.modPatch (ref₂_bar W₂.P.i)).1 (Obar_p.modPatch (ref₂_bar W₂.P.i)).2
             (W₂.P.angle ![q_t2.1, q_t2.2] 0, W₂.P.angle ![q_t2.1, q_t2.2] 1)) (ref₂_bar W₂.P.i)
           y₁' ∈ O_p.OY (ref₁ W₁.P.j) (ref₂ W₂.P.j) ∧
           y₁ ∈ Obar_p.OY (ref₁_bar W₁.P.i) (ref₂_bar W₂.P.i) ∧
           Obar_p.phiY (ref₁_bar W₁.P.i) (ref₂_bar W₂.P.i) y₁ = y₂ ∧
           P1P1Same (Obar_p.modPatch (ref₂_bar W₂.P.i)).1 (Obar_p.modPatch (ref₂_bar W₂.P.i)).2
             (W₂.P.angle ![q_t2.1, q_t2.2] 0, W₂.P.angle ![q_t2.1, q_t2.2] 1)
             (Obar_p.modPatch (ref₁_bar W₁.P.i)).1 (Obar_p.modPatch (ref₁_bar W₁.P.i)).2
             (W₁.P.angle ![q_t1.1, q_t1.2] 0, W₁.P.angle ![q_t1.1, q_t1.2] 1) ∧
           (conjCalibratedAffineHom J_aff₂_bar).unit W₂.P.i W₂.P.j y₂ * Obar_p.cY (ref₁_bar W₁.P.i) (ref₂_bar W₂.P.i) y₁ =
             O_p.cY (ref₁ W₁.P.j) (ref₂ W₂.P.j) y₁' * (conjCalibratedAffineHom J_aff₁_bar).unit W₁.P.i W₁.P.j y₁ ∧
           (conjCalibratedAffineHom J_aff₁_bar).unit W₁.P.i W₁.P.j y₁ ≠ 0 ∧
           (conjCalibratedAffineHom J_aff₂_bar).unit W₂.P.i W₂.P.j y₂ ≠ 0 ∧
           atlasCoord (conjOpTuple R₁_bar).phiY ((conjOpTuple R₁_bar).Q 0 ((conjOpTuple R₁_bar).modPatch W₁.P.i).1
             ((conjOpTuple R₁_bar).modPatch W₁.P.i).2 (W₁.P.angle ![q_t1.1, q_t1.2] 0, W₁.P.angle ![q_t1.1, q_t1.2] 1)) W₁.P.i = y₁ ∧
           atlasCoord (conjOpTuple R₂_bar).phiY ((conjOpTuple R₂_bar).Q 0 ((conjOpTuple R₂_bar).modPatch W₂.P.i).1
             ((conjOpTuple R₂_bar).modPatch W₂.P.i).2 (W₂.P.angle ![q_t2.1, q_t2.2] 0, W₂.P.angle ![q_t2.1, q_t2.2] 1)) W₂.P.i = y₂) →
          c = 1

end ProjectiveTwistorEinsteinGerms.Cards

end
