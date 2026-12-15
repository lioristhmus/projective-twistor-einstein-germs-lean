module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a2a: Normalized Standard-Coordinate `τ_J`, Universal Gevrey
Regularity, and Universal Exact Matching (`T_h_4c2d_lorentz_family_tau_j_norm_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given the standard-coordinate intertwiner package `(Φ_std, Φ_stdInv, χ, χInv, lam, J, ψ_std, A, AInv)`
on `(Ω', V_t', V_s', rZ_t', rTh_t', rZ_s', rTh_s')` together with any holomorphic nonvanishing
scalar normalization `mark : Ω' → ℂ` at the basepoint `q₀_tgt ∈ V_t'`, defines
`c p := mark p / J p q₀_tgt` and `τ_J p v := opModSmul (c p) (A p v)` and proves:
1. `c` is holomorphic and nonvanishing on `Ω'`;
2. `fun p => τ_J p opModGen0` is a joint Gevrey module family (`h4JointModuleFamilyV1`) of order `0`
   on `(Ω', V_t')` with order-`0` principal symbol `mark p` at `(q₀_tgt, 1)`;
3. Universal `ψ_std`-semilinearity and `h4JointModuleFamilyV1` preservation for `τ_J` on every
   open subchart `(Ω'', V1, V2)` with `χ(V2) ⊆ V1` and `Φ_std(h3Tube V2) ⊆ h3Tube V1`;
4. Universal exact matching: for any `p ∈ Ω'` and any open preconnected `V2 ⊆ V_t'` containing
   `q₀_tgt` with `χ p(V2) ⊆ V1` and `Φ_std p(h3Tube V2) ⊆ h3Tube V1`, ANY sheaf-locally
   `ψ_std p`-semilinear map `B : OpModSec → OpModSec` with
   `opModPrincipal 0 (B opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 = mark p` agrees identically with `τ_J p`
   on `h1SymbolCone V2` for all analytic sections `v` on `h1SymbolCone V1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a2a: normalized standard-coordinate `τ_J`, universal Gevrey regularity, and
universal exact matching against any sheaf-locally `ψ_std`-semilinear map `B`. -/
def T_h_4c2d_lorentz_family_tau_j_norm_v1 : Prop :=
  ∀ {k : ℕ} (Ω' : Set (H1PassiveParameterV1 k)) (V_t' V_s' : Set H3ModQ) (q₀_tgt : H3ModQ)
    (rZ_t' rTh_t' rZ_s' rTh_s' : ℝ)
    (Φ_std Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (χ χInv : H1PassiveParameterV1 k → H3ModQ → H3ModQ)
    (lam J : H1PassiveParameterV1 k → H3ModQ → ℂ)
    (ψ_std ψ_stdInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (A AInv : H1PassiveParameterV1 k → OpModSec → OpModSec)
    (mark : H1PassiveParameterV1 k → ℂ),
    IsOpen Ω' → IsOpen V_t' → q₀_tgt ∈ V_t' → IsOpen V_s' →
    0 < rZ_t' → 0 < rTh_t' → 0 < rZ_s' → 0 < rTh_s' →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2)
      (Ω' ×ˢ h3Tube V_t' rZ_t' rTh_t') →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2)
      (Ω' ×ˢ h3Tube V_s' rZ_s' rTh_s') →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω' ×ˢ V_t') →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2) (Ω' ×ˢ V_s') →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω' ×ˢ V_t') →
    AnalyticOnNhd ℂ mark Ω' → (∀ p ∈ Ω', mark p ≠ 0) →
    (∀ p ∈ Ω', ∀ q ∈ V_t',
      χ p q ∈ V_s' ∧ χInv p (χ p q) = q ∧ lam p q ≠ 0 ∧ J p q ≠ 0 ∧
      (J p q) ^ 2 =
        (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) ∧
      ∀ t : ℂ, t ≠ 0 →
        Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0])) →
    (∀ p ∈ Ω',
      Set.MapsTo (Φ_std p) (h3Tube V_t' rZ_t' rTh_t') (h3Tube V_s' rZ_s' rTh_s') ∧
      (∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', Φ_stdInv p (Φ_std p pt) = pt) ∧
      (∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', ∀ c : ℂ, c ≠ 0 →
        Φ_std p (pt.1, c • pt.2) = ((Φ_std p pt).1, c • (Φ_std p pt).2)) ∧
      (∀ z ∈ h3Tube V_s' rZ_s' rTh_s', Φ_std p (Φ_stdInv p z) = z)) →
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
        (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω' →
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s' rZ_s' rTh_s' →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t' rZ_t' rTh_t' →
      (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
      f4FamilyIsAnalytic m Ω'' V1 P →
      f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p))) →
    (∀ p ∈ Ω',
      (∀ pt ∈ h1SymbolCone V_t', opModPrincipal 0 (A p opModGen0) pt.1 pt.2 = J p ![pt.1.1, pt.1.2]) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
        0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
        0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
        Set.MapsTo (χ p) V2 V1 →
        Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
          h4GermStdModAct h4GermStdModAct (ψ_std p) (A p)) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
        0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
        0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
        Set.MapsTo (χInv p) V1 V2 →
        Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
          h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p)) ∧
      (∀ (V1 V2 : Set H3ModQ),
        IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
        Set.MapsTo (χ p) V2 V1 → Set.MapsTo (χInv p) V1 V2 →
        (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv p (A p v)) v) ∧
        (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A p (AInv p w)) w))) →
    h4JointModuleFamilyV1 Ω' V_t' 0 (fun p => A p opModGen0) →
    let c : H1PassiveParameterV1 k → ℂ := fun p => mark p / J p q₀_tgt
    let τ_J : H1PassiveParameterV1 k → OpModSec → OpModSec := fun p v => opModSmul (c p) (A p v)
    AnalyticOnNhd ℂ c Ω' ∧
    (∀ p ∈ Ω', c p ≠ 0) ∧
    h4JointModuleFamilyV1 Ω' V_t' 0 (fun p => τ_J p opModGen0) ∧
    (∀ p ∈ Ω', ∀ pt ∈ h1SymbolCone V_t',
      opModPrincipal 0 (τ_J p opModGen0) pt.1 pt.2 = c p * J p ![pt.1.1, pt.1.2]) ∧
    (∀ p ∈ Ω', opModPrincipal 0 (τ_J p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 = mark p) ∧
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
      IsOpen Ω'' → Ω'' ⊆ Ω' →
      IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
      0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
      0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
      (∀ p ∈ Ω'', Set.MapsTo (χ p) V2 V1 ∧
        Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
      (∀ p ∈ Ω'', h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct (ψ_std p) (τ_J p)) ∧
      (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
        h4JointModuleFamilyV1 Ω'' V1 d w →
        h4JointModuleFamilyV1 Ω'' V2 d (fun p => τ_J p (w p)))) ∧
    (∀ p ∈ Ω', ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ) (B : OpModSec → OpModSec),
      IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → IsPreconnected V2 → q₀_tgt ∈ V2 → V2 ⊆ V_t' →
      0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
      0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
      Set.MapsTo (χ p) V2 V1 →
      Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
      (∀ (V1' V2' : Set H3ModQ) (rZ1' rTh1' rZ2' rTh2' : ℝ),
        IsOpen V1' → V1' ⊆ V1 → IsOpen V2' → V2' ⊆ V2 →
        0 < rZ1' → rZ1' ≤ rZ1 → 0 < rTh1' → rTh1' ≤ rTh1 →
        0 < rZ2' → rZ2' ≤ rZ2 → 0 < rTh2' → rTh2' ≤ rTh2 →
        Set.MapsTo (χ p) V2' V1' →
        Set.MapsTo (Φ_std p) (h3Tube V2' rZ2' rTh2') (h3Tube V1' rZ1' rTh1') →
        h4IsOpModSemiOn (h3Tube V1' rZ1' rTh1') (h1SymbolCone V1') (h1SymbolCone V2')
          h4GermStdModAct h4GermStdModAct (ψ_std p) B) →
      opModPrincipal 0 (B opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 = mark p →
      ∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone V1) v →
        opModEqOn (h1SymbolCone V2) (B v) (τ_J p v))

end ProjectiveTwistorEinsteinGerms.Cards

end
