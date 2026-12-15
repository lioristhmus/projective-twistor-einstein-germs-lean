module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix BigOperators

/-- H.1, H.4 and J.6. On the actual three-edge word between two
standard charts, keep the phase and both quantizations on pointed tubes.
Use the given Jacobian root and nonzero mark to construct the module
isomorphisms for this same word. Arbitrary transported sections have
representative-independent mixed jets. Both composites agree with the
identity in all jets on fixed cones inside the moving domains. -/
def T_9_12_mixed_triple_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (μ₀ : E) (q₀ : H3ModQ) (χ η : E → H3ModQ → H3ModQ) (R : E → H3ModQ → ℂ)
    (lam : E → H3ModQ → ℂ)
    (Ω₀ : Set E) (Xt Xs : Set H3ModQ)
    (Vi Vj : Set H3ModQ) (ai bi aj bj : ℝ)
    {Bi Bj B : Set E}
    {Ni Li Wi Nj Lj Wj P U V W : Set F1PhasePt}
    {i iInv j jInv Φ Ψ : E → F1PhasePt → F1PhasePt}
    {ki kiInv kj kjInv A A' : E → F1ZSym → F1ZSym} (m : E → ℂ),
    let r₀ := χ μ₀ q₀
    let T₀ := h3Tube Vi ai bi
    let S₀ := h3Tube Vj aj bj
    let G := h912RechartPhaseV1 i Φ jInv
    let H := h912RechartPhaseV1 j Ψ iInv
    let K := h912RechartOpV1 ki A kjInv
    let K' := h912RechartOpV1 kj A' kiInv
    let localForm := fun (q : H3ModQ) (f : E → F1PhasePt → F1PhasePt) =>
      ∃ (D : Set E) (ρ : ℝ), IsOpen D ∧ μ₀ ∈ D ∧ 0 < ρ ∧
        ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (f p)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (![0,q 0,0,0,q 1] : P9Pt) ρ}
    IsOpen Ω₀ → μ₀ ∈ Ω₀ → IsOpen Xt → q₀ ∈ Xt → IsOpen Xs → r₀ ∈ Xs →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => χ z.1 z.2) (Ω₀ ×ˢ Xt) →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => η z.1 z.2) (Ω₀ ×ˢ Xs) →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => R z.1 z.2) (Ω₀ ×ˢ Xt) →
    AnalyticOnNhd ℂ (fun z : E × H3ModQ => lam z.1 z.2) (Ω₀ ×ˢ Xt) →
    (∀ μ ∈ Ω₀, LeftInvOn (η μ) (χ μ) Xt) →
    (∀ μ ∈ Ω₀, ∀ q ∈ Xt, R μ q ≠ 0 ∧ (R μ q) ^ 2 =
      (fderiv ℂ (fun w => χ μ w 0) q ![1,0] * fderiv ℂ (fun w => χ μ w 1) q ![0,1] -
       fderiv ℂ (fun w => χ μ w 0) q ![0,1] * fderiv ℂ (fun w => χ μ w 1) q ![1,0])) →
    IsOpen Vi → q₀ ∈ Vi → 0 < ai → 0 < bi → μ₀ ∈ Bi →
    h912InverseEdgeV1 Bi Ni T₀ Li Wi i iInv ki kiInv →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => i u.1 u.2) (Bi ×ˢ T₀) →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => iInv u.1 u.2) (Bi ×ˢ Ni) →
    (∀ p ∈ Bi, ∀ x ∈ Ni, i p (iInv p x) = x) →
    h1ChosenStraighteningAxisV1 q₀ 1 ∈ Wi → localForm q₀ i →
    IsOpen Vj → r₀ ∈ Vj → 0 < aj → 0 < bj → μ₀ ∈ Bj →
    h912InverseEdgeV1 Bj Nj S₀ Lj Wj j jInv kj kjInv →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => j u.1 u.2) (Bj ×ˢ S₀) →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => jInv u.1 u.2) (Bj ×ˢ Nj) →
    (∀ p ∈ Bj, ∀ x ∈ Nj, j p (jInv p x) = x) →
    h1ChosenStraighteningAxisV1 r₀ 1 ∈ Wj → localForm r₀ j →
    μ₀ ∈ B → h912InverseEdgeV1 B P U V W Φ Ψ A A' →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => Φ u.1 u.2) (B ×ˢ U) →
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => Ψ u.1 u.2) (B ×ˢ V) →
    (∀ p ∈ B, h1ChosenStraighteningLiouvilleV1 (Φ p) U) →
    i μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W →
    (∀ q ∈ Xt, ∀ p ∈ Ω₀, lam p q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      Φ p (i p (h1ChosenStraighteningAxisV1 q t)) =
        j p (h1ChosenStraighteningAxisV1 (χ p q) (lam p q * t))) →
    AnalyticOnNhd ℂ m Ω₀ → (∀ μ ∈ Ω₀, m μ ≠ 0) →
    ∃ (Ω : Set E) (ρt ρs zt ht zs hs : ℝ) (X Y M N : Set F1PhasePt),
      let Vt := ball q₀ ρt
      let Vs := ball r₀ ρs
      let T := h3Tube Vt zt ht
      let S := h3Tube Vs zs hs
      let J := R
      (Ω ⊆ Ω₀ ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧ Ω ⊆ B ∧
      0 < ρt ∧ Vt ⊆ Xt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Xs ∧ Vs ⊆ Vj ∧
      zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ aj ∧ hs ≤ bj ∧
      T ⊆ Wi ∧ S ⊆ Wj ∧
      h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W V i iInv j jInv Φ Ψ ∧
      (∀ p ∈ Ω, MapsTo (H p) S T₀) ∧
      IsOpen Ω ∧ μ₀ ∈ Ω ∧
      IsOpen Vs ∧ IsPreconnected Vs ∧
      IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
      0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
      AnalyticOnNhd ℂ (fun p : E × F1PhasePt => G p.1 p.2)
        (Ω ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun p : E × F1PhasePt => H p.1 p.2)
        (Ω ×ˢ S) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.1 p.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => η p.1 p.2) (Ω ×ˢ Vs) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) ∧
      AnalyticOnNhd ℂ (fun p : E × H3ModQ => J p.1 p.2) (Ω ×ˢ Vt) ∧
      (∀ μ ∈ Ω, ∀ q ∈ Vt,
        χ μ q ∈ Vs ∧ η μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
        (J μ q) ^ 2 =
          (fderiv ℂ (fun w => χ μ w 0) q ![1, 0] * fderiv ℂ (fun w => χ μ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ μ w 0) q ![0, 1] * fderiv ℂ (fun w => χ μ w 1) q ![1, 0])) ∧
      (∀ μ ∈ Ω,
        Set.MapsTo (G μ) T S ∧
        (∀ pt ∈ T, H μ (G μ pt) = pt) ∧
        (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
          G μ (pt.1, c • pt.2) = ((G μ pt).1, c • (G μ pt).2)) ∧
        (∀ pt ∈ T, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (G μ pt).2 a * (fderiv ℂ (G μ) pt v).1 a =
            ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
          G μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S T (K μ) (G μ)) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap T S (K' μ) (H μ)) ∧
      (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        Set.MapsTo (G μ) V2 V1 → Set.MapsTo (H μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (K' μ (K μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K μ (K' μ Q)) Q)) ∧
      (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        (∀ μ ∈ Δ, Set.MapsTo (G μ) V2 V1) →
        h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => K μ (P μ))) ∧
      (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
        IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
        (∀ μ ∈ Δ, Set.MapsTo (H μ) V1 V2) →
        h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => K' μ (Q μ)))) ∧
      ∃ (Ω' : Set E) (St Rs Ss : Set H3ModQ) (z t : ℝ)
        (F G₀ : E → OpModSec → OpModSec),
        let jets := fun (Δ : Set E) (Z : Set H3ModQ) (u v : E → OpModSec) =>
          ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom Z →
            h5JetEq n p (fun x => u x.1 a (x.2.1 0,x.2.1 1) x.2.2)
              (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        let readJets := fun (Δ : Set E) (Z : Set H3ModQ) (v : E → OpModSec) =>
          ∀ u : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Z) (u μ) (v μ)) → jets Δ Z u v
        (IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
        IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
        IsOpen Rs ∧ IsPreconnected Rs ∧ Rs ⊆ Vs ∧ IsOpen Ss ∧ χ μ₀ q₀ ∈ Ss ∧
        0 < z ∧ z ≤ zt ∧ 0 < t ∧ t ≤ ht ∧
        (∀ μ ∈ Ω',
          let X := χ μ '' St
          IsOpen X ∧ IsPreconnected X ∧ χ μ q₀ ∈ Ss ∧ Ss ⊆ X ∧ X ⊆ Rs ∧
          MapsTo (η μ) X St ∧
          opModPrincipal 0 (F μ opModGen0) (q₀ 0,q₀ 1) 1 = m μ ∧
          (∀ p ∈ h1SymbolCone St, opModPrincipal 0 (F μ opModGen0) p.1 p.2 =
            (m μ / J μ q₀) * J μ ![p.1.1,p.1.2]) ∧
          h4IsOpModSemiOn (h3Tube X zs hs) (h1SymbolCone X) (h1SymbolCone St)
            h4GermStdModAct h4GermStdModAct (K μ) (F μ) ∧
          h4IsOpModSemiOn (h3Tube St z t) (h1SymbolCone St) (h1SymbolCone X)
            h4GermStdModAct h4GermStdModAct (K' μ) (G₀ μ) ∧
          (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
            opModEqOn (h1SymbolCone X) (G₀ μ (F μ v)) v) ∧
          ∀ d w, opModIsAnalytic d (h1SymbolCone St) w →
            opModEqOn (h1SymbolCone St) (F μ (G₀ μ w)) w) ∧
        h4JointModuleFamilyV1 Ω' St 0 (fun μ => F μ opModGen0) ∧
        h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => G₀ μ opModGen0) ∧
        (∀ (Δ : Set E), IsOpen Δ → Δ ⊆ Ω' →
          (∀ d v, h4JointModuleFamilyV1 Δ Rs d v →
            h4JointModuleFamilyV1 Δ St d (fun μ => F μ (v μ))) ∧
          ∀ d w, h4JointModuleFamilyV1 Δ St d w →
            h4JointModuleFamilyV1 Δ Ss d (fun μ => G₀ μ (w μ))) ∧
        (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
          IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
          ((∀ μ ∈ Δ, MapsTo (χ μ) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
            h4JointModuleFamilyV1 Δ Y d (fun μ => F μ (v μ))) ∧
          ((∀ μ ∈ Δ, X ⊆ χ μ '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
            h4JointModuleFamilyV1 Δ X d (fun μ => G₀ μ (w μ)))) ∧
        ∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
          (MapsTo (χ μ) Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
            h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
              h4GermStdModAct h4GermStdModAct (K μ) (F μ)) ∧
          (X ⊆ χ μ '' Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
            h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
              h4GermStdModAct h4GermStdModAct (K' μ) (G₀ μ)) ∧
          (χ μ '' Y = X →
            (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
              opModEqOn (h1SymbolCone X) (G₀ μ (F μ v)) v) ∧
            ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
              opModEqOn (h1SymbolCone Y) (F μ (G₀ μ w)) w)) ∧
        (∀ n, ∀ p ∈ Ω' ×ˢ h3ConeDom St,
          h5JetEq n p (fun x => opModPrincipal 0 (F x.1 opModGen0) (x.2.1 0,x.2.1 1) x.2.2)
            (fun x => (m x.1 / J x.1 q₀) * J x.1 x.2.1)) ∧
        (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
          IsOpen X → X ⊆ Rs → IsOpen Y → Y ⊆ St →
          ((∀ μ ∈ Δ, MapsTo (χ μ) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
            readJets Δ Y (fun μ => F μ (v μ))) ∧
          ((∀ μ ∈ Δ, X ⊆ χ μ '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
            readJets Δ X (fun μ => G₀ μ (w μ)))) ∧
        ∀ (Δ : Set E), IsOpen Δ → Δ ⊆ Ω' →
          (∀ d v, h4JointModuleFamilyV1 Δ Rs d v →
            jets Δ Ss (fun μ => G₀ μ (F μ (v μ))) v) ∧
          ∀ d w, h4JointModuleFamilyV1 Δ St d w →
            jets Δ St (fun μ => F μ (G₀ μ (w μ))) w

end ProjectiveTwistorEinsteinGerms.Cards
end
