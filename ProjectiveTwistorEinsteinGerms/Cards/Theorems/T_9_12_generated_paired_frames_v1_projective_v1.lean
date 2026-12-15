module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix BigOperators

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 5000 in
/-- H.4 and J.6. Fix one generated output and an ancestor map with
its actual readings. On any common compact chart match two supplied
straightenings of the specified form, retaining their extra properties.
Use the generated quantizations in both directions and the actual
signed generator value. The jointly holomorphic module maps coincide
with the true transition and its local inverse on all analytic sections
at amplitude one over the marked parameter. In other fibres the
identification requires the indicated action and normalization. -/
def T_9_12_generated_paired_frames_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := H1PassiveParameterV1 k
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let d := fun (a b : Bool) (q t : ℂ) => if a = b then t else -(q^2) * t
    let H := fun (σ τ : P1P1Chart) (x : P9Pt) =>
      ![x 0, p1FactorCoord σ.1 τ.1 (x 1), d σ.1 τ.1 (x 1) (x 2),
        d σ.2 τ.2 (x 4) (x 3), p1FactorCoord σ.2 τ.2 (x 4)]
    ∀ p, ∀ hp : p ∈ Ω,
      let μ₀ : E := (p,1)
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let S := B.ray p 1
      ∀ r : Fin out.n → K5Chart,
      let F := fun i j (ν : E) => storedPoint (B.Y ν.1 ν.2) (r i) (r j)
      let C := fun i j (ν : E) => B.Y ν.1 ν.2 (.multiplier (r i) (r j) false)
      let f := fun i j ν => f1ContactSymplect (F i j ν) (C i j ν)
      let op := fun i j (ν : E) => D.op (r i) (r j) (ν.2,ν.1)
      (∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i →
        AtlasSame S.2.1 S.2.2.1 (r i, atlasCoord O.phiY (O.Q 0 a b z) i)
          (S.2.2.2.2.2.1 0 a b z)) →
      (∀ i j, O.OOp i j ⊆ D.O (r i) (r j)) →
      (∀ i j, EqOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (f i j μ₀) (O.OOp i j)) →
      (∀ i j, O.phiOp i j = op i j μ₀) →
      (∀ i j x a b z, O.rootTrans i j x a b z =
        h4P1RootTrans (O.modPatch i) (O.modPatch j) (p1p1Coord (a,b) (O.modPatch i) z)) →
      ∀ keep : Fin out.n → (ℂ × ℂ) → Set E → Set H3ModQ → ℝ → ℝ →
        Set F1PhasePt → Set F1PhasePt → Set F1PhasePt →
        (E → F1PhasePt → F1PhasePt) → (E → F1PhasePt → F1PhasePt) →
        (E → F1ZSym → F1ZSym) → (E → F1ZSym → F1ZSym) →
        (OpModSec → OpModSec) → (OpModSec → OpModSec) → (H3ModQ → ℂ) → Prop,
      ∀ i j (w z : ℂ × ℂ),
      let σ := O.modPatch i
      let τ := O.modPatch j
      let q₀ : H3ModQ := ![w.1,w.2]
      let χ := h912OldAngleV1 σ τ
      let η := h912OldAngleV1 τ σ
      let R := fun q : H3ModQ => h4P1RootTrans σ τ (q 0,q 1)
      (w,(1 : ℂ)) ∈ O.modDom 0 i →
      (z,(1 : ℂ)) ∈ O.modDom 0 j →
      P1P1Same σ.1 σ.2 w τ.1 τ.2 z →
      let valid := fun (I : K5Chart) (x : ℂ × ℂ) =>
        P1P1Same σ.1 σ.2 w I.2 I.1 x ∧ P1P1Same τ.1 τ.2 z I.2 I.1 x ∧
        ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1
      (∃ I x, valid I x) ∧ ∀ I x, valid I x →
      let γ := (I.2,I.1)
      let K := fun l x => J (H (O.modPatch l) γ x)
      let Φ := fun l (ν : E) x => storedPoint (B.Y ν.1 ν.2) I (r l) (K l x)
      let G := fun l (ν : E) x => H γ (O.modPatch l) (L (storedPoint (B.Y ν.1 ν.2) (r l) I x))
      let c := fun l (ν : E) x => B.Y ν.1 ν.2 (.multiplier I (r l) false) (K l x)
      let φ := fun l ν => f1ContactSymplect (Φ l ν) (c l ν)
      let ξ := fun l ν => f1ContactSymplect (G l ν) (fun y => (c l ν (G l ν y))⁻¹)
      let present := fun (l : Fin out.n) (u : ℂ × ℂ) (B' : Set E) (V : Set H3ModQ)
          (a b : ℝ) (N L' W : Set F1PhasePt) (A A' : E → F1ZSym → F1ZSym)
          (F G : OpModSec → OpModSec) (h : H3ModQ → ℂ)
          (K : H1ChosenStraighteningPhaseInverseV1 V a b (φ l μ₀))
          (J : H1ChosenStraighteningOperatorInverseV1 K (A μ₀)) =>
        let q : H3ModQ := ![u.1,u.2]
        let T := h3Tube V a b
        μ₀ ∈ B' ∧ IsOpen V ∧ q ∈ V ∧ 0 < a ∧ 0 < b ∧
        h912InverseEdgeV1 B' N T L' W (φ l) (ξ l) A A' ∧
        AnalyticOnNhd ℂ (fun v : E × F1PhasePt => φ l v.1 v.2) (B' ×ˢ T) ∧
        AnalyticOnNhd ℂ (fun v : E × F1PhasePt => ξ l v.1 v.2) (B' ×ˢ N) ∧
        (∀ ν ∈ B', ∀ y ∈ N, φ l ν (ξ l ν y) = y) ∧
        (∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ W) ∧
        K.inv = ξ l μ₀ ∧ J.inv = A' μ₀ ∧
        H1ChosenStraighteningV1 O 0 l u V a b (φ l μ₀) (A μ₀) F G ∧
        (∀ q ∈ V, h q ≠ 0) ∧
        (∀ Z, IsOpen Z → Z ⊆ V → ∀ v, opModIsAnalytic 0 (h1SymbolCone Z) v →
          ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (G v) pt.1 pt.2 =
            h ![pt.1.1,pt.1.2] * opModPrincipal 0 v pt.1 pt.2) ∧
        keep l u B' V a b N L' W (φ l) (ξ l) A A' F G h
      (∀ l (u : ℂ × ℂ), (u,(1 : ℂ)) ∈ O.modDom 0 l →
        P1P1Same (O.modPatch l).1 (O.modPatch l).2 u I.2 I.1 x →
        ∃ (B' : Set E) (V : Set H3ModQ) (a b : ℝ) (N L' W : Set F1PhasePt)
          (A A' : E → F1ZSym → F1ZSym) (F G : OpModSec → OpModSec) (h : H3ModQ → ℂ)
          (K : H1ChosenStraighteningPhaseInverseV1 V a b (φ l μ₀))
          (J : H1ChosenStraighteningOperatorInverseV1 K (A μ₀)),
          present l u B' V a b N L' W A A' F G h K J) →
      K i (Z q₀) = ![0,0,x.1,0,x.2] ∧ K j (Z (χ q₀)) = ![0,0,x.1,0,x.2] ∧
      ∃ (Bi Bj : Set E) (Vi Vj : Set H3ModQ) (ai bi aj bj : ℝ)
        (Ni Li Wi Nj Lj Wj : Set F1PhasePt) (Ai Ai' Aj Aj' : E → F1ZSym → F1ZSym)
        (Fi Gi Fj Gj : OpModSec → OpModSec) (hi hj : H3ModQ → ℂ)
        (Ki : H1ChosenStraighteningPhaseInverseV1 Vi ai bi (φ i μ₀))
        (Ii : H1ChosenStraighteningOperatorInverseV1 Ki (Ai μ₀))
        (Kj : H1ChosenStraighteningPhaseInverseV1 Vj aj bj (φ j μ₀))
        (Ij : H1ChosenStraighteningOperatorInverseV1 Kj (Aj μ₀)),
        present i w Bi Vi ai bi Ni Li Wi Ai Ai' Fi Gi hi Ki Ii ∧
        present j z Bj Vj aj bj Nj Lj Wj Aj Aj' Fj Gj hj Kj Ij ∧
        let Φ := h912RechartPhaseV1 (φ i) (f i j) (ξ j)
        let ΦInv := h912RechartPhaseV1 (φ j) (f j i) (ξ i)
        let ψ := h912RechartOpV1 Ai (op i j) Aj'
        let ψInv := h912RechartOpV1 Aj (op j i) Ai'
        let f := f1ContactSymplect (O.phiY i j) (O.cY i j)
        (∀ P, ψ μ₀ P = Ai μ₀ (O.phiOp i j (Ij.inv P))) ∧
        (∀ y, φ i μ₀ y ∈ O.OOp i j → Φ μ₀ y = Kj.inv (f (φ i μ₀ y))) ∧
        ∃ (Ω : Set E) (ρt ρs zt ht zs hs : ℝ),
          let Vt := ball q₀ ρt
          let Vs := ball (χ q₀) ρs
          let T := h3Tube Vt zt ht
          let S := h3Tube Vs zs hs
          let lam := fun (_ : E) (_ : H3ModQ) => (1 : ℂ)
          let root := fun (_ : E) => R
          Ω ⊆ pick.domain a ha u v ×ˢ ball (0 : ℂ) v.Re ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
          0 < ρt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Vj ∧
          zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ aj ∧ hs ≤ bj ∧ T ⊆ Wi ∧ S ⊆ Wj ∧
          (∀ q ∈ Vt, O.rootTrans i j 0 σ.1 σ.2 (q 0,q 1) = R q ∧
            ∀ t : ℂ, t ≠ 0 → ((q 0,q 1),t) ∈ O.modDom 0 i ∧
              ((χ q 0,χ q 1),t) ∈ O.modDom 0 j) ∧
          (∀ ν ∈ Ω, MapsTo (ΦInv ν) S (h3Tube Vi ai bi)) ∧
          (IsOpen Ω ∧ μ₀ ∈ Ω ∧
          IsOpen Vs ∧ IsPreconnected Vs ∧
          IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
          0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
          AnalyticOnNhd ℂ (fun p : E × F1PhasePt => Φ p.1 p.2)
            (Ω ×ˢ T) ∧
          AnalyticOnNhd ℂ (fun p : E × F1PhasePt => ΦInv p.1 p.2)
            (Ω ×ˢ S) ∧
          AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.2) (Ω ×ˢ Vt) ∧
          AnalyticOnNhd ℂ (fun p : E × H3ModQ => η p.2) (Ω ×ˢ Vs) ∧
          AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) ∧
          AnalyticOnNhd ℂ (fun p : E × H3ModQ => root p.1 p.2) (Ω ×ˢ Vt) ∧
          (∀ μ ∈ Ω, ∀ q ∈ Vt,
            χ q ∈ Vs ∧ η (χ q) = q ∧ lam μ q ≠ 0 ∧ root μ q ≠ 0 ∧
            (root μ q) ^ 2 =
              (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
               fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
          (∀ μ ∈ Ω,
            Set.MapsTo (Φ μ) T S ∧
            (∀ pt ∈ T, ΦInv μ (Φ μ pt) = pt) ∧
            (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
              Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
            (∀ pt ∈ T, ∀ v : F1PhasePt,
              ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
                ∑ a : Fin 3, pt.2 a * v.1 a) ∧
            (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
              Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam μ q * t, 0, 0]))) ∧
          (∀ μ ∈ Ω, f1IsSheafLocalOpMap S T (ψ μ) (Φ μ)) ∧
          (∀ μ ∈ Ω, f1IsSheafLocalOpMap T S (ψInv μ) (ΦInv μ)) ∧
          (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
            IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
            Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
            (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
            (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) ∧
          (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
            IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
            IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
            (∀ μ ∈ Δ, Set.MapsTo (Φ μ) V2 V1) →
            h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => ψ μ (P μ))) ∧
          (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
            IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
            IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
            (∀ μ ∈ Δ, Set.MapsTo (ΦInv μ) V1 V2) →
            h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => ψInv μ (Q μ)))) ∧
          let B := fun v => Fi (O.tauMod 0 i j (Gj v))
          let m := fun q : H3ModQ => h4P1RootTrans σ τ (q 0,q 1) * hj (χ q) / hi q
          let mark := m q₀
          let jets := fun (Δ : Set E) (V : Set H3ModQ) (v w : E → OpModSec) =>
            ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom V →
              h5JetEq n p (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
                (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          χ q₀ = ![z.1,z.2] ∧ mark ≠ 0 ∧
          ∃ (Ω' : Set E) (St Ss : Set H3ModQ) (z t : ℝ)
            (F G : E → OpModSec → OpModSec),
            IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
            IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
            IsOpen Ss ∧ IsPreconnected Ss ∧ χ q₀ ∈ Ss ∧ Ss ⊆ Vs ∧
            χ '' St = Ss ∧ MapsTo η Ss St ∧
            0 < z ∧ z ≤ zt ∧ 0 < t ∧ t ≤ ht ∧
            (∀ μ ∈ Ω',
              opModPrincipal 0 (F μ opModGen0) (q₀ 0,q₀ 1) 1 = mark ∧
              ∀ p ∈ h1SymbolCone St, opModPrincipal 0 (F μ opModGen0) p.1 p.2 =
                (mark / root μ q₀) * root μ ![p.1.1,p.1.2]) ∧
            h4JointModuleFamilyV1 Ω' St 0 (fun μ => F μ opModGen0) ∧
            h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => G μ opModGen0) ∧
            (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
              IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
              (MapsTo χ Y X → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
                h4JointModuleFamilyV1 Δ Y d (fun μ => F μ (v μ))) ∧
              (MapsTo η X Y → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
                h4JointModuleFamilyV1 Δ X d (fun μ => G μ (w μ)))) ∧
            (∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
              (MapsTo χ Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
                h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                  h4GermStdModAct h4GermStdModAct (ψ μ) (F μ)) ∧
              (MapsTo η X Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
                h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
                  h4GermStdModAct h4GermStdModAct (ψInv μ) (G μ)) ∧
              (MapsTo χ Y X → MapsTo η X Y →
                (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                  opModEqOn (h1SymbolCone X) (G μ (F μ v)) v) ∧
                ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
                  opModEqOn (h1SymbolCone Y) (F μ (G μ w)) w)) ∧
            (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
              IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St → MapsTo χ Y X → MapsTo η X Y →
              (∀ d v, h4JointModuleFamilyV1 Δ X d v →
                jets Δ X (fun μ => G μ (F μ (v μ))) v ∧
                ∀ w : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Y) (w μ) (F μ (v μ))) →
                  h4JointModuleFamilyV1 Δ Y d w ∧ jets Δ Y w (fun μ => F μ (v μ))) ∧
              (∀ d w, h4JointModuleFamilyV1 Δ Y d w →
                jets Δ Y (fun μ => F μ (G μ (w μ))) w ∧
                ∀ v : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone X) (v μ) (G μ (w μ))) →
                  h4JointModuleFamilyV1 Δ X d v ∧ jets Δ X v (fun μ => G μ (w μ)))) ∧
            (∃ Rv : OpModSec → OpModSec,
              let BInv := fun v => Fj (Rv (Gi v))
              ∀ Y₀ ∈ 𝓝 q₀, ∀ X₀ ∈ 𝓝 (χ q₀),
              ∃ (Y : Set H3ModQ) (u v : ℝ),
                let X := χ '' Y
                let WY := h1SymbolCone Y
                let WX := h1SymbolCone X
                IsOpen Y ∧ IsPreconnected Y ∧ q₀ ∈ Y ∧ Y ⊆ Y₀ ∧ Y ⊆ Vi ∧ Y ⊆ St ∧
                IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ X₀ ∧ X ⊆ Vj ∧ X ⊆ Ss ∧
                MapsTo η X Y ∧ OpModOvPair O 0 i j WX WY ∧ OpModOvPair O 0 j i WY WX ∧
                0 < u ∧ u ≤ ai ∧ 0 < v ∧ v ≤ bi ∧
                MapsTo (φ i μ₀) (h3Tube Y u v) Ki.U ∧ MapsTo (φ i μ₀) (h3Tube Y u v) (O.OOp i j) ∧
                MapsTo (fun x => f (φ i μ₀ x)) (h3Tube Y u v) Kj.U ∧
                EqOn (Φ μ₀) (fun x => Kj.inv (f (φ i μ₀ x))) (h3Tube Y u v) ∧
                (∀ q ∈ Y, m q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
                  opModPrincipal 0 (B opModGen0) (q 0,q 1) t = m q) ∧
                (∀ d w, opModIsAnalytic d WY w →
                  opModIsAnalytic d WX (Rv w) ∧ opModEqOn WY (O.tauMod 0 i j (Rv w)) w ∧
                  opModIsAnalytic d WX (BInv w) ∧ opModEqOn WY (B (BInv w)) w ∧
                  opModEqOn WX (BInv w) (G μ₀ w)) ∧
                ∀ d w, opModIsAnalytic d WX w →
                  opModIsAnalytic d WY (B w) ∧ opModEqOn WX (BInv (B w)) w ∧
                  opModEqOn WY (B w) (F μ₀ w)) ∧
            ∀ μ ∈ Ω', ∀ Y : Set H3ModQ, IsOpen Y → Y ⊆ St → IsPreconnected Y → q₀ ∈ Y →
              let X := χ '' Y
              IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ Ss ∧ MapsTo η X Y ∧
              ∀ (B : OpModSec → OpModSec) (s r : ℝ),
                0 < s → s ≤ zs → 0 < r → r ≤ hs →
                opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 = mark →
                (h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                   h4GermStdModAct h4GermStdModAct (ψ μ) B ∨
                 ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
                  ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
                    0 < a → a ≤ u → 0 < b → b ≤ v →
                    MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s r) →
                    h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Z)
                      h4GermStdModAct h4GermStdModAct (ψ μ) B) →
                (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                  opModEqOn (h1SymbolCone Y) (B v) (F μ v)) ∧
                ∀ (BInv : OpModSec → OpModSec) d w, opModIsAnalytic d (h1SymbolCone Y) w →
                  opModIsAnalytic d (h1SymbolCone X) (BInv w) →
                  opModEqOn (h1SymbolCone Y) (B (BInv w)) w →
                  opModEqOn (h1SymbolCone X) (BInv w) (G μ w)

end ProjectiveTwistorEinsteinGerms.Cards
end
