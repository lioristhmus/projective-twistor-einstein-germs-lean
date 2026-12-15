module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix BigOperators

/-- Definition 2.1, H.1 and J.6. For each pair of model charts, retain
the entire graph of their matched angles over the compact parameter
set and any closed amplitude disk of radius at least one strictly inside
the parent. One finite choice of standardizations and intertwiners
covers this graph by closed balls with a common positive enlargement
inside the open comparison domains. The same choice covers amplitude
one. The operator words use the original generated edges and inverse
height multipliers. Both inverse identities hold on sections and on
all mixed jets, with regularity for any representative agreeing on
the open restriction. -/
def T_9_12_generated_disk_refinement_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := H1PassiveParameterV1 k
    let M := Ω ×ˢ ball (0 : ℂ) v.Re
    let U := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.D.chart i}
    let b := fun q : H3ModQ => (q 0,q 1)
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let A := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let pt := fun q => f1ContactToPhase (A q)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let ψ := fun _ : E => f1ContactSymplect J (fun _ => 1)
    let ξ := fun _ : E => f1ContactSymplect L (fun _ => 1)
    let point := fun i j (ν : E) => storedPoint (B.Y ν.1 ν.2) i j
    let C := fun i j (ν : E) => B.Y ν.1 ν.2 (.multiplier i j false)
    let f := fun i j ν => f1ContactSymplect (point i j ν) (C i j ν)
    let op := fun i j (ν : E) => D.op i j (ν.2,ν.1)
    let chart := fun (i : K5Chart) (q₀ : H3ModQ) (μ₀ : E)
        (Δ : Set E) (ρ a b : ℝ) (N L₀ W : Set F1PhasePt)
        (kQ kInv : E → F1ZSym → F1ZSym) =>
      let V := ball q₀ ρ
      let T := h3Tube V a b
      IsOpen Δ ∧ μ₀ ∈ Δ ∧ Δ ⊆ M ∧
      0 < ρ ∧ IsOpen V ∧ IsPreconnected V ∧ q₀ ∈ V ∧ 0 < a ∧ 0 < b ∧ N ⊆ U i ∧
      h912InverseEdgeV1 Δ N T L₀ W ψ ξ kQ kInv ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Δ ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ξ u.1 u.2) (Δ ×ˢ N) ∧
      (∀ p ∈ Δ, ∀ x ∈ N, ψ p (ξ p x) = x) ∧
      h1ChosenStraighteningAxisV1 q₀ 1 ∈ W ∧
      (∃ (D : Set E) (r : ℝ), IsOpen D ∧ μ₀ ∈ D ∧ 0 < r ∧
        ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (ψ p)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (Z q₀) r}) ∧
      W = T ∧ (∀ p ∈ Δ, L₀ = ψ p '' T) ∧
      (∀ p ∈ Δ, h1ChosenStraighteningLiouvilleV1 (ψ p) T ∧
        h1ChosenStraighteningLiouvilleV1 (ξ p) N) ∧
      ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 →
        h1ChosenStraighteningAxisV1 q t ∈ W ∧ pt q t ∈ L₀ ∧
        ∀ p ∈ Δ, ψ p (h1ChosenStraighteningAxisV1 q t) = pt q t ∧
          ξ p (pt q t) = h1ChosenStraighteningAxisV1 q t
    let jets := fun (Δ : Set E) (V : Set H3ModQ) (v w : E → OpModSec) =>
      ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom V →
        h5JetEq n p (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
          (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
    IsOpen M ∧ a.retained ×ˢ closedBall (0 : ℂ) 1 ⊆ M ∧
    (∀ q, J (Z q) = A q ∧ L (A q) = Z q ∧ ∀ ν t, t ≠ 0 →
      ψ ν (h1ChosenStraighteningAxisV1 q t) = pt q t ∧
      ξ ν (pt q t) = h1ChosenStraighteningAxisV1 q t) ∧
    ∀ r : ℝ, 1 ≤ r → r < v.Re →
    a.retained ×ˢ closedBall (0 : ℂ) r ⊆ M ∧
    ∀ (i j : K5Chart),
      let σ := (i.2,i.1)
      let τ := (j.2,j.1)
      let χ := h912OldAngleV1 σ τ
      let η := h912OldAngleV1 τ σ
      let R := fun q => h4P1RootTrans σ τ (b q)
      let α := fun ν q => C i j ν (A q)
      let lam := fun ν q => (α ν q)⁻¹
      let β := fun ν r => C j i ν (A r)
      let comparison := fun (q₀ : H3ModQ) (μ₀ : E) (Ω' : Set E)
          (St Ss : Set H3ModQ) (z t : ℝ) (F G : E → OpModSec → OpModSec) =>
        ∃ (Δ : Set E) (V W : Set F1PhasePt) (ρ : ℝ)
          (Bi : Set E) (ρi ai bi : ℝ) (Ni Li Wi : Set F1PhasePt)
          (ki kiInv : E → F1ZSym → F1ZSym)
          (Bj : Set E) (ρj aj bj : ℝ) (Nj Lj Wj : Set F1PhasePt)
          (kj kjInv : E → F1ZSym → F1ZSym)
          (Λ : Set E) (ρt ρs zt ht zs hs : ℝ) (X Y M₁ N₁ : Set F1PhasePt),
          let Xt := ball q₀ ρ
          let Xs := χ '' Xt
          let Vi := ball q₀ ρi
          let Vj := ball (χ q₀) ρj
          let T₀ := h3Tube Vi ai bi
          let S₀ := h3Tube Vj aj bj
          let Vt := ball q₀ ρt
          let Vs := ball (χ q₀) ρs
          let T := h3Tube Vt zt ht
          let S := h3Tube Vs zs hs
          let Φ := h912RechartPhaseV1 ψ (f i j) ξ
          let ΦInv := h912RechartPhaseV1 ψ (f j i) ξ
          let K := h912RechartOpV1 ki (op i j) kjInv
          let KInv := h912RechartOpV1 kj (op j i) kiInv
          let root := fun (_ : E) => R
          Ω' ⊆ Λ ∧ St ⊆ Vt ∧ Ss ⊆ Vs ∧ z ≤ zt ∧ t ≤ ht ∧
          chart i q₀ μ₀ Bi ρi ai bi Ni Li Wi ki kiInv ∧
          chart j (χ q₀) μ₀ Bj ρj aj bj Nj Lj Wj kj kjInv ∧
          (IsOpen Δ ∧ μ₀ ∈ Δ ∧ Δ ⊆ M ∧ V ⊆ D.O j i ∧ W ⊆ D.O i j ∧
            h912InverseEdgeV1 Δ (U j) (D.O_par i j) V W (f i j) (f j i) (op i j) (op j i) ∧
            AnalyticOnNhd ℂ (fun z : E × F1PhasePt => f i j z.1 z.2) (Δ ×ˢ D.O_par i j) ∧
            AnalyticOnNhd ℂ (fun z : E × F1PhasePt => f j i z.1 z.2) (Δ ×ˢ V) ∧
            (∀ ν ∈ Δ, h1ChosenStraighteningLiouvilleV1 (f i j ν) (D.O_par i j)) ∧
            0 < ρ ∧ IsOpen Xs ∧ IsPreconnected Xs ∧ χ q₀ ∈ Xs ∧
            AnalyticOnNhd ℂ (fun z : E × H3ModQ => χ z.2) (M ×ˢ Xt) ∧
            AnalyticOnNhd ℂ (fun z : E × H3ModQ => η z.2) (M ×ˢ Xs) ∧
            AnalyticOnNhd ℂ (fun z : E × H3ModQ => R z.2) (M ×ˢ Xt) ∧
            AnalyticOnNhd ℂ (fun z : E × H3ModQ => α z.1 z.2) (M ×ˢ Xt) ∧
            AnalyticOnNhd ℂ (fun z : E × H3ModQ => lam z.1 z.2) (M ×ˢ Xt) ∧
            AnalyticOnNhd ℂ (fun z : E × H3ModQ => β z.1 z.2) (M ×ˢ Xs) ∧
            LeftInvOn η χ Xt ∧ LeftInvOn χ η Xs ∧
            (∀ q ∈ Xt, R q ≠ 0 ∧ R q ^ 2 =
              (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
               fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0])) ∧
            ψ μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W ∧
            (∀ q ∈ Xt, ∀ ν ∈ M, lam ν q ≠ 0 ∧
              ∀ t : ℂ, t ≠ 0 →
                f i j ν (ψ ν (h1ChosenStraighteningAxisV1 q t)) =
                  ψ ν (h1ChosenStraighteningAxisV1 (χ q) (lam ν q * t))) ∧
            ∀ q ∈ Xt,
              P1P1Same i.2 i.1 (b q) j.2 j.1 (b (χ q)) ∧
              ModelSkyIn B.D (A q) ∧ ModelSkyIn B.D (A (χ q)) ∧
              ∀ ν ∈ M,
                let S := B.ray ν.1 ν.2
                AtlasSame S.2.1 S.2.2.1 (i,A q) (j,A (χ q)) ∧
                point i j ν (A q) = A (χ q) ∧ point j i ν (A (χ q)) = A q ∧
                α ν q ≠ 0 ∧ β ν (χ q) = lam ν q ∧
                (i = j → α ν q = 1 ∧ R q = 1) ∧
                ∀ t : ℂ, t ≠ 0 →
                  pt q t ∈ W ∧ pt (χ q) t ∈ V ∧
                  f i j ν (pt q t) = pt (χ q) (lam ν q * t) ∧
                  f j i ν (pt (χ q) t) = pt q (α ν q * t) ∧
                  ξ ν (f i j ν (pt q t)) = h1ChosenStraighteningAxisV1 (χ q) (lam ν q * t) ∧
                  ξ ν (f j i ν (pt (χ q) t)) = h1ChosenStraighteningAxisV1 q (α ν q * t)) ∧
          (Λ ⊆ M ∧ Λ ⊆ Bi ∧ Λ ⊆ Bj ∧ Λ ⊆ Δ ∧
            0 < ρt ∧ Vt ⊆ Xt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Xs ∧ Vs ⊆ Vj ∧
            zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ aj ∧ hs ≤ bj ∧
            T ⊆ Wi ∧ S ⊆ Wj ∧
            h912OldTubesV1 Λ T₀ S₀ T S X Y M₁ N₁ Li Lj W V ψ ξ ψ ξ (f i j) (f j i) ∧
            (∀ p ∈ Λ, MapsTo (ΦInv p) S T₀) ∧
            IsOpen Λ ∧ μ₀ ∈ Λ ∧
            IsOpen Vs ∧ IsPreconnected Vs ∧
            IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
            0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
            AnalyticOnNhd ℂ (fun p : E × F1PhasePt => Φ p.1 p.2)
              (Λ ×ˢ T) ∧
            AnalyticOnNhd ℂ (fun p : E × F1PhasePt => ΦInv p.1 p.2)
              (Λ ×ˢ S) ∧
            AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.2) (Λ ×ˢ Vt) ∧
            AnalyticOnNhd ℂ (fun p : E × H3ModQ => η p.2) (Λ ×ˢ Vs) ∧
            AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Λ ×ˢ Vt) ∧
            AnalyticOnNhd ℂ (fun p : E × H3ModQ => root p.1 p.2) (Λ ×ˢ Vt) ∧
            (∀ μ ∈ Λ, ∀ q ∈ Vt,
              χ q ∈ Vs ∧ η (χ q) = q ∧ lam μ q ≠ 0 ∧ root μ q ≠ 0 ∧
              (root μ q) ^ 2 =
                (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
                 fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
            (∀ μ ∈ Λ,
              Set.MapsTo (Φ μ) T S ∧
              (∀ pt ∈ T, ΦInv μ (Φ μ pt) = pt) ∧
              (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
                Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
              (∀ pt ∈ T, ∀ v : F1PhasePt,
                ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
                  ∑ a : Fin 3, pt.2 a * v.1 a) ∧
              (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
                Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam μ q * t, 0, 0]))) ∧
            (∀ μ ∈ Λ, f1IsSheafLocalOpMap S T (K μ) (Φ μ)) ∧
            (∀ μ ∈ Λ, f1IsSheafLocalOpMap T S (KInv μ) (ΦInv μ)) ∧
            (∀ μ ∈ Λ, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
              Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
              (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (KInv μ (K μ P)) P) ∧
              (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (K μ (KInv μ Q)) Q)) ∧
            (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
              IsOpen Δ → Δ ⊆ Λ → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
              (∀ μ ∈ Δ, Set.MapsTo (Φ μ) V2 V1) →
              h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => K μ (P μ))) ∧
            (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
              IsOpen Δ → Δ ⊆ Λ → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
              IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
              (∀ μ ∈ Δ, Set.MapsTo (ΦInv μ) V1 V2) →
              h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => KInv μ (Q μ)))) ∧
          (∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
            (MapsTo χ Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
              h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                h4GermStdModAct h4GermStdModAct (K μ) (F μ)) ∧
            (MapsTo η X Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
              h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
                h4GermStdModAct h4GermStdModAct (KInv μ) (G μ)) ∧
            (MapsTo χ Y X → MapsTo η X Y →
              (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                opModEqOn (h1SymbolCone X) (G μ (F μ v)) v) ∧
              ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
                opModEqOn (h1SymbolCone Y) (F μ (G μ w)) w)) ∧
          ∀ μ ∈ Ω', ∀ Y : Set H3ModQ, IsOpen Y → Y ⊆ St → IsPreconnected Y → q₀ ∈ Y →
            let X := χ '' Y
            IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ Ss ∧ MapsTo η X Y ∧
            ∀ (B : OpModSec → OpModSec) (s r : ℝ),
              0 < s → s ≤ zs → 0 < r → r ≤ hs →
              opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 = R q₀ →
              (h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                 h4GermStdModAct h4GermStdModAct (K μ) B ∨
               ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
                ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
                  0 < a → a ≤ u → 0 < b → b ≤ v →
                  MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s r) →
                  h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Z)
                    h4GermStdModAct h4GermStdModAct (K μ) B) →
              (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                opModEqOn (h1SymbolCone Y) (B v) (F μ v)) ∧
              ∀ (BInv : OpModSec → OpModSec) d w, opModIsAnalytic d (h1SymbolCone Y) w →
                opModIsAnalytic d (h1SymbolCone X) (BInv w) →
                opModEqOn (h1SymbolCone Y) (B (BInv w)) w →
                opModEqOn (h1SymbolCone X) (BInv w) (G μ w)
      let selected := fun (μ₀ : E) (q₀ : H3ModQ) (Ω' : Set E) (St Ss : Set H3ModQ)
          (z t : ℝ) (F G : E → OpModSec → OpModSec) =>
        (IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ M ∧
          IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧
          IsOpen Ss ∧ IsPreconnected Ss ∧ χ q₀ ∈ Ss ∧
          χ '' St = Ss ∧ MapsTo η Ss St ∧ 0 < z ∧ 0 < t ∧
          (∀ μ ∈ Ω',
            opModPrincipal 0 (F μ opModGen0) (q₀ 0,q₀ 1) 1 = R q₀ ∧
            (∀ p ∈ h1SymbolCone St, opModPrincipal 0 (F μ opModGen0) p.1 p.2 =
              R ![p.1.1,p.1.2]) ∧
            (i = j → ∀ q ∈ St, ∀ s : ℂ, s ≠ 0 →
              opModPrincipal 0 (F μ opModGen0) (q 0,q 1) s = 1)) ∧
          h4JointModuleFamilyV1 Ω' St 0 (fun μ => F μ opModGen0) ∧
          h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => G μ opModGen0) ∧
          (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
            IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
            (MapsTo χ Y X → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
              h4JointModuleFamilyV1 Δ Y d (fun μ => F μ (v μ))) ∧
            (MapsTo η X Y → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
              h4JointModuleFamilyV1 Δ X d (fun μ => G μ (w μ)))) ∧
          (∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
            MapsTo χ Y X → MapsTo η X Y →
            (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
              opModEqOn (h1SymbolCone X) (G μ (F μ v)) v) ∧
            ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
              opModEqOn (h1SymbolCone Y) (F μ (G μ w)) w) ∧
          comparison q₀ μ₀ Ω' St Ss z t F G) ∧
        (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
          IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St → MapsTo χ Y X → MapsTo η X Y →
          (∀ d v, h4JointModuleFamilyV1 Δ X d v →
            jets Δ X (fun μ => G μ (F μ (v μ))) v ∧
            ∀ w : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Y) (w μ) (F μ (v μ))) →
              h4JointModuleFamilyV1 Δ Y d w ∧ jets Δ Y w (fun μ => F μ (v μ))) ∧
          (∀ d w, h4JointModuleFamilyV1 Δ Y d w →
            jets Δ Y (fun μ => F μ (G μ (w μ))) w ∧
            ∀ v : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone X) (v μ) (G μ (w μ))) →
              h4JointModuleFamilyV1 Δ X d v ∧ jets Δ X v (fun μ => G μ (w μ))))
      let Q := {q : H3ModQ | ‖q 0‖ ≤ 1 ∧ ‖q 1‖ ≤ 1}
      let angles := (Q ×ˢ Q) ∩ {x : H3ModQ × H3ModQ |
        P1P1Same i.2 i.1 (b x.1) j.2 j.1 (b x.2)}
      let K := (a.retained ×ˢ closedBall (0 : ℂ) r) ×ˢ angles
      IsCompact K ∧
      IsCompact ((fun x : E × H3ModQ × H3ModQ => (x.1,x.2.1)) '' K) ∧
      (∀ x ∈ angles, χ x.1 = x.2 ∧ η x.2 = x.1) ∧
      ∃ (s : Finset K) (d : ↥s → ℝ) (δ : ℝ) (Ω' : ↥s → Set E)
          (St Ss : ↥s → Set H3ModQ) (z t : ↥s → ℝ) (F G : ↥s → E → OpModSec → OpModSec),
        0 < δ ∧
        (∀ c : ↥s, 0 < d c ∧
          closedBall c.val.val (d c + δ) ⊆ Ω' c ×ˢ (St c ×ˢ Ss c) ∧
          selected c.val.val.1 c.val.val.2.1 (Ω' c) (St c) (Ss c) (z c) (t c) (F c) (G c)) ∧
        (∀ x ∈ K, ∃ c : ↥s, x ∈ closedBall c.val.val (d c) ∧ x ∈ Ω' c ×ˢ (St c ×ˢ Ss c)) ∧
        (∀ p ∈ a.retained, ∀ ε : ℂ, ‖ε‖ ≤ r → ∀ q ∈ Q,
          (∃ q' ∈ Q, P1P1Same i.2 i.1 (b q) j.2 j.1 (b q')) →
          ∃ c : ↥s, (p,ε) ∈ Ω' c ∧ q ∈ St c ∧ χ q ∈ Ss c) ∧
        ∀ p ∈ a.retained, ∀ x ∈ angles,
          ∃ c : ↥s, ((p,(1 : ℂ)),x) ∈ closedBall c.val.val (d c) ∧
            (p,(1 : ℂ)) ∈ Ω' c ∧ x.1 ∈ St c ∧ x.2 ∈ Ss c

end ProjectiveTwistorEinsteinGerms.Cards
end
