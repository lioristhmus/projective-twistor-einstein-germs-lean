module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6 at mark zero. The extra domain test is solely
on the old fourfold domains at height one for retained root charts
representing one sky point. Indices may repeat. With the quantizers
fixed on the tags, reserve all active ordered pairs, triangles and
quadruples together on the same finite closed stars. -/
def T_9_12_active_stars_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ Tag : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ] [Fintype Tag]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let z := fun p : P => (p,(0 : MPt))
    let X := P × SkySpinPoint
    let Sky : Set X := (a.retained ×ˢ Metric.closedBall (0 : ℂ) R) ×ˢ univ
    ∀ (label : Tag → α) (core parent : Tag → Set X) (read : Tag → X → Prop)
      {s : Tag → H1PassivePointV1 k} {r : Tag → H3ModQ}
      {B : Tag → Set (H1PassivePointV1 k)} {M : Tag → Set F1PhasePt}
      (I : ∀ i, Thm912MovingModuleChartV1Projective F (label i) (s i) (r i) (B i) (M i))
      (Ω : Tag → Set P) (T S : Tag → Set H3ModQ)
      (χ : Tag → P → H3ModQ → H3ModQ) (f g : Tag → P → OpModSec → OpModSec)
      (Δ : Tag → Set P) (D₀ D₁ D₂ D₃ : Tag → Set F1PhasePt)
      (G H : Tag → P → F1PhasePt → F1PhasePt) (A K : Tag → P → F1ZSym → F1ZSym),
    let idx := fun i => F.base.rootAtlas.index (label i)
    let old := fun i p (q : H3ModQ) =>
      let σ := (Q p).modPatch (idx i)
      (p,skySpinChart σ.1 σ.2 (q 0,q 1))
    let ray := fun i p (q : H3ModQ) => f1ContactToPhase (h912LegCoordV1 (Q p) (idx i) (q 0,q 1))
    let active := fun x : ↥Sky => {i : Tag // x.val ∈ core i}
    (∀ i, h912JoinedChartV1 (Ω i) (T i) (S i) (χ i) (f i) (g i)) →
    (∀ i, h912InverseEdgeV1 (Δ i) (D₀ i) (D₁ i) (D₂ i) (D₃ i) (G i) (H i) (A i) (K i)) →
    (∀ (x : ↥Sky) (i : Tag), x.val ∈ core i →
      ∃ q, (z x.val.1,q) ∈ F.base.rootCore (label i) ∧ old i x.val.1 q = x.val ∧
        z x.val.1 ∈ (I i).Ω ∧ q ∈ Metric.ball (r i) (I i).rV ∧
        x.val.1 ∈ Ω i ∧ q ∈ S i ∧ x.val.1 ∈ Δ i ∧ ray i x.val.1 q 1 ∈ D₃ i) →
    (∀ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R,
      let m := F.base.rootAtlas.index
      let dir := fun c (q : H3ModQ) =>
        let σ := (Q p).modPatch (m c)
        (p,skySpinChart σ.1 σ.2 (q 0,q 1))
      ∀ c d e h : α, ∀ q r u v : H3ModQ,
        (z p,q) ∈ F.base.rootCore c → (z p,r) ∈ F.base.rootCore d →
        (z p,u) ∈ F.base.rootCore e → (z p,v) ∈ F.base.rootCore h →
        dir c q = dir d r → dir c q = dir e u → dir c q = dir h v →
        (p,f1ContactToPhase (h912LegCoordV1 (Q p) (m c) (q 0,q 1)) 1) ∈
          interior {w : P × F1PhasePt | w.2 ∈ (Q w.1).O4Op (m c) (m d) (m e) (m h)}) →
    (∀ (reserve : ↥Sky → (n : Fin 5) → (Fin n.val → Tag) → Set X),
      (∀ (x : ↥Sky) (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x.val ∈ core (ts j)) → reserve x n ts ∈ 𝓝 x.val) →
      ∃ (l : ℕ) (W₀ : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W₀ b ∧
        ∀ b,
          let x := center b
          let star := h4ClosedStar W₀ b
          IsOpen (W₀ b) ∧ (pt b).val ∈ W₀ b ∩ core (tag b) ∧ IsCompact star ∧
          (∀ t, (star ∩ core t).Nonempty → x.val ∈ core t) ∧
          (∀ d, (closure (W₀ b) ∩ closure (W₀ d)).Nonempty →
            x.val ∈ core (tag d) ∧ closure (W₀ d) ⊆ star) ∧
          (∀ t, x.val ∈ core t → read t x.val ∧ star ⊆ parent t) ∧
          ∀ (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x.val ∈ core (ts j)) → star ⊆ reserve x n ts) →
    let Φ := fun i j => h912OldPhaseV1 Q (idx i) (idx j)
    let φ := fun i j => h912OldOpV1 Q (idx i) (idx j)
    let op := fun i j => h912RechartOpV1 (K i) (φ i j) (A j)
    let phase := fun i j => h912RechartPhaseV1 (H i) (Φ i j) (G j)
    let assoc := fun i j l p => (Q p).COp (idx i) (idx j) (idx l)
    let tr := fun i j p => (Q p).tauMod 0 (idx i) (idx j)
    let std := fun i j p v => (I i).iso (z p) (tr i j p ((I j).isoInv (z p) v))
    let word := fun i j => h912JoinedWordV1 (f i) (std i j) (g j)
    let dom := fun i => h912JoinedDomainV1 (T i) (χ i)
    let angle := fun i (Y : Set H3ModQ) (y : X) =>
      ∃ q ∈ Y, old i y.1 q = y ∧ ∃ u ∈ dom i Y y.1, χ i y.1 u = q
    let cone := fun i (Z : Set F1PhasePt) (y : X) =>
      ∃ q, old i y.1 q = y ∧ ∀ t : ℂ, t ≠ 0 → ray i y.1 q t ∈ Z
    let arm := fun i j (Ψ : P → F1PhasePt → F1PhasePt) (ψ : P → F1ZSym → F1ZSym)
        (Λ : Set P) (D : Set F1PhasePt) =>
      ∃ J M Z N X, IsOpen D ∧ f1IsConic D ∧ D ⊆ M ∧
        (∀ p ∈ Λ, ∀ u ∈ D, G i p u ∈ Z ∧ Ψ p u ∈ J ∧ G j p (Ψ p u) ∈ N ∧
          h912RechartPhaseV1 (H i) Ψ (G j) p (G i p u) = G j p (Ψ p u)) ∧
        h912RechartedEdgeV1 Λ X J M Z N (H i) Ψ (G j) (H j) (K i) ψ (A j) (K j)
    let pair := fun i j (U : Set X) =>
      ∃ (Λ : Set P) (Y Z : Set H3ModQ) (R : P → OpModSec → OpModSec),
        let back := fun p v => (I j).iso (z p) (R p ((I i).isoInv (z p) v))
        let inv := h912JoinedWordV1 (f j) back (g i)
        IsOpen Λ ∧ IsOpen Y ∧ IsOpen Z ∧
        (∀ y ∈ U, y.1 ∈ Λ ∧ angle i Y y ∧ angle j Z y) ∧
        (∀ p ∈ Λ, h912JoinedInverseV1 Z (tr i j p) (R p) ∧ h912JoinedInverseV1 Y (R p) (tr i j p)) ∧
        h912JoinedOpenV1 Λ (T i) (χ i) Y ∧ h912JoinedOpenV1 Λ (T j) (χ j) Z ∧
        h912JoinedEdgeV1 Λ Y Z (T j) (dom i Y) (dom j Z) (χ j) (f i) (f j) (g j) (std i j) ∧
        h912JoinedEdgeV1 Λ Z Y (T i) (dom j Z) (dom i Y) (χ i) (f j) (f i) (g i) back ∧
        h912JoinedLawV1 Λ (dom j Z) (dom j Z) (fun p => inv p ∘ word i j p) (fun _ => id) ∧
        h912JoinedLawV1 Λ (dom i Y) (dom i Y) (fun p => word i j p ∘ inv p) (fun _ => id) ∧
        ∃ (B B₁ B₂ : Set P) (V W L M D D' : Set F1PhasePt) (ψ : P → F1ZSym → F1ZSym),
          h912InverseEdgeV1 B V W L M (Φ i j) (Φ j i) (φ i j) ψ ∧
          arm i j (Φ i j) (φ i j) B₁ D ∧ arm j i (Φ j i) ψ B₂ D' ∧
          ∀ y ∈ U, y.1 ∈ B ∧ y.1 ∈ B₁ ∧ y.1 ∈ B₂ ∧
            cone i (D ∩ M) y ∧ cone j (D' ∩ L) y
    let triple := fun i j l (U : Set X) =>
      let m := fun p v => tr i l p ((I l).isoInv (z p) v)
      let left := fun p v => (I i).iso (z p) ((Q p).modAct 0 (idx i) (assoc i j l p) (m p v))
      let right := fun p v => (I i).iso (z p)
        (h912RechartActV1 (Q p) 0 (idx i) (A i p) (K i p (assoc i j l p)) (m p v))
      ∃ (Λ B : Set P) (Y Z W : Set H3ModQ) (M N T' Z' : Set F1PhasePt),
        IsOpen Λ ∧ Λ ⊆ B ∧ IsOpen B ∧ IsOpen Y ∧ IsOpen Z ∧ IsOpen W ∧
        (∀ y ∈ U, y.1 ∈ Λ ∧ angle i Y y ∧ angle j Z y ∧ angle l W y ∧
          cone i N y ∧ ∃ q, old i y.1 q = y ∧ ∀ t : ℂ, t ≠ 0 → G i y.1 (ray i y.1 q t) ∈ Z') ∧
        N ⊆ M ∧ h912OriginalAssociatorV1 B M Q (idx i) (idx j) (idx l) ∧
        h912RechartedTriangleLawsV1 B T' Z' (phase i l) (op i j) (op j l) (op i l) (K i) (assoc i j l) ∧
        (∀ p ∈ Λ, h912RechartedModuleV1 (Q p) 0 (idx i) (A i p) N Z' (h1SymbolCone Y)) ∧
        h912JoinedOpenV1 Λ (T i) (χ i) Y ∧ h912JoinedOpenV1 Λ (T j) (χ j) Z ∧ h912JoinedOpenV1 Λ (T l) (χ l) W ∧
        h912JoinedEdgeV1 Λ Y Z (T j) (dom i Y) (dom j Z) (χ j) (f i) (f j) (g j) (std i j) ∧
        h912JoinedEdgeV1 Λ Z W (T l) (dom j Z) (dom l W) (χ l) (f j) (f l) (g l) (std j l) ∧
        h912JoinedEdgeV1 Λ Y W (T l) (dom i Y) (dom l W) (χ l) (f i) (f l) (g l) (std i l) ∧
        h912JoinedLawV1 Λ (dom i Y) (dom l W) (fun p => word i j p ∘ word j l p) (h912JoinedWordV1 (f i) left (g l)) ∧
        h912JoinedLawV1 Λ (dom i Y) (dom l W) (fun p => word i j p ∘ word j l p) (h912JoinedWordV1 (f i) right (g l))
    let four := fun i j l n (U : Set X) =>
      ∃ (B : Set P) (D Z N : Set F1PhasePt), IsOpen B ∧ IsOpen D ∧ f1IsConic D ∧
        (∀ y ∈ U, y.1 ∈ B ∧ cone i D y) ∧
        (∀ p ∈ B, D ⊆ (Q p).O4Op (idx i) (idx j) (idx l) (idx n) ∧
          ∀ u ∈ D, G i p u ∈ Z ∧ G j p (Φ i j p u) ∈ N ∧ phase i j p (G i p u) = G j p (Φ i j p u)) ∧
        h912RechartedAssociatorV1 B Z (K i) (assoc i j l) ∧
        h912RechartedAssociatorV1 B Z (K i) (assoc i l n) ∧
        h912RechartedAssociatorV1 B Z (K i) (assoc i j n) ∧
        h912RechartedAssociatorV1 B N (K j) (assoc j l n) ∧
        h912SymbolEquationV1 0 B Z (fun p => K i p (φ i j p (assoc j l n p)))
          (fun p => op i j p (K j p (assoc j l n p))) ∧
        h912SymbolEquationV1 0 B Z
          (fun p => f1ZProd 0 0 (K i p (assoc i j l p)) (K i p (assoc i l n p)))
          (fun p => f1ZProd 0 0 (op i j p (K j p (assoc j l n p))) (K i p (assoc i j n p)))
    ∀ (U₀ : ↥Sky → Set X), (∀ x, U₀ x ∈ 𝓝 x.val) →
    ∃ U : ↥Sky → Set X,
      (∀ x, IsOpen (U x) ∧ x.val ∈ U x ∧ U x ⊆ U₀ x ∧
        (∀ i j : active x, ∃ V, IsOpen V ∧ U x ⊆ V ∧ pair i.val j.val V) ∧
        (∀ i j l : active x, ∃ V, IsOpen V ∧ U x ⊆ V ∧ triple i.val j.val l.val V) ∧
        ∀ i j l n : active x, ∃ V, IsOpen V ∧ U x ⊆ V ∧ four i.val j.val l.val n.val V) ∧
      ∃ (l : ℕ) (W₀ : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W₀ b ∧
        ∀ b,
          let x := center b
          let star := h4ClosedStar W₀ b
          IsOpen (W₀ b) ∧ (pt b).val ∈ W₀ b ∩ core (tag b) ∧ IsCompact star ∧
          (∀ t, (star ∩ core t).Nonempty → x.val ∈ core t) ∧
          (∀ d, (closure (W₀ b) ∩ closure (W₀ d)).Nonempty →
            x.val ∈ core (tag d) ∧ closure (W₀ d) ⊆ star) ∧
          (∀ t, x.val ∈ core t → read t x.val ∧ star ⊆ parent t) ∧ star ⊆ U x

end ProjectiveTwistorEinsteinGerms.Cards
end
