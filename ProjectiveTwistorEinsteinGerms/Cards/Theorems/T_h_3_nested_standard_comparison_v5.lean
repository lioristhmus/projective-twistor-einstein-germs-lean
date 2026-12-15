module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology Matrix

/-- The two old actions may use nested, unequal tube windows. In the
second case of the local hypothesis one need only know the marked
uniqueness property on the inner cone obtained from actual descent.
It is enough that the other transition is semilinear on the outer
window. The label of the cone mark may vary with the parameter. -/
def T_h_3_nested_standard_comparison_v5 : Prop :=
  ∀ {E α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (Z : α → Set F1QuadricPt) (o : α)
    (I : α → F1ConeCoverIdx) (V : α → Set H3ModQ) (anchor : α → F1QuadricPt)
    (A B : E → α → α → F1QuadricPt → Set H3ModQ)
    (τ υ : E → α → α → F1QuadricPt → OpModSec → OpModSec)
    (R Q J : E → α → α → F1QuadricPt → ℂ) (u v : E → α → F1QuadricPt → ℂ)
    (σ : E → F1QuadricPt) (x y : E → α → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let W := h1SymbolCone
    let p := fun i => h1RootOpMarkV1 (I i)
    let read := fun i z w => opModPrincipal 0 w (p i z).1 (p i z).2
    let lead := fun (F : E → α → α → F1QuadricPt → OpModSec → OpModSec) s i j z =>
      read i z (F s i j z opModGen0)
    let e := lead τ
    let f := lead υ
    let semi := fun X Y r t φ F =>
      h4IsOpModSemiOn (h3Tube X r t) (W X) (W Y) h4GermStdModAct h4GermStdModAct φ F
    let localHom := fun (D : α → OpModSec → OpModSec) =>
      ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
        ∃ r t, 0 < r ∧ 0 < t ∧ semi X X r t id (D i)
    let glue := fun (T H : E → α → α → F1QuadricPt → OpModSec → OpModSec)
        s (D : α → OpModSec → OpModSec) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (A s i j z)) w →
        opModEqOn (W (B s i j z)) (D i (T s i j z w)) (H s i j z (D j w))
    let carries := fun s (D : α → OpModSec → OpModSec) =>
      ∀ i, σ s ∈ U i → read i (σ s) (D i (opModSmul (x s i) opModGen0)) = y s i
    let framed := fun (L : E → α → α → F1QuadricPt → ℂ) (w : E → α → ℂ) =>
      (∀ s ∈ S, ∀ i, σ s ∈ U i → w s i ≠ 0 ∧ AnalyticAt ℂ (fun a => w a i) s) ∧
      ∀ s ∈ S, ∀ i j, σ s ∈ U i ∩ U j → w s i = L s i j (σ s) * w s j
    let roots := fun (L H : E → α → α → F1QuadricPt → ℂ)
        (g : E → α → F1QuadricPt → ℂ) =>
      (∀ s ∈ S, ∀ i, ∀ z ∈ U i, g s i z ≠ 0 ∧ AnalyticAt ℂ (fun a => g a i z) s) ∧
      (∀ s ∈ S, ∀ i j, ContinuousOn (L s i j) (U i ∩ U j) ∧
        (∀ z ∈ U i ∩ U j, L s i j z ≠ 0 ∧
          L s i j z * g s j z = H s i j z * g s i z ∧
          H s i j z ^ 2 * g s i z ^ 2 = J s i j z * g s j z ^ 2) ∧
        ∀ k, ∀ z ∈ U i ∩ U j ∩ U k, H s i j z * H s j k z = H s i k z) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, ContinuousOn (fun s => L s i j z) S
    let eqMap := fun (D F : α → OpModSec → OpModSec) =>
      ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
        ∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W X) (D i w) (F i w)
    IsOpen S →
    (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsPreconnected (U i) ∧
      IsOpen (V i) ∧ IsPreconnected (V i) ∧
      ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (I i) ∧ p i z ∈ W (V i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    AnalyticOnNhd ℂ σ S → MapsTo σ S f1SkyConeSet →
    framed e x → framed f y → roots e R u → roots f Q v →
    (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
      let X := A s i j z
      let Y := B s i j z
      let T := τ s i j z
      IsOpen X ∧ IsPreconnected X ∧ X ⊆ V j ∧ p j z ∈ W X ∧
      IsOpen Y ∧ IsPreconnected Y ∧ Y ⊆ V i ∧ p i z ∈ W Y ∧
      ∃ r t φ, 0 < r ∧ 0 < t ∧
        semi X Y r t φ T ∧ semi X Y r t φ (υ s i j z) ∧
        ((∃ b c ψ K, 0 < b ∧ 0 < c ∧ semi Y X b c ψ K ∧
          (∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W X) (K (T w)) w) ∧
          (∀ d w, opModIsAnalytic d (W Y) w → opModEqOn (W Y) (T (K w)) w)) ∨
        (∃ (Y' : Set H3ModQ) (b c : ℝ), IsOpen Y' ∧ Y ⊆ Y' ∧ 0 < b ∧ 0 < c ∧
          (∀ d P, f1ZIsAnalytic d (h3Tube X r t) P → f1ZIsAnalytic d (h3Tube Y' b c) (φ P)) ∧
          semi X Y' r t φ (υ s i j z) ∧
          ∀ F : OpModSec → OpModSec, semi X Y' r t φ F →
            opModPrincipal 0 (F opModGen0) (p i z).1 1 = e s i j z →
            ∀ d w, opModIsAnalytic d (W X) w → opModEqOn (W Y) (F w) (T w)))) →
    ∃ (b : E → α → ℂ) (k : E → ℂ),
      let raw := fun s i z => b s i * u s i z / v s i z
      let scale := fun s i => k s * b s i
      let G := fun s i => opModSmul (b s i)
      let N := fun s i => opModSmul (scale s i)
      let M := fun s i => opModSmul (scale s i)⁻¹
      (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧
        AnalyticOnNhd ℂ (fun s => scale s i) S ∧
        ∀ z ∈ U i, AnalyticOnNhd ℂ (fun s => raw s i z) S) ∧
      AnalyticOnNhd ℂ k S ∧
      (∀ s ∈ S, b s o = 1 ∧ k s ≠ 0 ∧
        (∀ i, b s i ^ 2 = 1 ∧ scale s i ≠ 0 ∧
          (∀ z ∈ U i, raw s i z ^ 2 * v s i z ^ 2 = u s i z ^ 2) ∧
          (∀ z ∈ U i, ∀ j, z ∈ U j →
            raw s i z * R s i j z = Q s i j z * raw s j z) ∧
          (σ s ∈ U i → scale s i * x s i = y s i ∧
            (scale s i ^ 2 = 1 ↔ y s i ^ 2 = x s i ^ 2))) ∧
        localHom (G s) ∧ glue τ υ s (G s) ∧
        localHom (N s) ∧ localHom (M s) ∧ glue τ υ s (N s) ∧ glue υ τ s (M s) ∧
        carries s (N s) ∧ (∀ i w, M s i (N s i w) = w ∧ N s i (M s i w) = w) ∧
        (∀ D, localHom D → glue τ υ s D →
          ∃! l : ℂ, eqMap D (fun i w => opModSmul l (N s i w))) ∧
        (∀ D, localHom D → glue τ υ s D → carries s D → eqMap D (N s))) ∧
      (∀ D : E → α → OpModSec → OpModSec,
        (∀ s ∈ S, localHom (D s) ∧ glue τ υ s (D s)) →
        AnalyticOnNhd ℂ (fun s => read o (anchor o) (D s o opModGen0)) S →
        ∃ l : E → ℂ, AnalyticOnNhd ℂ l S ∧
          ∀ s ∈ S, eqMap (D s) (fun i w => opModSmul (l s) (N s i w))) ∧
      ∀ i X, IsOpen X → IsPreconnected X → X ⊆ V i →
        ∀ d w, h4JointModuleFamilyV1 S X d w →
        h4JointModuleFamilyV1 S X d (fun s => N s i (w s)) ∧
        h4JointModuleFamilyV1 S X d (fun s => M s i (w s)) ∧
        ∀ D F : E → α → OpModSec → OpModSec,
          (∀ s ∈ S, localHom (D s) ∧ glue τ υ s (D s) ∧ carries s (D s) ∧
            localHom (F s) ∧ ∀ d' w', opModIsAnalytic d' (W X) w' →
              opModEqOn (W X) (F s i (D s i w')) w') →
          h4JointModuleFamilyV1 S X d (fun s => D s i (w s)) ∧
          h4JointModuleFamilyV1 S X d (fun s => F s i (w s)) ∧
          ∀ r n, ∀ z ∈ S ×ˢ h3ConeDom X,
            h5JetEq n z (fun p : E × H3ModPt => opModToH3Form d (D p.1 i (w p.1)) r p.2.1 p.2.2)
              (fun p => opModToH3Form d (N p.1 i (w p.1)) r p.2.1 p.2.2) ∧
            h5JetEq n z (fun p : E × H3ModPt => opModToH3Form d (F p.1 i (w p.1)) r p.2.1 p.2.2)
              (fun p => opModToH3Form d (M p.1 i (w p.1)) r p.2.1 p.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
