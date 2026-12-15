module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology Matrix

/-- H.3 and G.4, comparison on a fixed relative support in common standard
charts. The two root lines have actual local generator coordinates u, v
and flat transition factors g, h. The initial Hom has the local simple
symbol law up to an arbitrary unit, with no matching of the units imposed.
On each restricted pair the two routes intertwine the same old operator
map. No equality of the two routes is required. The normalized comparison
and its inverse act on whole joint families. The remaining scalar on the
complete cone is fixed by the moving vector, including when its chart varies. -/
def T_h_3_relative_cone_framing_v5 : Prop :=
  ∀ {E α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype α]
    (S : Set E) (I : α → F1ConeCoverIdx) (Z : α → Set F1QuadricPt)
    (V : α → Set H3ModQ) (r t : α → ℝ) (anchor : α → F1QuadricPt)
    (g h : E → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (u v : E → α → F1QuadricPt → ℂ)
    (ψ : E → α → F1ZSym → F1ZSym)
    (F G : E → α → OpModSec → OpModSec)
    (τ υ : E → α → α → OpModSec → OpModSec) (P : E → α → α → F1ZSym)
    (X Y : E → α → α → F1QuadricPt → Set H3ModQ)
    (σ : E → F1QuadricPt) (m : E → α) (x y : E → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let W := h1SymbolCone
    let p := fun i => h1RootOpMarkV1 (I i)
    let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
    let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
    let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
    let semi := fun A B z l f H =>
      h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
    let inv := fun A B (H K : OpModSec → OpModSec) =>
      (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
      (∀ d w, opModIsAnalytic d (W B) w →
        opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
      (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
        opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
      (∀ d c w, opModIsAnalytic d (W B) w →
        opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
    let glue := fun s (D : α → OpModSec → OpModSec) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
        opModEqOn (W (Y s i j z)) (D i (τ s i j w)) (T s i j (D j w))
    let localHom := fun s (D : α → OpModSec → OpModSec) =>
      (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (D i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, read i z (D i (τ s i j opModGen0)) =
        read i z (D i opModGen0) * read i z (τ s i j opModGen0)
    let carries := fun s (D : α → OpModSec → OpModSec) =>
      let i := m s
      read i (σ s) (D i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
    g4IsRelConeLocalSystem S g → g4IsRelConeLocalSystem S h →
    (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
      0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (I i) ∧ p i z ∈ W (V i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
    (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, I (m s') = I (m s)) →
    g4IsWholeParamFrame S (fun s => I (m s)) σ x →
    g4IsWholeParamFrame S (fun s => I (m s)) σ y →
    (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
      AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
      h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
      (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
        h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
        h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
    (∀ s ∈ S, ∀ i,
      semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
      (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
        f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
      (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
        read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
    (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
      let A := X s i j z
      let B := Y s i j z
      let L := F s i ∘ τ s i j
      let R := T s i j ∘ F s j
      IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
      IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
      ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
        0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
        semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
        f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
        (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
        (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
        (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
          opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
        (∀ d l w, opModIsAnalytic d (W A) w →
          opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
        read i z (τ s i j opModGen0) * u s i z = g s (I i) (I j) z * u s j z ∧
        read i z (L opModGen0) =
          read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
        ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
          h s (I i) (I j) z * (read j z w * v s j z)) →
    ∃ (b : E → F1ConeCoverIdx → ℂ) (k : E → ℂ),
      let scale := fun s i => k s * b s (I i) / a s i
      let N := fun s i w => opModSmul (scale s i) (F s i w)
      let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
      g4IsRelConeLocalSystemIso S h g (fun s J _ => b s J) ∧
      AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
      g4PreservesWholeFrame S (fun s => I (m s)) σ y x (fun s J _ => k s * b s J) ∧
      (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
        (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
          h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
          h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
      (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
        semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
        inv (V i) (V i) (N s i) (M s i) ∧
        ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (I i) * u s i z) ∧
        localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
      (∀ s ∈ S, ∀ D : α → OpModSec → OpModSec,
        localHom s D → glue s D →
        ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
          opModEqOn (W (V i)) (D i w) (opModSmul l (N s i w))) ∧
      (∀ s ∈ S, ∀ D : α → OpModSec → OpModSec,
        localHom s D → glue s D → carries s D →
        ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (D i w) (N s i w)) ∧
      (∀ D : E → α → OpModSec → OpModSec,
        (∀ s ∈ S, localHom s (D s) ∧ glue s (D s)) →
        (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (D s i opModGen0)) S) →
        ∃ l : E → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
          opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (D s i w) (opModSmul (l s) (N s i w))) ∧
      ∀ l : E → ℂ, (∀ s ∈ S, l s * b s (I (m s)) * x s = y s) → EqOn l k S

end ProjectiveTwistorEinsteinGerms.Cards
end
