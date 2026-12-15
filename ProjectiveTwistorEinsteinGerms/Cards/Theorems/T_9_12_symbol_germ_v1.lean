module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. In a fibre, read the selected physical comparison itself
in the transported chart. Correct the opposite comparison by the adjoint
of the given roundtrip unit, and undo the actual old change of label.
All orders use one inverse. Restrict both tests to any prescribed descent
cones containing the marked rays. Descent words are read by their values
there, with no analyticity assumption on an extension of a word. The
actual normalized unit and its adjoint also have unique inverse images.
No dependence of the selected comparison on parameters is differentiated. -/
def T_9_12_symbol_germ_v1 : Prop :=
  ∀ {E ι κ δ α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ}
    {I : IndependentOperatorTuple δ} {r : κ → ι}
    {c : OpPhysicalComparison κ δ} {d : OpPhysicalComparison δ κ}
    {rs : MPt → κ → H3ModQ → Prop} {rt : MPt → δ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => J) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => c.affHom.base 0) rt}
    {W : κ → Set P9Pt} {Z : δ → Set P9Pt}
    {i : ι} {a : κ} {b : δ} {u v w : ℂ × ℂ}
    {B : Set E} {S U V D : Set F1PhasePt} {p : E}
    {G H : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym}
    {n : ℕ} {R₁ R₂ : IndependentOperatorTuple (Fin n)}
    {cR cS : OpPhysicalComparison (Fin n) (Fin n)}
    {UR US : Fin n → Fin n → F1ZSym} {a₀ b₀ : Fin n} {P Q : F1ZSym},
    let l := r a
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    let θ' := f1ContactSymplect (O.phiY i l) (O.cY i l)
    let Φ := opCompPhaseMap J c.affHom a b
    let Ψ := opCompPhaseMap I d.affHom b a
    let Source := h4RoundtripPhaseSideV1 J I c.affHom d.affHom W a b
    let Target := h4RoundtripPhaseSideV1 I J d.affHom c.affHom Z b a
    let φ := O.phiOp l i
    let f := c.kOp a b
    let g := d.kOp b a
    let KOp := (f ∘ φ) ∘ A p
    let ξ := G p ∘ (θ ∘ Φ)
    let η := Ψ ∘ (θ' ∘ H p)
    IsIndependentOperatorObjectV2 Λ O →
    h912ActualLabelV1 O J r i a u v →
    h912ActualPhasePairV1 J I c d W Z a b v w →
    f1IsSheafLocalOpMap (J.UOp a) (opCompDtgt J I c.affHom a b) f Φ →
    h4IsRoundtripUnitOnV1 (Source ∩ Ψ ⁻¹' Target) (g ∘ f) P →
    h4IsRoundtripUnitOnV1 (Target ∩ Φ ⁻¹' Source) (f ∘ g) Q →
    h912InverseEdgeV1 B S U V D G H A k → p ∈ B →
    h912LegReadingV1 O J I r c d Cs Ct W Z i a b u v w R₁ R₂ cR cS UR US
      a₀ b₀ P Q V D (G p) (H p) (A p) (k p) →
    ∀ N₀ T₀ : Set F1PhasePt, IsOpen N₀ → f1IsConic N₀ → IsOpen T₀ → f1IsConic T₀ →
    (∀ t : ℂ, t ≠ 0 → G p (f1ContactToPhase (h912LegCoordV1 O i u) t) ∈ N₀ ∧
      f1ContactToPhase (h912LegCoordV1 I b w) t ∈ T₀) →
    ∃ (Y N M T : Set F1PhasePt) (L F : F1ZSym → F1ZSym),
      let R := k p ∘ L ∘ F
      (IsOpen Y ∧ f1IsConic Y ∧ Y ⊆ D ∧ Y ⊆ O.OOp i l ∧
       IsOpen N ∧ f1IsConic N ∧ N ⊆ V ∧ N ⊆ N₀ ∧
       IsOpen M ∧ f1IsConic M ∧ M ⊆ O.OOp l i ∧ M ⊆ Source ∩ Ψ ⁻¹' Target ∧
       IsOpen T ∧ f1IsConic T ∧ T ⊆ T₀ ∧ T ⊆ Target ∩ Φ ⁻¹' Source) ∧
      (∀ t : ℂ, t ≠ 0 →
        let q := f1ContactToPhase (h912LegCoordV1 O i u) t
        q ∈ Y ∧ G p q ∈ N ∧ f1ContactToPhase (h912LegCoordV1 J a v) t ∈ M ∧
          f1ContactToPhase (h912LegCoordV1 I b w) t ∈ T) ∧
      (MapsTo (G p) Y N ∧ MapsTo (H p) N Y ∧ MapsTo θ M Y ∧ MapsTo θ' Y M ∧
       MapsTo Φ T M ∧ MapsTo Ψ M T ∧ MapsTo ξ T N ∧ MapsTo η N T ∧
       LeftInvOn η ξ T ∧ LeftInvOn ξ η N ∧ f1IsSheafLocalOpMap N T KOp ξ) ∧
      (∀ m z, f1ZIsAnalytic m Y z → f1ZIsAnalytic m M (φ z) ∧
        f1ZEqOn Y (L (φ z)) z ∧ f1ZIsAnalytic m N (k p z) ∧
        f1ZEqOn T (KOp (k p z)) (f (φ z)) ∧ f1ZEqOn N (R (f (φ z))) (k p z)) ∧
      (∀ m z, f1ZIsAnalytic m M z → f1ZIsAnalytic m Y (L z) ∧
        f1ZEqOn M (φ (L z)) z ∧ f1ZIsAnalytic m T (f z) ∧ f1ZEqOn M (F (f z)) z) ∧
      (∀ m z, f1ZIsAnalytic m T z → f1ZIsAnalytic m M (F z) ∧
        f1ZEqOn M (F z) (g5Ad (f1ZAdjoint 0 P) m (g z)) ∧
        f1ZEqOn T (f (F z)) z ∧ f1ZIsAnalytic m N (R z) ∧ f1ZEqOn T (KOp (R z)) z) ∧
      (∀ m z, f1ZIsAnalytic m N z → f1ZIsAnalytic m T (KOp z) ∧
        f1ZEqOn N (R (KOp z)) z ∧
        ∀ z', f1ZEqOn T (KOp z) z' → f1ZIsAnalytic m T z' ∧ f1ZEqOn N (R z') z) ∧
      (∀ m z z', f1ZIsAnalytic m N₀ z → f1ZEqOn T₀ (KOp z) z' →
        f1ZIsAnalytic m T z' ∧ f1ZEqOn N (R z') z) ∧
      (∀ U₁, g5IsNormalizedUnitary T U₁ →
        g5IsNormalizedUnitary N (R U₁) ∧ f1ZEqOn T (KOp (R U₁)) U₁ ∧
        f1ZEqOn N (R (f1ZAdjoint 0 U₁)) (f1ZAdjoint 0 (R U₁)) ∧
        ∀ m z, f1ZIsAnalytic m T z →
          f1ZEqOn N (R (g5Ad U₁ m z)) (g5Ad (R U₁) m (R z))) ∧
      ∀ C U₁ word, f1ZIsAnalytic 0 N₀ C → g5IsNormalizedUnitary T₀ U₁ →
        f1ZEqOn T₀ word (f1ZProd 0 0 (KOp C) U₁) →
        f1ZEqOn N (R (f1ZProd 0 0 word (f1ZAdjoint 0 U₁))) C

end ProjectiveTwistorEinsteinGerms.Cards
end
