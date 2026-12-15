module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6 on the intersections of any one quantized cover.
The original roots read the same sky point in possibly different patches.
A double keeps both module cones, the transformed nonzero momentum and
the literal comparison in transverse charts. For three or four charts
use the original operator parent near the moving point. The original
edges and faces share a base. The transported laws hold on further
pointed neighbourhoods, using the very same quantizers. -/
def T_9_12_quantized_intersections_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (N c)) (q : H3ModQ),
    let P := H1PassiveParameterV1 (k+4)
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let p₀ := thm912PackPointV1 s
    let A := O s.1.1 s.1.2
    let idx := F.base.rootAtlas.index
    let i := idx c
    let w := W c u
    let σ := A.modPatch i
    let y := atlasCoord A.phiY (A.Q s.2 σ.1 σ.2 (q 0,q 1)) i
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let root (d : α) (v : Fin (N d)) (r : H3ModQ) :=
      let τ := A.modPatch (idx d)
      (s,r) ∈ F.base.rootCore d ∧ (s,r) ∈ thm912WindowDomainV1 (W d v) ∧
      P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)
    let base (B : Set P) :=
      IsOpen B ∧ p₀ ∈ B ∧ B ⊆ π ⁻¹' F.param ∧
      ∀ μ ∈ B, IsIndependentOperatorObjectV2 (L (π μ).1 (π μ).2) (Q μ)
    let edge (B : Set P) (i j : ι) (z : F1PhasePt) :=
      (∃ b : γ, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        s.1 ∈ (F.base.opParent b).param ∧ z ∈ (F.base.opParent b).U_i) ∧
      ∃ (S T V I : Set F1PhasePt) (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        z ∈ I ∧ Φ i j p₀ z ∈ V ∧
        (∀ μ ∈ B, S ⊆ (Q μ).UOp j ∧ T ⊆ (Q μ).OOp i j ∧ V ⊆ (Q μ).OOp j i) ∧
        ∀ Γ, IsOpen Γ → Γ ⊆ B →
          h912InverseEdgeV1 Γ S T V I (Φ i j) (Φ j i) (φ i j) (ψ ∘ π)
    let face (B : Set P) (H : Set F1PhasePt) (i j l : ι) :=
      ∀ Γ Z, IsOpen Γ → Γ ⊆ B → IsOpen Z → f1IsConic Z → Z ⊆ H →
        h912OriginalAssociatorV1 Γ Z Q i j l
    (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
    π p₀ = s.1 ∧ Q p₀ = A ∧ w.i = i ∧ w.patch = σ ∧ thm912WindowRayV1 w s q = y ∧
    Thm912QuantizedAtV1 Can β L O w s q ∧
    s ∈ F.base.pointCore ∧ s ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c ∧
    (∃ Ω : Set (H1PassivePointV1 k), IsOpen Ω ∧ s ∈ Ω ∧ Ω ⊆ F.skyParent ∧
      IsOpen w.tgt ∧ f1IsConic w.tgt ∧
      (∀ r ∈ Ω, w.tgt ⊆ (O r.1.1 r.1.2).UOp i) ∧
      ∀ t : ℂ, t ≠ 0 → f1ContactToPhase y t ∈ w.inv ∧ f1ContactToPhase y t ∈ w.tgt) ∧
    ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
    let j := idx d
    let wj := W d v
    let τ := A.modPatch j
    let χ := h912OldAngleV1 σ τ
    χ q = r ∧ (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) ∧
    (∃ (b : γ) (Ω : Set (H1PassivePointV1 k)) (U V : Set H3ModQ),
      H912OldModuleOverlapV1Projective F c d b σ τ Ω U V ∧
      s ∈ Ω ∧ q ∈ U ∧ r ∈ V ∧ Ω ×ˢ U ⊆ thm912WindowDomainV1 w ∧
      Ω ×ˢ V ⊆ thm912WindowDomainV1 wj ∧
      AnalyticOnNhd ℂ χ U ∧ MapsTo χ U V ∧ LeftInvOn (h912OldAngleV1 τ σ) χ U ∧
      ∀ a ∈ Ω, ∀ z ∈ U, ∀ t : ℂ, t ≠ 0 →
        let p := thm912PackPointV1 a
        let y' := thm912WindowRayV1 w a z
        let x := f1ContactToPhase y' t
        let t' := ((Q p).cY i j y')⁻¹ * t
        let x' := f1ContactToPhase (thm912WindowRayV1 wj a (χ z)) t'
        t' ≠ 0 ∧ Φ i j p x = x' ∧ x ∈ w.inv ∧ x' ∈ wj.inv ∧
        x ∈ (F.base.opParent b).U_i ∧ x' ∈ (F.base.opParent b).U_j ∧
        ((z 0,z 1),t) ∈ (Q p).modDom a.2 i ∧
        ((χ z 0,χ z 1),t') ∈ (Q p).modDom a.2 j) ∧
    ∀ (t : ℂ), t ≠ 0 →
      let x := f1ContactToPhase y t
      let xj := Φ i j p₀ x
      x ∈ w.inv ∧ xj ∈ wj.inv ∧
      (∃ B, base B ∧ edge B i j x ∧
        ∃ (Ω : Set P) (D J M Z N X : Set F1PhasePt),
          IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧
          IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ w.inv ∧ J ⊆ wj.inv ∧
          Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
          (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N ∧
            h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj) p (G w p z) = G wj p (Φ i j p z)) ∧
          h912RechartedEdgeV1 Ω X J M Z N (Ψ w) (Φ i j) (G wj) (Ψ wj)
            w.kInv (φ i j) wj.kQ wj.kInv) ∧
      ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
      ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
      let l := idx e
      let wl := W e v'
      let xl := Φ i l p₀ x
      let a := h912RechartOpV1 w.kInv (φ i j) wj.kQ
      let b := h912RechartOpV1 wj.kInv (φ j l) wl.kQ
      let g := h912RechartOpV1 w.kInv (φ i l) wl.kQ
      let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
      let three (B : Set P) (H : Set F1PhasePt) :=
        base B ∧ IsOpen H ∧ f1IsConic H ∧ x ∈ H ∧
        edge B i j x ∧ edge B j l xj ∧ edge B i l x ∧
        Φ j l p₀ xj = xl ∧ face B H i j l
      xl ∈ wl.inv ∧
      (∃ B H, three B H ∧
        ∃ (Ω : Set P) (D M J K Z N T : Set F1PhasePt),
          IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Ω ⊆ wl.inner ∧
          IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
          M ⊆ w.inv ∧ J ⊆ wj.inv ∧ K ⊆ wl.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧ T ⊆ wl.rev ∧
          (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N ∧
            Φ i l p z ∈ K ∧ G wl p (Φ i l p z) ∈ T) ∧
          (∀ p ∈ Ω, ∀ z ∈ M, Φ j l p (Φ i j p z) = Φ i l p z) ∧
          h912RechartedTriangleLawsV1 Ω T Z ξ a b g w.kInv (fun p => (Q p).COp i j l)) ∧
      ∀ (f : α) (v'' : Fin (N f)) (r'' : H3ModQ), root f v'' r'' →
        let n := idx f
        let xn := Φ i n p₀ x
        xn ∈ (W f v'').inv ∧
        ∃ B H R, three B H ∧ IsOpen R ∧ f1IsConic R ∧ xj ∈ R ∧
          edge B i n x ∧ edge B j n xj ∧ edge B l n xl ∧
          Φ l n p₀ xl = xn ∧ Φ j n p₀ xj = xn ∧ Φ l n p₀ (Φ j l p₀ xj) = Φ j n p₀ xj ∧
          (∀ μ ∈ B, H ⊆ (Q μ).O4Op i j l n) ∧
          face B H i l n ∧ face B H i j n ∧ face B R j l n ∧
          ∃ (Ω : Set P) (D M J Z N : Set F1PhasePt),
            IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧
            IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
            M ⊆ w.inv ∧ J ⊆ wj.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
            (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N) ∧
            h912RechartedAssociatorV1 Ω Z w.kInv (fun p => (Q p).COp i j l) ∧
            h912RechartedAssociatorV1 Ω Z w.kInv (fun p => (Q p).COp i l n) ∧
            h912RechartedAssociatorV1 Ω Z w.kInv (fun p => (Q p).COp i j n) ∧
            h912RechartedAssociatorV1 Ω N wj.kInv (fun p => (Q p).COp j l n) ∧
            h912SymbolEquationV1 0 Ω Z
              (fun p => f1ZProd 0 0 (w.kInv p ((Q p).COp i j l)) (w.kInv p ((Q p).COp i l n)))
              (fun p => f1ZProd 0 0 (a p (wj.kInv p ((Q p).COp j l n))) (w.kInv p ((Q p).COp i j n)))

end ProjectiveTwistorEinsteinGerms.Cards
end
