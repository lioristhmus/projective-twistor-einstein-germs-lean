module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6 on an actual triple of the given quantized cover.
Keep the old tags, the three recharted edges and their phase laws.
Inside these very windows, every smaller prescribed angular neighbourhood
admits open cones through the marked angles over a common moving base.
The original transitions compose by the old associator and by its image
under the same quantizer acting on the transported module. This is the
transported presentation, without a separately quantized target. -/
def T_9_12_quantized_module_triangle_v1_projective_v1 : Prop :=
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
    ∀ (d : α) (v : Fin (N d)) (r : H3ModQ), root d v r →
    let j := idx d
    let wj := W d v
    ∀ (t : ℂ), t ≠ 0 →
      let x := f1ContactToPhase y t
      let xj := Φ i j p₀ x
      ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
      ∀ (e : α) (v' : Fin (N e)) (r' : H3ModQ), root e v' r' →
      let l := idx e
      let wl := W e v'
      let xl := Φ i l p₀ x
      let a := h912RechartOpV1 w.kInv (φ i j) wj.kQ
      let b := h912RechartOpV1 wj.kInv (φ j l) wl.kQ
      let g := h912RechartOpV1 w.kInv (φ i l) wl.kQ
      let ξ := h912RechartPhaseV1 (Ψ w) (Φ i l) (G wl)
      let χ := h912RechartPhaseV1 (Ψ w) (Φ i j) (G wj)
      let η := h912RechartPhaseV1 (Ψ wj) (Φ j l) (G wl)
      let three (B : Set P) (H : Set F1PhasePt) :=
        base B ∧ IsOpen H ∧ f1IsConic H ∧ x ∈ H ∧
        edge B i j x ∧ edge B j l xj ∧ edge B i l x ∧
        Φ j l p₀ xj = xl ∧ face B H i j l
      π p₀ = s.1 ∧ Q p₀ = A ∧ thm912WindowRayV1 w s q = y ∧
      x ∈ w.inv ∧ xj ∈ wj.inv ∧ xl ∈ wl.inv ∧
      ∃ B H, three B H ∧
        ∃ (Ω : Set P) (D M J X K Z N T : Set F1PhasePt),
          IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Ω ⊆ wl.inner ∧
          IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
          M ⊆ w.inv ∧ J ⊆ wj.inv ∧ K ⊆ wl.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧ T ⊆ wl.rev ∧
          (∀ p ∈ Ω, ∀ z ∈ D, G w p z ∈ Z ∧ Φ i j p z ∈ J ∧ G wj p (Φ i j p z) ∈ N ∧
            Φ i l p z ∈ K ∧ G wl p (Φ i l p z) ∈ T ∧
            χ p (G w p z) = G wj p (Φ i j p z) ∧ ξ p (G w p z) = G wl p (Φ i l p z)) ∧
          h912RechartedEdgeV1 Ω X J M Z N (Ψ w) (Φ i j) (G wj) (Ψ wj)
            w.kInv (φ i j) wj.kQ wj.kInv ∧
          h912ForwardEdgeV1 Ω K X (Φ j l) (φ j l) ∧
          h912ForwardEdgeV1 Ω K M (Φ i l) (φ i l) ∧
          h912ForwardEdgeV1 Ω T K (G wl) wl.kQ ∧
          h912ForwardEdgeV1 Ω T N η b ∧ h912ForwardEdgeV1 Ω T Z ξ g ∧
          AnalyticOnNhd ℂ (fun u : P × F1PhasePt => η u.1 u.2) (Ω ×ˢ N) ∧
          AnalyticOnNhd ℂ (fun u : P × F1PhasePt => ξ u.1 u.2) (Ω ×ˢ Z) ∧
          (∀ p ∈ Ω, ∀ z ∈ M, Φ j l p (Φ i j p z) = Φ i l p z) ∧
          (∀ p ∈ Ω, ∀ z ∈ Z, η p (χ p z) = ξ p z) ∧
          h912RechartedTriangleLawsV1 Ω T Z ξ a b g w.kInv (fun p => (Q p).COp i j l) ∧
          h912OriginalAssociatorV1 Ω M Q i j l ∧
          ∀ Vi ∈ 𝓝 q, ∀ Vj ∈ 𝓝 r, ∀ Vl ∈ 𝓝 r',
          ∃ (Δ : Set (H1PassivePointV1 k)) (Uᵢ Uⱼ Uₗ : Set H3ModQ),
            IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ F.skyParent ∧ MapsTo thm912PackPointV1 Δ Ω ∧
            IsOpen Uᵢ ∧ q ∈ Uᵢ ∧ Uᵢ ⊆ Vi ∧ Δ ×ˢ Uᵢ ⊆ thm912WindowDomainV1 w ∧
            IsOpen Uⱼ ∧ r ∈ Uⱼ ∧ Uⱼ ⊆ Vj ∧ Δ ×ˢ Uⱼ ⊆ thm912WindowDomainV1 wj ∧
            IsOpen Uₗ ∧ r' ∈ Uₗ ∧ Uₗ ⊆ Vl ∧ Δ ×ˢ Uₗ ⊆ thm912WindowDomainV1 wl ∧
            ∀ z ∈ Δ,
              let p := thm912PackPointV1 z
              let R := Q p
              let Zi := h1SymbolCone Uᵢ
              let Zj := h1SymbolCone Uⱼ
              let Zl := h1SymbolCone Uₗ
              let C := R.COp i j l
              let C' := w.kInv p C
              R = O z.1.1 z.1.2 ∧
              OpModOvPair R z.2 i j Zj Zi ∧ OpModOvPair R z.2 j l Zl Zj ∧
              OpModOvPair R z.2 i l Zl Zi ∧ Zi ⊆ opModDom3 R z.2 i j l ∧
              h912RechartedModuleV1 R z.2 i (w.kQ p) D Z Zi ∧
              h912RechartedModuleV1 R z.2 j (wj.kQ p) J N Zj ∧
              h912RechartedModuleV1 R z.2 l (wl.kQ p) K T Zl ∧
              f1ZIsAnalytic 0 Z C' ∧ f1FirstUnitClass Z C' ∧
              ∀ d v, opModIsAnalytic d Zl v →
                let m := R.tauMod z.2 i l v
                let n := R.tauMod z.2 i j (R.tauMod z.2 j l v)
                let act := h912RechartActV1 R z.2 i (w.kQ p)
                opModIsAnalytic d Zi m ∧ opModIsAnalytic d Zi n ∧
                opModEqOn Zi n (R.modAct z.2 i C m) ∧
                opModEqOn Zi (R.modAct z.2 i C m) (act C' m) ∧
                opModEqOn Zi n (act C' m)

end ProjectiveTwistorEinsteinGerms.Cards
end
