module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6. Arbitrary mixed inverse edges through old roots
over one marked sky point. Each edge uses its own parameter domain and
its own quantizers. The old contact multiplier changes the momentum.
On genuine open overlaps the pulled operators, associators and adjoints
satisfy the double, triple and quadruple laws with all their finite jets.
The same triple also acts on smaller open cones of the original modules,
over an open set of incidences. No target quantization is chosen anew. -/
def T_9_12_mixed_overlaps_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (p₀ : H1PassiveParameterV1 k) (c : α) (q : H3ModQ),
    let P := H1PassiveParameterV1 k
    let s : H1PassivePointV1 k := (p₀,0)
    let Q := fun p : P => O p.1 p.2
    let A := Q p₀
    let idx := F.base.rootAtlas.index
    let i := idx c
    let σ := A.modPatch i
    let old (d : α) (r : H3ModQ) :=
      let τ := A.modPatch (idx d)
      (p₀,skySpinChart τ.1 τ.2 (r 0,r 1))
    let ray (m : ι) (r : H3ModQ) := h912LegCoordV1 A m (r 0,r 1)
    let y := ray i q
    let Φ := h912OldPhaseV1 Q
    let φ := h912OldOpV1 Q
    let root (d : α) (r : H3ModQ) :=
      (s,r) ∈ F.base.rootCore d ∧ old c q = old d r
    let base (B : Set P) :=
      IsOpen B ∧ p₀ ∈ B ∧ B ⊆ F.param ∧
      ∀ μ ∈ B, IsIndependentOperatorObjectV2 (L μ.1 μ.2) (Q μ)
    let edge (B : Set P) (i j : ι) (z : F1PhasePt) :=
      (∃ b : γ, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        s.1 ∈ (F.base.opParent b).param ∧ z ∈ (F.base.opParent b).U_i) ∧
      ∃ (S T V I : Set F1PhasePt) (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        z ∈ I ∧ Φ i j p₀ z ∈ V ∧
        (∀ μ ∈ B, S ⊆ (Q μ).UOp j ∧ T ⊆ (Q μ).OOp i j ∧ V ⊆ (Q μ).OOp j i) ∧
        ∀ Γ, IsOpen Γ → Γ ⊆ B →
          h912InverseEdgeV1 Γ S T V I (Φ i j) (Φ j i) (φ i j) ψ
    let face (B : Set P) (H : Set F1PhasePt) (i j l : ι) :=
      ∀ Γ Z, IsOpen Γ → Γ ⊆ B → IsOpen Z → f1IsConic Z → Z ⊆ H →
        h912OriginalAssociatorV1 Γ Z Q i j l
    (s,q) ∈ F.base.rootCore c →
    (∀ (d : α) (r : H3ModQ),
      let τ := A.modPatch (idx d)
      old c q = old d r ↔ P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)) ∧
    ∀ {Bi : Set P} {Si Ui Vi Wi : Set F1PhasePt}
      {Gi Ψi : P → F1PhasePt → F1PhasePt} {Ai ki : P → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Ψi Ai ki → p₀ ∈ Bi →
    f1ContactToPhase (ray i q) 1 ∈ Wi →
    ∀ (d : α) (r : H3ModQ), root d r →
    let j := idx d
    let τ := A.modPatch j
    let ρ := h912OldAngleV1 σ τ
    ρ q = r ∧ (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) ∧
    (∃ (b : γ) (Ω : Set (H1PassivePointV1 k)) (U V : Set H3ModQ),
      H912OldModuleOverlapV1Projective F c d b σ τ Ω U V ∧
      s ∈ Ω ∧ q ∈ U ∧ r ∈ V ∧
      AnalyticOnNhd ℂ ρ U ∧ MapsTo ρ U V ∧ LeftInvOn (h912OldAngleV1 τ σ) ρ U ∧
      ∀ t : ℂ, t ≠ 0 →
        let t' := (A.cY i j y)⁻¹ * t
        let x := f1ContactToPhase y t
        let x' := f1ContactToPhase (ray j r) t'
        t' ≠ 0 ∧ Φ i j p₀ x = x' ∧
        x ∈ (F.base.opParent b).U_i ∧ x' ∈ (F.base.opParent b).U_j) ∧
    ∀ {Bj : Set P} {Sj Uj Vj Wj : Set F1PhasePt}
      {Gj Ψj : P → F1PhasePt → F1PhasePt} {Aj kj : P → F1ZSym → F1ZSym},
    h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj → p₀ ∈ Bj →
    f1ContactToPhase (ray j r) 1 ∈ Wj →
    ∀ (t : ℂ), t ≠ 0 →
      let x := f1ContactToPhase y t
      let xj := Φ i j p₀ x
      x ∈ Wi ∧ xj ∈ Wj ∧
      (∃ B, base B ∧ edge B i j x ∧
        ∃ (Ω : Set P) (D J M Z N X : Set F1PhasePt),
          IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
          IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ Wi ∧ J ⊆ Wj ∧
          Z ⊆ Vi ∧ N ⊆ Vj ∧
          (∀ p ∈ Ω, ∀ z ∈ D, Gi p z ∈ Z ∧ Φ i j p z ∈ J ∧ Gj p (Φ i j p z) ∈ N ∧
            h912RechartPhaseV1 Ψi (Φ i j) Gj p (Gi p z) = Gj p (Φ i j p z)) ∧
          h912RechartedEdgeV1 Ω X J M Z N Ψi (Φ i j) Gj Ψj
            ki (φ i j) Aj kj) ∧
      ∀ _ : (∀ᶠ a in 𝓝 s, ∃ Y : Set MPt, a.2 ∈ Y ∧ Thm912OperatorParentV1 (O a.1.1 a.1.2) Y),
      ∀ (e : α) (r' : H3ModQ), root e r' →
      let l := idx e
      ∀ {Bl : Set P} {Sl Ul Vl Wl : Set F1PhasePt}
        {Gl Ψl : P → F1PhasePt → F1PhasePt} {Al kl : P → F1ZSym → F1ZSym},
      h912InverseEdgeV1 Bl Sl Ul Vl Wl Gl Ψl Al kl → p₀ ∈ Bl →
      f1ContactToPhase (ray l r') 1 ∈ Wl →
      let xl := Φ i l p₀ x
      let a := h912RechartOpV1 ki (φ i j) Aj
      let b := h912RechartOpV1 kj (φ j l) Al
      let g := h912RechartOpV1 ki (φ i l) Al
      let ξ := h912RechartPhaseV1 Ψi (Φ i l) Gl
      let χ := h912RechartPhaseV1 Ψi (Φ i j) Gj
      let η := h912RechartPhaseV1 Ψj (Φ j l) Gl
      let three (B : Set P) (H : Set F1PhasePt) :=
        base B ∧ IsOpen H ∧ f1IsConic H ∧ x ∈ H ∧
        edge B i j x ∧ edge B j l xj ∧ edge B i l x ∧
        Φ j l p₀ xj = xl ∧ face B H i j l
      xl ∈ Wl ∧
      (∃ B H, three B H ∧
        ∃ (Ω : Set P) (D M J X K Z N T : Set F1PhasePt),
          IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧ Ω ⊆ Bl ∧
          IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧
          M ⊆ Wi ∧ J ⊆ Wj ∧ K ⊆ Wl ∧ Z ⊆ Vi ∧ N ⊆ Vj ∧ T ⊆ Vl ∧
          (∀ p ∈ Ω, ∀ z ∈ D, Gi p z ∈ Z ∧ Φ i j p z ∈ J ∧ Gj p (Φ i j p z) ∈ N ∧
            Φ i l p z ∈ K ∧ Gl p (Φ i l p z) ∈ T ∧
            χ p (Gi p z) = Gj p (Φ i j p z) ∧ ξ p (Gi p z) = Gl p (Φ i l p z)) ∧
          h912RechartedEdgeV1 Ω X J M Z N Ψi (Φ i j) Gj Ψj
            ki (φ i j) Aj kj ∧
          h912ForwardEdgeV1 Ω K X (Φ j l) (φ j l) ∧
          h912ForwardEdgeV1 Ω K M (Φ i l) (φ i l) ∧
          h912ForwardEdgeV1 Ω T K Gl Al ∧
          h912ForwardEdgeV1 Ω T N η b ∧ h912ForwardEdgeV1 Ω T Z ξ g ∧
          AnalyticOnNhd ℂ (fun u : P × F1PhasePt => η u.1 u.2) (Ω ×ˢ N) ∧
          AnalyticOnNhd ℂ (fun u : P × F1PhasePt => ξ u.1 u.2) (Ω ×ˢ Z) ∧
          (∀ p ∈ Ω, ∀ z ∈ M, Φ j l p (Φ i j p z) = Φ i l p z) ∧
          (∀ p ∈ Ω, ∀ z ∈ Z, η p (χ p z) = ξ p z) ∧
          h912RechartedTriangleLawsV1 Ω T Z ξ a b g ki (fun p => (Q p).COp i j l) ∧
          h912OriginalAssociatorV1 Ω M Q i j l ∧
          ∀ Di ∈ 𝓝 q, ∀ Dj ∈ 𝓝 r, ∀ Dl ∈ 𝓝 r',
          ∃ (Δ : Set (H1PassivePointV1 k)) (Uᵢ Uⱼ Uₗ : Set H3ModQ) (Iᵢ Iⱼ Iₗ : Set F1PhasePt),
            IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ F.skyParent ∧ MapsTo Prod.fst Δ Ω ∧
            IsOpen Uᵢ ∧ q ∈ Uᵢ ∧ Uᵢ ⊆ Di ∧ IsOpen Uⱼ ∧ r ∈ Uⱼ ∧ Uⱼ ⊆ Dj ∧
            IsOpen Uₗ ∧ r' ∈ Uₗ ∧ Uₗ ⊆ Dl ∧ Iᵢ ⊆ D ∧ Iⱼ ⊆ J ∧ Iₗ ⊆ K ∧
            x ∈ Iᵢ ∧ xj ∈ Iⱼ ∧ xl ∈ Iₗ ∧
            ∀ z ∈ Δ,
              let p := z.1
              let R := Q p
              let Zi := h1SymbolCone Uᵢ
              let Zj := h1SymbolCone Uⱼ
              let Zl := h1SymbolCone Uₗ
              let C := R.COp i j l
              let C' := ki p C
              OpModOvPair R z.2 i j Zj Zi ∧ OpModOvPair R z.2 j l Zl Zj ∧
              OpModOvPair R z.2 i l Zl Zi ∧ Zi ⊆ opModDom3 R z.2 i j l ∧
              h912RechartedModuleV1 R z.2 i (Ai p) Iᵢ Z Zi ∧
              h912RechartedModuleV1 R z.2 j (Aj p) Iⱼ N Zj ∧
              h912RechartedModuleV1 R z.2 l (Al p) Iₗ T Zl ∧
              f1ZIsAnalytic 0 Z C' ∧ f1FirstUnitClass Z C' ∧
              ∀ d v, opModIsAnalytic d Zl v →
                let m := R.tauMod z.2 i l v
                let n := R.tauMod z.2 i j (R.tauMod z.2 j l v)
                let act := h912RechartActV1 R z.2 i (Ai p)
                opModIsAnalytic d Zi m ∧ opModIsAnalytic d Zi n ∧
                opModEqOn Zi n (R.modAct z.2 i C m) ∧
                opModEqOn Zi (R.modAct z.2 i C m) (act C' m) ∧
                opModEqOn Zi n (act C' m)) ∧
      ∀ (f : α) (r'' : H3ModQ), root f r'' →
        let n := idx f
        ∀ {Bn : Set P} {Sn Un Vn Wn : Set F1PhasePt}
          {Gn Ψn : P → F1PhasePt → F1PhasePt} {An kn : P → F1ZSym → F1ZSym},
        h912InverseEdgeV1 Bn Sn Un Vn Wn Gn Ψn An kn → p₀ ∈ Bn →
        f1ContactToPhase (ray n r'') 1 ∈ Wn →
        let xn := Φ i n p₀ x
        xn ∈ Wn ∧ Gn p₀ xn ∈ Vn ∧ Ψn p₀ (Gn p₀ xn) = xn ∧
        ∃ B H R, three B H ∧ IsOpen R ∧ f1IsConic R ∧ xj ∈ R ∧
          edge B i n x ∧ edge B j n xj ∧ edge B l n xl ∧
          Φ l n p₀ xl = xn ∧ Φ j n p₀ xj = xn ∧ Φ l n p₀ (Φ j l p₀ xj) = Φ j n p₀ xj ∧
          (∀ μ ∈ B, H ⊆ (Q μ).O4Op i j l n) ∧
          face B H i l n ∧ face B H i j n ∧ face B R j l n ∧
          B ⊆ Bl ∩ Bn ∧
          ∃ (Ω : Set P) (D M J X Z N : Set F1PhasePt),
            IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
            IsOpen D ∧ f1IsConic D ∧ x ∈ D ∧ D ⊆ M ∧ M ⊆ H ∧ X ⊆ R ∧
            M ⊆ Wi ∧ J ⊆ Wj ∧ Z ⊆ Vi ∧ N ⊆ Vj ∧
            (∀ p ∈ Ω, ∀ q ∈ D, Gi p q ∈ Z ∧ Φ i j p q ∈ J ∧ Gj p (Φ i j p q) ∈ N ∧
              χ p (Gi p q) = Gj p (Φ i j p q)) ∧
            h912RechartedEdgeV1 Ω X J M Z N Ψi (Φ i j) Gj Ψj ki (φ i j) Aj kj ∧
            h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i j l) ∧
            h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i l n) ∧
            h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i j n) ∧
            h912RechartedAssociatorV1 Ω N kj (fun p => (Q p).COp j l n) ∧
            h912SymbolEquationV1 0 Ω Z
              (fun p => ki p ((Q p).phiOp i j ((Q p).COp j l n)))
              (fun p => a p (kj p ((Q p).COp j l n))) ∧
            h912SymbolEquationV1 0 Ω Z
              (fun p => f1ZProd 0 0 (ki p ((Q p).COp i j l)) (ki p ((Q p).COp i l n)))
              (fun p => f1ZProd 0 0 (a p (kj p ((Q p).COp j l n))) (ki p ((Q p).COp i j n)))

end ProjectiveTwistorEinsteinGerms.Cards
end
