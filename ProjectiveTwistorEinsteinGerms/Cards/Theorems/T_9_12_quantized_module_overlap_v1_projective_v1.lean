module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.4 and J.6 at any actual double of the retained quantized cover.
The open product keeps both prescribed angles, the given phase, its
image and every nonzero rescaling. On every matched angular restriction
the transported module uses the original sections and the indicated
new symbol transition. The third equation has comparison unit one in
this presentation. The inverse agrees locally with any analytic right
inverse, and normalized units preserve the original root germs. -/
def T_9_12_quantized_module_overlap_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {n : α → ℕ} {W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F n W →
    ∀ (s : H1PassivePointV1 k) (c : α) (u : Fin (n c)) (q : H3ModQ)
      (d : α) (v : Fin (n d)) (r : H3ModQ),
    let P := H1PassiveParameterV1 (k+4)
    let π := fun μ : P => (thm912UnpackPointV1 k μ).1
    let Q := fun μ : P => O (π μ).1 (π μ).2
    let p₀ := thm912PackPointV1 s
    let A := O s.1.1 s.1.2
    let R := F.base.rootAtlas
    let i := R.index c
    let j := R.index d
    let w := W c u
    let wj := W d v
    let σ := A.modPatch i
    let τ := A.modPatch j
    let χ := h912OldAngleV1 σ τ
    let mark := h912OldMarkV1Projective F c d σ τ
    let Φ := h912OldPhaseV1 Q i j
    let φ := h912OldOpV1 Q i j
    let G := @thm912WindowPhaseV1 k ι
    let Ψ := @thm912WindowPhaseInvV1 k ι
    let K := h912RechartOpV1 w.kInv φ wj.kQ
    (s,q) ∈ F.base.rootCore c → (s,q) ∈ thm912WindowDomainV1 w →
    (s,r) ∈ F.base.rootCore d → (s,r) ∈ thm912WindowDomainV1 wj →
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    ∀ (t : ℂ), t ≠ 0 →
    let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
    χ q = r ∧ w.i = i ∧ wj.i = j ∧ w.patch = σ ∧ wj.patch = τ ∧
    ∃ (b : γ) (Ω : Set P) (Δ : Set (H1PassivePointV1 k)) (Ui Uj : Set H3ModQ)
      (I J M Z N X : Set F1PhasePt),
    H912OldModuleOverlapV1Projective F c d b σ τ Δ Ui Uj ∧
    s ∈ Δ ∧ q ∈ Ui ∧ r ∈ Uj ∧ Uj = χ '' Ui ∧
    Δ ×ˢ Ui ⊆ thm912WindowDomainV1 w ∧ Δ ×ˢ Uj ⊆ thm912WindowDomainV1 wj ∧
    AnalyticOnNhd ℂ mark (Δ ×ˢ Ui) ∧
    IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ w.inner ∧ Ω ⊆ wj.inner ∧ Δ ⊆ thm912PackPointV1 ⁻¹' Ω ∧
    IsOpen I ∧ f1IsConic I ∧ x ∈ I ∧ Φ p₀ x ∈ J ∧ I ⊆ M ∧
    M ⊆ w.inv ∧ J ⊆ wj.inv ∧ Z ⊆ w.rev ∧ N ⊆ wj.rev ∧
    (∀ p ∈ Ω, M ⊆ (Q p).OOp i j ∧ X ⊆ (Q p).UOp j ∧
      ∀ z ∈ I, G w p z ∈ Z ∧ Φ p z ∈ J ∧ G wj p (Φ p z) ∈ N ∧
        h912RechartPhaseV1 (Ψ w) Φ (G wj) p (G w p z) = G wj p (Φ p z)) ∧
    h912RechartedEdgeV1 Ω X J M Z N (Ψ w) Φ (G wj) (Ψ wj) w.kInv φ wj.kQ wj.kInv ∧
    ∀ h ∈ Δ,
    let p := thm912PackPointV1 h
    let B := O h.1.1 h.1.2
    let tr := B.tauMod h.2 i j
    let act := h912RechartActV1 B h.2 i (w.kQ p)
    let actJ := h912RechartActV1 B h.2 j (wj.kQ p)
    let F₀ : OpModSec → OpModSec := id
    Q p = B ∧ OpIsLocallyStandardModuleAtV2 B h.2 ∧
    f1IsConeLocalSystemIso (B.coneLocSys h.2) (B.coneLocSys h.2) (fun _ _ => 1) ∧
    1 * B.coneFrame h.2 = B.coneFrame h.2 ∧ F₀ opModGen0 = opModGen0 ∧
    (∀ z ∈ Ui, ∀ l : ℂ, l ≠ 0 →
      let y := thm912WindowRayV1 w h z
      let ξ := f1ContactToPhase y l
      let l' := (B.cY i j y)⁻¹ * l
      let η := f1ContactToPhase (thm912WindowRayV1 wj h (χ z)) l'
      ξ ∈ I ∧ l' ≠ 0 ∧ Φ p ξ = η ∧ η ∈ J ∧ mark (h,z) ≠ 0 ∧
      opModPrincipal 0 (tr opModGen0) (z 0,z 1) l = h912OldRootV1Projective F c d (h,z) ∧
      B.cY i j y * B.skyFrame h.2 i (z 0,z 1) =
        h912OldRootV1Projective F c d (h,z) * B.skyFrame h.2 j (χ z 0,χ z 1)) ∧
    ∃ Rv : OpModSec → OpModSec, ∀ Y ⊆ Ui, IsOpen Y →
      let Zi := h1SymbolCone Y
      let Zj := h1SymbolCone (χ '' Y)
      OpModOvPair B h.2 i j Zj Zi ∧ OpModOvPair B h.2 j i Zi Zj ∧
      h912RechartedModuleV1 B h.2 i (w.kQ p) I Z Zi ∧
      h912RechartedModuleV1 B h.2 j (wj.kQ p) J N Zj ∧
      (∀ m l P v, f1ZIsAnalytic m M P → opModIsAnalytic l Zi v →
        f1ZIsAnalytic m Z (w.kInv p P) ∧
        opModEqOn Zi (F₀ (B.modAct h.2 i P v)) (act (w.kInv p P) (F₀ v))) ∧
      (∀ l v, opModIsAnalytic l Zj v →
        opModIsAnalytic l Zi (tr v) ∧ opModEqOn Zj (Rv (tr v)) v ∧
        opModEqOn Zi (F₀ (tr v)) (act f1ZOne (tr (F₀ v))) ∧
        ∀ m P, f1ZIsAnalytic m N P →
          f1ZIsAnalytic m Z (K p P) ∧
          opModEqOn Zi (tr (actJ P v)) (B.modAct h.2 i (φ p (wj.kQ p P)) (tr v)) ∧
          opModEqOn Zi (tr (actJ P v)) (act (K p P) (tr v))) ∧
      (∀ l v, opModIsAnalytic l Zi v →
        opModIsAnalytic l Zj (Rv v) ∧ opModEqOn Zi (tr (Rv v)) v ∧
        opModEqOn Zj (F₀ (Rv v)) (actJ f1ZOne (Rv (F₀ v))) ∧
        (∀ u, opModIsAnalytic l Zj u → opModEqOn Zi (tr u) v → opModEqOn Zj u (Rv v)) ∧
        ∀ m P, f1ZIsAnalytic m N P →
          opModEqOn Zj (Rv (act (K p P) v)) (actJ P (Rv v))) ∧
      ∀ (Li : OpModDomLiftsInto B h.2 i I Zi) (Lj : OpModDomLiftsInto B h.2 j J Zj)
        (a₀ : h ∈ R.X c) (b₀ : h ∈ R.X d)
        (z z' : (ℂ × ℂ) × ℂ), p1p1Coord σ τ z.1 = z'.1 →
        ∀ (hz : z ∈ Zi) (hz' : z' ∈ Zj)
          (ri : z ∈ h1SymbolCone (R.V c)) (rj : z' ∈ h1SymbolCone (R.V d))
          (v : H1SymbolSection Zj) (hv : opModIsAnalytic 0 Zi (tr v.val)),
        h1GermAngularReadV1 (R.line c) h a₀ z ri
          (Quot.mk _ ⟨I,Zi,Li,hz,⟨tr v.val,hv⟩⟩) =
        B.rootTrans i j h.2 σ.1 σ.2 z.1 *
          h1GermAngularReadV1 (R.line d) h b₀ z' rj (Quot.mk _ ⟨J,Zj,Lj,hz',v⟩)

end ProjectiveTwistorEinsteinGerms.Cards
end
