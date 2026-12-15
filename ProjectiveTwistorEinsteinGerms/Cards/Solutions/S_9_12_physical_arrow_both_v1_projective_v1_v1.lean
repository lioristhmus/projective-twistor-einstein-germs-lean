module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_both_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_physical_arrow_module_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1 and J.6, the module square on the paired physical operator windows.
At a moving incidence the source is the primed object. The supplied
rooted comparison reads the original points via P' and P. Its angular
graph can vary with all parameters. On smaller open products the very
same framed module map intertwines the transported actions, with a
single inverse on all corresponding subwindows. For old standard
families on which the given physical arrow is jointly analytic, the
two paths agree with all mixed jets, including on the generator.
No comparison to a second independent quantizer is included. -/
private def T_9_12_physical_arrow_module_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites'}
    {c : α} {d : α'} {w : Thm912QuantizedWindowV1 k ι} {w' : Thm912QuantizedWindowV1 k ι'},
    Thm912ValidQuantizedWindowV1Projective Can β F c w →
    Thm912ValidQuantizedWindowV1Projective Can β F' d w' →
    let X := H1PassivePointV1 k
    ∀ (s : X) (q : H3ModQ) (e : X → X) (χ : X × H3ModQ → H3ModQ)
      (P P' : X → MPt → MPt) (h : X → OpPhysicalComparison ι' ι)
      (Γ Δ : Set X) (Vq : Set H3ModQ) (S I J M Z N : Set F1PhasePt),
    let O₁ := fun t => h4ReindexPointV1 (O' (e t).1.1 (e t).1.2) (P' t)
    let O₂ := fun t : X => h4ReindexPointV1 (O t.1.1 t.1.2) (P t)
    let x := fun t => (h t).affHom.base 0
    let i := w.i
    let j := w'.i
    let p := @thm912PackPointV1 k
    let p' := fun t => p (e t)
    let G := fun t => thm912WindowPhaseV1 w (p t)
    let G' := fun t => thm912WindowPhaseV1 w' (p' t)
    let R₁ := fun t => thm912WindowPhaseInvV1 w (p t)
    let R₂ := fun t => thm912WindowPhaseInvV1 w' (p' t)
    let f := fun t => opCompPhaseMap (O₁ t) (h t).affHom j i
    let φ := fun t => (h t).kOp j i
    let k₁ := fun t => w.kInv (p t)
    let k₂ := fun t => w'.kInv (p' t)
    let A₁ := fun t => w.kQ (p t)
    let A₂ := fun t => w'.kQ (p' t)
    let ray := thm912WindowRayV1 w
    let ray' := fun t => thm912WindowRayV1 w' (e t)
    let ψ := fun t y => atlasCoord (O₂ t).phiY ((h t).affHom.f (j,y)) i
    let tr := fun t => (h t).FMod j i
    let a₁ := fun t => h912RechartActV1 (O₂ t) (x t) i (A₁ t)
    let a₂ := fun t => h912RechartActV1 (O₁ t) 0 j (A₂ t)
    let K := h912RechartOpV1 k₁ φ A₂
    let f₁ : OpModSec → OpModSec := id
    let f₂ : OpModSec → OpModSec := id
    ∀ {δ ε : Type} [Fintype δ] [Fintype ε]
      {rs : X → MPt → ι' → H3ModQ → Prop} {rt : X → MPt → ι → H3ModQ → Prop}
      (Cs : ∀ t, H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O₁ t)
        (fun _ => (0 : MPt)) (rs t))
      (Ct : ∀ t, H1SlitProjectiveCalibrationAtlasV1 (α := ε) (fun _ => O₂ t)
        (fun _ => x t) (rt t)),
    IsOpen Γ → s ∈ Γ → Γ ⊆ Δ → IsOpen Vq → q ∈ Vq →
    AnalyticOnNhd ℂ χ (Γ ×ˢ Vq) → AnalyticAt ℂ (ψ s) (ray' s (χ (s,q))) →
    IsOpen I → f1IsConic I → I ⊆ M → M ⊆ w.inv → J ⊆ w'.inv → Z ⊆ w.rev → N ⊆ w'.rev →
    (∀ t ∈ Γ, M ⊆ opCompDtgt (O₁ t) (O₂ t) (h t).affHom j i ∧ MapsTo (G t) I Z) →
    h912RechartedEdgeV1 Δ S J M Z N R₁ f G' R₂ k₁ φ A₂ k₂ →
    (∀ t ∈ Γ, P' t 0 = (e t).2 ∧ P t (x t) = t.2 ∧
      ∃ ρ E₀ ϕ ξ, IsRootedOpPhysicalComparisonV1 (O₁ t) (O₂ t) ρ E₀ ϕ ξ (h t) (Cs t) (Ct t)) →
    (∀ t ∈ Γ, ∀ z ∈ Vq,
      let r := χ (t,z)
      let b := (h t).affHom.unit j i (ray' t r) * 1
      (t,z) ∈ thm912WindowDomainV1 w ∧ (e t,r) ∈ thm912WindowDomainV1 w' ∧
      b ≠ 0 ∧ f t (f1ContactToPhase (ray t z) 1) = f1ContactToPhase (ray' t r) b ∧
      ∀ u : ℂ, u ≠ 0 → f1ContactToPhase (ray t z) u ∈ I) →
    ∃ (Ω : Set X) (V : Set H3ModQ) (H : Set (X × H3ModQ)) (η : X × H3ModQ → H3ModQ),
      let χt := fun t z => χ (t,z)
      let ηt := fun t z => η (t,z)
      let Equation := fun (B : Set X) (Y : Set H3ModQ) (l : ℤ) (v u : X → OpModSec) =>
        (∀ t ∈ B, opModEqOn (h1SymbolCone Y) (v t) (u t)) ∧
        h4JointModuleFamilyV1 B Y l v ∧ h4JointModuleFamilyV1 B Y l u ∧
        ∀ (a : ℤ) (n : ℕ) (z : X × H3ModPt), z ∈ B ×ˢ h3ConeDom Y →
          h5JetEq n z (fun y => v y.1 a (y.2.1 0,y.2.1 1) y.2.2)
            (fun y => u y.1 a (y.2.1 0,y.2.1 1) y.2.2)
      IsOpen Ω ∧ s ∈ Ω ∧ Ω ⊆ Γ ∧ IsOpen V ∧ q ∈ V ∧ V ⊆ Vq ∧
      IsOpen H ∧ (s,χ (s,q)) ∈ H ∧ AnalyticOnNhd ℂ η H ∧
      AnalyticOnNhd ℂ χ (Ω ×ˢ V) ∧
      (∀ t ∈ Ω, ∀ z ∈ V, (t,χ (t,z)) ∈ H ∧ η (t,χ (t,z)) = z) ∧
      (∀ u ∈ H, χ (u.1,η u) = u.2) ∧
      (∀ t ∈ Ω,
        (∃ ρ E₀ ϕ ξ, IsCalibratedAffinePhysicalArrow
          (opToCalibratedAffine (O₁ t)) (opToCalibratedAffine (O₂ t))
          ρ E₀ ϕ ξ (h t).affHom (h t).spin) ∧
        (∃ m, f1IsConeLocalSystemIso ((O₂ t).coneLocSys (x t)) ((O₁ t).coneLocSys 0) m ∧
          m ((false,false),false) f1CalibratedConePt * (O₁ t).coneFrame 0 =
            (O₂ t).coneFrame (x t)) ∧
        (∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := (h t).affHom) (k := (h t).kOp) (Cs t) (Ct t)),
          (∀ a b z, ∃ R ∈ cover, ∃ u : ℂ × ℂ,
            P1P1Same a b z ((O₂ t).modPatch R.P.j).1 ((O₂ t).modPatch R.P.j).2 u ∧
            (![u.1,u.2] : H3ModQ) ∈ R.window) ∧
          ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R (h t).FMod ∧
            h4GluedSliceWindowSlitMarkComparisonV1 R (fun l m => f₁ ∘ (h t).FMod l m ∘ f₂)) ∧
        ∃ Rv : OpModSec → OpModSec, ∀ Y, IsOpen Y → Y ⊆ V →
          let W := χt t '' Y
          let Ws := h1SymbolCone W
          let Wt := h1SymbolCone Y
          IsOpen W ∧ MapsTo (ηt t) W Y ∧
          OpCompModBiPair (O₁ t) (O₂ t) (h t).affHom j i Ws Wt ∧
          h912RechartedModuleV1 (O₁ t) 0 j (A₂ t) J N Ws ∧
          h912RechartedModuleV1 (O₂ t) (x t) i (A₁ t) I Z Wt ∧
          h4IsOpModSemiOn N Ws Wt (a₂ t) (a₁ t) (K t) (tr t) ∧
          (∀ l v, opModIsAnalytic l Ws v →
            opModEqOn Ws (Rv (tr t v)) v ∧
            opModEqOn Wt (f₁ (tr t v)) (a₁ t f1ZOne (tr t (f₂ v))) ∧
            ∀ m B, f1ZIsAnalytic m N B →
              f1ZIsAnalytic m Z (K t B) ∧
              opModEqOn Wt (tr t (a₂ t B v))
                ((O₂ t).modAct (x t) i (φ t (A₂ t B)) (tr t v))) ∧
          ∀ l v, opModIsAnalytic l Wt v →
            opModIsAnalytic l Ws (Rv v) ∧ opModEqOn Wt (tr t (Rv v)) v ∧
            ∀ m B, f1ZIsAnalytic m N B →
              opModEqOn Ws (Rv (a₁ t (K t B) v)) (a₂ t B (Rv v))) ∧
      ∀ {si sj : X} {qi qj : H3ModQ} {Bi Bj : Set X}
        (It : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
        (Js : Thm912MovingModuleChartV1Projective F' d sj qj Bj w'.tgt)
        (B : Set X) (Y : Set H3ModQ), IsOpen B → B ⊆ Ω → IsOpen Y → Y ⊆ V →
        (∀ t ∈ B, t ∈ It.Ω ∧ e t ∈ Js.Ω ∧ MapsTo (χt t) Y (Metric.ball qj Js.rV)) →
        Y ⊆ Metric.ball qi It.rV →
        let left := fun t v => It.iso t (f₁ (tr t (Js.isoInv (e t) v)))
        let right := fun t v => It.iso t (a₁ t f1ZOne (tr t (f₂ (Js.isoInv (e t) v))))
        (h4JointModuleFamilyV1 B Y 0 (fun t => It.iso t (tr t (Js.isoInv (e t) opModGen0))) →
          Equation B Y 0 (fun t => left t opModGen0) (fun t => right t opModGen0)) ∧
        ∀ l (v : X → OpModSec), (∀ t ∈ B, opModIsAnalytic l (h1SymbolCone (χt t '' Y)) (v t)) →
          h4JointModuleFamilyV1 B Y l (fun t => It.iso t (tr t (Js.isoInv (e t) (v t)))) →
          Equation B Y l (fun t => left t (v t)) (fun t => right t (v t))
end

-- Proof adapted from S_9_12_physical_arrow_module_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private lemma vec_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i
  fin_cases i <;> rfl

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Equality on the full punctured cone preserves the compact estimates.
private lemma joint_congr {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (hw : ∀ μ ∈ Ω, opModIsAnalytic d (h1SymbolCone V) (w μ))
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (w μ) (v μ)) :
    h4JointModuleFamilyV1 Ω V d w := by
  have eq (μ : E) (hμ : μ ∈ Ω) (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      opModToH3Form d (w μ) r p.1 p.2 = opModToH3Form d (v μ) r p.1 p.2 :=
    he μ hμ _ ((p.1 0,p.1 1),p.2) ⟨by simpa only [vec_eta] using hp.1,hp.2⟩
  refine ⟨hw,?_,?_⟩
  · intro r x hx
    refine (hv.2.1 r x hx).congr ?_
    filter_upwards [(hΩ.prod (show IsOpen (h3ConeDom V) from hV.prod isOpen_ne)).mem_nhds hx] with y hy
    exact (eq _ hy.1 r _ hy.2).symm
  · intro K W hK hk hW hsub
    obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2 K W hK hk hW hsub
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,?_⟩⟩
    intro r p hp
    change ‖opModToH3Form d (w μ) r p.1 p.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [eq μ (hk hμ) r p (hsub hp)]
    exact (hf μ hμ).2.2 r p hp


private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (hw : ∀ p ∈ Δ, opModIsAnalytic l (h1SymbolCone Z) (w p))
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    (∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) ∧
    h4JointModuleFamilyV1 Δ Z l v ∧ h4JointModuleFamilyV1 Δ Z l w ∧
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  refine ⟨he,hv,joint_congr hΔ hZ hv hw (fun p hp a x hx => (he p hp a x hx).symm),?_⟩
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

end

private theorem generator_analytic {V : Set H3ModQ} (hV : IsOpen V) :
    opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  have hs : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
    ext p
    have hvec : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by ext i; fin_cases i <;> rfl
    simp only [opModToH3Set, h1SymbolCone, h3ConeDom, Set.mem_ofPred_eq, hvec]
  have hForm (r : ℕ) (p : H3ModPt) :
      h3ModPiece (opModToH3Form 0 opModGen0) r p = if r = 0 then 1 else 0 := by
    simp [h3ModPiece, opModToH3Form, opModGen0]
  refine ⟨?_,?_⟩
  · intro d hd p _
    simp [opModGen0,ne_of_gt hd]
  rw [hs]
  refine ⟨hV.prod isOpen_ne,?_,fun _ hp => hp.2,?_,?_⟩
  · intro p hp c hc
    exact ⟨hp.1,mul_ne_zero hc hp.2⟩
  · intro r
    refine ⟨?_,?_⟩
    · have he : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => if r = 0 then 1 else 0 :=
        funext (hForm r)
      rw [he]
      exact analyticOnNhd_const
    · intro p hp c hc
      rw [hForm,hForm]
      by_cases hr : r = 0 <;> simp [hr]
  · intro K _ _
    refine ⟨1,1,zero_le_one,zero_lt_one,?_⟩
    intro r p _
    change ‖h3ModPiece (opModToH3Form 0 opModGen0) r p‖ ≤ _
    rw [hForm]
    by_cases hr : r = 0
    · simp [hr]
    · simp [hr]
private theorem openCone {W : Set H3ModQ} (h : IsOpen W) : IsOpen (h1SymbolCone W) :=
  (h.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private theorem h4c2_f1PhaseToContact_contactToPhase_roundtrip (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    ar_atlasSame_trans hAt1 (ar_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    ar_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (ar_atlasSame_symm hAt2 hsame2) hj


-- Read the two directions of the same old comparison on the marked ray.
private lemma rayGraph {ι κ : Type} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ}
    {ρ E ϕ ξ A} (phys : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O) (opToCalibratedAffine Q) ρ E ϕ ξ h A)
    (ao : IsHoloAtlas 5 O.UY O.OY O.phiY) (aq : IsHoloAtlas 5 Q.UY Q.OY Q.phiY)
    {j : ι} {i : κ} {v : ι × P9Pt} {u : κ × P9Pt}
    (hj : AtlasInChart O.OY v j) (hi : AtlasInChart Q.OY u i)
    {r y : P9Pt} (hr : atlasCoord O.phiY v j = r) (hy : atlasCoord Q.phiY u i = y)
    (hs : r ∈ h.Vsrc j)
    (hd : f1ContactToPhase y 1 ∈ opCompDtgt O Q h j i)
    {b : ℂ} (hb : b ≠ 0) (he : opCompPhaseMap O h j i (f1ContactToPhase y 1) =
      f1ContactToPhase r b) :
    AtlasMapsTo O.OY O.phiY Q.OY Q.phiY h.Vsrc h.f v u ∧
    AtlasInChart Q.OY (h.f (j,r)) i ∧ atlasCoord Q.phiY (h.f (j,r)) i = y := by
  have ht := hd.2.1
  have hc := hd.2.2.1
  have ep := h4c2_f1PhaseToContact_contactToPhase_roundtrip y one_ne_zero
  rw [ep] at ht hc
  unfold opCompPhaseMap at he
  simp only [ep] at he
  have er : atlasCoord O.phiY (h.fInv (i,y)) j = r := by
    have h₀ := congrArg f1PhaseToContact he
    rwa [h4c2_f1PhaseToContact_contactToPhase_roundtrip _
      (show h.unit j i (atlasCoord O.phiY (h.fInv (i,y)) j) * (f1ContactToPhase y 1).2 0 ≠ 0
        from ne_of_eq_of_ne (congrArg (fun z : F1PhasePt => z.2 0) he) hb),
      h4c2_f1PhaseToContact_contactToPhase_roundtrip _ hb] at h₀
  have back : AtlasMapsTo Q.OY Q.phiY O.OY O.phiY h.Vtgt h.fInv u v :=
    ⟨(i,y),⟨hi,hy⟩,ht,ar_atlasSame_trans ao
      (show AtlasSame O.OY O.phiY (h.fInv (i,y)) (j,r) from ⟨hc,er⟩)
      (ar_atlasSame_symm ao ⟨hj,hr⟩)⟩
  obtain ⟨_,_,_,_,_,_,hf,_,_,hg,_⟩ := phys
  have hm := hg v u back
  subst r
  subst y
  exact ⟨hm,h4c2_atlasMapsTo_coord ao aq hf hj hs hi hm⟩

private lemma allScales {J : Set F1PhasePt} (h : f1IsConic J) {y : P9Pt}
    {b : ℂ} (hb : b ≠ 0) (hy : f1ContactToPhase y b ∈ J) (u : ℂ) (hu : u ≠ 0) :
    f1ContactToPhase y u ∈ J := by
  have hm := h _ hy (u / b) (div_ne_zero hu hb)
  have e : ((f1ContactToPhase y b).1,(u / b) • (f1ContactToPhase y b).2) =
      f1ContactToPhase y u := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ hb]
  rwa [e] at hm

-- The inverse need only be known in one old fibre. Its derivative
-- supplies the missing invertibility for the joint parameter theorem.
private lemma angles {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
    (inv : T_6_2_compact_parameter_inverse)
    {χ : E × H3ModQ → H3ModQ} {s : E} {q : H3ModQ} {B : Set E} {V : Set H3ModQ}
    (ho : IsOpen B) (hs : s ∈ B) (ov : IsOpen V) (hq : q ∈ V)
    (ha : AnalyticOnNhd ℂ χ (B ×ˢ V))
    (g : H3ModQ → H3ModQ) (hg : AnalyticAt ℂ g (χ (s,q)))
    (hleft : ∀ z ∈ V, g (χ (s,z)) = z) :
    ∃ (Ω : Set E) (U : Set H3ModQ) (H : Set (E × H3ModQ)) (η : E × H3ModQ → H3ModQ),
      IsOpen Ω ∧ s ∈ Ω ∧ Ω ⊆ B ∧ IsOpen U ∧ q ∈ U ∧ U ⊆ V ∧
      IsOpen H ∧ (s,χ (s,q)) ∈ H ∧ AnalyticOnNhd ℂ η H ∧
      (∀ t ∈ Ω, ∀ z ∈ U, (t,χ (t,z)) ∈ H ∧ η (t,χ (t,z)) = z) ∧
      (∀ u ∈ H, χ (u.1,η u) = u.2) := by
  let f := fun z => χ (s,z)
  have af : AnalyticAt ℂ f q := (ha (s,q) ⟨hs,hq⟩).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl
  have he : g ∘ f =ᶠ[𝓝 q] id :=
    eventually_of_mem (ov.mem_nhds hq) fun z hz => hleft z hz
  have dg : HasFDerivAt g (fderiv ℂ g (f q)) (f q) := hg.differentiableAt.hasFDerivAt
  have d := dg.comp q af.differentiableAt.hasFDerivAt
  have dl : Function.LeftInverse (fderiv ℂ g (f q)) (fderiv ℂ f q) := by
    intro v
    exact congrArg (fun T : H3ModQ →L[ℂ] H3ModQ => T v)
      (d.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜 := ℂ))))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ f q).toLinearMap) rfl).mp dl.injective
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ f q)
    (LinearMap.ker_eq_bot.mpr dl.injective) (LinearMap.range_eq_top.mpr sur)
  have dL : HasFDerivAt f (L : H3ModQ →L[ℂ] H3ModQ) q := by
    rw [show (L : H3ModQ →L[ℂ] H3ModQ) = fderiv ℂ f q from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact af.differentiableAt.hasFDerivAt
  let A := fun z : E × H3ModQ => (z.1,χ z)
  obtain ⟨D,H,η,od,hd,oh,hh,_,left,right,an⟩ :=
    inv χ {(s,q)} isCompact_singleton (injOn_singleton _ _)
      (fun z hz => by rw [mem_singleton_iff.mp hz]; exact ha _ ⟨hs,hq⟩)
      (fun z hz => by rw [mem_singleton_iff.mp hz]; exact ⟨L,dL⟩)
  have mH : A (s,q) ∈ H := hh (mem_image_of_mem A (mem_singleton _))
  have ca : ContinuousAt A (s,q) := continuousAt_fst.prodMk (ha _ ⟨hs,hq⟩).continuousAt
  obtain ⟨X,hX,Y,hY,sub⟩ := mem_nhds_prod_iff.mp
    (inter_mem ((ho.prod ov).mem_nhds (show (s,q) ∈ _ from ⟨hs,hq⟩))
      (inter_mem (od.mem_nhds (hd (mem_singleton _))) (ca.preimage_mem_nhds (oh.mem_nhds mH))))
  have hhX := mem_of_mem_nhds hX
  have hhY := mem_of_mem_nhds hY
  refine ⟨interior X,interior Y,H,η,isOpen_interior,mem_interior_iff_mem_nhds.mpr hX,
    fun t h => (sub (show (t,q) ∈ X ×ˢ Y from ⟨interior_subset h,hhY⟩)).1.1,
    isOpen_interior,mem_interior_iff_mem_nhds.mpr hY,
    fun z h => (sub (show (s,z) ∈ X ×ˢ Y from ⟨hhX,interior_subset h⟩)).1.2,oh,mH,an,?_,right⟩
  intro t ht z hz
  have u := sub (show (t,z) ∈ _ from ⟨interior_subset ht,interior_subset hz⟩)
  exact ⟨u.2.2,left _ u.2.1⟩

private lemma openImage {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Set (E × H3ModQ)} {η χ : E × H3ModQ → H3ModQ} {t : E} {Y : Set H3ModQ}
    (oh : IsOpen H) (aη : AnalyticOnNhd ℂ η H)
    (left : ∀ z ∈ Y, (t,χ (t,z)) ∈ H ∧ η (t,χ (t,z)) = z)
    (right : ∀ u ∈ H, χ (u.1,η u) = u.2) (oy : IsOpen Y) :
    IsOpen ((fun z => χ (t,z)) '' Y) ∧ MapsTo (fun z => η (t,z)) ((fun z => χ (t,z)) '' Y) Y := by
  have eq : (fun z => χ (t,z)) '' Y = (fun z => (t,z)) ⁻¹' (H ∩ η ⁻¹' Y) := by
    ext r
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(left z hz).1,show η (t,χ (t,z)) ∈ Y by rw [(left z hz).2]; exact hz⟩
    · rintro ⟨h,h'⟩
      exact ⟨η (t,r),h',right _ h⟩
  rw [eq]
  exact ⟨(aη.continuousOn.isOpen_inter_preimage oh oy).preimage
    (continuous_const.prodMk continuous_id),fun _ h => h.2⟩

section
variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {w : Thm912QuantizedWindowV1 k ι}
    {t : H1PassivePointV1 k} {q : H3ModQ}

-- Reindex only the point fields. All the local operator labels and rays
-- in the statement refer to the two original quantized windows.
private lemma markInfo (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    (h : (t,q) ∈ thm912WindowDomainV1 w)
    {P : MPt → MPt} {x : MPt} (hx : P x = t.2) :
    let Q := h4ReindexPointV1 (O t.1.1 t.1.2) P
    let i := w.i
    let σ := Q.modPatch i
    let u := Q.Q x σ.1 σ.2 (q 0,q 1)
    IsHoloAtlas 5 Q.UY Q.OY Q.phiY ∧ OpIsLocallyStandardModuleAtV2 Q x ∧
    AtlasInChart Q.OY u i ∧ atlasCoord Q.phiY u i = thm912WindowRayV1 w t q ∧
    thm912PackPointV1 t ∈ w.inner ∧ w.tgt ⊆ Q.UOp i ∧
    ∀ b : ℂ, b ≠ 0 → ((q 0,q 1),b) ∈ Q.modDom x i := by
  intro Q i σ u
  have pt := valid.atPoint t q h
  have old := valid.original _ pt.old
  dsimp only at old
  rw [pt.sectionEq,show thm912UnpackPointV1 k (thm912PackPointV1 t) = t
    from (thm912UnpackPointV1 k).apply_symm_apply t] at old
  obtain ⟨_,_,hsky,hroot,_,_,hchart,_⟩ := old
  have obj := F.base.fibre t.1 (F.param_subset (F.skyParent_subset hsky).2.1)
  have hat := obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have law := F.base.locally_standard t (F.base.rootParent_inside c hroot)
  have eu : u = (O t.1.1 t.1.2).Q t.2 w.patch.1 w.patch.2 (q 0,q 1) := by
    change (O t.1.1 t.1.2).Q (P x) σ.1 σ.2 _ = _
    rw [hx,show σ = w.patch from pt.patch]
  refine ⟨hat,?_,by rw [eu]; exact hchart,?_,pt.inner,?_,?_⟩
  · have hs : OpIsLocallyStandardModuleAtV2 (O t.1.1 t.1.2) (P x) := hx.symm ▸ law
    exact hs
  · rw [eu,thm912WindowRayV1,valid.rayEq]
    rfl
  · intro u' hu'
    have a₀ := (valid.projection _ pt.inner u' hu').2.2.1
    simp only [thm912PackPointV1,ContinuousLinearEquiv.apply_symm_apply] at a₀
    exact a₀
  · intro b hb
    change _ ∈ (O t.1.1 t.1.2).modDom (P x) _
    rw [hx]
    exact (pt.scales b hb).2.2.2.1

omit [Fintype ι] in
private lemma rayAnalytic (pt : Thm912QuantizedAtV1 Can β L O w t q) :
    AnalyticAt ℂ (thm912WindowRayV1 w t) q := by
  have ai (i : Fin 2) : AnalyticAt ℂ (fun z : H3ModQ => z i) q :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt q
  exact pt.analytic.comp_of_eq
    (analyticAt_const.prod (analyticAt_const.prod ((ai 0).prod (ai 1)))) rfl

private lemma chartUse {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    {s : H1PassivePointV1 k} {q₀ : H3ModQ}
    (I : Thm912MovingModuleChartV1Projective F c s q₀ Bi Ui)
    (hp : t ∈ I.Ω) {Y : Set H3ModQ} (ho : IsOpen Y) (hs : Y ⊆ Metric.ball q₀ I.rV) :
    (∀ d v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModIsAnalytic d (h1SymbolCone Y) (I.iso t v) ∧
      opModIsAnalytic d (h1SymbolCone Y) (I.isoInv t v)) ∧
    ∀ d v u, opModIsAnalytic d (h1SymbolCone Y) v → opModIsAnalytic d (h1SymbolCone Y) u →
      opModEqOn (h1SymbolCone Y) v u → opModEqOn (h1SymbolCone Y) (I.iso t v) (I.iso t u) := by
  have hstd := F.base.locally_standard t (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen t hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 Y ho hs
  have hw : {pt ∈ (O t.1.1 t.1.2).modDom t.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ Y} = h1SymbolCone Y := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  exact ⟨hl.2.2.2.1,fun d v u hv hu he => (hl.1 d v u hv hu he).1⟩

end

-- A pair of actual open cones for the two H.1 sheaf tests.
private lemma paired {ι κ : Type} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ} {j : ι} {i : κ}
    {Y : Set H3ModQ} {χ : H3ModQ → H3ModQ} {I J : Set F1PhasePt}
    (oy : IsOpen Y) (ow : IsOpen (χ '' Y))
    (oi : IsOpen I) (ci : f1IsConic I) (di : I ⊆ opCompDtgt O Q h j i)
    (oj : IsOpen J) (cj : f1IsConic J) (dj : J ⊆ O.UOp j)
    (rays : ∀ z ∈ Y,
      let r := χ z
      let v := O.Q 0 (O.modPatch j).1 (O.modPatch j).2 (r 0,r 1)
      let u := Q.Q (h.base 0) (Q.modPatch i).1 (Q.modPatch i).2 (z 0,z 1)
      let x := atlasCoord O.phiY v j
      let y := atlasCoord Q.phiY u i
      AtlasMapsTo O.OY O.phiY Q.OY Q.phiY h.Vsrc h.f v u ∧
      x ∈ h.Vsrc j ∧ AtlasInChart Q.OY (h.f (j,x)) i ∧
      atlasCoord Q.phiY (h.f (j,x)) i = y ∧ h.unit j i x ≠ 0 ∧
      AtlasInChart O.OY v j ∧ AtlasInChart Q.OY u i ∧
      ∀ b : ℂ, b ≠ 0 → ((r 0,r 1),b) ∈ O.modDom 0 j ∧
        ((z 0,z 1),b) ∈ Q.modDom (h.base 0) i ∧
        f1ContactToPhase x b ∈ J ∧ f1ContactToPhase y b ∈ I) :
    let Ws := h1SymbolCone (χ '' Y)
    let Wt := h1SymbolCone Y
    OpCompModBiPair O Q h j i Ws Wt ∧ OpModDomLiftsInto O 0 j J Ws ∧
    OpModDomLiftsInto Q (h.base 0) i I Wt := by
  intro Ws Wt
  have sc {V : Set H3ModQ} : ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧
      ∀ t : ℂ, t ≠ 0 → (pt.1,t * pt.2) ∈ h1SymbolCone V :=
    fun _ hp => ⟨hp.2,fun _ ht => ⟨hp.1,mul_ne_zero ht hp.2⟩⟩
  have pair (z : H3ModQ) (hz : z ∈ Y) (b : ℂ) (hb : b ≠ 0) :
      (((χ z 0,χ z 1),b) ∈ opCompModDsrc O Q h j i) ∧
      (((z 0,z 1),b) ∈ opCompModDtgt O Q h j i) := by
    obtain ⟨_,xv,hf,eq,hn,hj,hi,all⟩ := rays z hz
    have h' := all b hb
    refine ⟨⟨h'.1,hj,xv,hf,?_⟩,h'.2.1,hi,di h'.2.2.2⟩
    dsimp only
    rw [eq]
    exact di (all _ (mul_ne_zero (inv_ne_zero hn) hb)).2.2.2
  have rep (u) (hu : u ∈ Ws) : ∃ z ∈ Y, (χ z 0,χ z 1) = u.1 := by
    obtain ⟨z,hz,e⟩ := hu.1
    exact ⟨z,hz,by rw [e]; rfl⟩
  have ss : Ws ⊆ opCompModDsrcV2 O Q h j i := by
    intro u hu
    obtain ⟨z,hz,he⟩ := rep u hu
    have p := pair z hz u.2 hu.2
    have e : ((χ z 0,χ z 1),u.2) = u := by rw [he]
    rw [← e]
    exact ⟨p.1,_,p.2,(rays z hz).1⟩
  have tt : Wt ⊆ opCompModDtgtV2 O Q h j i := by
    intro u hu
    let z := (![u.1.1,u.1.2] : H3ModQ)
    have p := pair z hu.1 u.2 hu.2
    exact ⟨p.2,_,p.1,(rays z hu.1).1⟩
  refine ⟨⟨⟨openCone ow,sc,ss,openCone oy,sc,tt,?_⟩,?_⟩,
    ⟨oj,cj,dj,openCone ow,sc,fun _ h => (ss h).1.1,?_⟩,
    ⟨oi,ci,fun _ h => (di h).1,openCone oy,sc,fun _ h => (tt h).1.1,?_⟩⟩
  · intro u hu
    let z := (![u.1.1,u.1.2] : H3ModQ)
    exact ⟨(χ z 0,χ z 1),conePt (mem_image_of_mem χ hu.1) hu.2,(rays z hu.1).1⟩
  · intro u hu
    obtain ⟨z,hz,he⟩ := rep u hu
    refine ⟨(z 0,z 1),conePt hz hu.2,?_⟩
    rw [← he]
    exact (rays z hz).1
  · intro u hu
    obtain ⟨z,hz,he⟩ := rep u hu
    rw [← he]
    exact ⟨(rays z hz).2.2.2.2.2.1,
      ((rays z hz).2.2.2.2.2.2.2 u.2 hu.2).2.2.1⟩
  · intro u hu
    exact ⟨(tt hu).1.2.1,((rays _ hu.1).2.2.2.2.2.2.2 u.2 hu.2).2.2.2⟩

private lemma chainMod {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (a : opModEqOn W u v) (b : opModEqOn W v w) : opModEqOn W u w :=
  fun k z hz => (a k z hz).trans (b k z hz)

private lemma symmMod {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (a : opModEqOn W u v) : opModEqOn W v u := fun k z hz => (a k z hz).symm

private lemma pairByPrevious {P Q : Prop} (hp : P) (hq : P → Q) : P ∧ Q :=
  ⟨hp,hq hp⟩

/-- Use the old contact inverse in the selected target slice to invert
the varying angular graph. The image of each angular restriction gives
a two-sided sheaf test. Cancel the final quantizer only on its inner
cone, then apply the original inverse on this same pair of cones. -/
private theorem S_9_12_physical_arrow_module_v1_projective_v1_v1
    (inv : T_6_2_compact_parameter_inverse)
    (rechart : T_9_12_recharted_module_v1)
    (alg : T_f_1_local_model_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_9_12_physical_arrow_module_v1_projective_v1 := by
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' Can β F F' c d w w' val val' X
    s q e χ P P' h Γ Δ Vq S I J M Z N O₁ O₂ x i j p p' G G' R₁ R₂ f φ k₁ k₂ A₁ A₂
    ray ray' ψ tr a₁ a₂ K f₁ f₂ δ ε _ _ rs rt Cs Ct
    og sg gd ov qv aχ aψ oi ci im mw jw zw nw dom edge rooted rays
  have graph (t : X) (ht : t ∈ Γ) (z : H3ModQ) (hz : z ∈ Vq) :
      let r := χ (t,z)
      let v := (O₁ t).Q 0 ((O₁ t).modPatch j).1 ((O₁ t).modPatch j).2 (r 0,r 1)
      let u := (O₂ t).Q (x t) ((O₂ t).modPatch i).1 ((O₂ t).modPatch i).2 (z 0,z 1)
      let f₀ := (h t).affHom
      ψ t (ray' t r) = ray t z ∧
      AtlasMapsTo (O₁ t).OY (O₁ t).phiY (O₂ t).OY (O₂ t).phiY f₀.Vsrc f₀.f v u ∧
      ray' t r ∈ f₀.Vsrc j ∧ AtlasInChart (O₂ t).OY (f₀.f (j,ray' t r)) i ∧
      f₀.unit j i (ray' t r) ≠ 0 ∧
      ∀ b : ℂ, b ≠ 0 → f1ContactToPhase (ray' t r) b ∈ J := by
    intro r v u f₀
    obtain ⟨hp',hp,ρ,E₀,ϕ,ξ,hc⟩ := rooted t ht
    obtain ⟨hi,hj,hb,he,hI⟩ := rays t ht z hz
    obtain ⟨atI,_,chi,yi,_⟩ := markInfo val hi hp
    obtain ⟨atJ,_,chj,yj,_⟩ := markInfo val' hj hp'
    have hsrc : ray' t r ∈ f₀.Vsrc j := by
      rw [← show atlasCoord (O₁ t).phiY v j = ray' t r from yj]
      exact hc.2.2.1 _ _ _ _ chj
    have hu := hI 1 one_ne_zero
    obtain ⟨map,chart,eq⟩ := rayGraph hc.1 atJ atI chj chi yj yi hsrc
      ((dom t ht).1 (im hu)) hb he
    have hj' := edge.old.maps t (gd ht) (im hu)
    rw [he] at hj'
    exact ⟨eq,map,hsrc,chart,left_ne_zero_of_mul hb,allScales edge.old.srcConic hb hj'⟩
  let read := fun z => (w.S (p s,ψ s (ray' s z))).2
  let g := fun z => (![ (read z).1,(read z).2 ] : H3ModQ)
  have left : ∀ z ∈ Vq, g (χ (s,z)) = z := by
    intro z hz
    have hpt := val.atPoint _ _ (rays s sg z hz).1
    dsimp only [g,read]
    rw [(graph s sg z hz).1,show w.S (p s,ray s z) = (s.2,z 0,z 1) from hpt.sectionEq]
    exact vec_eta z
  have ar : AnalyticAt ℂ read (χ (s,q)) := by
    have a' := rayAnalytic (val'.atPoint _ _ (rays s sg q qv).2.1)
    have aS := val.sectionAnalytic _ (val.atPoint _ _ (rays s sg q qv).1).old
    have aa : AnalyticAt ℂ (fun z => ψ s (ray' s z)) (χ (s,q)) := aψ.comp a'
    apply analyticAt_snd.comp
    exact aS.comp_of_eq (analyticAt_const.prod aa)
      (congrArg (fun y => (p s,y)) (graph s sg q qv).1)
  have ag : AnalyticAt ℂ g (χ (s,q)) := by
    apply analyticAt_pi_iff.mpr
    intro l
    fin_cases l
    · exact analyticAt_fst.comp ar
    · exact analyticAt_snd.comp ar
  obtain ⟨Ω,Y₀,H,η,oo,so,os,oy₀,qy,ys,oh,sh,an,lft,rgt⟩ :=
    angles inv og sg ov qv aχ g ag left
  refine ⟨Ω,Y₀,H,η,?_⟩
  intro χt ηt Equation
  refine ⟨oo,so,os,oy₀,qy,ys,oh,sh,an,aχ.mono (prod_mono os ys),lft,rgt,?_⟩
  apply pairByPrevious
  · intro t ht
    have tg := os ht
    have td := gd tg
    obtain ⟨hp',hp,ρ,E₀,ϕ,ξ,hc⟩ := rooted t tg
    obtain ⟨phys,_,_,_,_,_,_,modLaw,_,⟨m,hm⟩,⟨cover,sky,marks⟩⟩ := hc
    obtain ⟨_,_,iso,vec⟩ := hm.self_of_nhds
    obtain ⟨forward,⟨Rv,inverse⟩,semi⟩ := modLaw j i
    have di := (dom t tg).1
    have gi := (dom t tg).2
    obtain ⟨_,lawI,_,_,pi,_,_⟩ := markInfo val (rays t tg q qv).1 hp
    obtain ⟨_,lawJ,_,_,pj,subJ,_⟩ := markInfo val' (rays t tg q qv).2.1 hp'
    refine ⟨⟨ρ,E₀,ϕ,ξ,phys⟩,⟨m 0,iso,vec⟩,⟨cover,sky,fun R hR => ⟨marks R hR,marks R hR⟩⟩,Rv,?_⟩
    intro Y oy sy W Ws Wt
    obtain ⟨ow,back⟩ := openImage oh an (fun z hz => lft t ht z (sy hz)) rgt oy
    have dj : J ⊆ (O₁ t).UOp j := jw.trans (val'.edge.innerSub.trans subJ)
    have tests := paired (χ := χt t) oy ow oi ci (im.trans di) edge.old.srcOpen
      edge.old.srcConic dj
    have both : OpCompModBiPair (O₁ t) (O₂ t) (h t).affHom j i Ws Wt ∧
        OpModDomLiftsInto (O₁ t) 0 j J Ws ∧ OpModDomLiftsInto (O₂ t) (x t) i I Wt := by
      apply tests
      intro z hz r v u xx yy
      have zv := ys (sy hz)
      obtain ⟨hi,hj,_,_,hI⟩ := rays t tg z zv
      obtain ⟨_,_,chi,yi,_,_,mdi⟩ := markInfo val hi hp
      obtain ⟨_,_,chj,yj,_,_,mdj⟩ := markInfo val' hj hp'
      obtain ⟨eq,hmap,hsrc,chart,hn,hJ⟩ := graph t tg z zv
      rw [show xx = ray' t r from yj,show yy = ray t z from yi]
      exact ⟨hmap,hsrc,chart,eq,hn,chj,chi,fun b hb => ⟨mdj b hb,mdi b hb,hJ b hb,hI b hb⟩⟩
    obtain ⟨pair,lj,li⟩ := both
    obtain ⟨acti,compare,_⟩ := (rechart (fun _ => O₂ t) (p t) (x t) i lawI).2 val.edge pi
    have actj := ((rechart (fun _ => O₁ t) (p' t) 0 j lawJ).2 val'.edge pj).1
    have on' := edge.backJ.srcOpen
    have cn := edge.backJ.srcConic
    have oz := edge.outI.tgtOpen
    have cz := edge.outI.tgtConic
    have mj := (actj J N Ws lj (jw.trans val'.edge.innerSub) on' cn
      (nw.trans val'.edge.revSub) (edge.backJ.maps t td)).1
    have mi := (acti I Z Wt li ((im.trans mw).trans val.edge.innerSub) oz cz
      (zw.trans val.edge.revSub) gi).1
    have cancel := (compare M Z I Wt edge.old.tgtOpen edge.old.tgtConic
      (mw.trans val.edge.innerSub) oz cz zw li (im.trans mw) im (edge.outI.maps t td) gi).1
    have Aj := edge.backJ.sheaf t td N J on' cn Subset.rfl lj.1 lj.2.1 Subset.rfl
      (edge.backJ.maps t td)
    have old := edge.old.sheaf t td J M lj.1 lj.2.1 Subset.rfl
      edge.old.tgtOpen edge.old.tgtConic Subset.rfl (edge.old.maps t td)
    obtain ⟨congrF,addF,smulF,anF⟩ := forward Ws Wt pair.1
    obtain ⟨congrR,_,_,anR,invL,invR⟩ := inverse Ws Wt pair
    have step (l v) (hv : opModIsAnalytic l Ws v) (m B) (hB : f1ZIsAnalytic m N B) :
        f1ZIsAnalytic m Z (K t B) ∧
        opModEqOn Wt (tr t (a₂ t B v)) ((O₂ t).modAct (x t) i (φ t (A₂ t B)) (tr t v)) ∧
        opModEqOn Wt (tr t (a₂ t B v)) (a₁ t (K t B) (tr t v)) := by
      have ha := (Aj.2.2.2.2.1 m B hB).1
      have hb := (old.2.2.2.2.1 m _ ha).1
      have sem := semi J I Ws Wt pair.1 lj li (im.trans di)
        (fun _ hz => edge.old.maps t td (im hz)) m l _ v ha hv
      obtain ⟨ak,act⟩ := cancel m l _ _ hb (anF l v hv)
      exact ⟨ak,sem,chainMod sem act⟩
    refine ⟨ow,back,pair,mj,mi,⟨congrF,addF,smulF,anF,fun m l B v hB hv =>
      (step l v hv m B hB).2.2⟩,?_,?_⟩
    · intro l v hv
      exact ⟨invL l v hv,symmMod (mi.one l _ (anF l v hv)),fun m B hB =>
        ⟨(step l v hv m B hB).1,(step l v hv m B hB).2.1⟩⟩
    · intro l v hv
      have av := anR l v hv
      have ev := invR l v hv
      refine ⟨av,ev,?_⟩
      intro m B hB
      obtain ⟨ak,_,sem⟩ := step l _ av m B hB
      have az := mj.filtered m l _ _ hB av
      have fa := anF (m+l) _ az
      have ec := mi.congr m l _ _ _ _ ak ak (anF l _ av) hv (fun _ _ _ => rfl) ev
      exact chainMod (congrR (m+l) _ _ (mi.filtered m l _ _ ak hv) fa
        (symmMod (chainMod sem ec))) (invL (m+l) _ az)
  · intro all si sj qi qj Bi Bj It Js B Y ob sb oy sy inside uy leftPath rightPath
    have family (l : ℤ) (v : X → OpModSec)
        (hv : ∀ t ∈ B, opModIsAnalytic l (h1SymbolCone (χt t '' Y)) (v t))
        (hjoint : h4JointModuleFamilyV1 B Y l
          (fun t => It.iso t (tr t (Js.isoInv (e t) (v t)))) ) :
        Equation B Y l (fun t => leftPath t (v t)) (fun t => rightPath t (v t)) := by
      have both (t : X) (ht : t ∈ B) :
          opModIsAnalytic l (h1SymbolCone Y) (rightPath t (v t)) ∧
          opModEqOn (h1SymbolCone Y) (leftPath t (v t)) (rightPath t (v t)) := by
        obtain ⟨_,_,_,_,ar⟩ := all t (sb ht)
        obtain ⟨ow,_,_,_,mi,sem,sq,_⟩ := ar Y oy sy
        obtain ⟨ti,tj,maps⟩ := inside t ht
        have src := ((chartUse Js tj ow (image_subset_iff.mpr maps)).1 l _ (hv t ht)).2
        have tgt := sem.2.2.2.1 l _ src
        have hu := alg.2.2.2.2.2.2.2.2.2.2.1.2.1 Z mi.newOpen mi.newConic
        have ax : opModIsAnalytic l (h1SymbolCone Y)
            (a₁ t f1ZOne (tr t (Js.isoInv (e t) (v t)))) := by
          have hh := mi.filtered 0 l _ _ hu tgt
          rw [zero_add] at hh
          exact hh
        have itest := chartUse It ti oy uy
        exact ⟨(itest.1 l _ ax).1,itest.2 l _ _ tgt ax (sq l _ src).2.1⟩
      exact eqJets jets ob oy hjoint (fun t ht => (both t ht).1) (fun t ht => (both t ht).2)
    refine ⟨family 0 (fun _ => opModGen0) ?_,family⟩
    intro t ht
    exact generator_analytic (openImage oh an (fun z hz => lft t (sb ht) z (sy hz)) rgt oy).1


end ProjectiveStep0
end

-- Proof adapted from S_9_12_physical_arrow_both_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

section Parameters
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- A family obtained by pulling back twice agrees only on the open base.
private lemma familyCongr {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hEq : EqOn A B Ω) :
    f4FamilyIsAnalytic m Ω U B := by
  rcases hA with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp => by rw [← hEq hp]; exact hFil p hp,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
      (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => by
        dsimp only
        rw [hEq hz.1]),
      fun p hp => by rw [← hEq hp]; exact (hPieces r).2 p hp⟩⟩,
    fun S K hSc hS hKc hK => ?_⟩
  obtain ⟨M,D,hM,hD,bd⟩ := hGev S K hSc hS hKc hK
  exact ⟨M,D,hM,hD,fun p hp => by dsimp only; rw [← hEq (hS hp)]; exact bd p hp⟩

-- Transport an arbitrary input family on L along b, use the original
-- operator on the open image e(L), then return via e.
private lemma alongBase (pull : T_9_12_coordinate_to_family_transport_v1)
    {e b : E → E} {B C Ω : Set E} {S T : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (hB : IsOpen B) (hC : IsOpen C) (he : MapsTo e B C)
    (hl : LeftInvOn b e B) (hr : LeftInvOn e b C)
    (ae : AnalyticOnNhd ℂ e B) (ab : AnalyticOnNhd ℂ b C)
    (H : h912ForwardEdgeV1 Ω S T f A) :
    h912ForwardEdgeV1 (B ∩ e ⁻¹' Ω) S T (fun t => f (e t)) (fun t => A (e t)) := by
  have ho := ae.continuousOn.isOpen_inter_preimage hB H.paramOpen
  refine ⟨ho,H.srcOpen,H.srcConic,H.tgtOpen,H.tgtConic,?_,
    fun _ ht => H.homog _ ht.2,fun _ ht => H.maps _ ht.2,fun _ ht => H.sheaf _ ht.2,?_⟩
  · exact H.cont.comp (f := fun x : E × F1PhasePt => (e x.1,x.2))
      ((ae.continuousOn.comp continuousOn_fst (fun _ h => h.1.1)).prodMk continuousOn_snd)
      (fun _ h => ⟨h.1.2,h.2⟩)
  intro L U V hL hsub hU hc hu hV hd hv hMap m P hP
  let R := C ∩ b ⁻¹' L
  have hopen : IsOpen R := ab.continuousOn.isOpen_inter_preimage hC hL
  have ret : MapsTo e L R := by
    intro t ht
    refine ⟨he (hsub ht).1,?_⟩
    change b (e t) ∈ L
    rwa [hl (hsub ht).1]
  have hR : R ⊆ Ω := by
    intro y hy
    have hw : e (b y) ∈ Ω := (hsub hy.2).2
    rwa [hr hy.1] at hw
  have hmaps : ∀ y ∈ R, MapsTo (f y) V U := by
    intro y hy
    have hw := hMap (b y) hy.2
    rwa [hr hy.1] at hw
  have hin := pull.1 b R L U m P hopen (ab.mono inter_subset_left) (fun _ hy => hy.2) hP
  have hout := H.transport R U V hopen hR hU hc hu hV hd hv hmaps
    m (fun y => P (b y)) hin
  apply familyCongr (pull.1 e L R V m (fun y => A y (P (b y))) hL
    (ae.mono (hsub.trans inter_subset_left)) ret hout)
  intro t ht
  dsimp only
  rw [hl (hsub ht).1]

private lemma inverseAlongBase (pull : T_9_12_coordinate_to_family_transport_v1)
    {e b : E → E} {B C Ω : Set E} {S T V W : Set F1PhasePt}
    {f g : E → F1PhasePt → F1PhasePt} {A R : E → F1ZSym → F1ZSym}
    (hB : IsOpen B) (hC : IsOpen C) (he : MapsTo e B C)
    (hl : LeftInvOn b e B) (hr : LeftInvOn e b C)
    (ae : AnalyticOnNhd ℂ e B) (ab : AnalyticOnNhd ℂ b C)
    (H : h912InverseEdgeV1 Ω S T V W f g A R) :
    h912InverseEdgeV1 (B ∩ e ⁻¹' Ω) S T V W (fun t => f (e t)) (fun t => g (e t))
      (fun t => A (e t)) (fun t => R (e t)) :=
  ⟨alongBase pull hB hC he hl hr ae ab H.fwd, alongBase pull hB hC he hl hr ae ab H.rev,
    H.revSub,H.innerOpen,H.innerConic,H.innerSub,fun _ ht => H.innerMaps _ ht.2,
    fun _ ht => H.left _ ht.2,fun _ ht => H.cancelSrc _ ht.2,fun _ ht => H.cancelTgt _ ht.2⟩
end Parameters

-- Phase formulas as in the proofs of coordinate transport and of the
-- quantized cover. The full conic ray is retained from its unit point.

private theorem liftContinuous :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) :=
  Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem projectContinuous : ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
  continuousWithinAt_pi.mpr fun i => by
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private theorem liftHomog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem allScales {U : Set F1PhasePt} (hu : f1IsConic U) {y : P9Pt}
    (h : f1ContactToPhase y 1 ∈ U) {b : ℂ} (hb : b ≠ 0) : f1ContactToPhase y b ∈ U := by
  have he : ((f1ContactToPhase y 1).1, b • (f1ContactToPhase y 1).2) = f1ContactToPhase y b := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  exact he ▸ hu _ h b hb

private theorem liftPhase {y : P9Pt} {b : ℂ} (hb : b ≠ 0)
    (f : P9Pt → P9Pt) (m : P9Pt → ℂ) :
    f1ContactSymplect f m (f1ContactToPhase y b) =
      f1ContactToPhase (f y) ((m y)⁻¹ * b) := by
  have he : f1PhaseToContact (f1ContactToPhase y b) = y := by
    funext j
    fin_cases j <;> simp [f1PhaseToContact,f1ContactToPhase,mul_div_cancel_left₀ _ hb]
  unfold f1ContactSymplect
  rw [he]
  rfl

-- The chart is fixed at the specified root; it reads all nearby rays.
section Rays
variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}

private lemma arrowRay {c : α} {w : Thm912QuantizedWindowV1 k ι}
    (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    {s : H1PassivePointV1 k} {q : H3ModQ} (hs : (s,q) ∈ thm912WindowDomainV1 w) :
    let i := F.base.rootAtlas.index c
    let A := O s.1.1 s.1.2
    let σ := A.modPatch i
    w.patch = σ ∧ ∀ (u : H1PassivePointV1 k) (z : H3ModQ),
      let B := O u.1.1 u.1.2
      thm912WindowRayV1 w u z = atlasCoord B.phiY (B.Q u.2 σ.1 σ.2 (z 0,z 1)) i := by
  intro i A σ
  have eq : w.patch = σ := by
    rw [← (valid.atPoint s q hs).patch,valid.label]
  refine ⟨eq,?_⟩
  intro u z B
  rw [thm912WindowRayV1,valid.rayEq,eq,valid.label]

omit [Fintype ι] in
private lemma unitRayContinuous {w : Thm912QuantizedWindowV1 k ι}
    {s : H1PassivePointV1 k} {q : H3ModQ}
    (hs : Thm912QuantizedAtV1 Can β L O w s q) :
    ContinuousAt (fun u : H1PassivePointV1 k × H3ModQ =>
      f1ContactToPhase (thm912WindowRayV1 w u.1 u.2) 1) (s,q) := by
  let read := fun u : H1PassivePointV1 k × H3ModQ => (u.1.1,u.1.2,u.2 0,u.2 1)
  have hread : Continuous read := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (((continuous_apply 0).comp continuous_snd).prodMk
      ((continuous_apply 1).comp continuous_snd)))
  have hy : ContinuousAt (fun u : H1PassivePointV1 k × H3ModQ =>
      thm912WindowRayV1 w u.1 u.2) (s,q) :=
    hs.analytic.continuousAt.comp (f := read) (x := (s,q)) hread.continuousAt
  exact liftContinuous.continuousAt.comp (hy.prodMk continuousAt_const)
end Rays

-- Pointed operator construction of the physical arrow square with its
-- exact sheaf input isolated. In particular it does not test the
-- original zero, which may lie outside the specified point parent.
private theorem squareAtMovingPoint
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (pack : T_9_12_reparameterized_edges_v1)
    (rechart : T_9_12_recharted_edge_v1) :
  ∀ {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites'}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    {N' : α' → ℕ} {W' : ∀ d, Fin (N' d) → Thm912QuantizedWindowV1 k ι'},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    Thm912QuantizedBetaCoverV1Projective Can β F' N' W' →
    ∀ (s : H1PassivePointV1 k) (c : α) (d : α') (q r : H3ModQ)
      (h : H1PassiveParameterV1 k → CalibratedAffineHom ι' ι)
      (K : H1PassiveParameterV1 k → ι' → ι → F1ZSym → F1ZSym)
      (g : H1PassiveParameterV1 k → MPt → MPt)
      (χ : H1PassivePointV1 k × H3ModQ → H3ModQ)
      (B B' : Set (H1PassivePointV1 k)) (Ω : Set (H1PassiveParameterV1 k))
      (S T : Set F1PhasePt),
    let P := H1PassiveParameterV1 k
    let X := H1PassivePointV1 k
    let e := fun t : X => (t.1,g t.1 t.2)
    let b := fun t : X => (t.1,(h t.1).base t.2)
    let Q := fun p : P => O p.1 p.2
    let Q' := fun p : P => O' p.1 p.2
    let i := F.base.rootAtlas.index c
    let j := F'.base.rootAtlas.index d
    let σ := (Q s.1).modPatch i
    let τ := (Q' s.1).modPatch j
    let Y := fun (t : X) (z : H3ModQ) => atlasCoord (Q t.1).phiY
      ((Q t.1).Q t.2 σ.1 σ.2 (z 0,z 1)) i
    let Y' := fun (t : X) (z : H3ModQ) => atlasCoord (Q' t.1).phiY
      ((Q' t.1).Q t.2 τ.1 τ.2 (z 0,z 1)) j
    let Φ := fun p y => atlasCoord (Q' p).phiY ((h p).fInv (i,y)) j
    let Ψ := fun p y => atlasCoord (Q p).phiY ((h p).f (j,y)) i
    let m := fun p y => ((h p).unit j i (Φ p y))⁻¹
    let f := fun p => opCompPhaseMap (Q' p) (h p) j i
    let φ := fun p => K p j i
    (s,q) ∈ F.base.rootCore c → (e s,r) ∈ F'.base.rootCore d →
    IsOpen B → IsOpen B' → s ∈ B → MapsTo e B B' →
    LeftInvOn b e B → LeftInvOn e b B' →
    AnalyticOnNhd ℂ e B → AnalyticOnNhd ℂ b B' →
    χ (s,q) = r → AnalyticAt ℂ χ (s,q) →
    (∀ᶠ t : X × H3ModQ in 𝓝 (s,q), Φ t.1.1 (Y t.1 t.2) = Y' (e t.1) (χ t)) →
    IsOpen Ω → s.1 ∈ Ω → IsOpen S → f1IsConic S → S ⊆ f1ConicSector →
    IsOpen T → f1IsConic T → T ⊆ f1ConicSector → f1ContactToPhase (Y s q) 1 ∈ T →
    (∀ p ∈ Ω, f1IsSheafLocalOpMap S T (φ p) (f p)) →
    (∀ p ∈ Ω, S ⊆ (Q' p).UOp j ∧ T ⊆ opCompDtgt (Q' p) (Q p) (h p) j i ∧
      MapsTo (f p) T S) →
    (∀ p ∈ Ω, ∀ z ∈ T,
      let y := f1PhaseToContact z
      ∃ (H : Set P) (δ : ℝ),
        IsOpen H ∧ p ∈ H ∧ H ⊆ Ω ∧ 0 < δ ∧
        AnalyticOnNhd ℂ (fun u : P × P9Pt => Φ u.1 u.2) (H ×ˢ Metric.ball y δ) ∧
        AnalyticOnNhd ℂ (fun u : P × P9Pt => Ψ u.1 u.2) (H ×ˢ Metric.ball (Φ p y) δ) ∧
        AnalyticOnNhd ℂ (fun u : P × P9Pt => m u.1 u.2) (H ×ˢ Metric.ball y δ) ∧
        m p y ≠ 0 ∧
        (∀ ν ∈ H, ∀ v ∈ Metric.ball y δ, ∀ l : P9Pt,
          p81ContactForm (Φ ν v) (fderiv ℂ (Φ ν) v l) = m ν v * p81ContactForm v l) ∧
        (∀ᶠ u : P × P9Pt in 𝓝 (p,y), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
        (∀ᶠ u : P × P9Pt in 𝓝 (p,Φ p y), Φ u.1 (Ψ u.1 u.2) = u.2)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω T (fun p => φ p (f1ZCoordY l))) →
    h912ForwardEdgeV1 Ω S T f φ ∧
    (∃ (u : Fin (N c)) (v : Fin (N' d)),
      (s,q) ∈ thm912WindowDomainV1 (W c u) ∧ (e s,r) ∈ thm912WindowDomainV1 (W' d v)) ∧
    ∀ (u : Fin (N c)) (v : Fin (N' d)),
    let w := W c u
    let w' := W' d v
    let p := @thm912PackPointV1 k
    let p' := fun t => p (e t)
    let G := fun t => thm912WindowPhaseV1 w (p t)
    let G' := fun t => thm912WindowPhaseV1 w' (p' t)
    let R₁ := fun t => thm912WindowPhaseInvV1 w (p t)
    let R₂ := fun t => thm912WindowPhaseInvV1 w' (p' t)
    let F₀ := fun t : X => f t.1
    let K₀ := fun t : X => φ t.1
    let k₁ := fun t => w.kInv (p t)
    let k₂ := fun t => w'.kInv (p' t)
    let A₂ := fun t => w'.kQ (p' t)
    (s,q) ∈ thm912WindowDomainV1 w → (e s,r) ∈ thm912WindowDomainV1 w' →
    w.i = i ∧ w'.i = j ∧ w.patch = σ ∧ w'.patch = τ ∧
    ∃ (Δ : Set X) (I J M Z Z' : Set F1PhasePt),
      IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ B ∧ MapsTo e Δ B' ∧
      (∀ t ∈ Δ, t.1 ∈ Ω ∧ p t ∈ w.inner ∧ p' t ∈ w'.inner ∧ b (e t) = t) ∧
      IsOpen I ∧ f1IsConic I ∧ f1ContactToPhase (Y s q) 1 ∈ I ∧ I ⊆ M ∧
      M ⊆ T ∧ M ⊆ w.inv ∧ J ⊆ w'.inv ∧ Z ⊆ w.rev ∧ Z' ⊆ w'.rev ∧
      (∀ t ∈ Δ, ∀ z ∈ I, G t z ∈ Z ∧ F₀ t z ∈ J ∧ G' t (F₀ t z) ∈ Z' ∧
        h912RechartPhaseV1 R₁ F₀ G' t (G t z) = G' t (F₀ t z)) ∧
      h912RechartedEdgeV1 Δ (S ∩ w'.tgt) J M Z Z' R₁ F₀ G' R₂ k₁ K₀ A₂ k₂ ∧
      ∃ (Γ : Set X) (Vq : Set H3ModQ),
        IsOpen Γ ∧ s ∈ Γ ∧ Γ ⊆ Δ ∧ IsOpen Vq ∧ q ∈ Vq ∧
        AnalyticOnNhd ℂ χ (Γ ×ˢ Vq) ∧
        ∀ t ∈ Γ, ∀ z ∈ Vq,
          let z' := χ (t,z)
          (t,z) ∈ thm912WindowDomainV1 w ∧ (e t,z') ∈ thm912WindowDomainV1 w' ∧
          thm912WindowRayV1 w t z = Y t z ∧ thm912WindowRayV1 w' (e t) z' = Y' (e t) z' ∧
          Thm912QuantizedAtV1 Can β L O w t z ∧ Thm912QuantizedAtV1 Can β L' O' w' (e t) z' ∧
          ∀ a : ℂ, a ≠ 0 →
            let a' := (h t.1).unit j i (Y' (e t) z') * a
            let x := f1ContactToPhase (Y t z) a
            let x' := f1ContactToPhase (Y' (e t) z') a'
            a' ≠ 0 ∧ x ∈ I ∧ x' ∈ J ∧ F₀ t x = x' ∧
            x ∈ opCompDtgt (Q' t.1) (Q t.1) (h t.1) j i ∧ x' ∈ (Q' t.1).UOp j ∧
            ((z 0,z 1),a) ∈ (Q t.1).modDom t.2 i ∧
            ((z' 0,z' 1),a') ∈ (Q' t.1).modDom (e t).2 j ∧
            G t x ∈ Z ∧ G' t x' ∈ Z' ∧
            h912RechartPhaseV1 R₁ F₀ G' t (G t x) = G' t x' := by
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' Can β F F' N W N' W' cover cover'
    s c d q r h K g χ B B' Ω S T P X e b Q Q' i j σ τ Y Y' Φ Ψ m f φ
    hc hd hB hB' hs he hl hr ae ab hχ aχ hinc hΩ hp hS hcS hsS hT hcT hsT hq
    sheaf hdom contact coords
  have lift : f = fun p => f1ContactSymplect (Φ p) (m p) := by
    funext p z
    simp only [f,opCompPhaseMap,f1ContactSymplect,m,Φ,inv_inv]
  have cont : ContinuousOn (fun u : P × F1PhasePt =>
      f1ContactSymplect (Φ u.1) (m u.1) u.2) (Ω ×ˢ T) := by
    intro u hu
    obtain ⟨H,δ,_,hH,_,hδ,hΦ,_,hm,hn,_⟩ := contact u.1 hu.1 u.2 hu.2
    have hsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have cp : ContinuousAt f1PhaseToContact u.2 :=
      (projectContinuous _ (hsT hu.2)).continuousAt (hsec.mem_nhds (hsT hu.2))
    let project := fun v : P × F1PhasePt => (v.1,f1PhaseToContact v.2)
    have cr : ContinuousAt project u :=
      continuousAt_fst.prodMk (cp.comp continuousAt_snd)
    have hy := (hΦ (project u) ⟨hH,Metric.mem_ball_self hδ⟩).continuousAt
    have cm := (hm (project u) ⟨hH,Metric.mem_ball_self hδ⟩).continuousAt
    exact (liftContinuous.continuousAt.comp
      ((hy.comp (f := project) (x := u) cr).prodMk (((cm.comp (f := project) (x := u) cr).inv₀ hn).mul
        ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).continuousAt))).continuousWithinAt
  have maps : ∀ y ∈ Ω, MapsTo (f y) T S := fun y hy => (hdom y hy).2.2
  have old : h912ForwardEdgeV1 Ω S T f φ := by
    rw [lift] at maps sheaf ⊢
    exact pull.2.1 Ω S T Φ Ψ m φ hΩ hS hcS hsS hT hcT hsT contact cont
      (fun _ _ z _ _ ht => liftHomog _ _ z ht) maps sheaf coords
  refine ⟨old,?_,?_⟩
  · obtain ⟨u,hu⟩ := cover.covers c s q hc
    obtain ⟨v,hv⟩ := cover'.covers d (e s) r hd
    exact ⟨u,v,hu,hv⟩
  intro u v w w' p p' G G' R₁ R₂ F₀ K₀ k₁ k₂ A₂ hu hv
  have hi := cover.valid c u
  have hj := cover'.valid d v
  obtain ⟨hσ,ry⟩ := arrowRay hi hu
  obtain ⟨hτ,ry'⟩ := arrowRay hj hv
  have yi : ∀ t z, thm912WindowRayV1 w t z = Y t z := ry
  have yj : ∀ t z, thm912WindowRayV1 w' t z = Y' t z := ry'
  have ai := hi.atPoint s q hu
  have aj := hj.atPoint (e s) r hv
  refine ⟨hi.label,hj.label,hσ,hτ,?_⟩
  -- On retained rays the scale is multiplied by the unit of h, since
  -- the contact multiplier for its inverse is the reciprocal unit.
  have ray : ∀ t : X, t.1 ∈ Ω → ∀ z, f1ContactToPhase (Y t z) 1 ∈ T →
      Φ t.1 (Y t z) = Y' (e t) (χ (t,z)) → ∀ a : ℂ, a ≠ 0 →
      let y' := Y' (e t) (χ (t,z))
      let a' := (h t.1).unit j i y' * a
      a' ≠ 0 ∧ F₀ t (f1ContactToPhase (Y t z) a) = f1ContactToPhase y' a' := by
    intro t ht z hz eq a₀ ha y' a₁
    have out : F₀ t (f1ContactToPhase (Y t z) a₀) = f1ContactToPhase y' a₁ := by
      change f t.1 _ = _
      rw [lift]
      simp only [liftPhase ha,m,inv_inv,eq,y',a₁]
    have mem : F₀ t (f1ContactToPhase (Y t z) a₀) ∈ f1ConicSector :=
      hsS (maps _ ht (allScales hcT hz ha))
    rw [out] at mem
    exact ⟨mem,out⟩
  have hsi : f1ContactToPhase (Y s q) 1 ∈ w.inv := by
    rw [← yi]
    exact (ai.scales 1 one_ne_zero).2.1
  have hsj : F₀ s (f1ContactToPhase (Y s q) 1) ∈ w'.inv := by
    obtain ⟨hne,himg⟩ := ray s hp q hq hinc.self_of_nhds 1 one_ne_zero
    rw [himg,hχ,← yj]
    rw [hχ,← yj] at hne
    exact (aj.scales _ hne).2.1
  -- Add the moving point to the old quantizer before changing the
  -- linear coordinates of the passive space.
  let unpack := thm912UnpackPointV1 k
  let π := fun μ => (unpack μ).1
  have ap : AnalyticOnNhd ℂ π univ := fun μ _ =>
    analyticAt_fst.comp ((unpack : H1PassiveParameterV1 (k+4) →L[ℂ] X).analyticAt μ)
  have hop : IsOpen (π ⁻¹' Ω) := hΩ.preimage (continuous_fst.comp unpack.continuous)
  have opX : IsOpen {t : X | t.1 ∈ Ω} := hΩ.preimage continuous_fst
  have added : h912ForwardEdgeV1 (π ⁻¹' Ω) S T (fun μ => f (π μ)) (fun μ => φ (π μ)) := by
    rw [lift] at old ⊢
    exact pull.2.2 Ω S T Φ Ψ m φ π _ hsS hsT contact old hop (ap.mono (subset_univ _))
      (fun _ hx => hx)
  have oldX : h912ForwardEdgeV1 {t : X | t.1 ∈ Ω} S T F₀ K₀ := by
    have sub : {t : X | t.1 ∈ Ω} ⊆ unpack.symm ⁻¹' (π ⁻¹' Ω) := by
      intro t ht
      change (unpack (unpack.symm t)).1 ∈ Ω
      rwa [unpack.apply_symm_apply]
    simpa only [π,unpack.apply_symm_apply] using
      pack.1 unpack.symm _ _ _ _ _ _ opX sub added
  have one := pack.2.1 unpack.symm (p ⁻¹' w.inner) _ _ _ _ _ _ _ _ _
    (hi.edge.fwd.paramOpen.preimage unpack.symm.continuous) Subset.rfl hi.edge
  have two := pack.2.1 unpack.symm (p ⁻¹' w'.inner) _ _ _ _ _ _ _ _ _
    (hj.edge.fwd.paramOpen.preimage unpack.symm.continuous) Subset.rfl hj.edge
  have moved := inverseAlongBase pull hB hB' he hl hr ae ab two
  obtain ⟨Δ,I,J,M,Z,Z',oΔ,sΔ,uΔ,vΔ,wΔ,oI,cI,xI,im,mt,mi,jj,zi,zj,ph,square⟩ :=
    rechart oldX one moved s hp ai.inner ⟨hs,aj.inner⟩ _ hq hsi hsj
  have sub : Δ ⊆ B := wΔ.trans inter_subset_left
  refine ⟨Δ,I,J,M,Z,Z',oΔ,sΔ,sub,fun _ ht => he (sub ht),
    fun t ht => ⟨uΔ ht,vΔ ht,(wΔ ht).2,hl (sub ht)⟩,
    oI,cI,xI,im,mt,mi,jj,zi,zj,ph,square,?_⟩
  -- Shrink only after the cancellation windows have been chosen,
  -- retaining an open product through the original moving incidence.
  have tr : Tendsto (fun t : X × H3ModQ => (e t.1,χ t)) (𝓝 (s,q)) (𝓝 (e s,r)) := by
    rw [← hχ]
    exact (((ae s hs).continuousAt.comp (f := Prod.fst) continuousAt_fst).prodMk
      aχ.continuousAt).tendsto
  have lifted : ContinuousAt (fun t : X × H3ModQ =>
      f1ContactToPhase (Y t.1 t.2) 1) (s,q) := by
    simp only [← yi]
    exact unitRayContinuous ai
  have win : ∀ᶠ t in 𝓝 (s,q), t ∈ thm912WindowDomainV1 w := hi.isOpen.mem_nhds hu
  have good := win.and
    ((tr.eventually (hj.isOpen.mem_nhds hv)).and
      (aχ.eventually_analyticAt.and (hinc.and (lifted.tendsto.eventually (oI.mem_nhds xI)))))
  obtain ⟨H,hH,Vq,hVq,hgood⟩ := mem_nhds_prod_iff.mp good
  obtain ⟨Γ,Gsub,oΓ,sΓ⟩ := mem_nhds_iff.mp (inter_mem hH (oΔ.mem_nhds sΔ))
  obtain ⟨V₀,Vsub,oV,qV⟩ := mem_nhds_iff.mp hVq
  have gsub := Gsub.trans inter_subset_right
  have subprod := Set.prod_mono (Gsub.trans inter_subset_left) Vsub
  refine ⟨Γ,V₀,oΓ,sΓ,gsub,oV,qV,fun _ ht => (hgood (subprod ht)).2.2.1,?_⟩
  intro t ht z hz z'
  obtain ⟨h₁,h₂,_,eq,inI⟩ := hgood (subprod (show (t,z) ∈ Γ ×ˢ V₀ from ⟨ht,hz⟩))
  have at1 := hi.atPoint t z h₁
  have at2 := hj.atPoint (e t) z' h₂
  refine ⟨h₁,h₂,yi t z,yj (e t) z',at1,at2,?_⟩
  intro a₀ ha a₁ x x'
  have htΔ := gsub ht
  have tΩ : t.1 ∈ Ω := uΔ htΔ
  have xI' : x ∈ I := allScales cI inI ha
  have xT := mt (im xI')
  obtain ⟨hne,himg⟩ := ray t tΩ z (mt (im inI)) eq a₀ ha
  have ephase : F₀ t x = x' := himg
  have iph : G t x ∈ Z ∧ F₀ t x ∈ J ∧ G' t (F₀ t x) ∈ Z' ∧
      h912RechartPhaseV1 R₁ F₀ G' t (G t x) = G' t (F₀ t x) := ph t htΔ x xI'
  rw [ephase] at iph
  refine ⟨hne,xI',iph.2.1,ephase,(hdom _ tΩ).2.1 xT,?_,?_,?_,iph.1,iph.2.2⟩
  · rw [← ephase]
    exact (hdom _ tΩ).1 (maps _ tΩ xT)
  · change _ ∈ (Q t.1).modDom t.2 (F.base.rootAtlas.index c)
    rw [← hi.label]
    exact (at1.scales a₀ ha).2.2.2.1
  · change _ ∈ (Q' t.1).modDom (e t).2 (F'.base.rootAtlas.index d)
    rw [← hj.label]
    exact (at2.scales a₁ hne).2.2.2.1

-- Reindex a constant slice at an arbitrary target point. The quotients
-- use precisely the old lifts and sections on both sides.
private def h4eReindex_fiber_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ} :
    H1SymbolFiber (h4ReindexPointV1 O f) x i U W p ≃ H1SymbolFiber O (f x) i U W p where
  toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  invFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
private def h4eReindex_germ_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {x : MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O f) x i p ≃ H1RootGermV1 O (f x) i p where
  toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f) (x := x)) hF⟩
  invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h4eReindex_fiber_equiv (O := O) (f := f) (x := x)).symm hF⟩
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

private abbrev h4eReindex_root {ι α : Type} [Fintype α] {O2 : IndependentOperatorTuple ι} {f : MPt → MPt} {x : MPt}
    {keep : MPt → ι → H3ModQ → Prop}
    (C2x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O2) (fun _ => f x)
      keep) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => h4ReindexPointV1 O2 f) (fun _ => x)
      keep :=
  { index := C2x.index, X := C2x.X, V := C2x.V, open_base := C2x.open_base, open_angle := C2x.open_angle,
    standard := C2x.standard,
    line := fun a =>
      { frame := (C2x.line a).frame
        model := fun s hs p hp => (h4eReindex_germ_equiv (O := O2) (f := f) (x := x)).trans ((C2x.line a).model s hs p hp)
        model_reads := fun s hs p hp v hv => (C2x.line a).model_reads s hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv },
    lift := C2x.lift, cover := C2x.cover, flat := C2x.flat, flat_iso := C2x.flat_iso,
    square := fun a b => C2x.square a b,
    angular := fun a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv =>
      C2x.angular a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv }


-- The two original calibrations are only given on the physical parent.
-- To apply a result whose families are total functions we fill their
-- unused values with reindexed constant slices of the old atlas.
private theorem sliceExists (slice : T_h_1_slit_moving_point_pullback_v1)
    {k : ℕ} {ι α : Type} [Fintype α]
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {keep : H1PassivePointV1 k → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun t : H1PassivePointV1 k => O t.1.1 t.1.2) Prod.snd keep)
    (p : H1PassiveParameterV1 k) (f : MPt → MPt) (x : MPt) :
    Nonempty (Σ r : MPt → ι → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α)
        (fun _ => h4ReindexPointV1 (O p.1 p.2) f) (fun _ => x) r) := by
  obtain ⟨D,_⟩ := slice C (univ : Set MPt) (fun _ => (p,f x)) isOpen_univ analyticOnNhd_const
  exact ⟨⟨_,h4eReindex_root (O2 := O p.1 p.2) (f := f) (x := x) D⟩⟩

private theorem extendOn {X : Type} (B : Set X) (D : X → Type)
    (given : ∀ t, t ∈ B → D t) (extra : ∀ t, Nonempty (D t)) :
    ∃ G : ∀ t, D t, ∀ t (ht : t ∈ B), G t = given t ht := by
  classical
  refine ⟨fun t => if ht : t ∈ B then given t ht else Classical.choice (extra t),?_⟩
  intro t ht
  exact dite_eq_left ht

section Roots
variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}


private lemma atRoot {c : α} {w : Thm912QuantizedWindowV1 k ι}
    (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    {t : H1PassivePointV1 k} {q : H3ModQ} (h : (t,q) ∈ thm912WindowDomainV1 w) :
    t ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c := by
  have pt := valid.atPoint t q h
  have old := valid.original _ pt.old
  dsimp only at old
  rw [pt.sectionEq,show thm912UnpackPointV1 k (thm912PackPointV1 t) = t
    from (thm912UnpackPointV1 k).apply_symm_apply t] at old
  have angle : (![q 0,q 1] : H3ModQ) = q := by
    ext n
    fin_cases n <;> rfl
  exact ⟨old.2.2.2.1,angle ▸ old.2.2.2.2.1⟩
end Roots

private lemma phaseOne (y : P9Pt) : f1PhaseToContact (f1ContactToPhase y 1) = y := by
  funext j
  fin_cases j <;> simp [f1PhaseToContact,f1ContactToPhase]

-- Existence of a pointed product on which both preassigned moving
-- standard charts can actually be tested. The image need not be fixed.
private lemma testProduct {X : Type} [TopologicalSpace X]
    {s : X} {q r : H3ModQ} {e : X → X} {χ : X × H3ModQ → H3ModQ}
    {Λ D D' : Set X} {V : Set H3ModQ} {a b : ℝ}
    (oΛ : IsOpen Λ) (hs : s ∈ Λ) (ov : IsOpen V) (hq : q ∈ V)
    (od : IsOpen D) (sd : s ∈ D) (od' : IsOpen D') (sd' : e s ∈ D')
    (ha : 0 < a) (hb : 0 < b) (ce : ContinuousAt e s)
    (cx : ContinuousAt χ (s,q)) (hx : χ (s,q) = r) :
    ∃ (U : Set X) (Y : Set H3ModQ), IsOpen U ∧ s ∈ U ∧ U ⊆ Λ ∧
      IsOpen Y ∧ q ∈ Y ∧ Y ⊆ V ∧ Y ⊆ Metric.ball q a ∧
      ∀ t ∈ U, t ∈ D ∧ e t ∈ D' ∧ MapsTo (fun z => χ (t,z)) Y (Metric.ball r b) := by
  have ns := inter_mem (oΛ.mem_nhds hs)
    (inter_mem (od.mem_nhds sd) (ce.preimage_mem_nhds (od'.mem_nhds sd')))
  have nq := inter_mem (ov.mem_nhds hq) (Metric.ball_mem_nhds q ha)
  have nr : χ (s,q) ∈ Metric.ball r b := hx.symm ▸ Metric.mem_ball_self hb
  obtain ⟨U,hU,Y,hY,sub⟩ := mem_nhds_prod_iff.mp
    (cx.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds nr))
  obtain ⟨U₀,us,ou,su⟩ := mem_nhds_iff.mp (inter_mem ns hU)
  obtain ⟨Y₀,ys,oy,qy⟩ := mem_nhds_iff.mp (inter_mem nq hY)
  refine ⟨U₀,Y₀,ou,su,fun _ h => (us h).1.1,oy,qy,fun _ h => (ys h).1.1,
    fun _ h => (ys h).1.2,?_⟩
  intro t ht
  exact ⟨(us ht).1.2.1,(us ht).1.2.2,fun _ hz => sub ⟨(us ht).2,(ys hz).2⟩⟩

/-- Apply sheaf locality at one actual incidence above each parameter,
then keep the entire angular product in the same two transverse
windows. The module inverse is supplied before any smaller test. -/
private theorem S_9_12_physical_arrow_both_v1_projective_v1_v1
    (slice : T_h_1_slit_moving_point_pullback_v1)
    (modSquare : T_9_12_physical_arrow_module_v1_projective_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (pack : T_9_12_reparameterized_edges_v1)
    (rechart : T_9_12_recharted_edge_v1) :
    T_9_12_physical_arrow_both_v1_projective_v1 := by
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' Can β F F' N W N' W' cover cover'
    s c d q r h A K g χ B B' S T P X e b Q Q' i j σ τ Y Y' Φ Ψ m f φ Ω
    P₁ P₂ R₂ Uop tr₀ O₁ O₂ h' x Src Tgt cs ct marks rooted
    hc hd hB hB' hs he hl hr ae ab hχ aχ hinc hS hcS hsS hT hcT hsT hq
    hdom contact coords
  obtain ⟨Cs,hcs⟩ := extendOn B Src cs
    (fun t => sliceExists slice (O := O') F'.base.rootAtlas (e t).1 (P₁ t) 0)
  obtain ⟨Ct,hct⟩ := extendOn B Tgt ct
    (fun t => sliceExists slice (O := O) F.base.rootAtlas t.1 (P₂ t) (x t))
  have zero (t : X) (ht : t ∈ B) : x t = 0 := by
    have old : (h t.1).base (e t).2 = t.2 := congrArg Prod.snd (hl ht)
    change R₂ t ((h t.1).base (P₁ t 0)) = 0
    rw [(marks t ht).1,old,(marks t ht).2.2]
  have read (t : X) (ht : t ∈ B) : P₂ t (x t) = t.2 := by
    rw [zero t ht,(marks t ht).2.1]
  refine ⟨Cs,Ct,fun t ht => ⟨hcs t ht,hct t ht,zero t ht,read t ht,rfl,rfl,rfl,rfl⟩,?_⟩
  have hΩ : IsOpen Ω := isOpenMap_fst B hB
  have hp : s.1 ∈ Ω := ⟨s,hs,rfl⟩
  have sheaf : ∀ y ∈ Ω, f1IsSheafLocalOpMap S T (φ y) (f y) := by
    rintro _ ⟨t,ht,rfl⟩ V₁ V₂ ho hco hsub ho' hco' hsub'
    obtain ⟨_,_,_,_,hc'⟩ := rooted t ht
    have dom := hdom t.1 (show t.1 ∈ Ω from ⟨t,ht,rfl⟩)
    exact hc'.2.2.2.2.1 j i V₁ V₂ ho hco (hsub.trans dom.1)
      ho' hco' (hsub'.trans dom.2.1)
  obtain ⟨old,pairs,windows⟩ := squareAtMovingPoint pull pack rechart cover cover'
    s c d q r h K g χ B B' Ω S T hc hd hB hB' hs he hl hr ae ab hχ aχ hinc hΩ hp
    hS hcS hsS hT hcT hsT hq sheaf hdom contact coords
  refine ⟨old,pairs,?_⟩
  intro u v w w' p p' G G' R₁ R₃ F₀ K₀ k₁ k₂ A₂ hu hv
  have vi : Thm912ValidQuantizedWindowV1Projective Can β F c w := cover.valid c u
  have vj : Thm912ValidQuantizedWindowV1Projective Can β F' d w' := cover'.valid d v
  have wi : w.i = i := vi.label
  have wj : w'.i = j := vj.label
  obtain ⟨_,_,hσ,hτ,Δ,I,J,M,Z,Z',oΔ,sΔ,dB,ed,inner,oI,cI,oneI,im,mt,mi,jj,zi,zj,
    ph,edge,Γ,Vq,og,sg,gd,ov,qv,angle,graph⟩ := windows u v hu hv
  have same : h912RechartedEdgeV1 Δ (S ∩ w'.tgt) J M Z Z' R₁
      (fun t => opCompPhaseMap (O₁ t) (h' t).affHom w'.i w.i) G' R₃ k₁
      (fun t => (h' t).kOp w'.i w.i) A₂ k₂ := by
    rw [wi,wj]
    exact edge
  refine ⟨wi,wj,hσ,hτ,Δ,I,J,M,Z,Z',oΔ,sΔ,dB,ed,inner,oI,cI,oneI,im,mt,mi,jj,zi,zj,
    ph,?_,?_,same,Γ,Vq,og,sg,gd,ov,qv,angle,graph,?_,?_⟩
  · exact congrArg₂ (fun l n => fun t => opCompPhaseMap (O₁ t) (h' t).affHom l n) wj wi
  · exact congrArg₂ (fun l n => fun t => (h' t).kOp l n) wj wi
  · intro t ht z hz
    obtain ⟨inI,inJ,_⟩ := graph t ht z hz
    exact ⟨(atRoot vi inI).1,(atRoot vi inI).2,atRoot vj inJ⟩
  have anInv : AnalyticAt ℂ (fun y => atlasCoord (O₂ s).phiY ((h' s).affHom.f (w'.i,y)) w.i)
      (thm912WindowRayV1 w' (e s) (χ (s,q))) := by
    rw [wi,wj,(graph s sg q qv).2.2.2.1]
    change AnalyticAt ℂ (Ψ s.1) (Y' (e s) (χ (s,q)))
    have hc' := contact s.1 hp _ hq
    dsimp only at hc'
    rw [phaseOne,hinc.self_of_nhds] at hc'
    obtain ⟨H,δ,_,hH,_,hδ,_,an,_⟩ := hc'
    have a₀ := an _ (show (s.1,Y' (e s) (χ (s,q))) ∈ _ from ⟨hH,Metric.mem_ball_self hδ⟩)
    exact a₀.comp (f := fun y => (s.1,y)) (analyticAt_const.prod analyticAt_id)
  have dom : ∀ t ∈ Γ, M ⊆ opCompDtgt (O₁ t) (O₂ t) (h' t).affHom w'.i w.i ∧ MapsTo (G t) I Z := by
    intro t ht
    rw [wi,wj]
    exact ⟨mt.trans (hdom _ (inner t (gd ht)).1).2.1,fun _ hz => (ph t (gd ht) _ hz).1⟩
  have marked : ∀ t ∈ Γ, P₁ t 0 = (e t).2 ∧ P₂ t (x t) = t.2 ∧
      ∃ ρ E₀ ϕ ξ, IsRootedOpPhysicalComparisonV1 (O₁ t) (O₂ t) ρ E₀ ϕ ξ (h' t)
        (Cs t).2 (Ct t).2 := by
    intro t ht
    have hb := dB (gd ht)
    rw [hcs t hb,hct t hb]
    exact ⟨(marks t hb).1,read t hb,rooted t hb⟩
  have rays : ∀ t ∈ Γ, ∀ z ∈ Vq,
      let r' := χ (t,z)
      let y := thm912WindowRayV1 w t z
      let y' := thm912WindowRayV1 w' (e t) r'
      let a' := (h' t).affHom.unit w'.i w.i y' * 1
      (t,z) ∈ thm912WindowDomainV1 w ∧ (e t,r') ∈ thm912WindowDomainV1 w' ∧
      a' ≠ 0 ∧ opCompPhaseMap (O₁ t) (h' t).affHom w'.i w.i (f1ContactToPhase y 1) =
        f1ContactToPhase y' a' ∧ ∀ l : ℂ, l ≠ 0 → f1ContactToPhase y l ∈ I := by
    intro t ht z hz
    obtain ⟨inI,inJ,eqI,eqJ,_,_,scales⟩ := graph t ht z hz
    dsimp only
    rw [wi,wj,eqI,eqJ]
    obtain ⟨nz,_,_,eq,_⟩ := scales 1 one_ne_zero
    exact ⟨inI,inJ,nz,eq,fun l hl => (scales l hl).2.1⟩
  obtain ⟨Λ,V₀,H,η,oΛ,sΛ,lg,oV,qV,vq,oH,sH,aη,ac,left,right,sections,std⟩ :=
    modSquare vi vj s q e χ P₂ P₁ h' Γ Δ Vq (S ∩ w'.tgt) I J M Z Z'
      (fun t => (Cs t).2) (fun t => (Ct t).2)
      og sg gd ov qv angle anInv oI cI im mi jj zi zj dom same marked rays
  refine ⟨Λ,V₀,H,η,oΛ,sΛ,lg,oV,qV,vq,oH,sH,aη,ac,left,right,sections,?_,std⟩
  intro Bi Bj It Js
  exact testProduct oΛ sΛ oV qV It.open_base It.mem_base Js.open_base Js.mem_base
    It.pos_V Js.pos_V (ae s hs).continuousAt aχ.continuousAt hχ


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_physical_arrow_both_v1_projective_v1_v1
    (arg0 : T_6_2_compact_parameter_inverse)
    (arg1 : T_9_12_recharted_module_v1)
    (arg2 : T_f_1_local_model_v1)
    (arg3 : T_h_5_finite_analytic_jets_v1)
    (arg4 : T_h_1_slit_moving_point_pullback_v1)
    (arg5 : T_9_12_coordinate_to_family_transport_v1)
    (arg6 : T_9_12_reparameterized_edges_v1)
    (arg7 : T_9_12_recharted_edge_v1) :
    T_9_12_physical_arrow_both_v1_projective_v1 := by
  have aux0 : T_9_12_physical_arrow_module_v1_projective_v1 := @ProjectiveStep0.S_9_12_physical_arrow_module_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  exact @ProjectiveStep1.S_9_12_physical_arrow_both_v1_projective_v1_v1 (@arg4) (@aux0) (@arg5) (@arg6) (@arg7)

end ProjectiveTwistorEinsteinGerms.Cards
end
