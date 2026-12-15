module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_module_symbol_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix


private theorem oldEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem inCone {q : H3ModQ} {W : Set H3ModQ} (hq : q ∈ W) {t : ℂ}
    (ht : t ≠ 0) : ((q 0,q 1),t) ∈ h1SymbolCone W :=
  ⟨by change (![q 0,q 1] : H3ModQ) ∈ W; rwa [oldEta],ht⟩

private theorem linearValue (l : ℂ ≃ₗ[ℂ] ℂ) (z : ℂ) : l z = l 1 * z := by
  calc
    l z = l (z • (1 : ℂ)) := by simp
    _ = z * l 1 := by rw [map_smul, smul_eq_mul]
    _ = l 1 * z := mul_comm _ _

private theorem originalSlit {B ι α : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {K : B → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x K)
    (c : α) (s : B) (hs : s ∈ A.X c) (Z W : Set H3ModQ)
    (hW : W ⊆ A.V c) (T : OpModSec → OpModSec)
    {U : Set F1PhasePt} (hL : OpModDomLiftsInto (O s) (x s) (A.index c) U (h1SymbolCone W))
    (ht : ∀ v, opModIsAnalytic 0 (h1SymbolCone Z) v →
      opModIsAnalytic 0 (h1SymbolCone W) (T v)) :
    h4OriginalSlitImageOnV1 A c s hs Z W hW T (A.standard c s ∘ T) := by
  refine ⟨U,hL,?_⟩
  intro I z _ p hp v
  refine ⟨ht v.val v.property,?_⟩
  intro hp'
  unfold h1GermSlitReadV1 h1GermAngularReadV1
  let w : H1RootGermRepV1 (O s) (x s) (A.index c) p :=
    ⟨U,h1SymbolCone W,hL,hp,⟨T v.val,ht v.val v.property⟩⟩
  have he := (A.line c).model_reads s hs p hp' w
    (show h1SymbolCone W ⊆ h1SymbolCone (A.V c) from fun _ h => ⟨hW h.1,h.2⟩)
  exact congrArg (fun a => (A.line c).frame.line (s,h1ProjectiveAngleV1 p) a *
    h1ProjectiveFlatReadV1 (A.flat s) I z) he

private theorem throughChart {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Ω : Set B} {W Z : Set H3ModQ} {χ : H3ModQ → H3ModQ}
    {f : B × H3ModQ → ℂ} (hχ : AnalyticOnNhd ℂ χ W) (h : MapsTo χ W Z)
    (hf : AnalyticOnNhd ℂ f (Ω ×ˢ Z)) :
    AnalyticOnNhd ℂ (fun p : B × H3ModQ => f (p.1,χ p.2)) (Ω ×ˢ W) := by
  intro p hp
  exact (hf (p.1,χ p.2) ⟨hp.1,h hp.2⟩).comp_of_eq
    (analyticAt_fst.prod ((hχ p.2 hp.2).comp_of_eq analyticAt_snd rfl)) rfl

private theorem scalarJet (hjets : T_h_5_finite_analytic_jets_v1)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {U : Set B} {f g : B → ℂ} (hu : IsOpen U) (he : EqOn f g U)
    (hg : AnalyticOnNhd ℂ g U) : ∀ p ∈ U, ∀ k, h5JetEq k p f g := by
  intro p hp k
  have eq : f =ᶠ[𝓝 p] g := by
    filter_upwards [hu.mem_nhds hp] with y hy
    exact he hy
  exact (hjets B ℂ ℂ).2.1 k p f g ((hg p hp).congr eq.symm) eq

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    {c d : α} {b : β} {σ τ : P1P1Chart} {Ω : Set (H1PassivePointV1 k)} {W Z : Set H3ModQ}
    (H : H912OldModuleOverlapV1Projective F c d b σ τ Ω W Z)

private theorem line_ne (c : α) (p : H1PassivePointV1 k × H3ModQ) :
    h912OldLineV1Projective F c p ≠ 0 := by
  let l := (F.base.rootAtlas.line c).frame.line p
  intro h
  exact one_ne_zero (l.injective (show l 1 = l 0 from h.trans (map_zero l).symm))

include H in
private theorem congrOnTarget (s : H1PassivePointV1 k) (hs : s ∈ Ω)
    (v w : OpModSec) (hv : opModIsAnalytic 0 (h1SymbolCone W) v)
    (hw : opModIsAnalytic 0 (h1SymbolCone W) w) (h : opModEqOn (h1SymbolCone W) v w) :
    opModEqOn (h1SymbolCone W) (F.base.rootAtlas.standard c s v)
      (F.base.rootAtlas.standard c s w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hch⟩ := F.base.atlas_standard c s (H.root_i hs)
  have hW := hch W H.open_target H.angles_i
  have hcon : h1SymbolCone W = {p ∈ (O s.1.1 s.1.2).modDom s.2 (F.base.rootAtlas.index c) |
      (![p.1.1,p.1.2] : H3ModQ) ∈ W} := by
    ext p
    constructor
    · intro hp
      exact ⟨(H.lift_i s hs).2.2.2.2.2.1 hp,hp.1⟩
    · rintro ⟨hp,hq⟩
      exact ⟨hq,(((F.base.locally_standard s (F.base.rootParent_inside c (H.root_i hs))).1 _).2 _ hp).1⟩
  rw [← hcon] at hW
  exact (hW.1 0 v w hv hw h).1

include H in
private theorem angularLaw (s : H1PassivePointV1 k) (hs : s ∈ Ω) (q : H3ModQ) (hq : q ∈ W)
    (hz : h912OldAngleV1 σ τ q ∈ Z) (t a' : ℂ) (ht : t ≠ 0) (ha : a' ≠ 0)
    (v : OpModSec) (hv : opModIsAnalytic 0 (h1SymbolCone Z) v)
    (hv' : opModIsAnalytic 0 (h1SymbolCone W)
      ((O s.1.1 s.1.2).tauMod s.2 (F.base.rootAtlas.index c) (F.base.rootAtlas.index d) v)) :
    let A := F.base.rootAtlas
    let T := (O s.1.1 s.1.2).tauMod s.2 (A.index c) (A.index d)
    let q' := h912OldAngleV1 σ τ q
    opModPrincipal 0 (A.standard c s (T v)) (q 0,q 1) t =
      h912OldMarkV1Projective F c d σ τ (s,q) * opModPrincipal 0 (A.standard d s v) (q' 0,q' 1) a' := by
  intro A T q'
  let p := ((q 0,q 1),t)
  let p' := ((q' 0,q' 1),a')
  have hq' : p ∈ h1SymbolCone (A.V c) := inCone (H.angles_i hq) ht
  have hz' : p' ∈ h1SymbolCone (A.V d) := inCone (H.angles_j hz) ha
  have hW : h1SymbolCone W ⊆ h1SymbolCone (A.V c) := fun _ h => ⟨H.angles_i h.1,h.2⟩
  have hZ : h1SymbolCone Z ⊆ h1SymbolCone (A.V d) := fun _ h => ⟨H.angles_j h.1,h.2⟩
  have eq : p1p1Coord ((O s.1.1 s.1.2).modPatch (A.index c))
      ((O s.1.1 s.1.2).modPatch (A.index d)) p.1 = p'.1 := by
    dsimp only [A]
    rw [H.patch_i s hs,H.patch_j s hs]
    rfl
  have hu := A.angular c d s (H.root_i hs) (H.root_j hs) _ _ _ _ (H.forward s hs)
    (H.lift_i s hs) (H.lift_j s hs) hW hZ p p' eq (inCone hq ht) (inCone hz ha)
    hq' hz' ⟨v,hv⟩ hv'
  unfold h1GermAngularReadV1 at hu
  rw [(A.line c).model_reads s (H.root_i hs) p hq' _ hW,
    (A.line d).model_reads s (H.root_j hs) p' hz' _ hZ,
    linearValue,linearValue ((A.line d).frame.line _)] at hu
  have ep : h1ProjectiveAngleV1 p = q := oldEta q
  have ep' : h1ProjectiveAngleV1 p' = q' := oldEta q'
  rw [ep,ep'] at hu
  change h912OldLineV1Projective F c (s,q) * opModPrincipal 0 (A.standard c s (T v)) (q 0,q 1) t =
    h912OldRootV1Projective F c d (s,q) * (h912OldLineV1Projective F d (s,q') *
      opModPrincipal 0 (A.standard d s v) (q' 0,q' 1) a') at hu
  unfold h912OldMarkV1Projective
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (line_ne F c _)).mpr
  rw [mul_comm,hu,mul_assoc]

/-- The multiplier comes from the original operator phases. Compute the
root by dividing two sky frames, and use the angular law on the actual
inverse image of a section to recover the inverse symbol. -/
theorem S_9_12_original_module_symbol_v1_projective_v1_v1
    (hPhase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (hSlit : T_h_1_slit_reference_family_v1)
    (hJet : T_h_5_finite_analytic_jets_v1) : T_9_12_original_module_symbol_v1_projective_v1 := by
  intro k ι V E U₀ C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d b σ τ Ω W Z H
    B A i j Q χ χ' Y U S r m n T u hχ hχ' hmap hmap' hleft hY
  let φ := fun p : B × H3ModQ => (Q p.1).cY i j (Y p)
  let f := fun (l : ι) (p : B × H3ModQ) => (Q p.1).skyFrame p.1.2 l (p.2 0,p.2 1)
  have ho : IsOpen U := H.open_base.prod H.open_target
  have hs : IsOpen S := H.open_base.prod H.open_source
  have hstd (s : B) (h : s ∈ Ω) : OpIsLocallyStandardModuleAtV2 (Q s) s.2 :=
    F.base.locally_standard s (F.base.rootParent_inside c (H.root_i h))
  have hU : U ⊆ A.X c ×ˢ A.V c := Set.prod_mono H.root_i H.angles_i
  have hS : S ⊆ A.X d ×ˢ A.V d := Set.prod_mono H.root_j H.angles_j
  have hP (p : B × H3ModQ) (hp : p ∈ U) :
      (p.1.1,Y p) ∈ h1RelativeContactOverlapV1 F.param
        (fun s => opToCalibratedAffine (O s.1 s.2)) i j := by
    have hO := F.base.fibre p.1.1 ((F.base.opParent b).param_subset (H.old_param _ hp.1))
    have hv := (H.forward p.1 hp.1).2.2.2.2.2.1 (inCone hp.2 one_ne_zero)
    have he : f1PhaseToContact (f1ContactToPhase (Y p) 1) = Y p := by
      funext l
      fin_cases l <;> simp [f1PhaseToContact,f1ContactToPhase]
    have hw : f1PhaseToContact (f1ContactToPhase (Y p) 1) ∈ (Q p.1).OY i j :=
      (hO.2.2.2.2.2.1 i j).1 hv.2.2.2.2.2.1
    rw [he] at hw
    exact ⟨(F.skyParent_subset (H.sky hp.1)).2.1,hw⟩
  have hφ : AnalyticOnNhd ℂ φ U := by
    intro p hp
    have ht : AnalyticAt ℂ (fun v : B × H3ModQ => v.1.1) p :=
      analyticAt_fst.comp_of_eq analyticAt_fst rfl
    exact ((hPhase F).2.1 i j _ (hP p hp)).comp_of_eq (ht.prod (hY p hp)) rfl
  have hf : AnalyticOnNhd ℂ (f i) U := (F.base.skyFrame_joint c).mono hU
  have hg : AnalyticOnNhd ℂ (fun p : B × H3ModQ => f j (p.1,χ p.2)) U :=
    throughChart hχ hmap (show AnalyticOnNhd ℂ (f j) S from (F.base.skyFrame_joint d).mono hS)
  have hrel (p : B × H3ModQ) (hp : p ∈ U) :
      f i p ≠ 0 ∧ f j (p.1,χ p.2) ≠ 0 ∧
      φ p * f i p / f j (p.1,χ p.2) = r p := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFrame,hFr⟩ := hstd _ hp.1
    have hL := (H.lift_i _ hp.1).2.2.2.2.2.1 (inCone hp.2 one_ne_zero)
    have hR := (H.lift_j _ hp.1).2.2.2.2.2.1 (inCone (hmap hp.2) one_ne_zero)
    have hneq : f j (p.1,χ p.2) ≠ 0 := (hFrame j _ hR).2
    refine ⟨(hFrame i _ hL).2,hneq,(div_eq_iff hneq).mpr ?_⟩
    have hv := (H.forward p.1 hp.1).2.2.2.2.2.1 (inCone hp.2 one_ne_zero)
    have he := hFr i j _ hv
    have eq : p1p1Coord ((Q p.1).modPatch i) ((Q p.1).modPatch j) (p.2 0,p.2 1) =
        (χ p.2 0,χ p.2 1) := by
      dsimp only [i,j,A,Q]
      rw [H.patch_i _ hp.1,H.patch_j _ hp.1]
      rfl
    change φ p * f i p = r p * (Q p.1).skyFrame p.1.2 j
      (p1p1Coord ((Q p.1).modPatch i) ((Q p.1).modPatch j) (p.2 0,p.2 1)) at he
    rw [eq] at he
    exact he
  have hr : AnalyticOnNhd ℂ r U := by
    intro p hp
    refine (((hφ p hp).mul (hf p hp)).div (hg p hp) (hrel p hp).2.1).congr ?_
    filter_upwards [ho.mem_nhds hp] with v hv
    exact (hrel v hv).2.2
  have hr0 (p) (hp : p ∈ U) : r p ≠ 0 := by
    rw [← (hrel p hp).2.2]
    exact div_ne_zero (mul_ne_zero ((hPhase F).1 i j _ (hP p hp)).2
      (hrel p hp).1) (hrel p hp).2.1
  have hm : AnalyticOnNhd ℂ m U := by
    have hl : AnalyticOnNhd ℂ (h912OldLineV1Projective F d) S := (A.line d).frame.line_analytic.mono hS
    intro p hp
    exact ((hr p hp).mul (throughChart hχ hmap hl p hp)).div
      ((A.line c).frame.line_analytic p (hU hp)) (line_ne F c p)
  have hm0 (p) (hp : p ∈ U) : m p ≠ 0 :=
    div_ne_zero (mul_ne_zero (hr0 p hp) (line_ne F d _)) (line_ne F c _)
  have hn : AnalyticOnNhd ℂ n S := fun p hp =>
    (throughChart hχ' hmap' hm p hp).inv (hm0 _ ⟨hp.1,hmap' hp.2⟩)
  refine ⟨hr,hm,hn,?_,fun _ hp => inv_ne_zero (hm0 _ ⟨hp.1,hmap' hp.2⟩),?_,?_⟩
  · intro p hp
    have hv := (H.forward p.1 hp.1).2.2.2.2.2.1 (inCone hp.2 one_ne_zero)
    have sq := A.square c d p.1 ⟨H.root_i hp.1,H.root_j hp.1⟩ _ hv (inCone (H.angles_i hp.2) one_ne_zero).1
      (H.angles_j ((H.forward _ hp.1).2.2.2.2.2.2 _ (inCone hp.2 one_ne_zero)).1)
    refine ⟨hr0 p hp,hm0 p hp,?_,sq.2.2.1⟩
    rw [← H.patch_i _ hp.1]
    exact sq.1
  · intro I z hz g
    have hsub : Ω ⊆ F.base.pointParent := H.root_i.trans (F.base.rootParent_inside c)
    have hrel' : g4IsRelConeLocalSystem Ω (fun s : B => (Q s).coneLocSys s.2) :=
      ⟨H.open_base,fun _ h => F.base.flat_transition_joint.2.1 _ (hsub h),
        fun l l' w hw => (F.base.flat_transition_joint.2.2 l l' w hw).mono hsub⟩
    obtain ⟨ha,hb⟩ := hSlit Ω Q Prod.snd A.flat hrel'
      (fun s h => A.flat_iso s ⟨c,H.root_i h⟩) I z hz
    exact ⟨ha,fun s h => (F.base.coneVector_joint s (hsub h)).mul (ha s h),hb⟩
  have hdata (s : B) (h : s ∈ Ω) :
      ∃ Rv : OpModSec → OpModSec,
        (∀ l v, opModIsAnalytic l (h1SymbolCone Z) v →
          opModIsAnalytic l (h1SymbolCone W) (T s v) ∧ opModEqOn (h1SymbolCone Z) (Rv (T s v)) v) ∧
        (∀ l w, opModIsAnalytic l (h1SymbolCone W) w →
          opModIsAnalytic l (h1SymbolCone Z) (Rv w) ∧ opModEqOn (h1SymbolCone W) (T s (Rv w)) w) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hT,hInv,_⟩ := hstd s h
    obtain ⟨Rv,hRV⟩ := hInv i j
    obtain ⟨_,_,_,h1,h2,h3⟩ := hRV _ _ (H.forward s h) (H.backward s h)
    exact ⟨Rv,fun l v hv => ⟨(hT _ _ _ _ (H.forward s h)).2.2.2 l v hv,h2 _ _ hv⟩,
      fun l w hw => ⟨h1 l w hw,h3 _ _ hw⟩⟩
  classical
  let Rv : B → OpModSec → OpModSec := fun s => if h : s ∈ Ω then (hdata s h).choose else id
  have hR (s : B) (h : s ∈ Ω) :
      (∀ l v, opModIsAnalytic l (h1SymbolCone Z) v →
        opModIsAnalytic l (h1SymbolCone W) (T s v) ∧ opModEqOn (h1SymbolCone Z) (Rv s (T s v)) v) ∧
      (∀ l w, opModIsAnalytic l (h1SymbolCone W) w →
        opModIsAnalytic l (h1SymbolCone Z) (Rv s w) ∧ opModEqOn (h1SymbolCone W) (T s (Rv s w)) w) := by
    simpa only [Rv,dite_eq_left h] using (hdata s h).choose_spec
  refine ⟨Rv,?_,?_,?_⟩
  · intro s h
    exact ⟨originalSlit A c s (H.root_i h) Z W H.angles_i (T s) (H.lift_i s h)
        (fun v hv => ((hR s h).1 0 v hv).1),
      originalSlit A d s (H.root_j h) W Z H.angles_j (Rv s) (H.lift_j s h)
        (fun w hw => ((hR s h).2 0 w hw).1),hR s h⟩
  · intro v hv t a' ht ha f' g
    have he : EqOn f' g U := by
      intro p hp
      exact angularLaw F H p.1 hp.1 p.2 hp.2 (hmap hp.2) t a' ht ha (v p.1)
        (hv _ hp.1) ((hR _ hp.1).1 0 _ (hv _ hp.1)).1
    exact ⟨he,fun h => scalarJet hJet ho he (fun p hp =>
      (hm p hp).mul (throughChart hχ hmap h p hp))⟩
  · intro w hw t a' ht ha f' g
    have he : EqOn f' g S := by
      intro p hp
      let q := χ' p.2
      have hq := hmap' hp.2
      have hEq : χ q = p.2 := hleft hp.2
      obtain ⟨hv,hv'⟩ := (hR _ hp.1).2 0 _ (hw _ hp.1)
      have hTv := ((hR _ hp.1).1 0 _ hv).1
      have H' := angularLaw F H p.1 hp.1 q hq (hmap hq) a' t ha ht _ hv hTv
      have H'' := congrOnTarget F H p.1 hp.1 _ _ hTv (hw _ hp.1) hv' 0 _ (inCone hq ha)
      change opModPrincipal 0 (A.standard c p.1 (T p.1 (Rv p.1 (w p.1)))) (q 0,q 1) a' =
        m (p.1,q) * opModPrincipal 0 (A.standard d p.1 (Rv p.1 (w p.1))) (χ q 0,χ q 1) t at H'
      rw [hEq] at H'
      have ee := H'.symm.trans H''
      change opModPrincipal 0 (A.standard d p.1 (Rv p.1 (w p.1))) (p.2 0,p.2 1) t =
        (m (p.1,q))⁻¹ * opModPrincipal 0 (A.standard c p.1 (w p.1)) (q 0,q 1) a'
      have heq : m (p.1,q) * opModPrincipal 0 (A.standard d p.1 (Rv p.1 (w p.1))) (p.2 0,p.2 1) t =
          opModPrincipal 0 (A.standard c p.1 (w p.1)) (q 0,q 1) a' := ee
      rw [← heq,inv_mul_cancel_left₀ (hm0 (p.1,q) ⟨hp.1,hq⟩)]
    exact ⟨he,fun h => scalarJet hJet hs he (fun p hp =>
      (hn p hp).mul (throughChart hχ' hmap' h p hp))⟩

end ProjectiveTwistorEinsteinGerms.Cards
end

