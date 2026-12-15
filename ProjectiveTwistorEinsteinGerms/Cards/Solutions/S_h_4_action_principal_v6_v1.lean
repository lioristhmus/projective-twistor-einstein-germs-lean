module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_action_principal_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c1_local_tau_reduced_same_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma tubeOpen {V : Set H3ModQ} (hV : IsOpen V) (z t : ℝ) :
    IsOpen (h3Tube V z t) := by
  have h1 : IsOpen {p : F1PhasePt | p.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {p : F1PhasePt | h3BaseQ p ∈ V} :=
    hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {p : F1PhasePt | ‖p.1 0‖ < z} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hr (a : Fin 3) : IsOpen {p : F1PhasePt | p.2 0 ≠ 0 ∧ ‖p.2 a / p.2 0‖ < t} :=
    ((((continuous_apply a).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V z t = ({p | p.2 0 ≠ 0} ∩ {p | h3BaseQ p ∈ V}) ∩
      ({p | ‖p.1 0‖ < z} ∩ ({p | p.2 0 ≠ 0 ∧ ‖p.2 1 / p.2 0‖ < t} ∩
        {p | p.2 0 ≠ 0 ∧ ‖p.2 2 / p.2 0‖ < t})) := by
    ext p; simp [h3Tube]; tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter ((hr 1).inter (hr 2)))

private lemma tubeConic (V : Set H3ModQ) (z t : ℝ) : f1IsConic (h3Tube V z t) :=
  fun _ hp c hc =>
    ⟨mul_ne_zero hc hp.1, hp.2.1, hp.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.2⟩


private lemma openConePull {A B : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (oA : IsOpen A) (cA : f1IsConic A) (cf : ContinuousOn f A)
    (sc : ∀ z ∈ A, ∀ c : ℂ, c ≠ 0 → f (z.1,c • z.2) = ((f z).1,c • (f z).2))
    (oB : IsOpen B) (cB : f1IsConic B) :
    IsOpen (A ∩ f ⁻¹' B) ∧ f1IsConic (A ∩ f ⁻¹' B) := by
  refine ⟨cf.isOpen_inter_preimage oA oB, ?_⟩
  intro z hz c hc
  refine ⟨cA z hz.1 c hc, ?_⟩
  change f (z.1, c • z.2) ∈ B
  rw [sc z hz.1 c hc]
  exact cB _ hz.2 c hc

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]


private lemma h4c1_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap V1 V2 φ1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap V2 V3 φ2 (fun f q => f (Φ2 q)))
    (hMap2 : Set.MapsTo Φ2 V3 V2) :
    f1IsLocalOpMap V1 V3 (fun P => φ2 (φ1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ?_,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩
  have h1P := h1.2.2.2.2.1 m P hP
  have h2P := h2.2.2.2.2.1 m (φ1 P) h1P.1
  exact ⟨h2P.1, fun q hq => (h2P.2 q hq).trans (h1P.2 (Φ2 q) (hMap2 hq))⟩

private lemma stdSemi (base : T_h_4b2a_linear_and_sheaf_mod_v1) {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {j : ι} {d : H3JointVertexV5 (D × MPt)}
    (hd : H3VertexRealizesV5 O j d) (a : H3JointVertexV5 (D × MPt))
    (μ : D × MPt) (pd : μ ∈ d.W)
    (A R : Set H3ModQ) (x y : ℝ)
    (π : F1ZSym → F1ZSym) (Q : OpModSec → OpModSec)
    (oR : IsOpen R) (hx : 0 < x) (hy : 0 < y) (sub : h3Tube R x y ⊆ h3Tube d.V d.z d.θ)
    (ow : IsOpen (d.f μ '' h3Tube R x y)) (cw : f1IsConic (d.f μ '' h3Tube R x y))
    (sw : d.f μ '' h3Tube R x y ⊆ d.old)
    (semi : h4IsOpModSemiOn (d.f μ '' h3Tube R x y) (h1SymbolCone R) (h1SymbolCone A)
      (h3OriginActionV6 d μ) (h3OriginActionV6 a μ) π Q) :
    h4IsOpModSemiOn (h3Tube R x y) (h1SymbolCone R) (h1SymbolCone A)
      h4GermStdModAct h4GermStdModAct (fun T => a.up μ (π (d.down μ T))) Q := by
  refine ⟨semi.1,semi.2.1,semi.2.2.1,semi.2.2.2.1,?_⟩
  intro m e T z hT hz
  let W := d.f μ '' h3Tube R x y
  have rev : MapsTo (d.r μ) W (h3Tube R x y) := by
    rintro _ ⟨b,hb,rfl⟩
    rw [(hd.pair.regular μ pd _ (sub hb) (hd.maps μ pd (sub hb))).1]
    exact hb
  have ot := tubeOpen oR x y
  have ct := tubeConic R x y
  have src := hd.pair.localize' μ pd _ W ot ct sub ow cw sw rev
  have can := (hd.pair.cancel μ pd W _ ow cw sw ot ct sub (mapsTo_image _ _) rev).2 m T hT
  have pu := (src.2.2.2.2.1 m _ hT).1
  have res := semi.2.2.2.2 m e _ z pu hz
  have std := (hd.pair.localize μ pd W _ ow cw sw ot ct sub (mapsTo_image _ _)).2.2.2.2.1 m _ pu
  obtain ⟨cong,an,_⟩ := base.2.2.1 (h3Tube R x y) (h1SymbolCone R) ot ct
    (coneOpen oR) (coneStable R) (coneLift hx hy)
  have eq := cong m e _ _ _ _ std.1 hT hz hz can (fun _ _ _ => rfl)
  have ha := an m e _ z std.1 hz
  have hb := an m e _ z hT hz
  exact fun l q hq => ((semi.1 (m+e) _ _ ha hb eq) l q hq).symm.trans (res l q hq)

theorem S_h_4_action_principal_v6_v1
    (principal : T_h_4c1c1_local_tau_reduced_same_atlas_v1)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_action_principal_v6 := by
  intro D ι κ _ _ O Z p i j a b A B r s t v Ξ π L χ Φ read ha hb pa pb oa ob hr hs ht hv
    sa sb hsem hχ haxis w hw q hq u hu
  obtain ⟨ox,cx,sx,oy,cy,sy,map,loc,sem⟩ := hsem
  have st := stdSemi base hb a p pb A B t v π L ob ht hv sb oy cy sy sem
  have rev : MapsTo (b.r p) (b.f p '' h3Tube B t v) (h3Tube B t v) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [(hb.pair.regular p pb _ (sb hz) (hb.maps p pb (sb hz))).1]
    exact hz
  have l := ha.pair.localize p pa _ _ ox cx sx (tubeOpen oa _ _) (tubeConic _ _ _) sa
    (mapsTo_image _ _)
  have g := hb.pair.localize' p pb _ _ (tubeOpen ob _ _) (tubeConic _ _ _) sb oy cy sy rev
  have joined := h4c1_localOpMap_comp (h4c1_localOpMap_comp g loc map) l (mapsTo_image _ _)
  have maps : MapsTo Φ (h3Tube A r s) (h3Tube B t v) := fun _ h =>
    rev (map (mem_image_of_mem _ h))
  let lam := fun x => (Φ (h1ChosenStraighteningAxisV1 x 1)).2 0
  have axis (x) (hx : x ∈ A) :
      Φ (![0,x 0,x 1], ![1,0,0]) = (![0,χ x 0,χ x 1], ![lam x,0,0]) := by
    obtain ⟨c,e⟩ := haxis x hx
    have el : lam x = c := by unfold lam; rw [e]; rfl
    rw [el]
    exact e
  have qeq : (![q 0,q 1] : H3ModQ) = q := by funext z; fin_cases z <;> rfl
  have pr := principal.2.2.1 B A t v r s Φ χ lam _ L ob oa ht hv hr hs hχ maps axis joined
    st w hw ((q 0,q 1),u) ⟨qeq.symm ▸ hq,hu⟩
  change read (L w) q u = read w (χ ![q 0,q 1]) 1 * read (L opModGen0) q u at pr
  rw [qeq] at pr
  exact pr

end ProjectiveTwistorEinsteinGerms.Cards
end
