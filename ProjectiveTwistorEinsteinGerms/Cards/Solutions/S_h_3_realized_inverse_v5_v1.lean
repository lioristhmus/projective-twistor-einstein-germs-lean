module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_inverse_v5
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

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

private lemma restrictAnalytic {A B : Set F1PhasePt} (oA : IsOpen A) (cA : f1IsConic A)
    (sub : A ⊆ B) {m : ℤ} {P : F1ZSym} (h : f1ZIsAnalytic m B P) :
    f1ZIsAnalytic m A P := by
  refine ⟨fun d hd z hz => h.1 d hd z (sub hz), oA, cA, ?_, ?_⟩
  · intro r
    obtain ⟨ha, hh⟩ := h.2.2.2.1 r
    exact ⟨fun z hz => ha z (sub hz), fun z hz => hh z (sub hz)⟩
  · exact fun K hk ks => h.2.2.2.2 K hk (ks.trans sub)

/-- The tested source may extend past the old chart. Intersect it with
that chart, keeping the entire tested target, and restrict the input
symbols there. The output equalities are unchanged. -/
private lemma largerSource {Y X Z T : Set F1PhasePt}
    {k : F1ZSym → F1ZSym} {f : F1PhasePt → F1PhasePt}
    (oY : IsOpen Y) (cY : f1IsConic Y) (loc : f1IsSheafLocalOpMap Y X k f)
    (sub : T ⊆ X) (maps : MapsTo f T Y) : f1IsSheafLocalOpMap Z T k f := by
  intro B A oB cB _ oA cA aT ab
  have oc := oB.inter oY
  have cc : f1IsConic (B ∩ Y) :=
    fun z hz c hc => ⟨cB z hz.1 c hc, cY z hz.2 c hc⟩
  obtain ⟨eq, one, add, smul, an, prod, adj⟩ :=
    loc (B ∩ Y) A oc cc inter_subset_right oA cA (aT.trans sub)
      (fun _ hz => ⟨ab hz, maps (aT hz)⟩)
  have res {m P} := restrictAnalytic (m := m) (P := P) oc cc inter_subset_left
  exact ⟨fun P Q he => eq P Q (fun d z hz => he d z hz.1), one, add, smul,
    fun m P hp => an m P (res hp), fun m n P Q hp hq => prod m n P Q (res hp) (res hq),
    fun m P hp => adj m P (res hp)⟩

/-- Pull the small tube back along the physical inverse. For each
restriction on either side, take its preimage inside the other window
to obtain matching domains for the two cancellation laws. -/
theorem S_h_3_realized_inverse_v5_v1 : T_h_3_realized_inverse_v5 := by
  intro D ι _ _ O i a ha p hp V r θ oV vV _ hr _ hθ
  let X := h3Tube a.V a.z a.θ
  let T := h3Tube V r θ
  let U := a.old ∩ a.r p ⁻¹' T
  have pair := ha.pair
  have ot : IsOpen T := tubeOpen oV r θ
  have ct : f1IsConic T := tubeConic V r θ
  have tx : T ⊆ X := fun _ hz =>
    ⟨hz.1, vV hz.2.1, hz.2.2.1.trans_le hr, hz.2.2.2.1.trans_le hθ, hz.2.2.2.2.trans_le hθ⟩
  have uy : U ⊆ a.old := inter_subset_left
  have af : AnalyticOnNhd ℂ (a.f p) X := fun x hx =>
    (pair.analytic (p,x) ⟨hp,hx⟩).comp (f := fun z : F1PhasePt => (p,z))
      (analyticAt_const.prod analyticAt_id)
  have ar : AnalyticOnNhd ℂ (a.r p) a.old := fun y hy =>
    (pair.analytic' (p,y) ⟨hp,hy⟩).comp (f := fun z : F1PhasePt => (p,z))
      (analyticAt_const.prod analyticAt_id)
  obtain ⟨ou,cu⟩ := openConePull pair.second pair.cone' ar.continuousOn
    (pair.scales' p hp) ot ct
  have fy : MapsTo (a.f p) T a.old := fun _ hx => ha.maps p hp (tx hx)
  have rt : MapsTo (a.r p) U T := fun _ hy => hy.2
  have lf (x) (hx : x ∈ T) : a.r p (a.f p x) = x :=
    (pair.regular p hp x (tx hx) (fy hx)).1
  have rg (y) (hy : y ∈ U) : a.f p (a.r p y) = y :=
    (pair.regular' p hp y hy.1 (tx (rt hy))).1
  have fu : MapsTo (a.f p) T U := fun x hx =>
    ⟨fy hx, show a.r p (a.f p x) ∈ T by rw [lf x hx]; exact hx⟩
  let S : H1ChosenStraighteningPhaseInverseV1 V r θ (a.f p) :=
    ⟨U, a.r p, ou, cu, fun y hy => ar y hy.1, fu, rt, lf, rg,
      fun y hy => pair.scales' p hp y hy.1⟩
  have forward : f1IsSheafLocalOpMap U T (a.up p) (a.f p) :=
    fun B A ob cb bu oa ca at' => pair.localize p hp B A ob cb (bu.trans uy)
      oa ca (at'.trans tx)
  have backward : f1IsSheafLocalOpMap T U (a.down p) (a.r p) :=
    fun A B oa ca at' ob cb bu => pair.localize' p hp A B oa ca (at'.trans tx)
      ob cb (bu.trans uy)
  refine ⟨S, ⟨a.down p, forward, backward, ?_, ?_⟩, rfl, rfl, uy,
    uy.trans (ha.subset p hp), largerSource pair.second pair.cone' (pair.localize p hp) tx fy⟩
  · intro B ob cb bu
    let A := T ∩ a.f p ⁻¹' B
    obtain ⟨oa,ca⟩ := openConePull ot ct (af.continuousOn.mono tx)
      (fun x hx => pair.scales p hp x (tx hx)) ob cb
    have ra : MapsTo (a.r p) B A := by
      intro y hy
      exact ⟨rt (bu hy), show a.f p (a.r p y) ∈ B by rw [rg y (bu hy)]; exact hy⟩
    exact (pair.cancel p hp B A ob cb (bu.trans uy) oa ca
      (inter_subset_left.trans tx) (fun _ hx => hx.2) ra).1
  · intro A oa ca at'
    let B := U ∩ a.r p ⁻¹' A
    obtain ⟨ob,cb⟩ := openConePull ou cu (ar.continuousOn.mono uy)
      (fun y hy => pair.scales' p hp y (uy hy)) oa ca
    have fb : MapsTo (a.f p) A B := by
      intro x hx
      exact ⟨fu (at' hx), show a.r p (a.f p x) ∈ A by rw [lf x (at' hx)]; exact hx⟩
    exact (pair.cancel p hp B A ob cb (inter_subset_left.trans uy) oa ca
      (at'.trans tx) fb (fun _ hy => hy.2)).2

end ProjectiveTwistorEinsteinGerms.Cards
end
