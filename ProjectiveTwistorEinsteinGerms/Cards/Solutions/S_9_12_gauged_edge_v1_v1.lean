module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_operator_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Fibre, restriction and jet arguments from the proofs of the pointed
-- return windows and the recharted associators.
private lemma gu912_f4_coordY {Ω : Set E} {U : Set F1PhasePt}
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY l) := by
  refine ⟨⟨hΩ, hUo, hUc, fun _ _ d hd _ _ => by simp [f1ZCoordY, f1OfDrop, hd], fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · cases r with
    | zero =>
      intro x _
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          (ContinuousLinearMap.snd ℂ E F1PhasePt))).analyticAt x
    | succ r => intro _ _; exact analyticAt_const
  · intro _ _ q _ c _
    cases r with
    | zero => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ r => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
  · intro S K _ _ hKc _
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun _ _ => ⟨le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      have hqM : ‖q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      have h1 : ‖q.1 l‖ ≤ ‖q‖ := (norm_le_pi_norm q.1 l).trans (le_max_left ‖q.1‖ ‖q.2‖)
      have hle : ‖q.1 l‖ ≤ max M 0 := h1.trans (hqM.trans (le_max_left M 0))
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero, le_refl, ↓reduceIte,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact hle
    | succ r => simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]; positivity
private theorem gu912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩
private lemma gu912_sheaf {X Y U V : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} (h : f1IsSheafLocalOpMap X Y A f)
    (hU : U ⊆ X) (hV : V ⊆ Y) : f1IsSheafLocalOpMap U V A f :=
  fun x y hxo hxc hx hyo hyc hy => h x y hxo hxc (hx.trans hU) hyo hyc (hy.trans hV)

private lemma gu912_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩


private lemma gu912_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma gu912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma gu912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (gu912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma gu912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma gu912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma gu912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩

private lemma gu912_from_left (jets : T_h_5_finite_analytic_jets_v1)
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  gu912_eq jets hx (gu912_family_congr hx he) he

private lemma gu912_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

private lemma gu912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(gu912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

-- Saturate an ordinary product neighbourhood only in the momentum.
-- Both homogeneous maps are evaluated inside their original domains.
private lemma gu912_point {B Bt : Set E} {N Z St Ut Vt Wt : Set F1PhasePt}
    {s t r : E → F1PhasePt → F1PhasePt} {K φt R : E → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 B N Z s K) (b : h912InverseEdgeV1 Bt St Ut Vt Wt t r φt R)
    (p₀ : E) (hp : p₀ ∈ B) (hpt : p₀ ∈ Bt)
    (z₀ : F1PhasePt) (hz : z₀ ∈ Z) (hw : z₀ ∈ Wt) (hs : z₀ ∈ f1ConicSector)
    (H : Set (E × F1PhasePt)) (ho : IsOpen H) (hm : (p₀,z₀) ∈ H)
    (he : ∀ x ∈ H, s x.1 x.2 = t x.1 x.2) :
    ∃ (Ω : Set E) (G : Set F1PhasePt),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ Bt ∧
      IsOpen G ∧ f1IsConic G ∧ z₀ ∈ G ∧ G ⊆ Z ∧ G ⊆ Wt ∧ G ⊆ f1ConicSector ∧
      ∀ p ∈ Ω, EqOn (s p) (t p) G := by
  obtain ⟨A,V,hA,hV,hpA,hzV,sub⟩ := isOpen_prod_iff.mp ho p₀ z₀ hm
  let scale : ℂ → F1PhasePt → F1PhasePt := fun c z => (z.1,c • z.2)
  let W : Set F1PhasePt := ⋃ c : {c : ℂ // c ≠ 0}, scale c ⁻¹' V
  have hwO : IsOpen W := by
    refine isOpen_iUnion (fun c => hV.preimage ?_)
    change Continuous (fun z : F1PhasePt => (z.1,(c : ℂ) • z.2))
    have hscal : Continuous (fun _ : F1PhasePt => (c : ℂ)) := continuous_const
    exact continuous_fst.prodMk (hscal.smul continuous_snd)
  have hwC : f1IsConic W := by
    intro z hz' d hd
    obtain ⟨⟨c,hc⟩,hcz⟩ := mem_iUnion.mp hz'
    refine mem_iUnion.mpr ⟨⟨c * d⁻¹,mul_ne_zero hc (inv_ne_zero hd)⟩,?_⟩
    change scale c z ∈ V at hcz
    change scale (c * d⁻¹) (z.1,d • z.2) ∈ V
    simpa only [scale,smul_smul,mul_assoc,inv_mul_cancel₀ hd,mul_one] using hcz
  have hzW : z₀ ∈ W := by
    refine mem_iUnion.mpr ⟨⟨1,one_ne_zero⟩,?_⟩
    change scale 1 z₀ ∈ V
    simpa only [scale,one_smul,Prod.eta] using hzV
  have hF : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hFc : f1IsConic f1ConicSector := fun _ ha _ hc => mul_ne_zero hc ha
  refine ⟨A ∩ (B ∩ Bt), Z ∩ (Wt ∩ (f1ConicSector ∩ W)),
    hA.inter (a.paramOpen.inter b.fwd.paramOpen), ⟨hpA,hp,hpt⟩,
    fun _ h => h.2.1,fun _ h => h.2.2,a.tgtOpen.inter (b.innerOpen.inter (hF.inter hwO)),
    gu912_inter a.tgtConic (gu912_inter b.innerConic (gu912_inter hFc hwC)),
    ⟨hz,hw,hs,hzW⟩,inter_subset_left,fun _ h => h.2.1,fun _ h => h.2.2.1,?_⟩
  intro p hp' z hz'
  obtain ⟨⟨c,hc⟩,hcz⟩ := mem_iUnion.mp hz'.2.2.2
  have e := he (p,scale c z) (sub ⟨hp'.1,hcz⟩)
  change s p (z.1,c • z.2) = t p (z.1,c • z.2) at e
  rw [a.homog p hp'.2.1 z hz'.1 c hc,b.fwd.homog p hp'.2.2 z (b.innerSub hz'.2.1) c hc] at e
  simpa only [scale,smul_smul,inv_mul_cancel₀ hc,one_smul,Prod.eta] using congrArg (scale c⁻¹) e

private lemma gu912_subunit {W D : Set F1PhasePt} {Q : F1ZSym}
    (hw : IsOpen W) (hc : f1IsConic W) (hs : W ⊆ D) (h : g5IsNormalizedUnitary D Q) :
    g5IsNormalizedUnitary W Q :=
  ⟨gu912_analytic_mono hw hc hs h.1, ⟨fun d hd q hq => h.2.1.1 d hd q (hs hq),
    fun q hq => h.2.1.2 q (hs hq)⟩,fun d q hq => h.2.2.1 d q (hs hq),
    fun d q hq => h.2.2.2 d q (hs hq)⟩

private lemma gu912_params {B Ω : Set E} {S Z : Set F1PhasePt}
    {s : E → F1PhasePt → F1PhasePt} {K : E → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 B S Z s K) (ho : IsOpen Ω) (hs : Ω ⊆ B) :
    h912ForwardEdgeV1 Ω S Z s K :=
  ⟨ho,a.srcOpen,a.srcConic,a.tgtOpen,a.tgtConic,a.cont.mono (Set.prod_mono hs Subset.rfl),
    fun p hp => a.homog p (hs hp),fun p hp => a.maps p (hs hp),fun p hp => a.sheaf p (hs hp),
    fun Δ X Y hΔ hsub => a.transport Δ X Y hΔ (hsub.trans hs)⟩

private lemma gu912_params_inv {B Ω : Set E} {St Ut Vt Wt : Set F1PhasePt}
    {t r : E → F1PhasePt → F1PhasePt} {φt R : E → F1ZSym → F1ZSym}
    (b : h912InverseEdgeV1 B St Ut Vt Wt t r φt R) (ho : IsOpen Ω) (hs : Ω ⊆ B) :
    h912InverseEdgeV1 Ω St Ut Vt Wt t r φt R :=
  ⟨gu912_params b.fwd ho hs,gu912_params b.rev ho hs,b.revSub,b.innerOpen,b.innerConic,b.innerSub,
    fun p hp => b.innerMaps p (hs hp),fun p hp => b.left p (hs hp),
    fun p hp => b.cancelSrc p (hs hp),fun p hp => b.cancelTgt p (hs hp)⟩

-- Equality on sections gives the family equation because the left
-- path transports arbitrary analytic families on the same subpairs.
private lemma gu912_law (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {S G : Set F1PhasePt} {t : E → F1PhasePt → F1PhasePt}
    {L B : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (tr : ∀ Δ V W, IsOpen Δ → Δ ⊆ Ω → IsOpen V → f1IsConic V → V ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ G → (∀ p ∈ Δ, MapsTo (t p) W V) →
      H4JointAnalyticOpTransportV1 Δ V W L)
    (act : ∀ p ∈ Ω, ∀ V W, IsOpen V → f1IsConic V → V ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ G → MapsTo (t p) W V →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (L p P) (g5Ad (U p) m (B p P))) :
    h912GaugeLawV1 Ω S G t L B U := by
  refine ⟨act,?_⟩
  intro Δ V W hΔ hd hv hc hs hw hwc hg hm m P hP
  exact gu912_from_left jets (tr Δ V W hΔ hd hv hc hs hw hwc hg hm m P hP)
    (fun p hp => act p (hd hp) V W hv hc hs hw hwc hg (hm p hp) m (P p) (gu912_fibre hP hp))

-- Use the very same quotient as in the joint square. Here the
-- prescribed inverse is available on all the nested local domains.
private lemma gu912_inner [FiniteDimensional ℂ E]
    (pointed : T_9_12_pointed_return_windows_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (glue : T_h_4a_sheaf_contact_quant_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {N Z St Ut Vt Wt G : Set F1PhasePt}
    {s t r : E → F1PhasePt → F1PhasePt} {K φt R : E → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 Ω N Z s K) (b : h912InverseEdgeV1 Ω St Ut Vt Wt t r φt R)
    (ho : IsOpen G) (hc : f1IsConic G) (hz : G ⊆ Z) (hw : G ⊆ Wt) (hs : G ⊆ f1ConicSector)
    (e : ∀ p ∈ Ω, EqOn (s p) (t p) G) :
    ∃ U : E → F1ZSym,
      f4FamilyIsAnalytic 0 Ω G U ∧ f4FamilyIsAnalytic 0 Ω G (fun p => f1ZAdjoint 0 (U p)) ∧
      (∀ p ∈ Ω, g5IsNormalizedUnitary G (U p)) ∧
      h912GaugeLawV1 Ω (N ∩ St) G t K φt U := by
  let ψ := fun p P => K p (R p P)
  let V := N ∩ Vt
  have hv : IsOpen V := a.srcOpen.inter b.rev.tgtOpen
  have hvc := gu912_inter a.srcConic b.rev.tgtConic
  have hm : ∀ p ∈ Ω, MapsTo (s p) G V := by
    intro p hp z hg
    refine ⟨a.maps p hp (hz hg),?_⟩
    rw [e p hp hg]
    exact b.innerMaps p hp (hw hg)
  have hLocal : ∀ p ∈ Ω, f1IsSheafLocalOpMap G G (ψ p) id := by
    intro p hp
    apply word G V G (R p) (K p) (r p) (s p) id hv hvc
      ((gu912_cont b.rev hp).mono inter_subset_right)
      (fun q hq => b.rev.homog p hp q hq.2) (hm p hp)
    · intro z hg
      change r p (s p z) = z
      rw [e p hp hg]
      exact b.left p hp z (b.innerSub (hw hg))
    · exact gu912_sheaf (b.rev.sheaf p hp) (hw.trans b.innerSub) inter_subset_right
    · exact gu912_sheaf (a.sheaf p hp) inter_subset_left hz
  have hY : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω G (fun p => ψ p (f1ZCoordY i)) := by
    intro i
    have hr := b.rev.transport Ω Ut V a.paramOpen Subset.rfl b.rev.srcOpen b.rev.srcConic
      Subset.rfl hv hvc inter_subset_right (fun p hp _ hq => b.rev.maps p hp hq.2)
    exact a.transport Ω V G a.paramOpen Subset.rfl hv hvc inter_subset_left ho hc hz hm
      0 _ (hr 0 _ (gu912_f4_coordY a.paramOpen b.rev.srcOpen b.rev.srcConic i))
  have hi := (pointed.1 Ω G a.paramOpen ho hc).fwd.sheaf
  obtain ⟨U,hU,hA,law⟩ :=
    glue.2 E Ω G G (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id) ψ
      a.paramOpen ho hc hs ho hc hs
      (fun _ _ => ⟨continuous_id.continuousOn,continuous_id.continuousOn,
        fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ hx => hx,fun _ hx => hx,fun _ _ => rfl,fun _ _ => rfl⟩)
      hi hi hLocal (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hY
  refine ⟨U,hU,hA,fun p hp => ⟨gu912_fibre hU hp,(law p hp).1,(law p hp).2.1,
    (law p hp).2.2.1⟩,gu912_law jets ?_ ?_⟩
  · intro Δ X W hd hd' hx hxc hxs hwo hwc hwg ht
    refine a.transport Δ X W hd hd' hx hxc (hxs.trans inter_subset_left) hwo hwc (hwg.trans hz) ?_
    intro p hp z hz'
    rw [e p (hd' hp) (hwg hz')]
    exact ht p hp hz'
  · intro p hp X W hx hxc hxs hwo hwc hwg ht m P hP
    let D := X ∩ (Vt ∩ r p ⁻¹' W)
    obtain ⟨hd,hdc⟩ := gu912_pre b.rev hp hwo hwc
    have hdo : IsOpen D := hx.inter hd
    have hdc' := gu912_inter hxc hdc
    have hmu : W ⊆ Ut := hwg.trans (hw.trans b.innerSub)
    have htm : MapsTo (t p) W D := fun z hz' =>
      ⟨ht hz',b.innerMaps p hp (hw (hwg hz')),show r p (t p z) ∈ W by
        rw [b.left p hp z (hmu hz')]; exact hz'⟩
    have hsm : MapsTo (s p) W D := by
      intro z hz'
      rw [e p hp (hwg hz')]
      exact htm hz'
    have hcan := b.cancelSrc p hp X W D hx hxc (hxs.trans inter_subset_right)
      hwo hwc hmu hdo hdc' (fun _ h => h.2.1) inter_subset_left ht
      (fun _ h => h.2.2) m P hP
    have heq := (a.sheaf p hp D W hdo hdc' (fun _ h => (hxs h.1).1)
      hwo hwc (hwg.trans hz) hsm).1 _ _ hcan
    have hB := (b.fwd.sheaf p hp X W hx hxc (hxs.trans inter_subset_right)
      hwo hwc hmu ht).2.2.2.2.1 m P hP
    have ha := (law p hp).2.2.2.1 W W hwo hwc hwg hwo hwc hwg
      (fun _ hx' => hx') m (φt p P) hB.1
    exact fun d z hz' => (heq d z hz').symm.trans (ha d z hz')

-- Test both units on one pointed return with s=K and i=j=id.
-- The inverse window is kept large enough for the entire image of W.

private lemma gu912_unique [FiniteDimensional ℂ E]
    (pointed : T_9_12_pointed_return_windows_v1) (sq : T_9_12_joint_operator_square_v1)
    {Ω : Set E} {N Z St Ut Vt Wt G : Set F1PhasePt}
    {s t r : E → F1PhasePt → F1PhasePt} {K φt R : E → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 Ω N Z s K) (b : h912InverseEdgeV1 Ω St Ut Vt Wt t r φt R)
    (hz : G ⊆ Z) (hw : G ⊆ Wt) (hs : G ⊆ f1ConicSector)
    (e : ∀ p ∈ Ω, EqOn (s p) (t p) G)
    {U : E → F1ZSym} (hu : ∀ p ∈ Ω, g5IsNormalizedUnitary G (U p))
    (hAct : h912GaugeLawV1 Ω (N ∩ St) G t K φt U)
    (p : E) (hp : p ∈ Ω) (W : Set F1PhasePt) (hwo : IsOpen W) (hwc : f1IsConic W)
    (hwg : W ⊆ G) (Q : F1ZSym) (hQ : g5IsNormalizedUnitary W Q)
    (hqa : ∀ V, IsOpen V → f1IsConic V → V ⊆ N ∩ St → MapsTo (t p) W V →
      ∀ P, f1ZIsAnalytic 0 V P → f1ZEqOn W (K p P) (g5Ad Q 0 (φt p P))) :
    f1ZEqOn W Q (U p) := by
  let V := N ∩ Vt
  have hv : IsOpen V := a.srcOpen.inter b.rev.tgtOpen
  have hc := gu912_inter a.srcConic b.rev.tgtConic
  have hvs : V ⊆ N ∩ St := fun _ h => ⟨h.1,b.revSub h.2⟩
  have hwu := hwg.trans (hw.trans b.innerSub)
  have hwz := hwg.trans hz
  have hm : ∀ u ∈ Ω, MapsTo (s u) W V := by
    intro u h z hq
    refine ⟨a.maps u h (hwz hq),?_⟩
    rw [e u h (hwg hq)]
    exact b.innerMaps u h (hw (hwg hq))
  have ht : MapsTo (t p) W V := by
    intro z hq
    rw [← e p hp (hwg hq)]
    exact hm p hp hq
  have hi := (pointed.1 Ω W a.paramOpen hwo hwc).fwd
  have hj := (pointed.1 Ω V a.paramOpen hv hc).fwd
  have hY (i : Fin 3) := gu912_f4_coordY a.paramOpen b.rev.srcOpen b.rev.srcConic i
  obtain ⟨P,_,_,uniq,_⟩ := sq Ω St Ut V W W V K φt (fun _ => id) (fun _ => id)
    (fun _ => id) R s r a.paramOpen hv hc (fun _ h => b.revSub h.2) hwo hwc hwu (hwg.trans hs)
    (fun u h => ⟨gu912_sheaf (a.sheaf u h) inter_subset_left hwz,
      gu912_sheaf (b.rev.sheaf u h) Subset.rfl inter_subset_right,
      hm u h,fun z hq => (congrArg (r u) (e u h (hwg hq))).trans (b.left u h z (hwu hq)),
      (gu912_cont b.rev h).mono inter_subset_right,fun q hq => b.rev.homog u h q hq.2⟩)
    (fun u h m X hX =>
      ⟨((b.fwd.sheaf u h St W b.fwd.srcOpen b.fwd.srcConic Subset.rfl hwo hwc hwu
        (fun _ hq => b.fwd.maps u h (hwu hq))).2.2.2.2.1 m X hX).1,
       b.cancelSrc u h St Ut V b.fwd.srcOpen b.fwd.srcConic Subset.rfl b.fwd.tgtOpen
        b.fwd.tgtConic Subset.rfl hv hc inter_subset_right (fun _ hq => b.revSub hq.2)
        (b.fwd.maps u h) (fun _ hq => b.rev.maps u h hq.2) m X hX⟩)
    (fun u h i => b.cancelTgt u h Ut Vt W b.rev.srcOpen b.rev.srcConic Subset.rfl
      b.rev.tgtOpen b.rev.tgtConic Subset.rfl hwo hwc (hwg.trans hw) hwu (b.rev.maps u h)
      (fun _ hq => b.innerMaps u h (hw (hwg hq))) 0 _ (gu912_fibre (hY i) h))
    (fun i => b.rev.transport Ω Ut V a.paramOpen Subset.rfl b.rev.srcOpen b.rev.srcConic
      Subset.rfl hv hc inter_subset_right (fun u h _ hq => b.rev.maps u h hq.2) 0 _ (hY i))
    (hj.transport Ω V V a.paramOpen Subset.rfl hv hc Subset.rfl hv hc Subset.rfl hj.maps)
    (a.transport Ω V W a.paramOpen Subset.rfl hv hc inter_subset_left hwo hwc hwz hm)
    (hi.transport Ω W W a.paramOpen Subset.rfl hwo hwc Subset.rfl hwo hwc Subset.rfl hi.maps)
  have hU := gu912_subunit hwo hwc hwg (hu p hp)
  have hUP := (uniq p hp).2.2.2.2 (U p) hU.1 hU.2.1 hU.2.2.1
    (hAct.sections p hp V W hv hc hvs hwo hwc hwg ht 0)
  have hQP := (uniq p hp).2.2.2.2 Q hQ.1 hQ.2.1 hQ.2.2.1 (hqa V hv hc hvs ht)
  exact fun d z hq => (hQP d z hq).trans (hUP d z hq).symm

-- Compare an old local section using the new source where kj can read it.
private lemma gu912_compare (jets : T_h_5_finite_analytic_jets_v1)
    {Ω B : Set E} {X J M Z N St G : Set F1PhasePt}
    {Ψi Φ Gj Ψj t : E → F1PhasePt → F1PhasePt}
    {ki φ Aj kj φt : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (a : h912RechartedEdgeV1 B X J M Z N Ψi Φ Gj Ψj ki φ Aj kj)
    (hb : Ω ⊆ B) (hz : G ⊆ Z) (ht : ∀ p ∈ Ω, MapsTo (t p) G St)
    (e : ∀ p ∈ Ω, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (t p) G)
    (hAct : h912GaugeLawV1 Ω (N ∩ St) G t (h912RechartOpV1 ki φ Aj) φt U)
    (hso : IsOpen St) (hsc : f1IsConic St) :
    h912GaugeLawV1 Ω X G (fun p q => Φ p (Ψi p q))
      (fun p P => ki p (φ p P)) (fun p P => φt p (kj p P)) U := by
  refine gu912_law jets ?_ ?_
  · intro Δ V W hd hd' hv hc hs hw hwc hg
    exact a.left.transport Δ V W hd (hd'.trans hb) hv hc hs hw hwc (hg.trans hz)
  intro p hp V W hv hc hs hw hwc hg hm m P hP
  let Y := (N ∩ Ψj p ⁻¹' V) ∩ St
  obtain ⟨ho,ho'⟩ := gu912_pre a.outJ (hb hp) hv hc
  have hyo : IsOpen Y := ho.inter hso
  have hyc := gu912_inter ho' hsc
  have htm : MapsTo (t p) W Y := by
    intro z hq
    refine ⟨⟨?_,?_⟩,ht p hp (hg hq)⟩
    · rw [← e p hp (hg hq)]
      exact a.transition.maps p (hb hp) (hz (hg hq))
    · change Ψj p (t p z) ∈ V
      rw [← e p hp (hg hq),a.phaseEq p (hb hp) z (hz (hg hq))]
      exact hm hq
  have hj := (a.outJ.sheaf p (hb hp) V Y hv hc hs hyo hyc
    (fun _ hq => hq.1.1) (fun _ hq => hq.1.2)).2.2.2.2.1 m P hP
  have h1 := a.sections p (hb hp) V W hv hc hs hw hwc (hg.trans hz) hm m P hP
  have h2 := hAct.sections p hp Y W hyo hyc (fun _ hq => ⟨hq.1.1,hq.2⟩)
    hw hwc hg htm m (kj p P) hj.1
  exact fun d z hq => (h1 d z hq).trans (h2 d z hq)

-- On old sections the competing law only sees kj. Test it at Aj P.
-- The original right inverse cancels on the part read by the target.
private lemma gu912_old_test (alg : T_f_1_local_model_v1)
    {Ω B Bj : Set E} {X J M Z N St Ut G Sj Uj Vj Wj : Set F1PhasePt}
    {Ψi Φ Gj Ψj t : E → F1PhasePt → F1PhasePt}
    {ki φ Aj kj φt : E → F1ZSym → F1ZSym}
    (a : h912RechartedEdgeV1 B X J M Z N Ψi Φ Gj Ψj ki φ Aj kj)
    (b : h912ForwardEdgeV1 Ω St Ut t φt)
    (hb : Ω ⊆ B) (hz : G ⊆ Z) (ht : G ⊆ Ut)
    (e : ∀ p ∈ Ω, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (t p) G)
    (p : E) (hp : p ∈ Ω)
    (j : h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj)
    (hpj : p ∈ Bj) (hju : J ⊆ Uj) (hnv : N ⊆ Vj)
    (W : Set F1PhasePt) (hw : IsOpen W) (hwc : f1IsConic W) (hg : W ⊆ G) (Q : F1ZSym)
    (act : ∀ V, IsOpen V → f1IsConic V → V ⊆ J → MapsTo (fun q => Φ p (Ψi p q)) W V →
      ∀ P, f1ZIsAnalytic 0 V P →
        f1ZEqOn W (ki p (φ p P)) (g5Ad Q 0 (φt p (kj p P))))
    (V : Set F1PhasePt) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ N ∩ St)
    (hm : MapsTo (t p) W V) (P : F1ZSym) (hP : f1ZIsAnalytic 0 V P) :
    f1ZEqOn W (h912RechartOpV1 ki φ Aj p P) (g5Ad Q 0 (φt p P)) := by
  let Y := J ∩ Gj p ⁻¹' V
  let D := V ∩ (N ∩ Ψj p ⁻¹' Y)
  obtain ⟨hy,hyc⟩ := gu912_pre a.backJ (hb hp) hv hc
  obtain ⟨hd,hdc⟩ := gu912_pre a.outJ (hb hp) hy hyc
  have hdo : IsOpen D := hv.inter hd
  have hdc' := gu912_inter hc hdc
  have hyMap : MapsTo (fun q => Φ p (Ψi p q)) W Y := by
    intro z hq
    refine ⟨a.old.maps p (hb hp) (a.outI.maps p (hb hp) (hz (hg hq))),?_⟩
    change h912RechartPhaseV1 Ψi Φ Gj p z ∈ V
    rw [e p hp (hg hq)]
    exact hm hq
  have htMap : MapsTo (t p) W D := by
    intro z hq
    refine ⟨hm hq,(hs (hm hq)).1,?_⟩
    change Ψj p (t p z) ∈ Y
    rw [← e p hp (hg hq),a.phaseEq p (hb hp) z (hz (hg hq))]
    exact hyMap hq
  have hY := (a.backJ.sheaf p (hb hp) V Y hv hc (hs.trans inter_subset_left)
    hy hyc inter_subset_left (fun _ hq => hq.2)).2.2.2.2.1 0 P hP
  have he := act Y hy hyc inter_subset_left hyMap (Aj p P) hY.1
  have can := j.cancelSrc p hpj V Y D hv hc
    (fun _ hq => j.revSub (hnv (hs hq).1)) hy hyc (fun _ hq => hju hq.1)
    hdo hdc' (fun _ hq => hnv hq.2.1) inter_subset_left (fun _ hq => hq.2)
    (fun _ hq => hq.2.2) 0 P hP
  have transported := (b.sheaf p hp D W hdo hdc' (fun _ hq => (hs hq.1).2)
    hw hwc (hg.trans ht) htMap).1 _ _ can
  have mult := alg.2.2.2.2.2.2.2.2.2.2.2.1 W hw
  have h1 := mult 0 0 Q Q _ _ (fun _ _ _ => rfl) transported
  have h2 := mult 0 0 _ _ (f1ZAdjoint 0 Q) (f1ZAdjoint 0 Q) h1 (fun _ _ _ => rfl)
  exact fun d z hq => (he d z hq).trans (h2 d z hq)

/-- Compare the recharted transition with the given target, then
identify the old overlap unit by the literal right cancellation. -/
theorem S_9_12_gauged_edge_v1_v1
    (pointed : T_9_12_pointed_return_windows_v1)
    (sq : T_9_12_joint_operator_square_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (glue : T_h_4a_sheaf_contact_quant_v1)
    (alg : T_f_1_local_model_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_9_12_gauged_edge_v1 := by
  intro E _ _ _ B Bt X J M Z N St Ut Vt Wt Ψi Φ Gj Ψj t r ki φ Aj kj φt R a b
  refine ⟨gu912_point a.transition b,?_⟩
  intro Ω G ho hb hbt hgo hgc hz hw hs e
  have c := gu912_params a.transition ho hb
  have d := gu912_params_inv b ho hbt
  obtain ⟨U,hU,hA,hu,law⟩ := gu912_inner pointed word glue jets c d hgo hgc hz hw hs e
  have uniq := gu912_unique pointed sq c d hz hw hs e hu law
  have hGauge : h912GaugedEdgeV1 Ω X J (N ∩ St) G N Ψi Φ Gj Ψj t ki φ Aj kj φt U := by
    refine ⟨hU,hA,hu,gu912_from_left jets (gu912_prod mul hA hU) (fun p hp => (hu p hp).2.2.1),
      gu912_from_left jets (gu912_prod mul hU hA) (fun p hp => (hu p hp).2.2.2),
      law,gu912_compare jets a hb hz (fun p hp _ hq => d.fwd.maps p hp (d.innerSub (hw hq)))
        e law d.fwd.srcOpen d.fwd.srcConic,uniq,?_⟩
    intro p hp Bj Sj Uj Vj Wj j hpj hju hnv W hwo hwc hg Q hQ act
    exact uniq p hp W hwo hwc hg Q hQ
      (gu912_old_test alg a d.fwd hb hz (hw.trans d.innerSub) e p hp j hpj hju hnv W hwo hwc hg Q act)
  refine ⟨U,hGauge,?_,?_,?_⟩
  · intro p hp z hq
    have h1 := a.outI.maps p (hb hp) (hz hq)
    have h2 := d.innerMaps p hp (hw hq)
    refine ⟨h1,a.old.maps p (hb hp) h1,⟨?_,h2⟩,d.revSub h2,?_,d.left p hp z (d.innerSub (hw hq))⟩
    · rw [← e p hp hq]
      exact c.maps p hp (hz hq)
    · rw [← e p hp hq]
      exact a.phaseEq p (hb hp) z (hz hq)
  · intro p hp Bj Sj Uj Vj Wj j hpj hju hnv ι κ O I h k T ht i l u v eqi eqj eqφ eqt hJ
      W hwo hwc hg hwd he
    obtain ⟨ha,hf,hl,hr,act⟩ := ht.1 i l u v
    apply hGauge.oldUnique p hp j hpj hju hnv W hwo hwc hg (T i l u v)
      (gu912_subunit hwo hwc hwd ⟨ha,hf,hl,hr⟩)
    intro V hv hc hvj hm P hP
    rw [eqi,eqj,eqφ,eqt]
    apply act V W hv hc (hvj.trans hJ) hwo hwc hwd _ 0 P hP
    intro z hq
    exact (he hq).symm ▸ hm hq
  · intro Δ W hd hd' hw' hwc hg Q hQ
    have hUQ : ∀ p ∈ Δ, f1ZEqOn W (U p) (Q p) :=
      fun p hp n z hq => (hQ p hp n z hq).symm
    exact ⟨gu912_from_left jets (gu912_narrow hU hd hd' hw' hwc hg) hUQ,
      gu912_from_left jets (gu912_narrow hA hd hd' hw' hwc hg)
        (fun p hp => alg.2.2.2.2.2.2.2.2.2.2.2.2.1 W hw' hwc 0 (U p) (Q p) (hUQ p hp))⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
