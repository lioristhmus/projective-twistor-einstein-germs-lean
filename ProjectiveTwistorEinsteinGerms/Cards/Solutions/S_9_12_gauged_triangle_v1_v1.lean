module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_triangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Restriction and mixed-jet arguments from the proof of the gauged edge.
private theorem gt912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩
private lemma gt912_family_congr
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


private lemma gt912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma gt912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (gt912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma gt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma gt912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma gt912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩

private lemma gt912_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

private lemma gt912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(gt912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

-- Only order zero is needed for the uniqueness test. The algebra in
-- H.4c2c is used here with the local F.1 laws on the actual open set.
private lemma gt912_same {W : Set F1PhasePt} (X : F1ZSym) : f1ZEqOn W X X :=
  fun _ _ _ => rfl

private lemma gt912_sym {W : Set F1PhasePt} {X Y : F1ZSym} (e : f1ZEqOn W X Y) :
    f1ZEqOn W Y X := fun d z hz => (e d z hz).symm

private lemma gt912_trans {W : Set F1PhasePt} {X Y Z : F1ZSym}
    (e : f1ZEqOn W X Y) (f : f1ZEqOn W Y Z) : f1ZEqOn W X Z :=
  fun d z hz => (e d z hz).trans (f d z hz)

private lemma gt912_mul (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y : F1ZSym} (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) :
    f1ZIsAnalytic 0 W (f1ZProd 0 0 X Y) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 W 0 0 X Y hx hy

private lemma gt912_adj (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X : F1ZSym} (hx : f1ZIsAnalytic 0 W X) :
    f1ZIsAnalytic 0 W (f1ZAdjoint 0 X) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 W 0 X hx

private lemma gt912_cancel (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P)
    (e : f1ZEqOn W (f1ZProd 0 0 X Y) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 X (f1ZProd 0 0 Y P)) P := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have a := laws.2.2.1 W 0 0 0 X Y P hx hy hp
  exact gt912_trans (gt912_sym a) (gt912_trans
    (laws.1 W hx.2.1 0 0 _ _ _ _ e (gt912_same P)) (laws.2.2.2.1 W 0 P hp))

private lemma gt912_ad_congr (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P Q : F1ZSym}
    (ho : IsOpen W) (hc : f1IsConic W) (e : f1ZEqOn W X Y) (f : f1ZEqOn W P Q) :
    f1ZEqOn W (g5Ad X 0 P) (g5Ad Y 0 Q) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have prod := laws.1 W ho 0 0
  exact prod _ _ _ _ (prod _ _ _ _ e f) (laws.2.1 W ho hc 0 _ _ e)

private lemma gt912_ad_pair (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P) :
    f1ZEqOn W (g5Ad X 0 (g5Ad Y 0 P)) (g5Ad (f1ZProd 0 0 X Y) 0 P) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have assoc := laws.2.2.1 W 0 0 0
  have prod := laws.1 W hx.2.1 0 0
  have a := gt912_sym (assoc _ _ _ hx (gt912_mul alg hy hp) (gt912_adj alg hy))
  have b := prod _ _ _ _ (gt912_sym (assoc _ _ _ hx hy hp)) (gt912_same (f1ZAdjoint 0 Y))
  have c := prod _ _ _ _ (gt912_trans a b) (gt912_same (f1ZAdjoint 0 X))
  have d := assoc _ _ _ (gt912_mul alg (gt912_mul alg hx hy) hp) (gt912_adj alg hy) (gt912_adj alg hx)
  have e := laws.2.2.2.2.2.2.2.2.2.2.2.1 W 0 0 X Y hx hy
  exact gt912_trans c (gt912_trans d
    (prod _ _ _ _ (gt912_same (f1ZProd 0 0 (f1ZProd 0 0 X Y) P)) (gt912_sym e)))

private lemma gt912_ad_map (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {U P : F1ZSym} (ha : f1IsLocalOpMap I W a F)
    (ho : IsOpen W) (hu : f1ZIsAnalytic 0 I U) (hp : f1ZIsAnalytic 0 I P) :
    f1ZEqOn W (a (g5Ad U 0 P)) (g5Ad (a U) 0 (a P)) := by
  have m := ha.2.2.2.2.2.1 0 0
  exact gt912_trans (m _ _ (gt912_mul alg hu hp) (gt912_adj alg hu))
    (alg.2.2.2.2.2.2.2.2.2.2.2.1 W ho 0 0 _ _ _ _ (m _ _ hu hp) (ha.2.2.2.2.2.2 0 _ hu))

-- Compare Kij Kjl with each implementer over c. Then remove the left
-- factor K = ki(Cs) by its adjoint. No regularity of Ct in p is used.
private lemma gt912_test (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a Kij : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {U V R K C B P J H : F1ZSym}
    (ha : f1IsLocalOpMap I W a F)
    (hu : g5IsNormalizedUnitary W U) (hv : g5IsNormalizedUnitary I V)
    (hr : g5IsNormalizedUnitary W R) (hk : g5IsNormalizedUnitary W K)
    (hc : g5IsNormalizedUnitary W C)
    (hb : f1ZIsAnalytic 0 I B) (hp : f1ZIsAnalytic 0 W P)
    (hij : ∀ Q, f1ZIsAnalytic 0 I Q → f1ZEqOn W (Kij Q) (g5Ad U 0 (a Q)))
    (hjl : f1ZEqOn I J (g5Ad V 0 B)) (hil : f1ZEqOn W H (g5Ad R 0 P))
    (hs : f1ZEqOn W (Kij J) (g5Ad K 0 H))
    (ht : f1ZEqOn W (a B) (g5Ad C 0 P)) :
    f1ZEqOn W H (g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 K)
      (f1ZProd 0 0 (f1ZProd 0 0 U (a V)) C)) 0 P) := by
  have ho := hp.2.1
  have hw := hp.2.2.1
  have hJ := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 I 0 _ _
    (gt912_mul alg (gt912_mul alg hv.1 hb) (gt912_adj alg hv.1)) (gt912_sym hjl)
  have hV := (ha.2.2.2.2.1 0 _ hv.1).1
  have hM := gt912_mul alg hu.1 hV
  have a₁ := gt912_trans (ha.1 _ _ hjl) (gt912_ad_map alg ha ho hv.1 hb)
  have a₂ := gt912_ad_congr alg ho hw (gt912_same U) a₁
  have a₃ := gt912_ad_pair alg hu.1 hV (ha.2.2.2.2.1 0 _ hb).1
  have a₄ := gt912_ad_congr alg ho hw (gt912_same (f1ZProd 0 0 U (a V))) ht
  have left := gt912_trans (hij J hJ) (gt912_trans a₂
    (gt912_trans a₃ (gt912_trans a₄ (gt912_ad_pair alg hM hc.1 hp))))
  have right := gt912_trans hs (gt912_trans (gt912_ad_congr alg ho hw (gt912_same K) hil)
    (gt912_ad_pair alg hk.1 hr.1 hp))
  have k := gt912_adj alg hk.1
  have middle := gt912_ad_congr alg ho hw (gt912_same (f1ZAdjoint 0 K))
    (gt912_trans (gt912_sym right) left)
  have start := gt912_ad_congr alg ho hw (gt912_sym (gt912_cancel alg k hk.1 hr.1 hk.2.2.1))
    (gt912_same P)
  exact gt912_trans hil (gt912_trans start (gt912_trans
    (gt912_sym (gt912_ad_pair alg k (gt912_mul alg hk.1 hr.1) hp))
    (gt912_trans middle (gt912_ad_pair alg k (gt912_mul alg hM hc.1) hp))))

-- First move the j-window inside the l-source, then move the
-- i-window inside the resulting j-window, retaining both images.
private lemma gt912_point (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B A₁ A₂ : Set E} {D N L L₁ D₁ L₂ D₂ : Set F1PhasePt}
    {χ η ξ : E → F1PhasePt → F1PhasePt} {a b : E → F1ZSym → F1ZSym}
    (ha : h912ForwardEdgeV1 A₁ L₁ D₁ χ a) (hb : h912ForwardEdgeV1 A₂ L₂ D₂ η b)
    (ob : IsOpen B) (od : IsOpen D) (cd : f1IsConic D) (on' : IsOpen N) (cn : f1IsConic N)
    (ol : IsOpen L) (cl : f1IsConic L) (ba : B ⊆ A₁) (bb : B ⊆ A₂)
    (da : D ⊆ D₁) (nb : N ⊆ D₂)
    (e : ∀ p ∈ B, ∀ z ∈ D, η p (χ p z) = ξ p z)
    {p₀ : E} {z₀ : F1PhasePt} (hp : p₀ ∈ B) (hz : z₀ ∈ D)
    (hj : χ p₀ z₀ ∈ N) (hl : ξ p₀ z₀ ∈ L) :
    ∃ Δ W I, p₀ ∈ Δ ∧ z₀ ∈ W ∧ χ p₀ z₀ ∈ I ∧
      IsOpen Δ ∧ Δ ⊆ B ∧ IsOpen W ∧ f1IsConic W ∧ W ⊆ D ∧
      IsOpen I ∧ f1IsConic I ∧ I ⊆ N ∧
      ∀ p ∈ Δ, MapsTo (χ p) W I ∧ MapsTo (η p) I L ∧ MapsTo (ξ p) W L := by
  obtain ⟨H,I,oh,ph,hb',oi,ci,ij,ni,im⟩ := rect B N L η ob on' cn ol cl
    (hb.cont.mono (Set.prod_mono bb nb)) (fun p hp' q hq => hb.homog p (bb hp') q (nb hq))
    p₀ hp _ hj (by rw [e p₀ hp _ hz]; exact hl)
  obtain ⟨Δ,W,oΔ,pΔ,hΔ,ow,cw,zw,wd,wm⟩ := rect H D I χ oh od cd oi ci
    (ha.cont.mono (Set.prod_mono (hb'.trans ba) da))
    (fun p hp' q hq => ha.homog p (ba (hb' hp')) q (da hq)) p₀ ph z₀ hz ij
  refine ⟨Δ,W,I,pΔ,zw,ij,oΔ,hΔ.trans hb',ow,cw,wd,oi,ci,ni,fun p h =>
    ⟨wm p h,im p (hΔ h),?_⟩⟩
  intro z hzw
  rw [← e p (hb' (hΔ h)) z (wd hzw)]
  exact im p (hΔ h) (wm p h hzw)

-- The three edge units are fixed before any of the common restrictions.
set_option maxHeartbeats 650000 in
theorem S_9_12_gauged_triangle_v1_v1
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1) (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_gauged_triangle_v1 := by
  intro E _ _ Ω B₁ B₂ B₃ A₁ A₂ A₃ T Z X₁ J₁ S₁ G₁ N₁ X₂ J₂ S₂ G₂ N₂ X₃ J₃ S₃ G₃ N₃
    L₁ D₁ L₂ D₂ L₃ D₃ Ψi Ψj Ψl Φij Φjl Φil Gj Gl χ η ξ ki kj kl Aj Al φij φjl φil
    a b c Cs Ct Uij Ujl Uil old ij jl il ha hb hc B D N L ob od cd on' cn ol cl
    bo b₁ b₂ b₃ ba bb bc dz d₁ d₃ da dc ns ng na nb lt' ls₂ ls₃ lb lc
    phase unit law p₀ hp₀ z₀ hz₀ hj₀ hl₀ window M X Y
  refine ⟨gt912_point rect ha hb ob od cd on' cn ol cl ba bb da nb
    (fun p hp z hz => (phase p hp z hz).1) hp₀ hz₀ hj₀ hl₀,?_⟩
  intro Δ W I hw
  obtain ⟨oΔ,sΔ,ow,cw,wd,oi,ci,in',maps⟩ := hw
  have wi := wd.trans d₁
  have wj := wd.trans d₃
  have wa := wd.trans da
  have ig := in'.trans ng
  have ia := in'.trans na
  have ib := in'.trans nb
  have wm := fun p hp => (maps p hp).1
  have restrict := tools.1.1
  have prod := tools.1.2.2.1
  have norm : ∀ p ∈ Δ,
      g5IsNormalizedUnitary W (X p) ∧ g5IsNormalizedUnitary W (Y p) ∧
      f1ZEqOn W (X p) (Y p) ∧
      f1ZEqOn W (Ct p) (f1ZProd 0 0 (f1ZAdjoint 0 (M p)) (Y p)) := by
    intro p hp
    have h := sΔ hp
    have hu := restrict _ W _ ow cw wi (ij.normalized p (b₁ h))
    have hv := restrict _ I _ oi ci ig (jl.normalized p (b₂ h))
    have hr := restrict _ W _ ow cw wj (il.normalized p (b₃ h))
    have hk := restrict _ W _ ow cw (wd.trans dz) (old.associator.normalized p (bo h))
    have ht := restrict _ W _ ow cw wd (unit p h)
    have hm : g5IsNormalizedUnitary W (M p) := prod W _ _ hu
      (tools.1.2.2.2.1 _ _ I W _ _ _ (ha.sheaf p (ba h)) oi ci ia ow cw wa (wm p hp) hv)
    have hx : g5IsNormalizedUnitary W (X p) := prod W _ _ hm ht
    have hy : g5IsNormalizedUnitary W (Y p) := prod W _ _ hk hr
    let K := ki p (Cs p)
    let Q := f1ZProd 0 0 (f1ZAdjoint 0 K) (X p)
    have hq : g5IsNormalizedUnitary W Q := prod W _ _ (tools.1.2.1 W _ hk) hx
    have eu : f1ZEqOn W Q (Uil p) := by
      refine il.unique p (b₃ h) W ow cw wj Q hq ?_
      intro V ov cv _ tv P hP
      -- A test may be defined only on V. Use the inverse image of V
      -- inside the live intermediate chart, not all of that chart.
      let R := V ∩ L
      have oR : IsOpen R := ov.inter ol
      have cR : f1IsConic R := gt912_inter cv cl
      have rL : R ⊆ L := inter_subset_right
      have tr : MapsTo (ξ p) W R := fun _ hz => ⟨tv hz,(maps p hp).2.2 hz⟩
      have hpR := gt912_analytic_mono oR cR inter_subset_left hP
      let J := I ∩ (D₂ ∩ η p ⁻¹' R)
      obtain ⟨op,cp⟩ := gt912_pre hb (bb h) oR cR
      have oj : IsOpen J := oi.inter op
      have cj : f1IsConic J := gt912_inter ci cp
      have ji : J ⊆ I := inter_subset_left
      have jm : MapsTo (η p) J R := fun _ hz => hz.2.2
      have wjm : MapsTo (χ p) W J := by
        intro z hz
        have hi := wm p hp hz
        refine ⟨hi,ib hi,show η p (χ p z) ∈ R from ?_⟩
        rw [(phase p h z (wd hz)).1]
        exact tr hz
      have oldm : MapsTo (h912RechartPhaseV1 Ψi Φil Gl p) W R := by
        intro z hz
        rw [(phase p h z (wd hz)).2]
        exact tr hz
      have al := ha.sheaf p (ba h) J W oj cj (ji.trans ia) ow cw wa wjm
      have bl := hb.sheaf p (bb h) R J oR cR (rL.trans lb) oj cj (ji.trans ib) jm
      have cl' := hc.sheaf p (bc h) R W oR cR (rL.trans lc) ow cw (wd.trans dc) tr
      have first := ij.inner.sections p (b₁ h) J W oj cj (ji.trans (in'.trans ns)) ow cw wi wjm 0
      have second := jl.inner.sections p (b₂ h) R J oR cR (rL.trans ls₂)
        oj cj (ji.trans ig) jm 0 P hpR
      have base := il.inner.sections p (b₃ h) R W oR cR (rL.trans ls₃) ow cw wj tr 0 P hpR
      have triangle := old.sections p (bo h) R W oR cR (rL.trans lt')
        ow cw (wd.trans dz) oldm 0 P hpR
      exact gt912_test alg al hu (restrict _ J _ oj cj ji hv) hr hk ht
        (bl.2.2.2.2.1 0 P hpR).1 (cl'.2.2.2.2.1 0 P hpR).1 first second base triangle
        (law p h R W oR cR rL ow cw wd tr P hpR)
    have mult := alg.2.2.2.2.2.2.2.2.2.2.2.1 W ow 0 0
    have exy : f1ZEqOn W (X p) (Y p) :=
      gt912_trans (gt912_sym (gt912_cancel alg hk.1 (gt912_adj alg hk.1) hx.1 hk.2.2.2))
        (mult _ _ _ _ (gt912_same K) eu)
    exact ⟨hx,hy,exy,
      gt912_trans (gt912_sym (gt912_cancel alg (gt912_adj alg hm.1) hm.1 ht.1 hm.2.2.1))
        (mult _ _ _ _ (gt912_same (f1ZAdjoint 0 (M p))) exy)⟩
  -- Joint regularity of Y is immediate. Recover Ct itself using the
  -- adjoint of M, then compute all mixed jets on this very open set.
  have anY : f4FamilyIsAnalytic 0 Δ W Y := gt912_prod mul
    (gt912_narrow old.associator.symbol oΔ (sΔ.trans bo) ow cw (wd.trans dz))
    (gt912_narrow il.symbol oΔ (sΔ.trans b₃) ow cw wj)
  have anM : f4FamilyIsAnalytic 0 Δ W M := gt912_prod mul
    (gt912_narrow ij.symbol oΔ (sΔ.trans b₁) ow cw wi)
    (ha.transport Δ I W oΔ (sΔ.trans ba) oi ci ia ow cw wa wm 0 _
      (gt912_narrow jl.symbol oΔ (sΔ.trans b₂) oi ci ig))
  have solved := gt912_prod mul (adj Δ W M anM) anY
  have anC : f4FamilyIsAnalytic 0 Δ W Ct :=
    gt912_family_congr solved (fun p hp => gt912_sym (norm p hp).2.2.2)
  have anX : f4FamilyIsAnalytic 0 Δ W X := gt912_prod mul anM anC
  exact ⟨fun p hp => ⟨(norm p hp).1,(norm p hp).2.1⟩,
    gt912_eq jets anX anY (fun p hp => (norm p hp).2.2.1),
    gt912_eq jets (adj Δ W X anX) (adj Δ W Y anY) (fun p hp =>
      alg.2.2.2.2.2.2.2.2.2.2.2.2.1 W ow cw 0 _ _ (norm p hp).2.2.1),
    gt912_eq jets anC solved (fun p hp => (norm p hp).2.2.2),adj Δ W Ct anC⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
