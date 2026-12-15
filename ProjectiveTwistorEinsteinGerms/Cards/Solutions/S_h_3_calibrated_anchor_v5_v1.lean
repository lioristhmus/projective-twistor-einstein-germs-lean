module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_calibrated_anchor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_physical_intertwiners_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_effective_scaling_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

private theorem anchor_line (L : ℂ ≃ₗ[ℂ] ℂ) (a : ℂ) : L a = a * L 1 := by
  simpa only [smul_eq_mul, mul_one] using L.map_smul a (1 : ℂ)

private theorem anchor_weight {X Y u v b k : ℂ}
    (hX : X ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : b * (X / u) = Y / v) (hk : k * X = Y) :
    b * v = k * u := by
  rw [← hk] at hc
  rw [← mul_div_assoc] at hc
  have w := (div_eq_div_iff hu hv).mp hc
  apply mul_right_cancel₀ hX
  exact (mul_right_comm b v X).trans (w.trans (mul_right_comm k X u))

private theorem anchor_gauge {α : Type} {U : α → Set F1QuadricPt}
    {c : α → α → F1QuadricPt → ℂ} {a t b : α → ℂ} {o : α} {f g : ℂ}
    (uniq : ∀ r, (∀ i j, ∀ z ∈ U i ∩ U j, r i * c i j z = r j) → r o * f = g → r = b)
    (na : ∀ i, a i ≠ 0)
    (trans : ∀ i j, ∀ z ∈ U i ∩ U j, t i * (a i * c i j z / a j) = t j)
    (mark : t o * (a o * f) = g) : (fun i => t i * a i) = b := by
  apply uniq
  · intro i j z hz
    have he := trans i j z hz
    rw [← mul_div_assoc] at he
    rw [mul_assoc]
    exact (div_eq_iff (na j)).mp he
  · rwa [mul_assoc]

theorem S_h_3_calibrated_anchor_v5_v1
    (relative : T_h_3_relative_physical_intertwiners_v5)
    (scale : T_h_3_effective_scaling_v5)
    (g4 : T_g_3_moving_modules_and_framing_v1) :
    T_h_3_calibrated_anchor_v5 := by
  classical
  intro E D ι α _ _ _ _ S O p o Z q lab N A Q J U Y x rep sym c solves
    os hZ cover cont actual hj Loc stamps
  have old i j z (hz : z ∈ U i ∩ U j) : AnalyticOnNhd ℂ (fun s => sym s i j z) S := by
    intro s hs
    obtain ⟨B,X,W,hsB,hx,l,gen,act⟩ := stamps i j z hz s hs
    have reg : h4JointModuleFamilyV1 B X 0 (fun t => rep t i j) :=
      (l 0 _ (act 0 _ gen)).1
    have eval₀ : AnalyticAt ℂ (fun y : E × H3ModPt =>
        opModToH3Form 0 (rep y.1 i j) 0 y.2.1 y.2.2) (s,q i z,1) :=
      reg.2.1 0 _ ⟨hsB,hx,one_ne_zero⟩
    have hf : AnalyticAt ℂ (fun t : E => (t,q i z,(1 : ℂ))) s :=
      analyticAt_id.prod analyticAt_const
    have ev := eval₀.comp (f := fun t : E => (t,q i z,(1 : ℂ))) hf
    simpa only [sym, opModPrincipal, opModToH3Form, Nat.cast_zero, sub_zero, Function.comp_def] using ev
  have step := relative S O p o Z q lab N A Q J os hZ cover cont actual
    (fun i j z hz => ⟨old i j z hz,hj i j z hz⟩)
  refine ⟨old,step.1,?_⟩
  intro I z₀ pt q₀ g₁ X₁ V C C' g₂ X₂ mark hmark hp₀ hq hg₁ hg₂ hX hY hxy u v f g
  have hn (L : H1RelativeProjectiveFrameV1 S V) (s : E) : L.line (s,q₀) 1 ≠ 0 :=
    fun h => one_ne_zero ((L.line (s,q₀)).injective (h.trans (map_zero _).symm))
  have an (L : H1RelativeProjectiveFrameV1 S V) :
      AnalyticOnNhd ℂ (fun s => L.line (s,q₀) 1) S := by
    intro s hs
    have a := L.line_analytic (s,q₀) ⟨hs,hq⟩
    exact a.comp (f := fun t : E => (t,q₀)) (analyticAt_id.prod analyticAt_const)
  have hf : AnalyticOnNhd ℂ f S := fun s hs => (hX s hs).div (an C.frame s hs) (hn C.frame s)
  have hg : AnalyticOnNhd ℂ g S := fun s hs => (hY s hs).div (an C' s hs) (hn C' s)
  obtain ⟨b,anb,law⟩ := step.2.2 f g hf hg (fun s hs =>
    ⟨div_ne_zero (hxy s hs).1 (hn C.frame s),div_ne_zero (hxy s hs).2 (hn C' s)⟩)
  have href : z₀ ∈ f1SkyConeSlitDom I := by
    norm_num [I,z₀,f1SkyConeSlitDom,f1SkyConeSet,f1CalibratedConePt,f1SkyConeSlot,f1SlitPlane]
  obtain ⟨⟨H,hH,hHX⟩,hu⟩ := (g4.2.2.2.2.2.1 E S os).2.2.2.2.2.1 g₂ g₁
    (fun _ => I) (fun _ => z₀) X₂ X₁ hg₂ hg₁
    ⟨fun _ _ => href,fun s hs => (hxy s hs).2,hY⟩
    ⟨fun _ _ => href,fun s hs => (hxy s hs).1,hX⟩
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
  refine ⟨hf,hg,b,H,?_⟩
  intro R R'
  refine ⟨hH,hHX,fun K hk he => hu K H hk he hH hHX,anb,?_,?_⟩
  · intro s hs
    obtain ⟨base,ne,coh,unique,_,inter⟩ := law s hs
    have weight : b s o * v s = H s I z₀ * u s :=
      anchor_weight (hxy s hs).1 (hn C.frame s) (hn C' s) base (hHX s hs)
    refine ⟨base,weight,ne,coh,unique,?_,?_,inter⟩
    · intro hp
      constructor
      · let L := (C.model s hs pt hp).trans (C.frame.line (s,q₀)).toEquiv
        exact ⟨L.symm (X₁ s),L.apply_symm_apply _,fun w hw =>
          L.injective (Eq.trans hw (L.apply_symm_apply _).symm)⟩
      · intro ξ hξ
        have eqv : C'.line (s,q₀) (opModPrincipal 0 (R s o ξ.rep.val) pt.1 pt.2) =
                H s I z₀ * h1GermAngularReadV1 C s hs pt hp (Quot.mk _ ξ) := by
          unfold h1GermAngularReadV1
          rw [C.model_reads s hs pt hp ξ hξ,anchor_line,anchor_line (C.frame.line (s,h1ProjectiveAngleV1 pt))]
          change b s o * _ * v s = H s I z₀ * (_ * u s)
          rw [mul_right_comm,weight,mul_assoc,mul_comm (u s)]
          rfl
        exact ⟨eqv,fun he => by rw [eqv,he];exact hHX s hs⟩
    · intro a t na h ht i w
      have hh := congrFun (anchor_gauge (U := U) (c := c s) unique na h ht) i
      funext d z l
      change t i * (a i * _) = b s i * _
      rw [← mul_assoc,show t i * a i = b s i from hh]
  · intro i B W opB sub opW inc
    have hstd (s) (hs : s ∈ B) := (actual s (sub hs)).2.2.2.2.2.2
    have sv := scale O p (lab i) (N i) (fun s => A s i) B W (fun s => b s i)
      opB opW (fun s hs => (anb i).1 s (sub hs))
      (fun s hs => (law s (sub hs)).2.1 i)
      (fun s hs => (hstd s hs).1)
      (fun s hs => ⟨((hstd s hs).2.1 i).1,inc s hs⟩)
    refine ⟨sv.1,?_⟩
    intro joint d w hw
    obtain ⟨hf,hg,_,_,jets⟩ := sv.2 joint d w hw
    exact ⟨hf,hg,fun r n z hz => (jets r n z hz).2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
