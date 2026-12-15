module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_three_edge_leading_and_parent_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_shared_central_edge_constant_leading_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section OperatorParent
open Set

private theorem symbol_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hO : IsOpen V) (hC : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd p hp => hP.1 d hd p (hVU hp),hO,hC,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU,fun p hp => (hP.2.2.2.1 r).2 p (hVU hp)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem local_map_output_mono {U V V' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap U V φ E) (hO : IsOpen V') (hC : f1IsConic V') (hVU : V' ⊆ V) :
    f1IsLocalOpMap U V' φ E :=
  ⟨fun P Q hPQ n p hp => h.1 P Q hPQ n p (hVU hp),
    fun n p hp => h.2.1 n p (hVU hp),
    fun P Q n p hp => h.2.2.1 P Q n p (hVU hp),
    fun c P n p hp => h.2.2.2.1 c P n p (hVU hp),
    fun m P hP => ⟨symbol_mono hO hC hVU (h.2.2.2.2.1 m P hP).1,
      fun p hp => (h.2.2.2.2.1 m P hP).2 p (hVU hp)⟩,
    fun m n P Q hP hQ d p hp => h.2.2.2.2.2.1 m n P Q hP hQ d p (hVU hp),
    fun m P hP n p hp => h.2.2.2.2.2.2 m P hP n p (hVU hp)⟩

/-- The operator source of the reverse is exactly the open phase parent
returned by its actual round-trip construction. The forward maps and the
original associator are restricted to that parent. -/
private theorem operator_parent_for_triple
    {X : Type} [TopologicalSpace X] {D : Set ℂ} {μ₀ : X} {Ω : Set X}
    {p₀ : F1PhasePt} {N₁ N₂ E₀ : Set F1PhasePt}
    (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → X → F1ZSym → F1ZSym)
    (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → X → F1PhasePt → F1PhasePt)
    (C : ℂ → X → F1ZSym)
    (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ Ω)
    (hE₀ : IsOpen E₀ ∧ f1IsConic E₀ ∧ p₀ ∈ E₀)
    (h₀₁ : ∀ a ∈ D, ∀ μ ∈ Ω, f1IsLocalOpMap N₁ E₀ (φ₀₁ a μ) (fun F p => F (Φ₀₁ a μ p)))
    (h₁₂ : ∀ a ∈ D, ∀ μ ∈ Ω, f1IsLocalOpMap N₂ N₁ (φ₁₂ a μ) (fun F p => F (Φ₁₂ a μ p)))
    (hC : ∀ a ∈ D, ∀ μ ∈ Ω,
      f1ZIsAnalytic 0 E₀ (C a μ) ∧ f1FirstUnitClass E₀ (C a μ) ∧
      f1ZEqOn E₀ (f1ZProd 0 0 (f1ZAdjoint 0 (C a μ)) (C a μ)) f1ZOne ∧
      f1ZEqOn E₀ (f1ZProd 0 0 (C a μ) (f1ZAdjoint 0 (C a μ))) f1ZOne)
    (hAssoc : ∀ E, IsOpen E → f1IsConic E → p₀ ∈ E →
      ∃ (Θ : Set X) (A : Set F1PhasePt),
        IsOpen Θ ∧ μ₀ ∈ Θ ∧ IsOpen A ∧ f1IsConic A ∧ p₀ ∈ A ∧ A ⊆ E ∧
        ∀ a ∈ D, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m N₂ P →
          f1ZEqOn A (φ₀₁ a μ (φ₁₂ a μ P))
            (f1ZProd m 0 (f1ZProd 0 m (C a μ) (φ₀₂ a μ P)) (f1ZAdjoint 0 (C a μ))))
    (hReverse : ∀ E, IsOpen E → f1IsConic E → p₀ ∈ E →
      ∃ (Θ : Set X) (W N₀ W₀ : Set F1PhasePt),
        IsOpen Θ ∧ μ₀ ∈ Θ ∧
        IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧
        IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N₂ ∧
        IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
        ∀ a ∈ D, ∀ μ ∈ Θ,
          f1IsLocalOpMap N₂ W (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
          f1IsLocalOpMap W N₀ (φInv a μ) (fun F p => F (ΦInv a μ p)) ∧
          f1IsLocalOpMap N₀ W₀ (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
          (∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn N₀ (φInv a μ (φ₀₂ a μ P)) P) ∧
          ∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W₀ (φ₀₂ a μ (φInv a μ Q)) Q) :
    ∃ (Ω' : Set X) (W N₀ W₀ : Set F1PhasePt),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E₀ ∧
      IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N₂ ∧
      IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
      ∀ a ∈ D, ∀ μ ∈ Ω',
        f1IsLocalOpMap N₁ W (φ₀₁ a μ) (fun F p => F (Φ₀₁ a μ p)) ∧
        f1IsLocalOpMap N₂ N₁ (φ₁₂ a μ) (fun F p => F (Φ₁₂ a μ p)) ∧
        f1IsLocalOpMap N₂ W (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
        f1IsLocalOpMap W N₀ (φInv a μ) (fun F p => F (ΦInv a μ p)) ∧
        f1IsLocalOpMap N₀ W₀ (φ₀₂ a μ) (fun F p => F (Φ₀₂ a μ p)) ∧
        (∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn N₀ (φInv a μ (φ₀₂ a μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W₀ (φ₀₂ a μ (φInv a μ Q)) Q) ∧
        f1ZIsAnalytic 0 W (C a μ) ∧ f1FirstUnitClass W (C a μ) ∧
        f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (C a μ)) (C a μ)) f1ZOne ∧
        f1ZEqOn W (f1ZProd 0 0 (C a μ) (f1ZAdjoint 0 (C a μ))) f1ZOne ∧
        ∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn W (φ₀₁ a μ (φ₁₂ a μ P))
          (f1ZProd m 0 (f1ZProd 0 m (C a μ) (φ₀₂ a μ P)) (f1ZAdjoint 0 (C a μ))) := by
  obtain ⟨Θa,A,hΘa,hμa,hAo,hAc,hAp,hAE,hAssocA⟩ := hAssoc E₀ hE₀.1 hE₀.2.1 hE₀.2.2
  obtain ⟨Θi,W,N₀,W₀,hΘi,hμi,hWo,hWc,hWp,hWA,hN₀o,hN₀c,hN₀p,hN₀₂,hW₀o,hW₀c,hW₀p,hW₀W,hIR⟩ :=
    hReverse A hAo hAc hAp
  have hWE := hWA.trans hAE
  refine ⟨Ω ∩ Θa ∩ Θi,W,N₀,W₀,(hΩ.inter hΘa).inter hΘi,⟨⟨hμ₀,hμa⟩,hμi⟩,
    fun _ h => h.1.1,hWo,hWc,hWp,hWE,hN₀o,hN₀c,hN₀p,hN₀₂,hW₀o,hW₀c,hW₀p,hW₀W,?_⟩
  intro a ha μ hμ
  obtain ⟨hφ02,hφInv,hφ02small,hLeft,hRight⟩ := hIR a ha μ hμ.2
  obtain ⟨hCAn,hUnit,hCLeft,hCRight⟩ := hC a ha μ hμ.1.1
  refine ⟨local_map_output_mono (h₀₁ a ha μ hμ.1.1) hWo hWc hWE,h₁₂ a ha μ hμ.1.1,
    hφ02,hφInv,hφ02small,hLeft,hRight,symbol_mono hWo hWc hWE hCAn,?_,?_,?_,?_⟩
  · exact ⟨fun d hd p hp => hUnit.1 d hd p (hWE hp),fun p hp => hUnit.2 p (hWE hp)⟩
  · exact fun d p hp => hCLeft d p (hWE hp)
  · exact fun d p hp => hCRight d p (hWE hp)
  · exact fun m P hP d p hp => hAssocA a ha μ hμ.1.2 m P hP d p (hWA hp)
end OperatorParent

section RootDomain
open Set Metric

/-- A single physical neighborhood supplies the label and chart-domain
conditions for the calibrated roots of all three comparisons. -/
private theorem root_geometric_domain
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {I : Fin 3 → ι}
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
    {Z : Set MPt} {V : Set H3ModQ} {r : ℝ}
    (hZo : IsOpen Z) (hx : x ∈ Z) (hVo : IsOpen V) (hu : u ∈ V) (hr : 0 < r) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ t ∈ closedBall (0 : ℂ) r, ∀ μ ∈ ball (0 : MPt) δ, ∀ q ∈ ball (0 : H3ModQ) ε,
        let z := x + t • μ
        ∀ a b, z ∈ Z ∧ z ∈ (G a).W ∧ z ∈ (G b).W ∧ q ∈ (G a).VNew ∧
          (G a).U (z,q) ∈ V ∧ (G a).U (z,q) ∈ (G b).VOld ∧
          ((G b).point z ((G a).U (z,q))).2.1 ∈ (G b).VNew := by
  let label := fun a (p : MPt × H3ModQ) => (p.1,(G a).U p)
  let angle := fun b (p : MPt × H3ModQ) => ((G b).point p.1 p.2).2.1
  let Old := fun b => (G b).W ×ˢ ((G b).VOld ∩ V)
  let New := fun a => (Z ∩ (G a).W) ×ˢ (G a).VNew
  let OldGood := fun b => Old b ∩ angle b ⁻¹' (G b).VNew
  let Good := fun (a b : Fin 3) => New a ∩ label a ⁻¹' OldGood b
  have hOld (b : Fin 3) : IsOpen (Old b) := (G b).open_W.prod ((G b).open_old.inter hVo)
  have hNew (a : Fin 3) : IsOpen (New a) := (hZo.inter (G a).open_W).prod (G a).open_new
  have hAngle (b : Fin 3) : ContinuousOn (angle b) (Old b) :=
    (G b).angle_analytic.continuousOn.mono (fun _ p => ⟨p.1,p.2.1⟩)
  have hOldGood (b : Fin 3) : IsOpen (OldGood b) :=
    (hAngle b).isOpen_inter_preimage (hOld b) (G b).open_new
  have hLabel (a : Fin 3) : ContinuousOn (label a) (New a) :=
    continuous_fst.continuousOn.prodMk ((G a).U_analytic.continuousOn.mono (fun _ p => ⟨p.1.2,p.2⟩))
  have hGood (a b : Fin 3) : IsOpen (Good a b) :=
    (hLabel a).isOpen_inter_preimage (hNew a) (hOldGood b)
  have hLabel0 (a : Fin 3) : label a (x,0) = (x,u) := by
    have h := ((G a).flat 0 (G a).center_new).2
    simp [label,h]
  have hAngle0 (b : Fin 3) : angle b (x,u) = 0 := by
    have h := (G b).left_inv (G b).contact_center_new
    rw [(G b).at_center] at h
    exact congrArg (fun p : H2ContactPt => p.2.1) h
  have hGood0 (a b : Fin 3) : (x,(0 : H3ModQ)) ∈ Good a b := by
    refine ⟨⟨⟨hx,(G a).center_W⟩,(G a).center_new⟩,?_⟩
    change label a (x,0) ∈ OldGood b
    rw [hLabel0 a]
    refine ⟨⟨(G b).center_W,⟨(G b).center_old,hu⟩⟩,?_⟩
    change angle b (x,u) ∈ (G b).VNew
    rw [hAngle0 b]
    exact (G b).center_new
  let H := ⋂ a : Fin 3, ⋂ b : Fin 3, Good a b
  have hH : IsOpen H := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite (hGood a)
  have h0 : (x,(0 : H3ModQ)) ∈ H := mem_iInter.mpr fun a => mem_iInter.mpr (hGood0 a)
  obtain ⟨ε,hε,hεH⟩ := Metric.isOpen_iff.mp hH _ h0
  refine ⟨ε,ε/r,hε,div_pos hε hr,?_⟩
  intro t ht μ hμ q hq
  have ht' : ‖t‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using ht
  have hμ' : ‖μ‖ < ε/r := by simpa only [mem_ball,dist_zero_right] using hμ
  have hProd : ‖t‖ * ‖μ‖ < ε :=
    (mul_le_mul_of_nonneg_right ht' (norm_nonneg μ)).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ hr).mp hμ')
  have hp : (x + t • μ,q) ∈ ball (x,(0 : H3ModQ)) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact ⟨hProd,hq⟩
  intro z a b
  have h : (x + t • μ,q) ∈ Good a b := mem_iInter.mp (mem_iInter.mp (hεH hp) a) b
  exact ⟨h.1.1.1,h.1.1.2,h.2.1.1,h.1.2,h.2.1.2.2,h.2.1.2.1,h.2.2⟩
end RootDomain

section CentralFormLeading
open Set

private theorem axis_analytic_at (q : G1Q) :
    AnalyticAt ℂ (fun z : G1Q => h1ChosenStraighteningAxisV1 z 1) q := by
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) : G1Q →L[ℂ] ℂ).analyticAt q
    · exact ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) : G1Q →L[ℂ] ℂ).analyticAt q
  · exact analyticAt_const

private theorem axis_scale (q : G1Q) (s t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q t).1,s • (h1ChosenStraighteningAxisV1 q t).2) =
      h1ChosenStraighteningAxisV1 q (s*t) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [h1ChosenStraighteningAxisV1,Pi.smul_apply,smul_eq_mul]

private theorem generator_presentation : opModOfH3Form 0 g1ModGen = opModGen0 := by
  funext d q t
  by_cases hd : d = 0
  · subst d
    rfl
  · by_cases hn : d ≤ 0
    · have hk : (0-d).toNat ≠ 0 := by omega
      simp only [opModOfH3Form,g1ModGen,opModGen0,ite_eq_left hn,ite_eq_right hk,ite_eq_right hd]
    · simp only [opModOfH3Form,opModGen0,ite_eq_right hn,ite_eq_right hd]

/-- Read the central constant leading coefficient in the G.1 form of
the actual integer comparison. The radial factor is derived from the
central phase map on unit covectors and its conic scaling law. -/
private theorem central_form_leading
    (hLeading : T_h_3_shared_central_edge_constant_leading_v1)
    (S T Uold : Set F1PhasePt) (A₀ : Set H3ModQ) (Φ Ψ : F1PhasePt → F1PhasePt)
    (φ φInv : F1ZSym → F1ZSym) (M MI : OpModSec → OpModSec) :
    let Z := h1SymbolCone A₀
    IsOpen S → f1IsConic S → S ⊆ f1ConicSector → IsOpen T → f1IsConic T →
    IsOpen Uold → f1IsConic Uold → Uold ⊆ f1ConicSector →
    IsOpen A₀ → IsPreconnected A₀ → (0 : H3ModQ) ∈ A₀ →
    h1ChosenStraighteningAxisV1 0 1 ∈ T →
    MapsTo Φ T S → LeftInvOn Ψ Φ T → AnalyticOnNhd ℂ Φ T → AnalyticOnNhd ℂ Ψ S →
    (∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2)) →
    (∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Ψ (p.1,c • p.2) = ((Ψ p).1,c • (Ψ p).2)) →
    h1ChosenStraighteningLiouvilleV1 Φ T →
    (∀ q ∈ A₀, h1ChosenStraighteningAxisV1 q 1 ∈ T ∧
      ∃ k ≠ 0, Φ (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q k) →
    f1IsSheafLocalOpMap S T φ Φ → f1IsSheafLocalOpMap T S φInv Ψ →
    (∀ U, IsOpen U → f1IsConic U → U ⊆ S → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φInv (φ P)) P) →
    (∀ U, IsOpen U → f1IsConic U → U ⊆ T → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φ (φInv P)) P) →
    (∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Φ V U →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D U P → h2FamilyIsAnalytic m D V (fun a => φ (P a))) →
    (∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Ψ U V →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D V P → h2FamilyIsAnalytic m D U (fun a => φInv (P a))) →
    h4IsOpModSemiOn Uold Z Z h4GermStdModAct h4GermStdModAct φ M →
    (∀ A, IsOpen A → A ⊆ A₀ →
      let W := h1SymbolCone A
      (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (M v) ∧ opModEqOn W (MI (M v)) v) ∧
      ∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w → opModEqOn W v w →
        opModEqOn W (MI v) (MI w)) →
    let c := M opModGen0 0 (0,0) 1
    let MForm := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    c ≠ 0 ∧ ∀ q ∈ A₀, MForm 0 g1ModGen 0 q 1 = c
 := by
  intro Z hSo hSc hSs hTo hTc hUoldo hUoldc hUoldS hA₀o hA₀c
    h0 hp hΦ hLeft hΦA hΨA hΦs hΨs hL hRead hφ hφi hLR hRL hFwd hBack hM hLocal c MForm
  let k := fun q => (Φ (h1ChosenStraighteningAxisV1 q 1)).2 0
  have hk : AnalyticOnNhd ℂ k A₀ := by
    intro q hq
    have hP := AnalyticAt.comp (f := fun z : G1Q => h1ChosenStraighteningAxisV1 z 1) (g := Φ)
      (hΦA _ (hRead q hq).1) (axis_analytic_at q)
    let proj : F1Coord →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)
    have hCoord : AnalyticAt ℂ (fun p : F1PhasePt => p.2 0) (Φ (h1ChosenStraighteningAxisV1 q 1)) :=
      (proj.comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _
    exact AnalyticAt.comp (f := fun z : G1Q => Φ (h1ChosenStraighteningAxisV1 z 1))
      (g := fun p : F1PhasePt => p.2 0) hCoord hP
  have hAxis (q : G1Q) (hq : q ∈ A₀) :
      k q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
        Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 q (k q * t) := by
    obtain ⟨hT,k',hk',hUnit⟩ := hRead q hq
    have hkEq : k q = k' := congrArg (fun p : F1PhasePt => p.2 0) hUnit
    refine ⟨hkEq.symm ▸ hk',fun t ht => ?_⟩
    have ht' := hΦs (h1ChosenStraighteningAxisV1 q 1) hT t ht
    rw [axis_scale,mul_one,hUnit,axis_scale,mul_comm t k'] at ht'
    simpa only [hkEq] using ht'
  obtain ⟨hc,hEq⟩ := hLeading S T Uold A₀ Φ Ψ φ φInv k M MI
    hSo hSc hSs hTo hTc hUoldo hUoldc hUoldS hA₀o hA₀c h0 hp hΦ hLeft hΦA hΨA
    hΦs hΨs hL hk hAxis hφ hφi hLR hRL hFwd hBack hM hLocal
  refine ⟨hc,fun q hq => ?_⟩
  change opModToH3Form 0 (M (opModOfH3Form 0 g1ModGen)) 0 q 1 = c
  simpa [generator_presentation,opModToH3Form] using hEq q hq
end CentralFormLeading

section PresentCentralInverse
open Set

private theorem angle_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private theorem cone_eq (V : Set G1Q) : opModToH3Set (h1SymbolCone V) = g1ConeDom V := by
  ext ⟨q,t⟩
  simp [opModToH3Set,h1SymbolCone,g1ConeDom,angle_eta]

private theorem present_read (d : ℤ) (f : G1ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext n q t
  simp [opModToH3Form,opModOfH3Form,show d - (n : ℤ) ≤ d by omega,angle_eta]

private theorem read_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have h' := h.2
  rw [cone_eq] at h'
  exact h'

private theorem present_analytic {d : ℤ} {V : Set G1Q} {f : G1ModForm}
    (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    opModIsAnalytic d (h1SymbolCone V) (opModOfH3Form d f) := by
  refine ⟨fun k hk p hp => by simp [opModOfH3Form,show ¬ k ≤ d by omega],?_⟩
  rw [cone_eq,present_read]
  exact h

private theorem read_eq {d : ℤ} {V : Set G1Q} {v w : OpModSec}
    (h : opModEqOn (h1SymbolCone V) v w) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d w) := by
  intro n p hp
  apply h (d - n) ((p.1 0,p.1 1),p.2)
  change (![p.1 0,p.1 1] : G1Q) ∈ V ∧ p.2 ≠ 0
  rw [angle_eta]
  exact hp

private theorem present_eq {d : ℤ} {V : Set G1Q} {f g : G1ModForm}
    (h : g1ModEqOn (g1ConeDom V) f g) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d f) (opModOfH3Form d g) := by
  intro k p hp
  by_cases hk : k ≤ d
  · simpa only [opModOfH3Form,ite_eq_left hk] using h (d-k).toNat (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
  · simp [opModOfH3Form,hk]

private theorem read_representative {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d (opModToH3Form d v)) v := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,ite_eq_left hk,opModToH3Form,Matrix.cons_val_zero,
      Matrix.cons_val_one,show d - ((d-k).toNat : ℤ) = k by omega]
  · simp [opModOfH3Form,hk,h.1 k (lt_of_not_ge hk) p hp]

/-- Present the exact same central section maps at each integer order.
Their locality and both round trips carry over to the local G.1 forms. -/
private theorem present_central_inverse {V : Set G1Q} {M MI : OpModSec → OpModSec} :
    let Z := h1SymbolCone V
    let W := g1ConeDom V
    let P := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    let PI := fun d f => opModToH3Form d (MI (opModOfH3Form d f))
    (∀ d v, opModIsAnalytic d Z v → opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MI v) ∧
      opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) →
    (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
      opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w)) →
    (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (P d f) ∧
      g1ModIsAnalytic d W (PI d f) ∧
      g1ModEqOn W (PI d (P d f)) f ∧ g1ModEqOn W (P d (PI d f)) f) ∧
    ∀ d f g, g1ModIsAnalytic d W f → g1ModIsAnalytic d W g → g1ModEqOn W f g →
      g1ModEqOn W (P d f) (P d g) ∧ g1ModEqOn W (PI d f) (PI d g) := by
  intro Z W P PI hRound hLoc
  constructor
  · intro d f hf
    let v := opModOfH3Form d f
    obtain ⟨hM,hMI,hLeft,hRight⟩ := hRound d v (present_analytic hf)
    refine ⟨read_analytic hM,read_analytic hMI,?_,?_⟩
    · have h := (hLoc d _ _ (present_analytic (read_analytic hM)) hM (read_representative hM)).2
      have hh : opModEqOn Z (MI (opModOfH3Form d (P d f))) v :=
        fun k p hp => (h k p hp).trans (hLeft k p hp)
      simpa only [v,present_read] using read_eq (d := d) hh
    · have h := (hLoc d _ _ (present_analytic (read_analytic hMI)) hMI (read_representative hMI)).1
      have hh : opModEqOn Z (M (opModOfH3Form d (PI d f))) v :=
        fun k p hp => (h k p hp).trans (hRight k p hp)
      simpa only [v,present_read] using read_eq (d := d) hh
  · intro d f g hf hg he
    obtain ⟨h₁,h₂⟩ := hLoc d _ _ (present_analytic hf) (present_analytic hg) (present_eq he)
    exact ⟨read_eq h₁,read_eq h₂⟩
end PresentCentralInverse

section CalibratedRescale
open Set
private def T_h_3_calibrated_marked_leading_rescale_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Set E) (V : Set G1Q) (mark : E → G1Q) (J r : E × G1Q → ℂ) (c₀ : ℂ),
    IsPreconnected V → AnalyticOnNhd ℂ mark P → MapsTo mark P V →
    AnalyticOnNhd ℂ J (P ×ˢ V) → AnalyticOnNhd ℂ r (P ×ˢ V) → c₀ ≠ 0 →
    (∀ p ∈ P ×ˢ V, J p ≠ 0 ∧ r p ^ 2 = J p ^ 2) →
    let α := fun p : E => r (p,mark p) / (J (p,mark p) * c₀)
    AnalyticOnNhd ℂ α P ∧ (∀ p ∈ P, α p ≠ 0) ∧
    (∀ p ∈ P ×ˢ V, α p.1 * (J p * c₀) = r p) ∧
    ∀ p ∈ P, ∀ z : ℂ, z * (J (p,mark p) * c₀) = r (p,mark p) → z = α p
open Set

private theorem calibrated_marked_leading_rescale_v1 : T_h_3_calibrated_marked_leading_rescale_v1 := by
  intro E _ _ P V mark J r c₀ hV hMarkA hMark hJ hr hc hSq α
  have hR (p : E × G1Q) (hp : p ∈ P ×ˢ V) : r p ≠ 0 := by
    intro he
    apply pow_ne_zero 2 (hSq p hp).1
    rw [← (hSq p hp).2,he,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hDen (p : E) (hp : p ∈ P) : J (p,mark p) * c₀ ≠ 0 :=
    mul_ne_zero (hSq _ ⟨hp,hMark hp⟩).1 hc
  have hAt (p : E) (hp : p ∈ P) : α p * (J (p,mark p) * c₀) = r (p,mark p) :=
    div_mul_cancel₀ _ (hDen p hp)
  refine ⟨?_,fun p hp => div_ne_zero (hR _ ⟨hp,hMark hp⟩) (hDen p hp),?_,?_⟩
  · intro p hp
    have hIn : AnalyticAt ℂ (fun p : E => (p,mark p)) p := analyticAt_id.prod (hMarkA p hp)
    have hM : (p,mark p) ∈ P ×ˢ V := ⟨hp,hMark hp⟩
    exact ((hr _ hM).comp (f := fun p : E => (p,mark p)) hIn).div
      (((hJ _ hM).comp (f := fun p : E => (p,mark p)) hIn).mul analyticAt_const) (hDen p hp)
  · intro p hp
    have hEqSq : (α p.1 * c₀) ^ 2 = 1 := by
      have hmp : (p.1,mark p.1) ∈ P ×ˢ V := ⟨hp.1,hMark hp.1⟩
      have hNe := pow_ne_zero 2 (hSq _ hmp).1
      apply mul_right_cancel₀ hNe
      calc
        _ = (α p.1 * (J (p.1,mark p.1) * c₀)) ^ 2 := by ring
        _ = _ := by rw [hAt p.1 hp.1,(hSq _ hmp).2,one_mul]
    let inc := fun q : G1Q => (p.1,q)
    have hInc : Continuous inc := continuous_const.prodMk continuous_id
    have hMap : MapsTo inc V (P ×ˢ V) := fun _ hq => ⟨hp.1,hq⟩
    have hJ' := hJ.continuousOn.comp hInc.continuousOn hMap
    have hr' := hr.continuousOn.comp hInc.continuousOn hMap
    have hC : ContinuousOn (fun q : G1Q => α p.1 * (J (inc q) * c₀)) V :=
      continuousOn_const.mul (hJ'.mul continuousOn_const)
    have hEq : EqOn (fun q : G1Q => α p.1 * (J (inc q) * c₀)) (fun q => r (inc q)) V := by
      apply hV.eq_of_sq_eq hC hr' _ (fun hq => hR _ (hMap hq)) (hMark hp.1) (hAt p.1 hp.1)
      intro q hq
      change (α p.1 * (J (inc q) * c₀)) ^ 2 = r (inc q) ^ 2
      calc
        _ = (α p.1 * c₀)^2 * J (inc q)^2 := by ring
        _ = _ := by rw [hEqSq,one_mul,(hSq _ (hMap hq)).2]
    exact hEq hp.2
  · intro p hp z hz
    exact mul_right_cancel₀ (hDen p hp) (hz.trans (hAt p hp).symm)
end CalibratedRescale

section PhysicalFlowLeading
open Set

/-- The zeroth coefficient of the same Volterra formula on the initial
generator uses the central coefficient at its actual transported angle.
Homogeneity removes the nonzero radial change in degree zero. -/
private theorem physical_flow_leading
    {V_s V_t : Set G1Q} {χ : G1Q → G1Q} {lam J : G1Q → ℂ}
    {S : G1ModForm → G1ModForm} {M : ℤ → G1ModForm → G1ModForm} {c : ℂ}
    (hM : g1ModIsAnalytic 0 (g1ConeDom V_s) (M 0 g1ModGen))
    (hMleading : ∀ q ∈ V_s, M 0 g1ModGen 0 q 1 = c)
    (hχ : MapsTo χ V_t V_s) (hLam : ∀ q ∈ V_t, lam q ≠ 0)
    (hS : ∀ pt ∈ g1ConeDom V_t, S (M 0 g1ModGen) 0 pt.1 pt.2 =
      g2HalfFormPull χ lam J (g1ModPiece (M 0 g1ModGen) 0) pt) :
    ∀ pt ∈ g1ConeDom V_t, g3LeadingCoeff (fun f => S (M 0 f)) pt = J pt.1 * c := by
  intro pt hpt
  have hAngle := hχ hpt.1
  have hRad := mul_ne_zero (hLam pt.1 hpt.1) hpt.2
  have hHom := (hM.2.2.2.1 0).2 (χ pt.1,1) ⟨hAngle,one_ne_zero⟩ (lam pt.1 * pt.2) hRad
  have hValue : M 0 g1ModGen 0 (χ pt.1) (lam pt.1 * pt.2) = c := by
    simpa [g1ModPiece,hMleading _ hAngle] using hHom
  simpa only [g3LeadingCoeff,g2HalfFormPull,g1ModPiece,hValue] using hS pt hpt

/-- The same calibrated root on the connected physical chart is the
leading coefficient after rescaling at its physical mark. -/
private theorem calibrated_physical_flow_normalization
    (hCal : T_h_3_calibrated_marked_leading_rescale_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Set E} {V : Set G1Q} {mark : E → G1Q} {J root : E × G1Q → ℂ} {c : ℂ}
    (T : E → ℤ → G1ModForm → G1ModForm)
    (hP : IsOpen P) (hV : IsPreconnected V) (hMark : AnalyticOnNhd ℂ mark P) (hMarkV : MapsTo mark P V)
    (hJ : AnalyticOnNhd ℂ J (P ×ˢ V)) (hR : AnalyticOnNhd ℂ root (P ×ˢ V)) (hc : c ≠ 0)
    (hSq : ∀ p ∈ P ×ˢ V, J p ≠ 0 ∧ root p ^ 2 = J p ^ 2)
    (hL : ∀ p ∈ P ×ˢ V, g3LeadingCoeff (T p.1 0) (p.2,1) = J p * c) :
    let e := fun p => g3LeadingCoeff (T p 0) (mark p,1)
    let s := fun p => root (p,mark p)
    let α := fun p => s p / e p
    AnalyticOnNhd ℂ α P ∧ (∀ p ∈ P, e p ≠ 0 ∧ α p ≠ 0) ∧
    ∀ p ∈ P ×ˢ V, g3LeadingCoeff (g3NormalizeIntertwiner (s p.1) (e p.1) (T p.1 0)) (p.2,1) = root p := by
  intro e s α
  have hE (p : E) (hp : p ∈ P) : e p = J (p,mark p) * c := hL (p,mark p) ⟨hp,hMarkV hp⟩
  obtain ⟨han,hnz,heq,_⟩ := hCal E P V mark J root c hV hMark hMarkV hJ hR hc hSq
  refine ⟨AnalyticOnNhd.congr hP han (fun p hp => ?_),?_,?_⟩
  · simp only [α,s,hE p hp]
  · intro p hp
    exact ⟨(hE p hp).symm ▸ mul_ne_zero (hSq _ ⟨hp,hMarkV hp⟩).1 hc,by
      simpa only [α,s,hE p hp] using hnz p hp⟩
  · intro p hp
    change (s p.1 / e p.1) * g3LeadingCoeff (T p.1 0) (p.2,1) = root p
    rw [hL p hp,hE p.1 hp.1]
    exact heq p hp
end PhysicalFlowLeading

section FlowRootSquare
open Set Filter
open scoped Topology

/-- The transported half-density and the given root have the same square
when the flow is the actual angular comparison on its open angle chart. -/
private theorem root_square_for_same_flow
    {D : Set ℂ} {V₀ V₁ V₂ V_B : Set G1Q}
    {B : ℂ → F1ZSym} {χ η : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hFlow : g2IsTangentConeFlow D V₀ V₁ V₂ V_B B χ η lam J)
    {t : ℂ} (ht : t ∈ D) {q : G1Q} (hq : q ∈ V_B)
    {physical : G1Q → G1Q} (hPhysical : EqOn (χ t) physical V_B)
    {r : ℂ} (hr : r ^ 2 = (g2JacQ physical q).det) :
    J t q ≠ 0 ∧ r ^ 2 = (J t q) ^ 2 := by
  obtain ⟨_,_,_,_,_,_,hOpen,_,_,_,_,_,_,_,_,_,_,hSquare,_,_⟩ := hFlow
  have hJac : g2JacQ (χ t) q = g2JacQ physical q := by
    ext i j
    have he : (fun w => χ t w i) =ᶠ[𝓝 q] (fun w => physical w i) := by
      filter_upwards [hOpen.mem_nhds hq] with w hw
      exact congrFun (hPhysical hw) i
    exact congrArg (fun d : G1Q →L[ℂ] ℂ => d (Pi.single j 1)) he.fderiv_eq
  obtain ⟨_,hJ,hJS⟩ := hSquare t ht q hq
  rw [hJac] at hJS
  exact ⟨hJ,hr.trans hJS.symm⟩
end FlowRootSquare

section Main
open Set

private theorem normalize_at_fixed_parameter
    {V : Set G1Q} {mark : G1Q} {J root : G1Q → ℂ} {c : ℂ}
    (T : ℤ → G1ModForm → G1ModForm)
    (hV : IsPreconnected V) (hmark : mark ∈ V)
    (hJ : AnalyticOnNhd ℂ J V) (hR : AnalyticOnNhd ℂ root V) (hc : c ≠ 0)
    (hSq : ∀ q ∈ V, J q ≠ 0 ∧ root q ^ 2 = (J q) ^ 2)
    (hL : ∀ q ∈ V, g3LeadingCoeff (T 0) (q, 1) = J q * c) :
    let e := g3LeadingCoeff (T 0) (mark, 1)
    let s := root mark
    e ≠ 0 ∧ s ≠ 0 ∧
    ∀ q ∈ V, g3LeadingCoeff (g3NormalizeIntertwiner s e (T 0)) (q, 1) = root q := by
  intro e s
  have hJa : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => J p.2) ((univ : Set ℂ) ×ˢ V) :=
    fun p hp => (hJ p.2 hp.2).comp (f := Prod.snd) analyticAt_snd
  have hRa : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => root p.2) ((univ : Set ℂ) ×ˢ V) :=
    fun p hp => (hR p.2 hp.2).comp (f := Prod.snd) analyticAt_snd
  obtain ⟨_, hNZ, hL'⟩ := calibrated_physical_flow_normalization
    calibrated_marked_leading_rescale_v1 (fun _ : ℂ => T)
    isOpen_univ hV analyticOnNhd_const (fun _ _ => hmark) hJa hRa hc
    (fun p hp => hSq p.2 hp.2) (fun p hp => hL p.2 hp.2)
  have he : e ≠ 0 := (hNZ 0 (mem_univ _)).1
  have hs : s ≠ 0 := by
    intro hs
    have hh : s / e ≠ 0 := (hNZ 0 (mem_univ _)).2
    exact hh (by simp [hs])
  exact ⟨he, hs, fun q hq => hL' (0, q) ⟨mem_univ _, hq⟩⟩

theorem S_h_3_fixed_three_edge_leading_and_parent_helpers_v1_v1
    (hCentralLeading : T_h_3_shared_central_edge_constant_leading_v1) :
    T_h_3_fixed_three_edge_leading_and_parent_helpers_v1 :=
  ⟨fun φ₀₁ φ₁₂ φ₀₂ φInv Φ₀₁ Φ₁₂ Φ₀₂ ΦInv C hΩ hμ₀ hE₀ h₀₁ h₁₂ hC hAssoc hRev =>
      operator_parent_for_triple φ₀₁ φ₁₂ φ₀₂ φInv Φ₀₁ Φ₁₂ Φ₀₂ ΦInv C hΩ hμ₀ hE₀ h₀₁ h₁₂ hC hAssoc hRev,
   root_geometric_domain,
   fun S T Uold A₀ Φ Ψ φ φInv M MI => central_form_leading hCentralLeading S T Uold A₀ Φ Ψ φ φInv M MI,
   present_central_inverse,
   ⟨physical_flow_leading, normalize_at_fixed_parameter, root_square_for_same_flow⟩⟩

end Main

end ProjectiveTwistorEinsteinGerms.Cards
