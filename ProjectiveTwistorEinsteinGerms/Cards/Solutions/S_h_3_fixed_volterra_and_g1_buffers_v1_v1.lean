module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_volterra_and_g1_buffers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace ProjectiveTwistorEinsteinGerms.Cards

section ReverseVolterraLocality
open Set

private theorem reverse_local (hEngine : T_g_2b_inter_engine_v1)
    {D : Set ℂ} {W₀ W₁ W₂ V_B : Set G1Q} {B : ℂ → F1ZSym} {χ η : ℂ → G1Q → G1Q}
    {lam J : ℂ → G1Q → ℂ}
    (hConv : Convex ℝ D) (hFlow : g2IsTangentConeFlow D W₀ W₁ W₂ V_B B χ η lam J)
    {a : ℂ} (ha : a ∈ D) {L T : Set G1Q} (hL : IsOpen L) (hL₂ : L ⊆ W₂)
    (hχL : MapsTo (χ a) L W₀) (hT : T ⊆ W₂) (hηT : MapsTo (η a) T L)
    {m n : G1ModForm} (h : g1ModEqOn (g1ConeDom L) m n) :
    g1ModEqOn (g1ConeDom T) (g2TangentEvolInv B χ η lam J a m)
      (g2TangentEvolInv B χ η lam J a n) := by
  rcases hFlow with ⟨_,hD0,_,_,hW₁,_,_,h01,h12,h2B,hχ,hη,hLam,_,h01map,h12map,h2map,hNZ,hInit,_⟩
  let D' := {u : ℂ | a-u ∈ D}
  let cr := g2RevChi χ η a
  let ir := g2RevChiInv χ η a
  let lr := g2RevLam χ η lam a
  let jr := g2RevJ χ η J a
  have hStar : ∀ u ∈ D', ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ)*u ∈ D' := by
    intro u hu s hs
    change a - (s : ℂ)*u ∈ D
    have hcomb : a - (s : ℂ)*u = (1-s) • a + s • (a-u) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hcomb]
    exact hConv ha hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hχc (u : ℂ) (hu : u ∈ D) : ContinuousOn (χ u) V_B :=
    continuousOn_pi.mpr fun i q hq =>
      ((hχ i (u,q) ⟨hu,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hηc : ContinuousOn (η a) V_B :=
    continuousOn_pi.mpr fun i q hq =>
      ((hη i (a,q) ⟨ha,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hLc (u : ℂ) (hu : u ∈ D) : ContinuousOn (lam u) V_B := fun q hq =>
    ((hLam (u,q) ⟨hu,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hcrV (u : ℂ) (hu : u ∈ D') : MapsTo (cr u) W₁ V_B := by
    intro q hq
    exact (h2map a ha _ (h12map (a-u) hu q hq).1).2.1
  have hcrc (u : ℂ) (hu : u ∈ D') : ContinuousOn (cr u) W₁ :=
    hηc.comp ((hχc (a-u) hu).mono (h12.trans h2B))
      (fun q hq => h2B (h12map (a-u) hu q hq).1)
  have hirc (u : ℂ) (hu : u ∈ D') : MapsTo (ir u) L W₁ := fun q hq =>
    (h01map (a-u) hu _ (hχL hq)).2
  have hLeft (u : ℂ) (hu : u ∈ D') (q : G1Q) (hq : q ∈ L) :
      cr u (ir u q) = q := by
    change η a (χ (a-u) (η (a-u) (χ a q))) = q
    rw [(h2map (a-u) hu _ (h12 (h01 (hχL hq)))).2.2.2,
      (h2map a ha _ (hL₂ hq)).2.2.1]
  have hlrc (u : ℂ) (hu : u ∈ D') : ContinuousOn (lr u) W₁ :=
    (((hLc a ha).comp (hcrc u hu) (hcrV u hu)).inv₀
      (fun q hq => (hNZ a ha _ (hcrV u hu hq)).1)).mul
      ((hLc (a-u) hu).mono (h12.trans h2B))
  have hlrn (u : ℂ) (hu : u ∈ D') (q : G1Q) (hq : q ∈ W₁) : lr u q ≠ 0 :=
    mul_ne_zero (inv_ne_zero (hNZ a ha _ (hcrV u hu hq)).1)
      (hNZ (a-u) hu _ (h2B (h12 hq))).1
  have ha' : a ∈ D' := by change a-a ∈ D; simpa using hD0
  have hLoc := hEngine.2.1 D' L W₁ (g2RevOp B a) cr ir lr jr m n hL hW₁ hStar
    hcrc (fun u hu q hq => hirc u hu hq) hLeft hlrc hlrn h
  intro k p hp
  obtain ⟨hχ0,hl0,_⟩ := hInit p.1 (h2B (hT hp.1))
  have hcr0 : cr a p.1 = η a p.1 := by
    change η a (χ (a-a) p.1) = _
    rw [sub_self,hχ0]
  have hlr0 : lr a p.1 = (lam a (η a p.1))⁻¹ := by
    change (lam a (η a (χ (a-a) p.1)))⁻¹ * lam (a-a) p.1 = _
    rw [sub_self,hχ0,hl0,mul_one]
  have hnz : lr a p.1 ≠ 0 := by
    rw [hlr0]
    exact inv_ne_zero (hNZ a ha _ (h2B (hL₂ (hηT hp.1)))).1
  have hp' : (cr a p.1,lr a p.1*p.2) ∈ g1ConeDom L := by
    rw [hcr0]
    exact ⟨hηT hp.1,mul_ne_zero hnz hp.2⟩
  exact congrArg (jr a p.1 * ·) (hLoc k a ha' _ hp')

/-- The same reverse Volterra evolution followed by the given central
module inverse is local on the smaller test cone. The relevant input
angle is the actual reverse angle of the supplied flow. -/
private theorem reverse_volterra_locality
    (hEngine : T_g_2b_inter_engine_v1)
    {D : Set ℂ} {W₀ W₁ W₂ V_B : Set G1Q} {B : ℂ → F1ZSym} {χ η : ℂ → G1Q → G1Q}
    {lam J : ℂ → G1Q → ℂ}
    (hConv : Convex ℝ D) (hFlow : g2IsTangentConeFlow D W₀ W₁ W₂ V_B B χ η lam J)
    {a : ℂ} (ha : a ∈ D) {L T : Set G1Q} (hL : IsOpen L) (hL₂ : L ⊆ W₂)
    (hχL : MapsTo (χ a) L W₀) (hT : T ⊆ W₂) (hηT : MapsTo (η a) T L)
    (MI : ℤ → G1ModForm → G1ModForm) :
    let V := g1ConeDom T
    let SInv := g2TangentEvolInv B χ η lam J a
    (∀ d v w, g1ModIsAnalytic d V v → g1ModIsAnalytic d V w →
      g1ModEqOn V v w → g1ModEqOn V (MI d v) (MI d w)) →
    (∀ d v, g1ModIsAnalytic d (g1ConeDom L) v → g1ModIsAnalytic d V (SInv v)) →
    ∀ d v w, g1ModIsAnalytic d (g1ConeDom L) v → g1ModIsAnalytic d (g1ConeDom L) w →
      g1ModEqOn (g1ConeDom L) v w →
      g1ModEqOn V (MI d (SInv v)) (MI d (SInv w)) := by
  intro V SInv hMI hAnalytic d v w hv hw he
  exact hMI d _ _ (hAnalytic d v hv) (hAnalytic d w hw)
    (reverse_local hEngine hConv hFlow ha hL hL₂ hχL hT hηT he)
end ReverseVolterraLocality

section ExactVolterraBuffers
open Set

private theorem section_mono {d : ℤ} {V' V : Set G1Q} {f : G1ModForm}
    (hV' : IsOpen V') (hV : V' ⊆ V) (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModIsAnalytic d (g1ConeDom V') f := by
  have hSub : g1ConeDom V' ⊆ g1ConeDom V := fun _ p => ⟨hV p.1,p.2⟩
  exact ⟨hV'.prod isOpen_ne,fun _ hp _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(h.2.2.2.1 r).1.mono hSub,fun p hp => (h.2.2.2.1 r).2 p (hSub hp)⟩,
    fun K hK hKV => h.2.2.2.2 K hK (hKV.trans hSub)⟩

/-- Use successive collars of one G.2 flow for both directions of the
Volterra round trip. The middle forward comparison reads on Vₛ, while
the final normalized composition only needs locality and scalar
linearity when reading on the smaller V₂'. -/
private theorem exact_volterra_buffers
    (hG2 : T_g_2c_evol_properties_v1) (hEngine : T_g_2b_inter_engine_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {D : Set ℂ} {V₀' Vₘ V₀ Vₛ V₂' Vₐ Vᵦ W₀ W₁ W₂ V_B : Set G1Q} {rZ rΘ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    (MInv : ℤ → G1ModForm → G1ModForm)
    (hΩ : IsOpen Ω) (hD : Convex ℝ D) (hrZ : 0 < rZ) (hrΘ : 0 < rΘ)
    (hVᵦ₀ : Vᵦ ⊆ V₀) (hVₛW₀ : Vₛ ⊆ W₀) :
    let U_B := g1Tube V_B rZ rΘ
    let hFlow := fun V₀ V₁ V₂ => ∀ μ ∈ Ω,
      g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)
    (∀ μ ∈ Ω, ∀ a ∈ D, g2IsTangentSkewOp U_B (B μ a)) →
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1-(l : ℤ)) p.2.1 p.2.2)
      ((Ω ×ˢ D) ×ˢ U_B)) →
    (∀ (K_μ : Set E) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ Ω → IsCompact K_a → K_a ⊆ D → IsCompact K_U → K_U ⊆ U_B →
      ∃ C A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
        (fun p => f1ToDrop 1 (B p.1 p.2)) C A) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    hFlow Vₘ Vₛ Vᵦ → hFlow V₂' Vₘ Vₛ → hFlow Vₐ V₀' V₂' → hFlow W₀ W₁ W₂ →
    let W₀' := g1ConeDom V₀'
    let Wₘ := g1ConeDom Vₘ
    let W₀Big := g1ConeDom V₀
    let Wₛ := g1ConeDom Vₛ
    let W₂' := g1ConeDom V₂'
    (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
      g1ModEqOn W₂' f g → g1ModEqOn W₂' (MInv d f) (MInv d g)) →
    ∀ μ ∈ Ω, ∀ a ∈ D,
      let S := fun f => g2TangentEvol (B μ) (χ μ) (η μ) (lam μ) (J μ) f a
      let SI := g2TangentEvolInv (B μ) (χ μ) (η μ) (lam μ) (J μ) a
      (∀ f g, g1ModEqOn W₂' f g → g1ModEqOn W₀' (S f) (S g)) ∧
      (∀ d c f, g1ModIsAnalytic d W₂' f →
        g1ModEqOn W₀' (S (g1ModSmul c f)) (g1ModSmul c (S f))) ∧
      (∀ f g, g1ModEqOn Wₛ f g → g1ModEqOn Wₘ (S f) (S g)) ∧
      (∀ d f, g1ModIsAnalytic d W₀Big f → g1ModIsAnalytic d Wₛ (SI f)) ∧
      (∀ d f, g1ModIsAnalytic d Wₛ f →
        g1ModIsAnalytic d W₂' (SI (S f)) ∧ g1ModEqOn W₂' (SI (S f)) f) ∧
      (∀ d f, g1ModIsAnalytic d W₀Big f → g1ModEqOn Wₘ (S (SI f)) f) ∧
      (∀ d f g, g1ModIsAnalytic d Wₘ f → g1ModIsAnalytic d Wₘ g →
        g1ModEqOn Wₘ f g → g1ModEqOn W₂' (MInv d (SI f)) (MInv d (SI g))) := by
  intro U_B hFlow hSkew hBHol hBGe hχ hη hLam hJ hFlowBig hFlowMid hFlowSmall hFlowWide
    W₀' Wₘ W₀Big Wₛ W₂' hMILoc μ hμ a ha S SI
  let solve (A₀ A₁ A₂ : Set G1Q) (hf : hFlow A₀ A₁ A₂) :=
    hG2 E Ω D A₀ A₁ A₂ V_B rZ rΘ B χ η lam J hΩ hD hrZ hrΘ
      hSkew hBHol hBGe hf hχ hη hLam hJ
  obtain ⟨_,_,_,_,hBigInv,_,_⟩ := solve Vₘ Vₛ Vᵦ hFlowBig
  obtain ⟨hMidAn,_,_,hMidInv,hMidRound,_,hMidLoc⟩ := solve V₂' Vₘ Vₛ hFlowMid
  obtain ⟨_,hSmallLin,_,_,_,_,hSmallLoc⟩ := solve Vₐ V₀' V₂' hFlowSmall
  have hB := hFlowBig μ hμ
  have hM := hFlowMid μ hμ
  have hS := hFlowSmall μ hμ
  obtain ⟨_,_,_,_,_,hVᵦ,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hB
  obtain ⟨_,_,_,_,hVₘ,hVₛ,_,h₂'ₘ,hₘₛ,_,_,_,_,_,hMaps₁,hMaps₂,_,_,_,_⟩ := hM
  obtain ⟨_,_,_,_,_,hV₂',_,_,_,_,_,_,_,_,_,hMapsSmall,_,_,_,_⟩ := hS
  refine ⟨?_,fun d c f hf => (hSmallLin μ hμ a ha d c f f hf hf).2,?_,?_,?_,?_,?_⟩
  · intro f g he n p hp
    exact hSmallLoc μ hμ a ha V₂' f g hV₂' Subset.rfl he p hp (hMapsSmall a ha p.1 hp.1).1 n
  · intro f g he n p hp
    exact hMidLoc μ hμ a ha Vₛ f g hVₛ Subset.rfl he p hp (hMaps₂ a ha p.1 hp.1).1 n
  · intro d f hf
    exact (hBigInv μ hμ a ha d f (section_mono hVᵦ hVᵦ₀ hf)).1
  · intro d f hf
    exact ⟨hMidInv μ hμ a ha d _ ((hMidAn μ hμ d f hf).2.1 a ha).1,
      (hMidRound μ hμ a ha d f hf).2.1⟩
  · intro d f hf
    exact (hBigInv μ hμ a ha d f (section_mono hVᵦ hVᵦ₀ hf)).2.2
  · have hWW := hFlowWide μ hμ
    have hWWCopy := hWW
    obtain ⟨_,_,_,_,_,_,_,hW₀₁,hW₁₂,_,_,_,_,_,_,_,_,_,_,_⟩ := hWWCopy
    have hSW₂ := hVₛW₀.trans (hW₀₁.trans hW₁₂)
    exact reverse_volterra_locality hEngine hD hWW ha hVₘ (hₘₛ.trans hSW₂)
      (fun q hq => hVₛW₀ (hMaps₂ a ha q hq).1) ((h₂'ₘ.trans hₘₛ).trans hSW₂)
      (fun q hq => (hMaps₁ a ha q hq).2) MInv hMILoc (hMidInv μ hμ a ha)
end ExactVolterraBuffers

section EvolvedModuleGuard
/-- Combine the locality and linearity of the same Volterra evolution with
those of the given central comparison. The remaining action law is the
semilinearity of their literal composite along the operator path. -/
private theorem evolved_module_guard
    {U : Set F1PhasePt} {V_s V_t : Set G1Q}
    {φ ψ : F1ZSym → F1ZSym} {M : ℤ → G1ModForm → G1ModForm} {S : G1ModForm → G1ModForm} :
    let W_s := g1ConeDom V_s
    let W_t := g1ConeDom V_t
    H3BufGuard U W_s W_s φ M →
    (∀ f g, g1ModEqOn W_s f g → g1ModEqOn W_t (S f) (S g)) →
    (∀ d f, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_t (S f)) →
    (∀ d (c : ℂ) f g, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_s g →
      g1ModEqOn W_t (S (g1ModAdd f g)) (g1ModAdd (S f) (S g)) ∧
      g1ModEqOn W_t (S (g1ModSmul c f)) (g1ModSmul c (S f))) →
    (∀ m d P f, f1ZIsAnalytic m U P → g1ModIsAnalytic d W_s f →
      g1ModEqOn W_t (S (M (m+d) (g1Act m P f))) (g1Act m (ψ P) (S (M d f)))) →
    H3BufGuard U W_s W_t ψ (fun d f => S (M d f)) := by
  intro W_s W_t hM hLoc hAn hLin hSemi
  refine ⟨?_,fun d f hf => hAn d (M d f) (hM.2.1 d f hf),?_,?_,hSemi⟩
  · intro d f g hf hg he
    exact hLoc _ _ (hM.1 d f g hf hg he)
  · intro d f g hf hg r q hq
    have h1 := hLoc _ _ (hM.2.2.1 d f g hf hg) r q hq
    have h2 := hLin d (1 : ℂ) _ _ (hM.2.1 d f hf) (hM.2.1 d g hg)
    exact h1.trans (h2.1 r q hq)
  · intro d c f hf r q hq
    have h1 := hLoc _ _ (hM.2.2.2.1 d c f hf) r q hq
    have hMf := hM.2.1 d f hf
    have h2 := hLin d c _ _ hMf hMf
    exact h1.trans (h2.2 r q hq)
end EvolvedModuleGuard

section G1OnFixedVolterraFlow
open Set

/-- Restrict the actual G.2 formula for one fixed tangent generator
and one fixed coordinate flow. The initial G.1 comparison is composed
with that formula at its stated integer order. -/
private theorem g1_on_fixed_volterra_flow
    (hG2 : T_g_2c_evol_properties_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {D : Set ℂ} {V₀ V₁ V₂ V_B : Set G1Q} {rZ rΘ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    {N : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {ψ : ℂ → E → F1ZSym → F1ZSym}
    {M : ℤ → G1ModForm → G1ModForm}
    (hΩ : IsOpen Ω) (hD : Convex ℝ D) (hrZ : 0 < rZ) (hrΘ : 0 < rΘ) :
    let U_B := g1Tube V_B rZ rΘ
    let U₁ := g1Tube V₁ rZ rΘ
    let U₂ := g1Tube V₂ rZ rΘ
    let W₁ := g1ConeDom V₁
    let W₂ := g1ConeDom V₂
    (∀ μ ∈ Ω, ∀ a ∈ D, g2IsTangentSkewOp U_B (B μ a)) →
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1-(l : ℤ)) p.2.1 p.2.2)
      ((Ω ×ˢ D) ×ˢ U_B)) →
    (∀ (K_μ : Set E) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ Ω → IsCompact K_a → K_a ⊆ D → IsCompact K_U → K_U ⊆ U_B →
      ∃ C A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
        (fun p => f1ToDrop 1 (B p.1 p.2)) C A) →
    (∀ μ ∈ Ω, g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    H3BufGuard N W₂ W₂ φ M →
    (∀ μ ∈ Ω, ∀ m P, f1ZIsAnalytic m N P →
      f1ZIsAnalytic m U₂ (φ P) ∧
      (∀ a ∈ D, f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D ×ˢ U₁)) ∧
      f1ZEqOn U₁ (ψ 0 μ P) (φ P) ∧
      (∀ a ∈ D, ∀ l : ℕ, ∀ pt ∈ U₁,
        deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 m (B μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2)) →
    let S := fun μ a f => g2TangentEvol (B μ) (χ μ) (η μ) (lam μ) (J μ) f a
    ∀ μ ∈ Ω, ∀ a ∈ D, H3BufGuard N W₂ W₁ (ψ a μ) (fun d f => S μ a (M d f)) := by
  intro U_B U₁ U₂ W₁ W₂ hSkew hBHol hBGe hFlow hχ hη hLam hJ hM hRun S μ hμ a ha
  obtain ⟨hAn,hLin,_,_,_,hSemi,hLoc⟩ :=
    hG2 E Ω D V₀ V₁ V₂ V_B rZ rΘ B χ η lam J hΩ hD hrZ hrΘ
      hSkew hBHol hBGe hFlow hχ hη hLam hJ
  have hF := hFlow μ hμ
  obtain ⟨_,_,_,_,_,hO₂,_,_,_,_,_,_,_,_,_,hMap,_,_,_,_⟩ := hF
  have hEq (f g : G1ModForm) (he : g1ModEqOn W₂ f g) :
      g1ModEqOn W₁ (S μ a f) (S μ a g) :=
    fun r pt hp => hLoc μ hμ a ha V₂ f g hO₂ Subset.rfl he pt hp (hMap a ha pt.1 hp.1).1 r
  refine evolved_module_guard hM hEq
    (fun d f hf => ((hAn μ hμ d f hf).2.1 a ha).1) (hLin μ hμ a ha) ?_
  intro m d P f hP hf
  obtain ⟨hφP,hψP,hψFam,hZero,hDiff⟩ := hRun μ hμ m P hP
  have h1 := hEq _ _ (hM.2.2.2.2 m d P f hP hf)
  have h2 := hSemi μ hμ m d (φ P) (fun u _ => ψ u μ P) (M d f)
    hφP (hM.2.1 d f hf) hψP hψFam hZero hDiff a ha
  exact fun r pt hp => (h1 r pt hp).trans (h2 r pt hp)
end G1OnFixedVolterraFlow

section PresentedGuardedModule
open Set
open scoped Matrix
private lemma angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,angular_eta]

private lemma from_form_eq {d : ℤ} {V : Set G1Q} {m n : G1ModForm}
    (h : g1ModEqOn (g1ConeDom V) m n) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d m) (opModOfH3Form d n) := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,ite_eq_left hk]
    exact h (d-k).toNat (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
  · simp [opModOfH3Form,hk]

private lemma h4b2b_opModToH3Set_eq (V : Set H3ModQ) :
    opModToH3Set {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} = h3ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h3ConeDom,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModToH3Form_ofH3Form (d : ℤ) (f : H3ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext r q t
  simp [opModToH3Form, opModOfH3Form, show d - (r : ℤ) ≤ d by omega,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModOfH3Form_analytic (d : ℤ) (V : Set H3ModQ) (f : H3ModForm)
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      (opModOfH3Form d f) := by
  refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ d by omega], ?_⟩
  rw [h4b2b_opModToH3Set_eq, h4b2b_opModToH3Form_ofH3Form]; exact hf

private lemma section_analytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (hv : opModIsAnalytic d W v) (hEq : opModEqOn W v w) :
    opModIsAnalytic d W w := by
  have hEqH : ∀ r, Set.EqOn (h3ModPiece (opModToH3Form d v) r) (h3ModPiece (opModToH3Form d w) r)
      (opModToH3Set W) := fun r qt hqt => hEq (d - r) _ hqt
  refine ⟨fun k hk pt hpt => by rw [← hEq k pt hpt]; exact hv.1 k hk pt hpt,
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨(hv.2.2.2.2.1 r).1.congr hv.2.1 (fun qt hqt => hEqH r hqt),
      fun qt hqt c hc => by
        rw [← hEqH r (hv.2.2.1 qt hqt c hc), ← hEqH r hqt]
        exact (hv.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hK hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      change ‖h3ModPiece (opModToH3Form d w) r qt‖ ≤ _
      rw [← hEqH r (hKW hqt)]
      exact hbd r qt hqt⟩

private lemma to_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have h' := h.2
  change h3ModIsAnalytic d
    (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h'
  rw [h4b2b_opModToH3Set_eq] at h'
  exact h'

private theorem to_form_eq {d : ℤ} {V : Set G1Q} {m n : OpModSec}
    (h : opModEqOn (h1SymbolCone V) m n) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d m) (opModToH3Form d n) :=
  fun r p hp => h (d - r) _ ((model_cone V p).2 hp)

private theorem present_add (d : ℤ) (f g : G1ModForm) :
    opModOfH3Form d (g1ModAdd f g) = opModAdd (opModOfH3Form d f) (opModOfH3Form d g) := by
  funext k q t
  by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModAdd, g1ModAdd, hk]

private theorem present_smul (d : ℤ) (c : ℂ) (f : G1ModForm) :
    opModOfH3Form d (g1ModSmul c f) = opModSmul c (opModOfH3Form d f) := by
  funext k q t
  by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModSmul, g1ModSmul, hk]

private theorem op_cone_open {V : Set G1Q} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd)).inter (isOpen_ne.preimage continuous_snd)

private theorem project_action (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set G1Q} {r s : ℝ} (hV : IsOpen V) (hr : 0 < r) (hs : 0 < s)
    (m d : ℤ) (P : F1ZSym) (v : OpModSec)
    (hP : f1ZIsAnalytic m (g1Tube V r s) P) (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModEqOn (h1SymbolCone V) (h4GermStdModAct P v)
      (opModOfH3Form (m + d) (g1Act m P (opModToH3Form d v))) :=
  hH4.1.2.2 V r s (h1SymbolCone V) m d P v hV hr hs (op_cone_open hV)
    (fun _ hp => ⟨hp.2,hp.1⟩) hP hv

/-- The integer presentation of a comparison induces the guarded G.1
semilinearity used for G.3, at precisely the same analytic orders. -/
private theorem presented_guarded_module
    (hG1 : T_g_1_local_model_v1) (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Vsrc Vtgt : Set G1Q} {rs ss rt st : ℝ}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {F : OpModSec → OpModSec}
    (hsrc : IsOpen Vsrc) (htgt : IsOpen Vtgt)
    (hrs : 0 < rs) (hss : 0 < ss) (hrt : 0 < rt) (hst : 0 < st)
    (hφ : f1IsLocalOpMap (g1Tube Vsrc rs ss) (g1Tube Vtgt rt st) φ E)
    (hF : h4IsOpModSemiOn (g1Tube Vsrc rs ss) (h1SymbolCone Vsrc) (h1SymbolCone Vtgt)
      h4GermStdModAct h4GermStdModAct φ F) :
    H3BufGuard (g1Tube Vsrc rs ss) (g1ConeDom Vsrc) (g1ConeDom Vtgt) φ
      (fun d f => opModToH3Form d (F (opModOfH3Form d f))) := by
  have hAn := fun d f hf => h4b2b_opModOfH3Form_analytic d Vsrc f hf
  refine ⟨?_,fun d f hf => to_analytic (hF.2.2.2.1 d _ (hAn d f hf)),?_,?_,?_⟩
  · intro d f g hf hg hfg
    exact to_form_eq (hF.1 d _ _ (hAn d f hf) (hAn d g hg) (from_form_eq hfg))
  · intro d f g hf hg
    dsimp only
    rw [present_add]
    exact to_form_eq (hF.2.1 d _ _ (hAn d f hf) (hAn d g hg))
  · intro d c f hf
    dsimp only
    rw [present_smul]
    exact to_form_eq (hF.2.2.1 d c _ (hAn d f hf))
  · intro m d P f hP hf
    let v := opModOfH3Form d f
    have hv := hAn d f hf
    have hvc := (hG1.2.2.2.1 Vsrc rs ss hsrc hrs hss).1 m d P f hP hf
    have hP' := (hφ.2.2.2.2.1 m P hP).1
    have hLeft := project_action hH4 hsrc hrs hss m d P v hP hv
    have hRight := project_action hH4 htgt hrt hst m d (φ P) (F v) hP' (hF.2.2.2.1 d v hv)
    rw [h4b2b_opModToH3Form_ofH3Form] at hLeft
    have hActAn := h4b2b_opModOfH3Form_analytic (m+d) Vsrc (g1Act m P f) hvc
    have hAct' : opModIsAnalytic (m+d) (h1SymbolCone Vsrc) (h4GermStdModAct P v) := by
      -- Analyticity transfers under equality of all local coefficients.
      exact section_analytic_congr hActAn (fun k p hp => (hLeft k p hp).symm)
    have hEq := hF.1 (m+d) _ _ hAct' hActAn hLeft
    have hSemi := hF.2.2.2.2 m d P v hP hv
    have hOut := to_form_eq (d := m+d)
      (fun k p hp => (hEq k p hp).symm.trans ((hSemi k p hp).trans (hRight k p hp)))
    simpa only [h4b2b_opModToH3Form_ofH3Form] using hOut

/-- Read the same guarded edge from a source operator domain containing the input cone tube. -/
private theorem presented_guarded_module_on_larger_symbol_source
    (hG1 : T_g_1_local_model_v1) (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {N : Set F1PhasePt} {Vsrc Vtgt : Set G1Q} {rs ss rt st : ℝ}
    {φ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    (hsrc : IsOpen Vsrc) (htgt : IsOpen Vtgt)
    (hrs : 0 < rs) (hss : 0 < ss) (hrt : 0 < rt) (hst : 0 < st)
    (hTube : IsOpen (g1Tube Vsrc rs ss) ∧ f1IsConic (g1Tube Vsrc rs ss))
    (hIn : g1Tube Vsrc rs ss ⊆ N)
    (hφ : ∀ m P, f1ZIsAnalytic m N P → f1ZIsAnalytic m (g1Tube Vtgt rt st) (φ P))
    (hF : h4IsOpModSemiOn N (h1SymbolCone Vsrc) (h1SymbolCone Vtgt)
      h4GermStdModAct h4GermStdModAct φ F) :
    H3BufGuard N (g1ConeDom Vsrc) (g1ConeDom Vtgt) φ
      (fun d f => opModToH3Form d (F (opModOfH3Form d f))) := by
  have hAn := fun d f hf => h4b2b_opModOfH3Form_analytic d Vsrc f hf
  refine ⟨?_,fun d f hf => to_analytic (hF.2.2.2.1 d _ (hAn d f hf)),?_,?_,?_⟩
  · intro d f g hf hg hfg
    exact to_form_eq (hF.1 d _ _ (hAn d f hf) (hAn d g hg) (from_form_eq hfg))
  · intro d f g hf hg
    dsimp only
    rw [present_add]
    exact to_form_eq (hF.2.1 d _ _ (hAn d f hf) (hAn d g hg))
  · intro d c f hf
    dsimp only
    rw [present_smul]
    exact to_form_eq (hF.2.2.1 d c _ (hAn d f hf))
  · intro m d P f hP hf
    let v := opModOfH3Form d f
    have hv := hAn d f hf
    have hPsrc : f1ZIsAnalytic m (g1Tube Vsrc rs ss) P :=
      ⟨fun k hk p hp => hP.1 k hk p (hIn hp),hTube.1,hTube.2,
        fun r => ⟨(hP.2.2.2.1 r).1.mono hIn,fun p hp => (hP.2.2.2.1 r).2 p (hIn hp)⟩,
        fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hIn)⟩
    have hvc := (hG1.2.2.2.1 Vsrc rs ss hsrc hrs hss).1 m d P f hPsrc hf
    have hP' := hφ m P hP
    have hLeft := project_action hH4 hsrc hrs hss m d P v hPsrc hv
    have hRight := project_action hH4 htgt hrt hst m d (φ P) (F v) hP' (hF.2.2.2.1 d v hv)
    rw [h4b2b_opModToH3Form_ofH3Form] at hLeft
    have hActAn := h4b2b_opModOfH3Form_analytic (m+d) Vsrc (g1Act m P f) hvc
    have hAct' : opModIsAnalytic (m+d) (h1SymbolCone Vsrc) (h4GermStdModAct P v) := by
      -- Analyticity transfers under equality of all local coefficients.
      exact section_analytic_congr hActAn (fun k p hp => (hLeft k p hp).symm)
    have hEq := hF.1 (m+d) _ _ hAct' hActAn hLeft
    have hSemi := hF.2.2.2.2 m d P v hP hv
    have hOut := to_form_eq (d := m+d)
      (fun k p hp => (hEq k p hp).symm.trans ((hSemi k p hp).trans (hRight k p hp)))
    simpa only [h4b2b_opModToH3Form_ofH3Form] using hOut


/-- Read the exact coefficients of a certified presentation on its
analytic cone. The integer order is the one used in the presentation. -/
private theorem read_presented_g1_section {V : Set G1Q} {d : ℤ} {v : OpModSec} {f : G1ModForm}
    (h : opModEqOn (h1SymbolCone V) v (opModOfH3Form d f)) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d v) f := by
  simpa only [h4b2b_opModToH3Form_ofH3Form] using to_form_eq (d := d) h

/-- Convert a G.1 form on its cone to the corresponding integer section. -/
private theorem presented_g1_analytic {V : Set G1Q} {d : ℤ} {f : G1ModForm}
    (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    opModIsAnalytic d (h1SymbolCone V) (opModOfH3Form d f) :=
  h4b2b_opModOfH3Form_analytic d V f h
end PresentedGuardedModule

section PrescribedGeometricG2Windows
open Set Metric

private theorem uniform_window
    {E : Type} [TopologicalSpace E] {μ₀ : E} {Ω : Set E} {D C : Set ℂ} {V : Set G1Q}
    {F : E → ℂ → G1Q → G1Q} {r s : ℝ}
    (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ Ω) (hD : IsOpen D) (hC : IsCompact C) (hCD : C ⊆ D)
    (hV : IsOpen V) (hRV : closedBall (0 : G1Q) r ⊆ V) (hrs : r < s)
    (hF : ContinuousOn (fun p : E × ℂ × G1Q => F p.1 p.2.1 p.2.2) (Ω ×ˢ D ×ˢ V))
    (hFix : ∀ t ∈ C, ∀ q ∈ closedBall (0 : G1Q) r, F μ₀ t q = q) :
    ∃ Ω' : Set E, IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      ∀ t ∈ C, ∀ μ ∈ Ω', MapsTo (F μ t) (closedBall 0 r) (ball 0 s) := by
  let H := (Ω ×ˢ D ×ˢ V) ∩ (fun p : E × ℂ × G1Q => F p.1 p.2.1 p.2.2) ⁻¹' ball 0 s
  have hH : IsOpen H := hF.isOpen_inter_preimage (hΩ.prod (hD.prod hV)) isOpen_ball
  have hSeed : ({μ₀} : Set E) ×ˢ C ×ˢ closedBall (0 : G1Q) r ⊆ H := by
    rintro ⟨μ,t,q⟩ ⟨hμ,ht,hq⟩
    have hm : μ = μ₀ := mem_singleton_iff.mp hμ
    subst μ
    refine ⟨⟨hμ₀,hCD ht,hRV hq⟩,?_⟩
    change F μ₀ t q ∈ ball (0 : G1Q) s
    rw [hFix t ht q hq]
    exact closedBall_subset_ball hrs hq
  obtain ⟨Ω',R,hΩ',_,hΩ'0,hR,hH'⟩ :=
    generalized_tube_lemma isCompact_singleton (hC.prod (isCompact_closedBall _ _)) hH hSeed
  refine ⟨Ω' ∩ Ω,hΩ'.inter hΩ,⟨hΩ'0 rfl,hμ₀⟩,inter_subset_right,?_⟩
  intro t ht μ hμ q hq
  have htq : (t,q) ∈ R := hR ⟨ht,hq⟩
  have hHit : (μ,t,q) ∈ H := hH' ⟨hμ.1,htq⟩
  exact hHit.2

/-- Restrict the same tangent flow to prescribed strictly nested angular
balls. The entire smaller time disk is kept, and all flow functions and
the tangent generator are unchanged. -/
private theorem prescribed_geometric_g2_windows
    {E : Type} [TopologicalSpace E] {μ₀ : E} {Ω : Set E}
    {V₀ V₁ V₂ V_B : Set G1Q} {R r c₀ c₁ c₂ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    (hΩ : IsOpen Ω) (hμ₀ : μ₀ ∈ Ω) (hr : 0 < r) (hrR : r < R)
    (hc₀₁ : c₀ < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : closedBall (0 : G1Q) c₂ ⊆ V₂) :
    let D := ball (0 : ℂ) R
    let D' := ball (0 : ℂ) r
    (∀ μ ∈ Ω, g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)) →
    ContinuousOn (fun p : E × ℂ × G1Q => χ p.1 p.2.1 p.2.2) (Ω ×ˢ D ×ˢ V_B) →
    ContinuousOn (fun p : E × ℂ × G1Q => η p.1 p.2.1 p.2.2) (Ω ×ˢ D ×ˢ V_B) →
    (∀ t ∈ closedBall (0 : ℂ) r, ∀ q ∈ V₂, χ μ₀ t q = χ μ₀ 0 q) →
    ∃ Ω' : Set E, IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      ∀ μ ∈ Ω', g2IsTangentConeFlow D' (ball 0 c₀) (ball 0 c₁) (ball 0 c₂) V_B
        (B μ) (χ μ) (η μ) (lam μ) (J μ) := by
  intro D D' hFlow hχ hη hFix
  have hCD : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball hrR
  have hD'D : D' ⊆ D := ball_subset_ball hrR.le
  have hVBo : IsOpen V_B := (hFlow μ₀ hμ₀).2.2.2.2.2.2.1
  have h₂B : V₂ ⊆ V_B := (hFlow μ₀ hμ₀).2.2.2.2.2.2.2.2.2.1
  have hA (s : ℝ) (hs : s ≤ c₂) : closedBall (0 : G1Q) s ⊆ V₂ :=
    (closedBall_subset_closedBall hs).trans hc₂
  have hFixed (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) r) (q : G1Q) (hq : q ∈ V₂) :
      χ μ₀ a q = q ∧ η μ₀ a q = q := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRound,_,hInit,_⟩ := hFlow μ₀ hμ₀
    have h1 := (hFix a ha q hq).trans (hInit q (h₂B hq)).1
    have h2 := (hRound a (hCD ha) q hq).2.2.1
    rw [h1] at h2
    exact ⟨h1,h2⟩
  have h01 := hA c₀ (hc₀₁.le.trans hc₁₂.le)
  have h12 := hA c₁ hc₁₂.le
  have hRunχ {s t : ℝ} (hst : s < t) (h : closedBall (0 : G1Q) s ⊆ V₂) :=
    uniform_window hΩ hμ₀ isOpen_ball (isCompact_closedBall _ _) hCD hVBo (h.trans h₂B) hst hχ
      (fun a ha q hq => (hFixed a ha q (h hq)).1)
  have hRunη {s t : ℝ} (hst : s < t) (h : closedBall (0 : G1Q) s ⊆ V₂) :=
    uniform_window hΩ hμ₀ isOpen_ball (isCompact_closedBall _ _) hCD hVBo (h.trans h₂B) hst hη
      (fun a ha q hq => (hFixed a ha q (h hq)).2)
  obtain ⟨O₁,hO₁,hμ₁,hS₁,hχ01⟩ := hRunχ hc₀₁ h01
  obtain ⟨O₂,hO₂,hμ₂,_,hη01⟩ := hRunη hc₀₁ h01
  obtain ⟨O₃,hO₃,hμ₃,_,hχ12⟩ := hRunχ hc₁₂ h12
  obtain ⟨O₄,hO₄,hμ₄,_,hη12⟩ := hRunη hc₁₂ h12
  refine ⟨O₁ ∩ O₂ ∩ O₃ ∩ O₄,((hO₁.inter hO₂).inter hO₃).inter hO₄,
    ⟨⟨⟨hμ₁,hμ₂⟩,hμ₃⟩,hμ₄⟩,fun _ h => hS₁ h.1.1.1,?_⟩
  intro μ hμ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hχA,hηA,hLamA,hJA,_,_,hRound,hNz,hInit,hPDE⟩ :=
    hFlow μ (hS₁ hμ.1.1.1)
  have hV₂' : ball (0 : G1Q) c₂ ⊆ V₂ := ball_subset_closedBall.trans hc₂
  refine ⟨isOpen_ball,mem_ball_self hr,?_,isOpen_ball,isOpen_ball,isOpen_ball,hVBo,
    ball_subset_ball hc₀₁.le,ball_subset_ball hc₁₂.le,hV₂'.trans h₂B,
    fun i => (hχA i).mono (prod_mono hD'D Subset.rfl),
    fun i => (hηA i).mono (prod_mono hD'D Subset.rfl),
    hLamA.mono (prod_mono hD'D Subset.rfl),hJA.mono (prod_mono hD'D Subset.rfl),
    ?_,?_,fun a ha q hq => hRound a (hD'D ha) q (hV₂' hq),
    fun a ha => hNz a (hD'D ha),hInit,fun a ha => hPDE a (hD'D ha)⟩
  · intro a ha s hs
    have ha' : ‖a‖ < r := by simpa only [D',mem_ball,dist_zero_right] using ha
    rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg a) hs.2).trans_lt ha'
  · intro a ha q hq
    exact ⟨hχ01 a (ball_subset_closedBall ha) μ hμ.1.1.1 (ball_subset_closedBall hq),
      hη01 a (ball_subset_closedBall ha) μ hμ.1.1.2 (ball_subset_closedBall hq)⟩
  · intro a ha q hq
    exact ⟨hχ12 a (ball_subset_closedBall ha) μ hμ.1.2 (ball_subset_closedBall hq),
      hη12 a (ball_subset_closedBall ha) μ hμ.2 (ball_subset_closedBall hq)⟩
end PrescribedGeometricG2Windows

theorem S_h_3_fixed_volterra_and_g1_buffers_v1_v1
    (hG2 : T_g_2c_evol_properties_v1)
    (hEngine : T_g_2b_inter_engine_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_3_fixed_volterra_and_g1_buffers_v1 :=
  ⟨fun MInv hΩ hD hrZ hrΘ hVᵦ₀ hVₛW₀ =>
      exact_volterra_buffers hG2 hEngine MInv hΩ hD hrZ hrΘ hVᵦ₀ hVₛW₀,
   fun hΩ hD hrZ hrΘ =>
      g1_on_fixed_volterra_flow hG2 hΩ hD hrZ hrΘ,
   fun hsrc htgt hrs hss hrt hst hTube hIn hφ hF =>
      presented_guarded_module_on_larger_symbol_source hG1 hH4 hsrc htgt hrs hss hrt hst hTube hIn hφ hF,
   fun hΩ hμ₀ hr hrR hc₀₁ hc₁₂ hc₂ =>
      prescribed_geometric_g2_windows hΩ hμ₀ hr hrR hc₀₁ hc₁₂ hc₂⟩

end ProjectiveTwistorEinsteinGerms.Cards
