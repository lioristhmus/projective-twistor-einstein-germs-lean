module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_effective_scaling_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/- Scalar bounds as in the proof of relative cone framing. On each
compact parameter set only the prefactor in the estimate changes. -/
private theorem local_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]
        ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem joint_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v : E → OpModSec} {c : E → ℂ}
    (hc : AnalyticOnNhd ℂ c Ω) (hv : h4JointModuleFamilyV1 Ω V d v) :
    h4JointModuleFamilyV1 Ω V d (fun μ => opModSmul (c μ) (v μ)) := by
  refine ⟨fun μ hμ => local_smul (c μ) (hv.1 μ hμ),?_,?_⟩
  · intro r x hx
    exact ((hc x.1 hx.1).comp analyticAt_fst).mul (hv.2.1 r x hx)
  · intro K W hKc hK hWc hW
    obtain ⟨L,hL⟩ := hKc.exists_bound_of_continuousOn (hc.continuousOn.mono hK)
    obtain ⟨M,A,hM,hA,hvbd⟩ := hv.2.2 K W hKc hK hWc hW
    let L' := max L 0
    have hL' : 0 ≤ L' := le_max_right _ _
    have hLM := mul_nonneg hL' hM
    refine ⟨L' * M,A,hLM,hA,fun μ hμ => ⟨hLM,hA,?_⟩⟩
    intro r z hz
    have hb := (hvbd μ hμ).2.2 r z hz
    change ‖c μ * opModToH3Form d (v μ) r z.1 z.2‖ ≤ L' * M * A ^ r * (r.factorial : ℝ)
    rw [norm_mul]
    calc
      _ ≤ L' * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul ((hL μ hμ).trans (le_max_left _ _)) hb (norm_nonneg _) hL'
      _ = _ := by ring

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma parent_jets (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (v μ) (w μ)) :
    ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom V, h5JetEq n y
      (fun x : E × H3ModPt => opModToH3Form d (v x.1) r x.2.1 x.2.2)
      (fun x => opModToH3Form d (w x.1) r x.2.1 x.2.2) := by
  have ho : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  intro r n y hy
  apply (jets (E × H3ModPt) ℂ ℂ).2.1 n y _ _ (hv.2.1 r y hy)
  filter_upwards [(hΩ.prod ho).mem_nhds hy] with z hz
  have hp : ((z.2.1 0,z.2.1 1),z.2.2) ∈ h1SymbolCone V := by
    change (![z.2.1 0,z.2.1 1] : H3ModQ) ∈ V ∧ z.2.2 ≠ 0
    rw [h4c2_vec2_eta]
    exact hz.2
  exact he _ hz.1 (d - (r : ℤ)) _ hp

private theorem chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  constructor
  · intro hp
    exact ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, ((hStd.1 i).2 p hp).1⟩

/- Restrict the very maps supplied by the physical window. The cone
identity uses conicity of the physical domain, including exclusion of zero. -/
private theorem scaled_pair {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {p : D × MPt} {i : ι}
    {a : H3JointVertexV5 (D × MPt)} {F : H3FibreWindowV5}
    {V : Set H3ModQ} {b : ℂ} (hb : b ≠ 0) (hV : IsOpen V)
    (hStd : OpIsLocallyStandardModuleAtV2 (O p.1) p.2)
    (hfit : H3FibreWindowFitsV5 O p i a F) (hsub : V ⊆ F.V) :
    let W := h1SymbolCone V
    let R := fun v => opModSmul b (F.read v)
    let B := fun v => opModSmul b⁻¹ (F.back v)
    ∀ d v, opModIsAnalytic d W v →
      opModIsAnalytic d W (R v) ∧ opModIsAnalytic d W (B v) ∧
      opModEqOn W (B (R v)) v ∧ opModEqOn W (R (B v)) v := by
  obtain ⟨_,_,_,_,_,hChosen⟩ := hfit
  obtain ⟨_,_,_,_,_,hDom,_,_,_,_,_,_,hLoc⟩ := hChosen
  have hSmall := hLoc V hV hsub
  rw [← chosen_cone_module_eq hStd (fun y hy => hDom y (hsub hy))] at hSmall
  obtain ⟨_,_,hlin,hanalytic,hinv,_⟩ := hSmall
  intro W R B d v hv
  obtain ⟨hr,hb'⟩ := hanalytic d v hv
  obtain ⟨hl,hu⟩ := hinv d v hv
  refine ⟨local_smul _ hr,local_smul _ hb',?_,?_⟩
  · intro k z hz
    change b⁻¹ * F.back (opModSmul b (F.read v)) k z.1 z.2 = _
    rw [(hlin d b _ hr).2 k z hz]
    change b⁻¹ * (b * F.back (F.read v) k z.1 z.2) = _
    rw [← mul_assoc,inv_mul_cancel₀ hb,one_mul,hl k z hz]
  · intro k z hz
    change b * F.read (opModSmul b⁻¹ (F.back v)) k z.1 z.2 = _
    rw [(hlin d b⁻¹ _ hb').1 k z hz]
    change b * (b⁻¹ * F.read (F.back v) k z.1 z.2) = _
    rw [← mul_assoc,mul_inv_cancel₀ hb,one_mul,hu k z hz]

/-- Apply the compact scalar estimates in each direction and pass the
actual inverse identities on the open product to all mixed jets. -/
theorem S_h_3_effective_scaling_v5_v1 (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_3_effective_scaling_v5 := by
  intro E D ι _ _ _ _ O p i a F Ω V b W R B hΩ hV hb hn hStd hF
  have pair s (hs : s ∈ Ω) := scaled_pair (hn s hs) hV (hStd s hs)
    (hF s hs).1 (hF s hs).2
  refine ⟨pair,?_⟩
  intro joint d v hv
  have hi : AnalyticOnNhd ℂ (fun s => (b s)⁻¹) Ω :=
    fun s hs => (hb s hs).inv (hn s hs)
  have forward : h4JointModuleFamilyV1 Ω V d (fun s => R s (v s)) :=
    joint_smul hb (joint d v hv).1
  have backward : h4JointModuleFamilyV1 Ω V d (fun s => B s (v s)) :=
    joint_smul hi (joint d v hv).2
  have left := joint_smul hi (joint d _ forward).2
  have right := joint_smul hb (joint d _ backward).1
  refine ⟨forward,backward,left,right,?_⟩
  intro r n y hy
  have eqs s (hs : s ∈ Ω) := (pair s hs d _ (hv.1 s hs)).2.2
  exact ⟨(jets (E × H3ModPt) ℂ ℂ).2.1 n y _ _ (forward.2.1 r y hy) Filter.EventuallyEq.rfl,
    (jets (E × H3ModPt) ℂ ℂ).2.1 n y _ _ (backward.2.1 r y hy) Filter.EventuallyEq.rfl,
    parent_jets jets hΩ hV left (fun s hs => (eqs s hs).1) r n y hy,
    parent_jets jets hΩ hV right (fun s hs => (eqs s hs).2) r n y hy⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
