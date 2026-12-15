module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_cross_axis_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_contact_chart_pair_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_hom_v6
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Matrix Topology

private lemma axis {V : Set H3ModQ} {z t : ℝ} {v : H3ModQ}
    (hv : v ∈ V) (hz : 0 < z) (ht : 0 < t) :
    ((![0,v 0,v 1], ![1,0,0]) : F1PhasePt) ∈ h3Tube V z t := by
  have he : (![v 0,v 1] : H3ModQ) = v := by funext i; fin_cases i <;> rfl
  refine ⟨one_ne_zero,?_,by simpa using hz,by simpa using ht,by simpa using ht⟩
  change (![v 0,v 1] : H3ModQ) ∈ V
  rwa [he]

private lemma scaling (z : P9Pt) (u t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase z u = ((f1ContactToPhase z t).1, (u / t) • (f1ContactToPhase z t).2) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,div_mul_cancel₀ _ ht]

private lemma proj (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

/-- On the second sector the actual output momentum is nonzero.
Dividing its zeroth component by the scale of the second sky therefore
matches the full cotangent vector, with no choice of a new lift. -/
private lemma matchSky (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (x z : F1PhasePt)
    (y y' : P9Pt) (u t : ℂ) (hu : u ≠ 0) (ht : t ≠ 0)
    (hx : x = f1ContactToPhase y u) (hz : z = f1ContactToPhase y' t)
    (he : Φ y = y') (hs : f1ContactSymplect Φ c x ∈ f1ConicSector) :
    ∃ l : ℂ, l ≠ 0 ∧ f1ContactSymplect Φ c x = (z.1,l • z.2) := by
  have h : f1ContactSymplect Φ c x = f1ContactToPhase y' ((c y)⁻¹ * u) := by
    rw [hx]
    unfold f1ContactSymplect
    rw [proj y hu,he]
    rfl
  rw [h] at hs
  have hn : (c y)⁻¹ * u ≠ 0 := hs
  refine ⟨((c y)⁻¹ * u) / t,div_ne_zero hn ht,?_⟩
  rw [h,hz]
  exact scaling _ _ _ ht

/-- Quantize at the true contact point, restrict along the continuous
source axis into the inner window, and apply the mixed Hom construction
to these same representatives for every requested pair of neighbourhoods. -/
theorem S_h_4_cross_axis_v6_v1 (chart : T_h_4_contact_chart_pair_v6)
    (mixed : T_h_4_mixed_origin_hom_v6) : T_h_4_cross_axis_v6 := by
  intro D ι κ _ _ _ O O' i j a b p v χ χInv J ct cs Φ Ψ c ax w ya yb y g s
    ha hb pa pb va wb ach aci aj act acs nt ns root aΦ aΨ ac nc form invL invR sky
  obtain ⟨_,u,hu,hx⟩ := ha.axis p pa v va 1 one_ne_zero
  have hx' : a.f p (ax v) = f1ContactToPhase y u := hx
  have hs : a.f p (ax v) ∈ f1ConicSector := by rw [hx']; exact hu
  have hy : f1PhaseToContact (a.f p (ax v)) = y := by rw [hx',proj y hu]
  have localPair := chart p.1 (a.f p (ax v)) Φ Ψ c hs
  simp only [hy] at localPair
  obtain ⟨Δ,S₀,U₀,B,A,k,back,pd,ma,mb,subS,subU,edge,pair,cancel⟩ :=
    localPair aΦ aΨ ac nc form invL invR
  have hax : Continuous ax := by
    refine Continuous.prodMk (continuous_pi fun l => ?_) continuous_const
    fin_cases l
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
  have cf : ContinuousAt (fun r : (D × MPt) × H3ModQ => a.f r.1 (ax r.2)) (p,v) :=
    (ha.pair.analytic (p,ax v) ⟨pa,axis va ha.pos ha.slope⟩).continuousAt.comp
      (x := (p,v)) (f := fun r : (D × MPt) × H3ModQ => (r.1,ax r.2))
      (g := fun t : (D × MPt) × F1PhasePt => a.f t.1 t.2)
      (continuousAt_fst.prodMk (hax.continuousAt.comp (x := (p,v)) (f := Prod.snd) continuousAt_snd))
  have mΔ : ∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v), r.1.1 ∈ Δ :=
    continuousAt_fst (continuousAt_fst (pair.base.mem_nhds pd))
  have mA : ∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v), a.f r.1 (ax r.2) ∈ A :=
    cf (pair.first.mem_nhds ma)
  have mB : ∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v), χ r.1 r.2 ∈ b.V :=
    ach.continuousAt (hb.angles.mem_nhds wb)
  have mW : ∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v), r.1 ∈ a.W ∩ b.W :=
    continuousAt_fst ((ha.pair.base.inter hb.pair.base).mem_nhds ⟨pa,pb⟩)
  have mV : ∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v), r.2 ∈ a.V :=
    continuousAt_snd (ha.angles.mem_nhds va)
  have incidence : ∀ᶠ r : (D × MPt) × H3ModQ in 𝓝 (p,v),
      let z := b.f r.1 (ax (χ r.1 r.2))
      ∃ l : ℂ, l ≠ 0 ∧ g r.1.1 (a.f r.1 (ax r.2)) = (z.1,l • z.2) := by
    filter_upwards [mΔ,mA,mB,mW,mV,sky] with r rd ra rb rw' rv he
    obtain ⟨_,u',hu',hx₁⟩ := ha.axis r.1 rw'.1 r.2 rv 1 one_ne_zero
    obtain ⟨_,t,ht,hx₂⟩ := hb.axis r.1 rw'.2 (χ r.1 r.2) rb 1 one_ne_zero
    exact matchSky (Φ r.1.1) (c r.1.1) (a.f r.1 (ax r.2)) (b.f r.1 (ax (χ r.1 r.2)))
      (ya r.1 r.2) (yb r.1 (χ r.1 r.2)) u' t hu' ht hx₁ hx₂ he
      (subS (edge.revSub (edge.innerMaps r.1.1 rd ra)))
  refine ⟨Δ,S₀,U₀,B,A,k,back,pd,ma,mb,subS,subU,edge,pair,cancel,incidence,?_⟩
  intro L M hL hM
  refine mixed O O' i j a b Δ A B g s k back p v χ χInv J ct cs L M
    ha hb pair pa pb pd va wb ma mb ach aci aj act acs nt ns hL hM ?_
  filter_upwards [root,incidence] with r hr hi
  exact ⟨hr.1,hr.2.1,hr.2.2,hi⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
