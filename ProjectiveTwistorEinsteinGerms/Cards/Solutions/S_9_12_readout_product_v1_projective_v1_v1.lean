module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_readout_product_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

-- A standard spin patch is open even at points missing from another patch.
private theorem openSpin (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((charts.1 _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((charts.1 _ _ _ _ _ _).mpr ht').symm⟩

private theorem unpack (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem openRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) (V : Set H3ModQ) (ho : IsOpen V) :
    IsOpen ((fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V) := by
  let f := fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have eq : (fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V =
      skySpinChart a b '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q 0,q 1),show (![q 0,q 1] : H3ModQ) ∈ V by rw [unpack]; exact hq,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
  rw [eq]
  exact openSpin charts conv a b _ (ho.preimage hf)

private lemma samePatch {a b : Bool} {q w : H3ModQ}
    (h : P1P1Same a b (q 0,q 1) a b (w 0,w 1)) : q = w := by
  have eq {a : Bool} {x y : ℂ} (h : P1Same a x a y) : x = y := by
    rcases h with ⟨_,rfl⟩ | ⟨hn,_⟩
    · rfl
    · exact (hn rfl).elim
  have h₀ : q 0 = w 0 := eq h.1
  have h₁ : q 1 = w 1 := eq h.2
  exact (unpack q).symm.trans (by rw [h₀,h₁,unpack])

-- Freeze the two patches using the supplied roots. Pull the intersection
-- of the three parents and the image of Y₀ back along the moving angle.
-- On the resulting product uniqueness in each patch identifies the
-- witnesses supplied by the parents with the actual readings.
theorem S_9_12_readout_product_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) : T_9_12_readout_product_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a₁ Tin Rrad D₀' Λ O sites F B₀ P Q z
    Tag label s r B M ch Ω Tg Sg χ f g Δ D₃ idx old ray valid dom parent hparent
    i j k' Ω₀ X₀ Y₀ p₀ θ₀ qi qj hi hB hpB hΩ hpΩ hX hqi hY hqj hpi hpj hpk vi vj
  have hp : p₀ ∈ Ω i := vi.2.2.2.1
  refine ⟨hi.covers p₀ hp vi.2.2.2.2.1,?_⟩
  intro w₀ hw he N hN R hR
  let x := (p₀,w₀)
  let q := fun y : P × H3ModQ => χ i y.1 y.2
  let view := fun y : P × H3ModQ => (y.1,old p₀ i (q y))
  let A := R ∩ parent i ∩ parent j ∩ parent k'
  have hA : A ∈ 𝓝 (p₀,θ₀) :=
    inter_mem (inter_mem (inter_mem hR ((hparent i).1.mem_nhds hpi))
      ((hparent j).1.mem_nhds hpj)) ((hparent k').1.mem_nhds hpk)
  have same (t : Tag) (ht : z p₀ ∈ (ch t).Ω) :
      ∀ᶠ y in 𝓝 x, old y.1 t = old p₀ t := by
    have hz : Continuous (fun y : P × H3ModQ => z y.1) :=
      continuous_fst.prodMk continuous_const
    have hh := (hz.continuousAt (x := x)).eventually
      (F.modPatch_locally_constant (label t) (z p₀) ((ch t).root ht))
    filter_upwards [hh] with y hy
    change (Q y.1).modPatch (idx t) = (Q p₀).modPatch (idx t) at hy
    funext u
    unfold old
    rw [hy]
  have hc : ContinuousAt q x :=
    hi.cont.continuousAt ((hi.base.prod hi.target).mem_nhds ⟨hp,hw⟩)
  have ho : Continuous (old p₀ i) :=
    (charts.2.1 _ _).comp ((continuous_apply 0).prodMk (continuous_apply 1))
  have hv : Tendsto view (𝓝 x) (𝓝 (p₀,θ₀)) := by
    have h : ContinuousAt view x :=
      continuous_fst.continuousAt.prodMk (ho.continuousAt.comp hc)
    have e : view x = (p₀,θ₀) := Prod.ext rfl ((congrArg (old p₀ i) he).trans vi.1)
    exact e ▸ h.tendsto
  have hY' : IsOpen (old p₀ j '' Y₀) := openRead charts conv _ _ _ hY
  have ht : A ∩ (univ ×ˢ (old p₀ j '' Y₀)) ∈ 𝓝 (p₀,θ₀) :=
    inter_mem hA ((isOpen_univ.prod hY').mem_nhds ⟨mem_univ _,qj,hqj,vj.1⟩)
  have hb : Tendsto Prod.fst (𝓝 x) (𝓝 p₀) := continuous_fst.continuousAt
  have hw' : Tendsto Prod.snd (𝓝 x) (𝓝 w₀) := continuous_snd.continuousAt
  have hq : q x ∈ X₀ := by
    change χ i p₀ w₀ ∈ X₀
    rw [he]
    exact hqi
  let good := {y : P × H3ModQ | y ∈ N ∧ y.1 ∈ B₀ ∩ Ω₀ ∧ y.2 ∈ dom i X₀ y.1 ∧
    (y.1,old y.1 i (q y)) ∈ A ∧ old y.1 i (q y) ∈ old y.1 j '' Y₀}
  have hgood : good ∈ 𝓝 x := by
    filter_upwards [hN,hb.eventually ((hB.inter hΩ).mem_nhds ⟨hpB,hpΩ⟩),
      hw'.eventually (hi.target.mem_nhds hw),hc.eventually (hX.mem_nhds hq),
      same i vi.2.1,same j vj.2.1,hv.eventually ht] with y hn hbase htg hx ei ej hy
    refine ⟨hn,hbase,⟨htg,hx⟩,?_,?_⟩
    · rw [ei]
      exact hy.1
    · rw [ei,ej]
      exact hy.2.2
  obtain ⟨D,hD,Z,hZ,hsub⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨Δ',sD,oD,mD⟩ := mem_nhds_iff.mp hD
  obtain ⟨Z',sZ,oZ,mZ⟩ := mem_nhds_iff.mp hZ
  have all (p : P) (h₁ : p ∈ Δ') (w : H3ModQ) (h₂ : w ∈ Z') : (p,w) ∈ good :=
    hsub ⟨sD h₁,sZ h₂⟩
  refine ⟨Δ',Z',oD,mD,fun p h => (all p h w₀ mZ).2.1,oZ,mZ,
    fun y h => (all y.1 h.1 y.2 h.2).1,
    fun p h w hw => (all p h w hw).2.2.1,
    fun p h w hw => (all p h w hw).2.2.2.1,?_⟩
  intro p h w hw
  let θ := old p i (χ i p w)
  have ha : (p,θ) ∈ A := (all p h w hw).2.2.2.1
  obtain ⟨u,hu⟩ := (hparent i).2 (p,θ) ha.1.1.2
  obtain ⟨v,hv⟩ := (hparent j).2 (p,θ) ha.1.2
  obtain ⟨r',hr',er⟩ := (all p h w hw).2.2.2.2
  have inj (t : Tag) : Function.Injective (old p t) := by
    intro a b hab
    let σ := (Q p).modPatch (idx t)
    exact samePatch ((charts.1 σ.1 σ.2 (a 0,a 1) σ.1 σ.2 (b 0,b 1)).mp hab)
  have eu : u = χ i p w := inj i hu.1
  have ev : v = r' := inj j (hv.1.trans er.symm)
  subst u
  subst v
  exact ⟨hu,r',hr',hv,(hparent k').2 (p,θ) ha.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
