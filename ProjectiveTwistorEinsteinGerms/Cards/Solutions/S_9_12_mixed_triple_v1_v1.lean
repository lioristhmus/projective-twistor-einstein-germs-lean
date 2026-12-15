module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_triple_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_standard_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Matrix Topology

private theorem vec_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private theorem conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

private theorem cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext p
  change ((![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ p.1 ∈ V ∧ p.2 ≠ 0
  rw [vec_eta]

-- Restrict before applying the inverse on the actual, moving image.
private theorem fibre_mono {V Z : Set H3ModQ} {d : ℤ} {v : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v) (hZ : IsOpen Z) (hz : Z ⊆ V) :
    opModIsAnalytic d (h1SymbolCone Z) v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  obtain ⟨hf,ha⟩ := hv
  refine ⟨fun k hk p hp => hf k hk p ⟨hz hp.1,hp.2⟩,?_⟩
  rw [cone_eq] at ha ⊢
  exact ⟨hZ.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(ha.2.2.2.1 r).1.mono hs,fun p hp => (ha.2.2.2.1 r).2 p (hs hp)⟩,
    fun K hK hk => ha.2.2.2.2 K hK (hk.trans hs)⟩

-- Coefficients above the filtration degree vanish on the entire open product.
-- An alternative representative needs no separate regularity assumption.
private theorem readJets (jet : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Δ : Set E} {Z V : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z) (hzv : Z ⊆ V)
    (hv : h4JointModuleFamilyV1 Δ V d v)
    (u : E → OpModSec) (he : ∀ μ ∈ Δ, opModEqOn (h1SymbolCone Z) (u μ) (v μ)) :
    ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n p (fun x => u x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n p hp
  have heq : (fun x : E × H3ModPt => u x.1 a (x.2.1 0,x.2.1 1) x.2.2) =ᶠ[𝓝 p]
      (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2) :=
    Filter.eventually_of_mem (ho.mem_nhds hp) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2)
  refine (jet (E × H3ModPt) ℂ ℂ).2.1 n p _ _ (AnalyticAt.congr ?_ heq.symm) heq
  by_cases ha : d < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hp) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt (hzv hx.2.1) hx.2.2)).symm)
  · have e : a = d - ((d - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (d - a).toNat p ⟨hp.1,hzv hp.2.1,hp.2.2⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
/-- First choose the tubes. Apply the moving-angle Hom construction to
their operators and restrict the mark to the same parameter domain.
Use the inverse laws on each actual angular image before taking jets. -/
theorem S_9_12_mixed_triple_v1_v1
    (tubes : T_9_12_mixed_tubes_v1)
    (hom : T_9_12_mixed_standard_hom_v1)
    (jet : T_h_5_finite_analytic_jets_v1) :
    T_9_12_mixed_triple_v1 := by
  intro E _ _ _ μ₀ q₀ χ η R lam Ω₀ Xt Xs Vi Vj ai bi aj bj Bi Bj B Ni Li Wi Nj Lj Wj P U V W
    i iInv j jInv Φ Ψ ki kiInv kj kjInv A A' m r₀ T₀ S₀ G H K K' localForm
    o₀ p₀ ot₀ qt₀ os₀ rs₀ aχ aη aR aLam left det
    oi qi pai pbi pi₀ I ia ib ri wi li oj rj' paj pbj pj₀ J ja jb rj wj lj
    pb₀ old aΦ aΨ lΦ xw hit hm hn
  obtain ⟨Ω,ρt,ρs,zt,ht,zs,hs,X,Y,M,N,hT⟩ :=
    tubes μ₀ q₀ χ η R lam Ω₀ Xt Xs Vi Vj ai bi aj bj
      o₀ p₀ ot₀ qt₀ os₀ rs₀ aχ aη aR aLam left det
      oi qi pai pbi pi₀ I ia ib ri wi li oj rj' paj pbj pj₀ J ja jb rj wj lj
      pb₀ old aΦ aΨ lΦ xw hit
  refine ⟨Ω,ρt,ρs,zt,ht,zs,hs,X,Y,M,N,hT,?_⟩
  -- Keep the full tube result intact. Its last fields are exactly the
  -- hypotheses needed for these two module maps.
  have dom := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have rad := dom.2.2.2.2.2.2.2
  have reg := rad.2.2.2.2
  have maps := reg.2.2.2.2.2.2
  have ops := maps.2.2.2.2
  obtain ⟨Ω',St,Rs,Ss,z,t,F,G₀,hM⟩ :=
    hom E Ω μ₀ (ball r₀ ρs) (ball q₀ ρt) q₀ zs hs zt ht G H χ η lam R K K' m
      dom.1 dom.2.1 dom.2.2.1 dom.2.2.2.1 dom.2.2.2.2.1 dom.2.2.2.2.2.1 dom.2.2.2.2.2.2.1
      rad.1 rad.2.1 rad.2.2.1 rad.2.2.2.1
      reg.1 reg.2.1 reg.2.2.1 reg.2.2.2.1 reg.2.2.2.2.1 reg.2.2.2.2.2.1
      maps.1 maps.2.1 maps.2.2.1 maps.2.2.2.1 ops.1 ops.2.1 ops.2.2
      (hm.mono hT.1) (fun μ hμ => hn μ (hT.1 hμ))
  have os := hM.2.2.2.2.2.2.2.2.2.2.1
  have ot := hM.2.2.2.1
  have tail := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have fibre := tail.1
  have gen := tail.2.1
  have transport := tail.2.2.2.2.1
  refine ⟨Ω',St,Rs,Ss,z,t,F,G₀,hM,?_,?_,?_⟩
  · have ho : IsOpen (Ω' ×ˢ h3ConeDom St) := hM.1.prod (ot.prod isOpen_ne)
    intro n p hp
    refine (jet (E × H3ModPt) ℂ ℂ).2.1 n p _ _ ?_ ?_
    · simpa only [opModPrincipal,opModToH3Form,Nat.cast_zero,sub_zero] using gen.2.1 0 p hp
    · filter_upwards [ho.mem_nhds hp] with x hx
      simpa only [vec_eta] using
        ((fibre x.1 hx.1).2.2.2.2.2.2.2.1 _ (conePt hx.2.1 hx.2.2))
  · intro Δ L D hΔ hd oL hl oD hd'
    have hh := transport Δ L D hΔ hd oL hl oD hd'
    exact ⟨fun hf d v hv => readJets jet hΔ oD Subset.rfl (hh.1 hf d v hv),
      fun hg d w hw => readJets jet hΔ oL Subset.rfl (hh.2 hg d w hw)⟩
  · intro Δ hΔ hd
    constructor
    · intro d v hv
      have ssr : Ss ⊆ Rs :=
        (fibre μ₀ hM.2.1).2.2.2.1.trans (fibre μ₀ hM.2.1).2.2.2.2.1
      refine readJets jet hΔ os ssr hv (fun μ => G₀ μ (F μ (v μ))) ?_
      intro μ hμ
      have h := fibre μ (hd hμ)
      have hv' := fibre_mono (hv.1 μ hμ) h.1 h.2.2.2.2.1
      have eq := h.2.2.2.2.2.2.2.2.2.2.1 d _ hv'
      exact fun a p hp => eq a p ⟨h.2.2.2.1 hp.1,hp.2⟩
    · intro d w hw
      refine readJets jet hΔ ot Subset.rfl hw (fun μ => F μ (G₀ μ (w μ))) ?_
      intro μ hμ
      exact (fibre μ (hd hμ)).2.2.2.2.2.2.2.2.2.2.2 d _ (hw.1 μ hμ)

end ProjectiveTwistorEinsteinGerms.Cards
end
