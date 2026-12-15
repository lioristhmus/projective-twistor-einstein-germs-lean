module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_support_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_sup_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_embedding_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_polarization_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_support_persistence_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_global_normal_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_completeness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology Set TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {ι : Type}
private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev Sky (ι : Type) := Bool → Bool → Z → ι × Y

private structure Fibre (ι : Type) where
  U : ι → Set Y
  O : ι → ι → Set Y
  phi : ι → ι → Y → Y
  alpha : ι → Y → Y →L[ℂ] ℂ
  c : ι → ι → Y → ℂ
  atlas : IsHoloAtlas 5 U O phi
  contact : IsHoloContact U O phi alpha c

private abbrev Vis (s : Fibre ι) (Q : Sky ι) (a b : Bool) (z : Z) (i : ι) :=
  AtlasInChart s.O (Q a b z) i

private theorem same (s : Fibre ι) {p q : ι × Y} {i : ι}
    (h : AtlasSame s.O s.phi p q) (k : AtlasInChart s.O q i) :
    AtlasInChart s.O p i ∧ atlasCoord s.phi p i = atlasCoord s.phi q i := by
  have n : s.phi p.1 q.1 p.2 ∈ s.O q.1 i := by rw [h.2]; exact k
  obtain ⟨m,e⟩ := s.atlas.2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨m, e.symm.trans (congrArg (s.phi q.1 i) h.2)⟩

private theorem frame (s : Fibre ι) {p : ι × Y} {i j : ι}
    (a : AtlasInChart s.O p i) (b : AtlasInChart s.O p j) :
    atlasCoord s.phi p i ∈ s.O i j ∧ s.phi i j (atlasCoord s.phi p i) = atlasCoord s.phi p j :=
  same s (p := (i, atlasCoord s.phi p i)) (q := p)
    ⟨s.atlas.2.2.2.2.1 _ _ a,s.atlas.2.2.2.2.2.1 _ _ _ a⟩ b

private theorem covariant (s : Fibre ι)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : E → ι × Y} {u : E} {i j : ι}
    (hi : IsAtlasHolAt s.O s.phi q u i) (hj : IsAtlasHolAt s.O s.phi q u j) (v : E) :
    s.alpha j (atlasCoord s.phi (q u) j) (fderiv ℂ (fun z => atlasCoord s.phi (q z) j) u v) =
      s.c i j (atlasCoord s.phi (q u) i) *
        s.alpha i (atlasCoord s.phi (q u) i) (fderiv ℂ (fun z => atlasCoord s.phi (q z) i) u v) := by
  have e := frame s hi.1.self_of_nhds hj.1.self_of_nhds
  let f := fun z => atlasCoord s.phi (q z) i
  have eq : (fun z => atlasCoord s.phi (q z) j) =ᶠ[𝓝 u] (s.phi i j) ∘ f := by
    filter_upwards [hi.1,hj.1] with z vi vj
    exact (frame s vi vj).2.symm
  have d : DifferentiableAt ℂ (s.phi i j) (f u) :=
    (s.atlas.2.2.2.1 i j).differentiableAt ((s.atlas.2.1 _ _).1.mem_nhds e.1)
  have d₀ : DifferentiableAt ℂ f u := hi.2
  rw [eq.fderiv_eq, fderiv_comp _ d d₀, ← e.2]
  exact s.contact.2.2.2.2 _ _ _ e.1 _

private theorem contactDifferentiable (s : Fibre ι)
    (smooth : T_4_2_holo_map_smooth_germ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {q : E → ι × Y} {u : E} {i : ι} (h : ∀ᶠ y in 𝓝 u, IsAtlasHolAt s.O s.phi q y i)
    (v : E) :
    DifferentiableAt ℂ (fun y => s.alpha i (atlasCoord s.phi (q y) i)
      (fderiv ℂ (fun z => atlasCoord s.phi (q z) i) y v)) u := by
  have vis := h.self_of_nhds.1.self_of_nhds
  have m := (s.atlas.2.1 _ _).2 (frame s vis vis).1
  have d := (s.contact.2.1 i).differentiableAt ((s.atlas.1 i).mem_nhds m)
  have d₂ := smooth E Y (fun z => atlasCoord s.phi (q z) i) u (h.mono fun _ k => k.2) 2
  have d' := (d₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have αd := DifferentiableAt.comp (f := fun z => atlasCoord s.phi (q z) i) (g := s.alpha i)
    u d h.self_of_nhds.2
  exact αd.clm_apply (d'.clm_apply (differentiableAt_const v))

/-- On one ruling the quotient of the pulled-back contact differential by
the twist frame represents O(-1), with opposite signs on the two charts. -/
private theorem oneRuling (s : Fibre ι)
    (smooth : T_4_2_holo_map_smooth_germ) (neg : T_4_2_sky_p1_refined_section_zero)
    (q : Bool → ℂ → ι × Y) (m : Bool → ℂ → ι → ℂ)
    (hol : ∀ a z i, AtlasInChart s.O (q a z) i → IsAtlasHolAt s.O s.phi (q a) z i)
    (cov : ∀ a z, ∃ i, AtlasInChart s.O (q a z) i)
    (flip : ∀ z : ℂ, z ≠ 0 → AtlasSame s.O s.phi (q false z) (q true z⁻¹))
    (md : ∀ a z i, AtlasInChart s.O (q a z) i → DifferentiableAt ℂ (fun w => m a w i) z)
    (mn : ∀ a z i, AtlasInChart s.O (q a z) i → m a z i ≠ 0)
    (mc : ∀ a z i j, AtlasInChart s.O (q a z) i → AtlasInChart s.O (q a z) j →
      m a z j = s.c i j (atlasCoord s.phi (q a z) i) * m a z i)
    (mf : ∀ z i, z ≠ 0 → AtlasInChart s.O (q false z) i →
      AtlasInChart s.O (q true z⁻¹) i → m false z i = z⁻¹ * m true z⁻¹ i) :
    ∀ a z i, AtlasInChart s.O (q a z) i →
      s.alpha i (atlasCoord s.phi (q a z) i)
        (fderiv ℂ (fun w => atlasCoord s.phi (q a w) i) z 1) = 0 := by
  let U (a : Bool) (i : ι) := {z | AtlasInChart s.O (q a z) i}
  let f (a : Bool) (i : ι) (z : ℂ) := atlasCoord s.phi (q a z) i
  let h (a : Bool) (i : ι) (z : ℂ) := s.alpha i (f a i z) (fderiv ℂ (f a i) z 1)
  let g (a : Bool) (i : ι) (z : ℂ) := (if a then -1 else 1 : ℂ) * (h a i z / m a z i)
  have op (a : Bool) (i : ι) : IsOpen (U a i) :=
    isOpen_iff_mem_nhds.mpr fun z hz => (hol a z i hz).1
  have ch (i : ι) (z : ℂ) (nz : z ≠ 0) : z ∈ U false i ↔ z⁻¹ ∈ U true i := by
    have e := flip z nz
    have back : AtlasSame s.O s.phi (q true z⁻¹) (q false z) := by
      unfold AtlasSame
      constructor
      · rw [← e.2]
        exact s.atlas.2.2.2.2.1 _ _ e.1
      · rw [← e.2]
        exact s.atlas.2.2.2.2.2.1 _ _ _ e.1
    exact ⟨fun k => (same s back k).1,fun k => (same s e k).1⟩
  have diff (a : Bool) (i : ι) : DifferentiableOn ℂ (g a i) (U a i) := by
    intro z hz
    have hd : DifferentiableAt ℂ (h a i) z := contactDifferentiable s smooth
      ((hol a z i hz).1.mono fun y k => hol a y i k) 1
    have quotient : DifferentiableAt ℂ (fun w => h a i w / m a w i) z :=
      hd.div (d := fun w => m a w i) (md a z i hz) (mn a z i hz)
    exact (quotient.const_mul (if a then -1 else 1 : ℂ)).differentiableWithinAt
  have agree (a : Bool) (i j : ι) (z : ℂ) (hz : z ∈ U a i ∩ U a j) :
      g a i z = g a j z := by
    have k : h a j z = s.c i j (f a i z) * h a i z :=
      covariant s (hol a z i hz.1) (hol a z j hz.2) 1
    unfold g
    congr 1
    apply (div_eq_div_iff (mn a z i hz.1) (mn a z j hz.2)).mpr
    rw [k, mc a z i j hz.1 hz.2]
    unfold f
    ring
  have inv (i : ι) (z : ℂ) (nz : z ≠ 0) (hi : z ∈ U false i) :
      g false i z = z⁻¹ * g true i z⁻¹ := by
    have hj := (ch i z nz).mp hi
    have e : f false i =ᶠ[𝓝 z] f true i ∘ Inv.inv := by
      filter_upwards [eventually_ne_nhds nz, (op false i).mem_nhds hi] with t ht vt
      exact (same s (flip t ht) ((ch i t ht).mp vt)).2
    have der := ((hol false z i hi).2.hasFDerivAt.hasDerivAt).unique
      (((((hol true z⁻¹ i hj).2.hasFDerivAt).hasDerivAt).scomp z
        (hasDerivAt_inv nz)).congr_of_eventuallyEq e)
    have d : h false i z = -(z^2)⁻¹ * h true i z⁻¹ := by
      unfold h
      rw [e.self_of_nhds,Function.comp_apply]
      unfold f
      rw [der,map_smul,smul_eq_mul]
    unfold g
    rw [d,mf z i nz hi hj]
    change 1 * (-(z^2)⁻¹ * h true i z⁻¹ / (z⁻¹ * m true z⁻¹ i)) =
      z⁻¹ * (-1 * (h true i z⁻¹ / m true z⁻¹ i))
    rw [one_mul, ← inv_pow, sq, neg_mul, mul_assoc, neg_div,
      mul_div_mul_left _ _ (inv_ne_zero nz), neg_one_mul, mul_neg, mul_div_assoc]
  have hzero := neg ι U g op (fun a z => cov a z) ch diff agree inv
  intro a z i hi
  have e := hzero a i z hi
  have ht : h a i z / m a z i = 0 :=
    (mul_eq_zero.mp e).resolve_left (by cases a <;> simp)
  exact (div_eq_zero_iff.mp ht).resolve_right (mn a z i hi)

private theorem legendrian (s : Fibre ι)
    (smooth : T_4_2_holo_map_smooth_germ) (neg : T_4_2_sky_p1_refined_section_zero)
    {Q : Sky ι} (hol : ∀ a b z i, Vis s Q a b z i → IsAtlasHolAt s.O s.phi (Q a b) z i)
    (hc : IsSkyChartCompatible s.O s.phi Q)
    {m} (hm : IsSkyLineSection s.O s.phi s.c Q (-1) (-1) m) (mn : SkyNowhereZero s.O Q m) :
    ∀ a b z i, Vis s Q a b z i → ∀ w : Z,
      s.alpha i (atlasCoord s.phi (Q a b z) i)
        (fderiv ℂ (fun z' => atlasCoord s.phi (Q a b z') i) z w) = 0 := by
  have own (a b : Bool) (z : Z) : ∃ i, Vis s Q a b z i :=
    ⟨_, (hc a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1⟩
  have md (a b : Bool) (z : Z) (i : ι) (v : Vis s Q a b z i) :=
    (hm.1 a b i).differentiableAt (hol _ _ _ _ v).1
  intro a b z i hi w
  let L := (s.alpha i (atlasCoord s.phi (Q a b z) i)).comp
    (fderiv ℂ (fun z' => atlasCoord s.phi (Q a b z') i) z)
  have e₁ : L (1,0) = 0 := by
    let E := fun u : ℂ => (u,z.2)
    have de (u : ℂ) : HasFDerivAt E (ContinuousLinearMap.inl ℂ ℂ ℂ) u :=
      hasFDerivAt_prodMk_left u z.2
    have h := oneRuling s smooth neg (fun a' u => Q a' b (E u)) (fun a' u => m a' b (E u))
      (fun a' u j v => ⟨(de u).continuousAt.tendsto.eventually (hol a' b _ j v).1,
        (hol a' b _ j v).2.comp u (de u).differentiableAt⟩)
      (fun a' u => own a' b (E u))
      (fun u hu => hc _ _ _ _ _ _ ⟨Or.inr ⟨by decide,hu,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩)
      (fun a' u j v => (md a' b _ j v).comp u (de u).differentiableAt)
      (fun a' u => mn a' b (E u)) (fun a' u => hm.2.1 a' b (E u))
      (fun u j hu v v' => by simpa only [zpow_neg_one] using hm.2.2.1 b (E u) j hu v v')
      a z.1 i hi
    have e := ((hol a b z i hi).2.hasFDerivAt.comp z.1 (de z.1)).fderiv
    change s.alpha i _ (fderiv ℂ ((fun t => atlasCoord s.phi (Q a b t) i) ∘ E) z.1 1) = 0 at h
    rw [e] at h
    exact h
  have e₂ : L (0,1) = 0 := by
    let E := fun u : ℂ => (z.1,u)
    have de (u : ℂ) : HasFDerivAt E (ContinuousLinearMap.inr ℂ ℂ ℂ) u :=
      hasFDerivAt_prodMk_right z.1 u
    have h := oneRuling s smooth neg (fun b' u => Q a b' (E u)) (fun b' u => m a b' (E u))
      (fun b' u j v => ⟨(de u).continuousAt.tendsto.eventually (hol a b' _ j v).1,
        (hol a b' _ j v).2.comp u (de u).differentiableAt⟩)
      (fun b' u => own a b' (E u))
      (fun u hu => hc _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hu,rfl⟩⟩)
      (fun b' u j v => (md a b' _ j v).comp u (de u).differentiableAt)
      (fun b' u => mn a b' (E u)) (fun b' u => hm.2.1 a b' (E u))
      (fun u j hu v v' => by simpa only [zpow_neg_one] using hm.2.2.2 a (E u) j hu v v')
      b z.2 i hi
    have e := ((hol a b z i hi).2.hasFDerivAt.comp z.2 (de z.2)).fderiv
    change s.alpha i _ (fderiv ℂ ((fun t => atlasCoord s.phi (Q a b t) i) ∘ E) z.2 1) = 0 at h
    rw [e] at h
    exact h
  change L w = 0
  have e : w = w.1 • ((1,0) : Z) + w.2 • ((0,1) : Z) := by ext <;> simp
  rw [e,map_add,map_smul,map_smul,e₁,e₂,smul_zero,smul_zero,add_zero]

/-- Recenter the same holomorphic map in the fixed fibre. The point at
which we recenter has already been proved embedded and polarized. -/
private theorem recenter (s : Fibre ι)
    (smooth : T_4_2_holo_map_smooth_germ) (neg : T_4_2_sky_p1_refined_section_zero)
    (fixed : T_h_3_complete_support_persistence_v4)
    (Q : MPt → Sky ι) (x : MPt)
    (near : ∀ᶠ u in 𝓝 x, IsSkyChartCompatible s.O s.phi (Q u) ∧
      ∀ a b z i, Vis s (Q u) a b z i →
        IsAtlasHolAt s.O s.phi (fun p : MPt × Z => Q p.1 a b p.2) (u,z) i)
    (emb : IsSkyEmbedding s.O s.phi (Q x))
    (pol : ∃ μ, IsSkyLineSection s.O s.phi s.c (Q x) (-1) (-1) μ ∧ SkyNowhereZero s.O (Q x) μ)
    (inj : ∀ v : MPt, (∀ a b z i, Vis s (Q x) a b z i →
      skyKod s.phi s.alpha Q x v a b z i = 0) → v = 0) :
    IsSkyAt s.O s.phi s.alpha s.c Q x := by
  obtain ⟨comp,joint⟩ := near.self_of_nhds
  have hol (a b : Bool) (z : Z) (i : ι) (h : Vis s (Q x) a b z i) :
      IsAtlasHolAt s.O s.phi (Q x a b) z i := by
    have f := joint _ _ _ _ h
    have d : DifferentiableAt ℂ (fun w : Z => (x,w)) z :=
      (differentiableAt_const x).prodMk differentiableAt_id
    exact ⟨d.continuousAt.tendsto.eventually f.1,f.2.comp z d⟩
  obtain ⟨m,hm,mn⟩ := pol
  have leg := legendrian s smooth neg hol comp hm mn
  let r : RawCentralContactSeed ι := {
    U := s.U, O := s.O, phi := s.phi, alpha := s.alpha, c := s.c, sky := Q x
    atlas := s.atlas, contact := s.contact
    holomorphic := by
      intro a b z _
      have vis := (comp a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
      exact ⟨_,hol _ _ _ _ vis⟩
    compatible := comp, embedded := emb, legendrian := leg, polarized := ⟨m,hm,mn⟩ }
  let Q' := fun y => Q (x+y)
  have eq : Q' 0 = Q x := by simp [Q']
  have ht : Tendsto (fun y => x+y) (𝓝 0) (𝓝 x) := by
    have h : Tendsto (fun y => x+y) (𝓝 0) (𝓝 (x+0)) :=
      (continuous_const.add continuous_id : Continuous (fun y : MPt => x+y)).tendsto 0
    rwa [add_zero] at h
  have an : ∃ V ∈ 𝓝 (0 : MPt), ∀ a b,
      IsAtlasHolOn s.O s.phi (V ×ˢ Set.univ) (fun p : MPt × Z => Q' p.1 a b p.2) := by
    refine ⟨_, ht.eventually near, ?_⟩
    intro a b p hp
    have vis := (hp.1.1 a b p.2 a b p.2 ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    have h := hp.1.2 _ _ _ _ vis
    have d : DifferentiableAt ℂ (fun y : MPt × Z => (x + y.1,y.2)) p :=
      (differentiableAt_fst.const_add x).prodMk differentiableAt_snd
    let j := (Q (x+p.1) a b p.2).1
    exact ⟨j,d.continuousAt.tendsto.eventually h.1,
      DifferentiableAt.comp (g := fun r : MPt × Z => atlasCoord s.phi (Q r.1 a b r.2) j)
        (f := fun y : MPt × Z => (x + y.1,y.2)) p h.2 d⟩
  have sameKod (v : MPt) (a b : Bool) (z : Z) (i : ι) :
      skyKod s.phi s.alpha Q' 0 v a b z i = skyKod s.phi s.alpha Q x v a b z i := by
    unfold skyKod
    rw [eq]
    have e := fderiv_comp_add_left (𝕜 := ℂ) (f := fun y => atlasCoord s.phi (Q y a b z) i)
      (x := 0) x
    rw [add_zero] at e
    exact congrArg (fun L : MPt →L[ℂ] Y => s.alpha i (atlasCoord s.phi (Q x a b z) i) (L v)) e
  have incidence := fixed.1 r Q' eq an ((ht.eventually near).mono fun _ h => h.1)
    (fun v hv => inj v fun a b z i h => (sameKod v a b z i).symm.trans (hv a b z i h))
  have atZero : IsSkyAt s.O s.phi s.alpha s.c Q' 0 := incidence.2.2.2.self_of_nhds
  refine ⟨comp,emb,leg,⟨m,hm,mn⟩,inj,?_,?_⟩
  · intro l hl
    obtain ⟨v,hv⟩ := atZero.2.2.2.2.2.1 l (by rwa [eq])
    exact ⟨v, fun a b z i h => (hv a b z i (by rwa [eq])).trans (sameKod v a b z i)⟩
  · intro a b z i hi
    have surj := atZero.2.2.2.2.2.2 a b z i (by rwa [eq])
    let f := fun y : MPt × Z => atlasCoord s.phi (Q y.1 a b y.2) i
    have e := fderiv_comp_add_left (𝕜 := ℂ) (f := f) (x := ((0 : MPt),z)) (x,(0 : Z))
    have funEq : (fun y : MPt × Z => atlasCoord s.phi (Q' y.1 a b y.2) i) =
        (fun y => f ((x,(0 : Z)) + y)) := by
      funext y
      change _ = atlasCoord s.phi (Q (x+y.1) a b (0+y.2)) i
      exact congrArg (fun z : Z => atlasCoord s.phi (Q (x+y.1) a b z) i) (zero_add y.2).symm
    rw [show (x,(0 : Z)) + ((0 : MPt),z) = (x,z) from Prod.ext (add_zero _) (zero_add _)] at e
    rw [funEq,e] at surj
    exact surj

/-- Product coordinates make the differential triangular. The same
rank-nullity calculation counts the two line kernels. -/
private theorem totalRank {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (f : (B × MPt) × Z → Y) (ρ : B) (x : MPt) (z : Z)
    (h : AnalyticAt ℂ f ((ρ,x),z))
    (hs : Function.Surjective (fderiv ℂ (fun p : MPt × Z => f ((ρ,p.1),p.2)) (x,z))) :
    let d := fderiv ℂ (fun p : MPt × Z => f ((ρ,p.1),p.2)) (x,z)
    let D := fderiv ℂ (fun p : (B × MPt) × Z => (p.1.1,f p)) ((ρ,x),z)
    Function.Surjective D ∧
    Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
    Module.finrank ℂ (LinearMap.ker D.toLinearMap) = 1 := by
  intro d D
  let i : MPt × Z →L[ℂ] (B × MPt) × Z :=
    ((0 : MPt × Z →L[ℂ] B).prod (ContinuousLinearMap.fst ℂ MPt Z)).prod
      (ContinuousLinearMap.snd ℂ MPt Z)
  let G := fderiv ℂ f ((ρ,x),z)
  have di : HasFDerivAt (fun p : MPt × Z => ((ρ,p.1),p.2)) i (x,z) :=
    ((hasFDerivAt_const ρ (x,z)).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have eq : d = G.comp i := (h.differentiableAt.hasFDerivAt.comp (x,z) di).fderiv
  let j := (ContinuousLinearMap.fst ℂ B MPt).comp (ContinuousLinearMap.fst ℂ (B × MPt) Z)
  have jh : HasFDerivAt (fun p : (B × MPt) × Z => p.1.1) j ((ρ,x),z) := j.hasFDerivAt
  have ed : D = j.prod G := (jh.prodMk h.differentiableAt.hasFDerivAt).fderiv
  have onto : Function.Surjective D := by
    rintro ⟨b,y⟩
    let v : (B × MPt) × Z := ((b,0),0)
    obtain ⟨w,hw⟩ := hs (y - G v)
    change d w = _ at hw
    rw [eq] at hw
    refine ⟨i w + v,?_⟩
    rw [ed,map_add]
    change ((0 : B),G (i w)) + (b,G v) = _
    change (0+b,G (i w) + G v) = _
    exact Prod.ext (zero_add _) (eq_sub_iff_add_eq.mp hw)
  have dimX : Module.finrank ℂ MPt = 4 := by
    change Module.finrank ℂ ((Fin 2 × Fin 2) → ℂ) = 4
    simp
  have dimY : Module.finrank ℂ Y = 5 := Module.finrank_fin_fun ℂ
  have dimZ : Module.finrank ℂ Z = 2 := by
    change Module.finrank ℂ (ℂ × ℂ) = 2
    rw [Module.finrank_prod,CommSemiring.finrank_self]
  refine ⟨onto,?_,?_⟩
  · have r := d.toLinearMap.finrank_range_add_finrank_ker
    rw [show LinearMap.range d.toLinearMap = ⊤ from LinearMap.range_eq_top.mpr hs,finrank_top] at r
    simp only [Module.finrank_prod,dimX,dimY,dimZ] at r
    omega
  · have r := D.toLinearMap.finrank_range_add_finrank_ker
    rw [show LinearMap.range D.toLinearMap = ⊤ from LinearMap.range_eq_top.mpr onto,finrank_top] at r
    simp only [Module.finrank_prod,dimX,dimY,dimZ] at r
    omega

/-- A normal value determines the contact jet as soon as its vanishing
implies jet vanishing. Dimension three makes the factor an isomorphism. -/
private theorem jetChange {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (E : RawCentralBilinear →ₗ[ℂ] M) (J : RawCentralBilinear →ₗ[ℂ] (Fin 3 → ℂ))
    (d : Module.finrank ℂ M = 3) (onto : Function.Surjective J)
    (kernel : ∀ v, E v = 0 → J v = 0) :
    ∃ R : M ≃ₗ[ℂ] (Fin 3 → ℂ), ∀ v, R (E v) = J v := by
  have sub : LinearMap.ker E ≤ LinearMap.ker J := fun v h => kernel v h
  have smaller := Submodule.finrank_mono sub
  have hr := E.finrank_range_add_finrank_ker
  have hj := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun] at hj
  have dim := (LinearMap.range E).finrank_le
  have sur : Function.Surjective E :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let R := E.liftOfSurjective sur ⟨J,sub⟩
  have eq (v : RawCentralBilinear) : R (E v) = J v :=
    LinearMap.equivOfSurjective_apply sur sub
  have rs : Function.Surjective R := by
    intro y
    obtain ⟨v,h⟩ := onto y
    exact ⟨E v,(eq v).trans h⟩
  have ri : Function.Injective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := R)
       (d.trans (Module.finrank_fin_fun ℂ).symm)).mpr rs
  exact ⟨LinearEquiv.ofBijective R ⟨ri,rs⟩,eq⟩

/-- All four affine charts are needed. In particular the two boundary
rulings at the vanishing of the last coefficient are kept. -/
private theorem segre (v : RawCentralBilinear) :
    v 0 * v 3 = v 1 * v 2 ↔
      ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z := by
  constructor
  · intro h
    by_cases hd : v 3 = 0
    · rw [hd,mul_zero] at h
      rcases mul_eq_zero.mp h.symm with hb|hc
      · by_cases hc : v 2 = 0
        · refine ⟨true,true,(0,0),v 0,?_⟩
          funext i
          fin_cases i <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex,hb,hc,hd]
        · refine ⟨true,false,(0,-v 0 / v 2),v 2,?_⟩
          funext i
          fin_cases i <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex,hb,hd]
          field_simp
      · by_cases hb : v 1 = 0
        · refine ⟨true,true,(0,0),v 0,?_⟩
          funext i
          fin_cases i <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex,hb,hc,hd]
        · refine ⟨false,true,(-v 0 / v 1,0),v 1,?_⟩
          funext i
          fin_cases i <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex,hc,hd]
          field_simp
    · refine ⟨false,false,(-v 2 / v 3,-v 1 / v 3),v 3,?_⟩
      funext i
      fin_cases i <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex] <;>
        field_simp
      linear_combination h
  · rintro ⟨a,b,z,k,rfl⟩
    cases a <;> cases b <;> simp [rawBilinearKernelGen,rawBilinearRechart,rawBilinearIndex] <;> ring

/-- In one fibre use the lifted section of the very same polarized sky.
The complete normal section theorem realizes it by a unique point
variation. Its contact reading fixes the coefficient basis globally. -/
private theorem jets (dn : T_d_7_raw_central_density) (normal : T_h_3_raw_global_normal_v4)
    (complete : T_4_2_sky_normal_completeness)
    (s : Fibre ι) (Q : MPt → Sky ι) (x : MPt)
    (atSky : ∀ᶠ u in 𝓝 x, IsSkyAt s.O s.phi s.alpha s.c Q u)
    (joint : ∀ a b z i, Vis s (Q x) a b z i →
      ∀ᶠ p : MPt × Z in 𝓝 (x,z), IsAtlasHolAt s.O s.phi (fun t : MPt × Z => Q t.1 a b t.2) p i) :
    let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
      (skyTangentRange s.phi (Q x) a b z i).mkQ
        (fderiv ℂ (fun y => atlasCoord s.phi (Q y a b z) i) x v);
    (∀ v, IsSkyNormalSection s.O s.phi (Q x) (N v)) ∧
    (∀ n, IsSkyNormalSection s.O s.phi (Q x) n →
      ∃! v, ∀ a b z i, AtlasInChart s.O (Q x a b z) i → n a b z i = N v a b z i) ∧
    ∃ μ, IsSkyLineSection s.O s.phi s.c (Q x) (-1) (-1) μ ∧ SkyNowhereZero s.O (Q x) μ ∧
    ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
      (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
      (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
        ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
      ∀ a b z i, AtlasInChart s.O (Q x a b z) i →
        (∀ v, skyKod s.phi s.alpha Q x (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
        (∃ R : (Y ⧸ skyTangentRange s.phi (Q x) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
          ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
        Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
        ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z := by
  classical
  intro N
  have sky := atSky.self_of_nhds
  obtain ⟨varies,unique⟩ := complete ι s.U s.O s.phi s.alpha s.c Q x s.atlas s.contact atSky joint
  obtain ⟨μ,hμ,nz⟩ := sky.2.2.2.1
  let r : RawCentralContactSeed ι := {
    U := s.U, O := s.O, phi := s.phi, alpha := s.alpha, c := s.c, sky := Q x
    atlas := s.atlas, contact := s.contact
    holomorphic := by
      intro a b z _
      have vis := (sky.1 a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
      have h := (joint a b z _ vis).self_of_nhds
      have i : DifferentiableAt ℂ (fun w : Z => (x,w)) z :=
        (differentiableAt_const x).prodMk differentiableAt_id
      exact ⟨_,i.continuousAt.tendsto.eventually h.1,h.2.comp z i⟩
    compatible := sky.1, embedded := sky.2.1, legendrian := sky.2.2.1, polarized := ⟨μ,hμ,nz⟩ }
  let pol : RawCentralPolarization r := ⟨μ,hμ,nz⟩
  obtain ⟨mem,_,_,nondeg,_,_,e,_,rep,_,jet⟩ := dn ι r pol
  have realize (v : RawCentralBilinear) : ∃ w : MPt, ∀ a b z i, Vis s (Q x) a b z i →
      skyKod s.phi s.alpha Q x w a b z i = (e v).val a b z i ∧
      (N w a b z i = 0 → rawBilinearJet a b z v = 0) := by
    obtain ⟨n,hn,read,first⟩ := (normal ι r).1 _ ((mem _).mp (e v).property)
    have ns : IsSkyNormalSection s.O s.phi (Q x) n := by
      refine ⟨?_,fun a b z a' b' z' i j => hn.2.2 a b z a' b' z' i j trivial⟩
      intro a b z i h
      obtain ⟨V,hV⟩ := hn.2.1 a b z i trivial h
      exact ⟨V,hV.mono fun _ k => k.2⟩
    obtain ⟨w,hw,_⟩ := unique n ns
    refine ⟨w,?_⟩
    intro a b z i h
    refine ⟨read a b z i h _ (hw a b z i h).symm,?_⟩
    intro zero
    have zn : (skyTangentRange r.phi r.sky a b z i).mkQ 0 = n a b z i :=
      (map_zero _).trans ((hw a b z i h).trans zero).symm
    apply ((jet a b z i h).2.2.2.1 v).mpr
    have value := read a b z i h 0 zn
    rw [map_zero] at value
    refine ⟨value.symm,?_⟩
    intro t
    have slope := first a b z i h 0 zn t
    simpa [formDeriv] using slope.symm
  choose f hf using realize
  have inject (v w : MPt)
      (h : ∀ a b z i, Vis s (Q x) a b z i →
        skyKod s.phi s.alpha Q x v a b z i = skyKod s.phi s.alpha Q x w a b z i) :
      v = w := by
    apply sub_eq_zero.mp
    apply sky.2.2.2.2.1
    intro a b z i hi
    have k := h a b z i hi
    unfold skyKod at k ⊢
    rw [map_sub,map_sub,k,sub_self]
  let L : RawCentralBilinear →ₗ[ℂ] MPt := {
    toFun := f
    map_add' := by
      intro v w
      apply inject
      intro a b z i hi
      have e₁ := (hf v a b z i hi).1
      have e₂ := (hf w a b z i hi).1
      rw [(hf (v+w) a b z i hi).1,map_add]
      unfold skyKod at e₁ e₂ ⊢
      rw [map_add,map_add]
      exact congrArg₂ (fun v w : ℂ => v + w) e₁.symm e₂.symm
    map_smul' := by
      intro k v
      apply inject
      intro a b z i hi
      have e₁ := (hf v a b z i hi).1
      rw [(hf (k • v) a b z i hi).1,map_smul]
      unfold skyKod at e₁ ⊢
      rw [map_smul,map_smul]
      exact congrArg (fun t : ℂ => k • t) e₁.symm }
  have li : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    change f v = 0 at hv
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    funext a b z i
    by_cases h : Vis s (Q x) a b z i
    · have eq := (hf v a b z i h).1
      rw [hv,skyKod,map_zero,map_zero] at eq
      exact eq.symm
    · exact ((mem _).mp (e v).property).1 a b z i h
  have dim : Module.finrank ℂ RawCentralBilinear = Module.finrank ℂ MPt := by
    change Module.finrank ℂ (Fin 4 → ℂ) = Module.finrank ℂ ((Fin 2 × Fin 2) → ℂ)
    simp
  have ls := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) dim).mp li
  refine ⟨varies,unique,μ,hμ,nz,LinearEquiv.ofBijective L ⟨li,ls⟩,nondeg,segre,?_⟩
  intro a b z i hi
  obtain ⟨onto,gen,lead,_⟩ := jet a b z i hi
  let K := skyTangentRange s.phi (Q x) a b z i
  let E := K.mkQ.comp ((fderiv ℂ (fun y => atlasCoord s.phi (Q y a b z) i) x).toLinearMap.comp L)
  have dk : Module.finrank ℂ K = 2 := by
    have hm : Function.Injective
        (fderiv ℂ (fun y => atlasCoord s.phi (Q x a b y) i) z).toLinearMap :=
      sky.2.1.2 a b z i hi
    have d := LinearMap.finrank_range_of_inj hm
    rw [Module.finrank_prod,CommSemiring.finrank_self] at d
    exact d
  have dq : Module.finrank ℂ (Y ⧸ K) = 3 := by
    have d : Module.finrank ℂ (Y ⧸ K) + Module.finrank ℂ K = Module.finrank ℂ Y :=
      K.finrank_quotient_add_finrank
    rw [dk,show Module.finrank ℂ Y = 5 from Module.finrank_fin_fun ℂ] at d
    exact Nat.add_right_cancel (show Module.finrank ℂ (Y ⧸ K) + 2 = 3 + 2 from d)
  obtain ⟨R,eR⟩ := jetChange E (rawBilinearJet a b z) dq onto (fun v => (hf v a b z i hi).2)
  refine ⟨?_,⟨R,eR⟩,onto,gen,?_⟩
  · intro v
    exact (hf v a b z i hi).1.trans
      ((congrArg (fun l : RawCentralContactValues ι => l a b z i) (rep v)).trans
        (pol.contactValue_of v hi))
  · intro v
    change E v = 0 ↔ _
    rw [← lead v,← eR v]
    exact ⟨fun h => by rw [h,map_zero],fun h => R.injective (h.trans (map_zero R).symm)⟩

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

private abbrev Family (B ι : Type) := B × MPt → Bool → Bool → Z → ι × Y

private def fibre (s : RelativeContactSeed B ι) (b : B) (hb : b ∈ s.V) : Fibre ι :=
  ⟨s.U b,s.O b,s.phi b,s.alpha b,s.c b,s.atlas b hb,s.contact b hb⟩

private theorem allCharts (s : RelativeContactSeed B ι) (Q : Family B ι)
    {t : B × MPt} (ht : t.1 ∈ s.V) {a b : Bool} {z : Z} {i j : ι}
    (hi : s.HolAt Q a b t z i) (hj : AtlasInChart (s.O t.1) (Q t a b z) j) :
    s.HolAt Q a b t z j := by
  let f := fun p : (B × MPt) × Z => (p.1.1,atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i)
  have an : AnalyticAt ℂ f (t,z) := (analyticAt_fst.comp analyticAt_fst).prod hi.2
  have mem : (f (t,z)).1 ∈ s.V ∧ (f (t,z)).2 ∈ s.O (f (t,z)).1 i j :=
    ⟨ht,(frame (fibre s t.1 ht) hi.1.self_of_nhds hj).1⟩
  have localChange : ∀ᶠ p in 𝓝 (t,z), AtlasInChart (s.O p.1.1) (Q p.1 a b p.2) j ∧
      s.changeChart i j (f p) = atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) j := by
    filter_upwards [hi.1,an.continuousAt.eventually ((s.overlap i j).mem_nhds mem)] with u hu hx
    exact (s.atlas u.1.1 hx.1).2.2.2.2.2.2.1 _ _ _ _ hu hx.2
  exact ⟨localChange.mono fun _ h => h.1,
    ((s.transition i j (f (t,z)) mem).comp (f := f) an).congr (localChange.mono fun _ h => h.2)⟩

private theorem glue [FiniteDimensional ℂ B] (osgood : T_holo_osgood) {I : Type}
    (seed : RelativeContactSeed B ι) (W : I → Opens SkySpinPoint)
    (A : I → ι) (q : B × MPt → I → SkySpinPoint → Fin 5 → ℂ)
    (cover : ∀ x, ∃ i, x ∈ W i)
    (center : ∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart (seed.O 0) (seed.sky a b z) (A i) ∧
      q 0 i (skySpinChart a b z) = atlasCoord (seed.phi 0) (seed.sky a b z) (A i))
    (good : ∀ᶠ t in 𝓝 (0 : B × MPt),
      (∀ i a b z, skySpinChart a b z ∈ W i →
        DifferentiableAt ℂ (fun p : (B × MPt) × Z => q p.1 i (skySpinChart a b p.2)) (t,z)) ∧
      ∀ i j x, x ∈ W i → x ∈ W j →
        q t i x ∈ seed.O t.1 (A i) (A j) ∧ seed.phi t.1 (A i) (A j) (q t i x) = q t j x) :
    ∃ Q : Family B ι, Q 0 = seed.sky ∧
      (∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b z i,
        AtlasInChart (seed.O t.1) (Q t a b z) i → seed.HolAt Q a b t z i) ∧
      (∀ᶠ t in 𝓝 (0 : B × MPt), IsSkyChartCompatible (seed.O t.1) (seed.phi t.1) (Q t)) ∧
      ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ i a b z, skySpinChart a b z ∈ W i →
        AtlasInChart (seed.O t.1) (Q t a b z) (A i) ∧
        atlasCoord (seed.phi t.1) (Q t a b z) (A i) = q t i (skySpinChart a b z) := by
  classical
  choose pick inside using cover
  let Q (t : B × MPt) (a b : Bool) (z : Z) :=
    if t = 0 then seed.sky a b z
    else (A (pick (skySpinChart a b z)),q t (pick (skySpinChart a b z)) (skySpinChart a b z))
  have zero : Q 0 = seed.sky := by funext a b z; simp [Q]
  have read : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ i a b z, skySpinChart a b z ∈ W i →
      AtlasInChart (seed.O t.1) (Q t a b z) (A i) ∧
      atlasCoord (seed.phi t.1) (Q t a b z) (A i) = q t i (skySpinChart a b z) := by
    filter_upwards [good] with t ht
    intro i a b z hz
    by_cases h : t = 0
    · rw [h,zero]
      exact ⟨(center i a b z hz).1, (center i a b z hz).2.symm⟩
    · simp only [Q, ite_eq_right h]
      exact ht.2 _ i _ (inside _) hz
  refine ⟨Q,zero,?_,?_,read⟩
  · have base : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ seed.V :=
      (continuous_fst.tendsto (0 : B × MPt)) (seed.op.mem_nhds seed.zero)
    filter_upwards [base,read.eventually_nhds,good.eventually_nhds] with t ht rd gd
    intro a b z j hv
    let k := pick (skySpinChart a b z)
    have inside' : ∀ᶠ w in 𝓝 z, skySpinChart a b w ∈ W k :=
      (W k).isOpen a b |>.mem_nhds (inside _)
    let r := fun p : (B × MPt) × Z => q p.1 k (skySpinChart a b p.2)
    have germ : ∀ᶠ p in 𝓝 (t,z), AtlasInChart (seed.O p.1.1) (Q p.1 a b p.2) (A k) ∧
        atlasCoord (seed.phi p.1.1) (Q p.1 a b p.2) (A k) = r p ∧ DifferentiableAt ℂ r p := by
      filter_upwards [continuousAt_fst.tendsto.eventually rd,continuousAt_fst.tendsto.eventually gd,
        continuousAt_snd.tendsto.eventually inside'] with p h h' hp
      exact ⟨(h k a b _ hp).1,(h k a b _ hp).2,h'.1 k a b _ hp⟩
    obtain ⟨D,hD,op,hz⟩ := _root_.eventually_nhds_iff.mp (germ.mono fun _ h => h.2.2)
    have an : AnalyticAt ℂ r (t,z) := analyticAt_pi_iff.mpr fun l =>
      osgood _ D _ op (fun u hu => (((ContinuousLinearMap.proj l : Y →L[ℂ] ℂ).differentiableAt).comp u
        (hD u hu)).differentiableWithinAt) _ hz
    exact allCharts seed Q ht (i := A k)
      ⟨germ.mono fun _ h => h.1, an.congr (germ.mono fun _ h => h.2.1.symm)⟩ hv
  · filter_upwards [good] with t ht
    by_cases h : t = 0
    · rw [h,zero]; exact seed.compatible
    intro a b z a' b' z' he
    have eq : skySpinChart a b z = skySpinChart a' b' z' :=
      Quotient.sound (s := skySpinSetoid) he
    simp only [Q, ite_eq_right h, eq]
    exact ht.2 _ _ _ (inside _) (inside _)


private theorem fibreRead (s : RelativeContactSeed B ι) (Q : Family B ι)
    (a b : Bool) (ρ : B) (x : MPt) (z : Z) (j : ι)
    (h : s.HolAt Q a b (ρ,x) z j) :
    IsAtlasHolAt (s.O ρ) (s.phi ρ) (fun p : MPt × Z => Q (ρ,p.1) a b p.2) (x,z) j := by
  have i : DifferentiableAt ℂ (fun p : MPt × Z => ((ρ,p.1),p.2)) (x,z) :=
    ((differentiableAt_const ρ).prodMk differentiableAt_fst).prodMk differentiableAt_snd
  exact ⟨i.continuousAt.tendsto.eventually h.1,
    DifferentiableAt.comp (g := fun p : (B × MPt) × Z =>
      atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) j)
      (f := fun p : MPt × Z => ((ρ,p.1),p.2)) (x,z) h.2.differentiableAt i⟩

private theorem incidenceAt (s : RelativeContactSeed B ι) (Q : Family B ι)
    (smooth : T_4_2_holo_map_smooth_germ) (neg : T_4_2_sky_p1_refined_section_zero)
    (fixed : T_h_3_complete_support_persistence_v4)
    (ρ : B) (x : MPt) (hρ : ρ ∈ s.V)
    (read : ∀ᶠ t in 𝓝 (ρ,x), ∀ a b z j,
      AtlasInChart (s.O t.1) (Q t a b z) j → s.HolAt Q a b t z j)
    (comp : ∀ᶠ t in 𝓝 (ρ,x), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (emb : IsSkyEmbedding (s.O ρ) (s.phi ρ) (Q (ρ,x)))
    (pol : ∃ μ, IsSkyLineSection (s.O ρ) (s.phi ρ) (s.c ρ) (Q (ρ,x)) (-1) (-1) μ ∧
      SkyNowhereZero (s.O ρ) (Q (ρ,x)) μ)
    (inj : ∀ v : MPt, (∀ a b z i, AtlasInChart (s.O ρ) (Q (ρ,x) a b z) i →
      skyKod (s.phi ρ) (s.alpha ρ) (fun u => Q (ρ,u)) x v a b z i = 0) → v = 0) :
    IsSkyAt (s.O ρ) (s.phi ρ) (s.alpha ρ) (s.c ρ) (fun u => Q (ρ,u)) x := by
  refine recenter (fibre s ρ hρ) smooth neg fixed (fun u => Q (ρ,u)) x ?_ emb pol inj
  have c : ContinuousAt (fun u : MPt => (ρ,u)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.tendsto.eventually read,c.tendsto.eventually comp] with u rd ct
  exact ⟨ct,fun a b z i hi => fibreRead s Q a b ρ u z i (rd a b z i hi)⟩

private theorem relativeIncidence (s : RelativeContactSeed B ι) (Q : Family B ι)
    (read : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ a b z j,
      AtlasInChart (s.O t.1) (Q t a b z) j → s.HolAt Q a b t z j)
    (atSky : ∀ᶠ t in 𝓝 (0 : B × MPt),
      IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun u => Q (t.1,u)) t.2) :
    ∀ᶠ ρ in 𝓝 (0 : B),
      IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ) (s.c ρ) (fun u => Q (ρ,u)) := by
  have c : ContinuousAt (fun ρ : B => (ρ,(0 : MPt))) 0 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [s.op.mem_nhds s.zero,c.tendsto.eventually (read.and atSky).eventually_nhds]
    with ρ hρ ht
  have i : ContinuousAt (fun x : MPt => (ρ,x)) 0 := continuousAt_const.prodMk continuousAt_id
  have ev := i.tendsto.eventually ht
  refine ⟨s.atlas ρ hρ,s.contact ρ hρ,?_,ev.mono fun _ h => h.2⟩
  refine ⟨_,ev,?_⟩
  intro a b p hp
  have vis := (hp.1.2.1 a b p.2 a b p.2 ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  exact ⟨_,fibreRead s Q a b ρ p.1 p.2 _ (hp.1.1 a b p.2 _ vis)⟩

open Metric

private abbrev coord (s : RelativeContactSeed B ι) (Q : Family B ι) (a b : Bool) (j : ι) :=
  fun p : ((B × MPt) × Z) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) j

private theorem localInverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : E → F} {p : E} (ha : AnalyticAt ℂ f p)
    (hi : Function.Injective (fderiv ℂ f p)) : ∃ U ∈ 𝓝 p, InjOn f U := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨r,hr⟩ := (fderiv ℂ f p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let R := r.toContinuousLinearMap
  let g := R ∘ f
  have hg : AnalyticAt ℂ g p := (R.analyticAt _).comp ha
  have hd : fderiv ℂ g p = ContinuousLinearMap.id ℂ E := by
    rw [show fderiv ℂ g p = R.comp (fderiv ℂ f p) from
      (R.hasFDerivAt.comp p ha.differentiableAt.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hr v
  have h : HasStrictFDerivAt g (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) p := by
    have a := hg.hasStrictFDerivAt
    rwa [hd] at a
  let e := h.toOpenPartialHomeomorph g
  refine ⟨e.source, e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy eq
  exact e.injOn hx hy (congrArg R eq)

private theorem h3direction {a b : Bool} {z y : ℂ} (h : P1Same a z b y) :
    (if a = b then z else z⁻¹) = y ∧
    (∀ᶠ t in 𝓝 z, P1Same a t b (if a = b then t else t⁻¹)) ∧
    AnalyticAt ℂ (fun t : ℂ => if a = b then t else t⁻¹) z := by
  rcases h with ⟨eq,rfl⟩ | ⟨ne,nz,rfl⟩
  · subst b
    cases a <;> exact ⟨rfl,Eventually.of_forall (fun _ => Or.inl ⟨rfl,rfl⟩),analyticAt_id⟩
  · refine ⟨by simp [ne],?_,?_⟩
    · filter_upwards [eventually_ne_nhds nz] with t ht
      exact Or.inr ⟨ne,ht,by simp [ne]⟩
    · simp only [ite_eq_right ne]
      exact (analyticAt_id (𝕜 := ℂ)).inv nz

private theorem h3angle {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') :
    let g := skyAngularChange a b a' b'
    g z = z' ∧ AnalyticAt ℂ g z ∧ ∀ᶠ y in 𝓝 z, P1P1Same a b y a' b' (g y) := by
  obtain ⟨e₁,n₁,g₁⟩ := h3direction h.1
  obtain ⟨e₂,n₂,g₂⟩ := h3direction h.2
  refine ⟨Prod.ext e₁ e₂,(g₁.comp analyticAt_fst).prod (g₂.comp analyticAt_snd),?_⟩
  exact (continuousAt_fst.tendsto.eventually n₁).and (continuousAt_snd.tendsto.eventually n₂)

private theorem coordTransition (s : RelativeContactSeed B ι) {ρ : B} (hρ : ρ ∈ s.V) {p q : ι × Y} {i j : ι}
    (h : AtlasSame (s.O ρ) (s.phi ρ) p q) (a : AtlasInChart (s.O ρ) p i) (b : AtlasInChart (s.O ρ) q j) :
    atlasCoord (s.phi ρ) p i ∈ (s.O ρ) i j ∧
      (s.phi ρ) i j (atlasCoord (s.phi ρ) p i) = atlasCoord (s.phi ρ) q j := by
  have hj := (same (fibre s ρ hρ) h b).1
  have h' : AtlasSame (s.O ρ) (s.phi ρ) (i,atlasCoord (s.phi ρ) p i) p :=
    ⟨(s.atlas ρ hρ).2.2.2.2.1 _ _ a, (s.atlas ρ hρ).2.2.2.2.2.1 _ _ _ a⟩
  exact ⟨(same (fibre s ρ hρ) h' hj).1, (same (fibre s ρ hρ) h' hj).2.trans (same (fibre s ρ hρ) h b).2⟩

omit [NormedSpace ℂ B] in
private theorem tube {E : Type} [TopologicalSpace E] {K : Set E} (c : IsCompact K)
    {C : (B × MPt) → E → Prop} (near : ∀ z ∈ K, ∀ᶠ u in 𝓝 ((0 : (B × MPt)),z), C u.1 u.2) :
    ∀ᶠ t in 𝓝 (0 : (B × MPt)), ∀ z ∈ K, C t z := by
  let A := {p : (B × MPt) × E | C p.1 p.2}
  have hyp : ({0} : Set (B × MPt)) ×ˢ K ⊆ interior A := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain rfl : p = 0 := mem_singleton_iff.mp hp
    exact mem_interior_iff_mem_nhds.mpr (near z hz)
  obtain ⟨R,D,op,_,cover,covered,inside⟩ :=
    generalized_tube_lemma isCompact_singleton c isOpen_interior hyp
  filter_upwards [op.mem_nhds (cover (Set.mem_singleton 0))] with p hp
  intro z hz
  exact interior_subset (s := A) (inside (show (p,z) ∈ R ×ˢ D from ⟨hp,covered hz⟩))

private def K : Set Z := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1

private theorem bounded (a b : Bool) (z : Z) :
    ∃ c d w, w ∈ K ∧ P1P1Same a b z c d w := by
  have chooseBounded (i : Bool) (u : ℂ) : ∃ j v, P1Same i u j v ∧ ‖v‖ ≤ 1 := by
    by_cases h : ‖u‖ ≤ 1
    · exact ⟨i,u,Or.inl ⟨rfl,rfl⟩,h⟩
    · refine ⟨!i,u⁻¹,Or.inr ⟨by cases i <;> decide,fun hz => h (by simp [hz]),rfl⟩,?_⟩
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
  obtain ⟨c,v,hv,mv⟩ := chooseBounded a z.1
  obtain ⟨d,w,hw,mw⟩ := chooseBounded b z.2
  refine ⟨c,d,(v,w),⟨?_,?_⟩,hv,hw⟩
  · simpa only [mem_closedBall,dist_zero_right] using mv
  · simpa only [mem_closedBall,dist_zero_right] using mw

private abbrev Compare (B : Type) := (B × MPt) × MPt
private abbrev other (t : Compare B) := (t.1.1,t.2)

private theorem chain (s : Fibre ι) {p q r : ι × Y}
    (h : AtlasSame s.O s.phi p q) (k : AtlasSame s.O s.phi q r) :
    AtlasSame s.O s.phi p r :=
  ⟨(same s h k.1).1,(same s h k.1).2.trans k.2⟩

/-- On a separated compact sky all nearby hits of one marked point are
seen inside any prescribed neighbourhood of its own angular coordinate. -/
private theorem nearValue (s : RelativeContactSeed B ι) (Q : Family B ι) (zero : Q 0 = s.sky)
    (hc : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧ IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (rd : ∀ a b z, s.HolAt Q a b 0 z (s.sky a b z).1)
    (z : Z) (V : Set Z) (hv : V ∈ 𝓝 z) :
    ∀ᶠ t in 𝓝 (0 : Compare B),
      (∃ a b u, AtlasSame (s.O t.1.1) (s.phi t.1.1)
        (Q t.1 false false z) (Q (other t) a b u)) →
      ∃ w ∈ V, coord s Q false false (s.sky false false z).1 (t.1,z) =
        coord s Q false false (s.sky false false z).1 (other t,w) := by
  let i := (s.sky false false z).1
  have comp : ContinuousAt (fun t : Compare B => other t) 0 :=
    (continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_snd
  have first := rd false false z
  let P (t : Compare B) (a b : Bool) (w : Z) : Prop :=
    AtlasSame (s.O t.1.1) (s.phi t.1.1) (Q t.1 false false z) (Q (other t) a b w) →
    ∃ y ∈ V, coord s Q false false i (t.1,z) = coord s Q false false i (other t,y)
  have all : ∀ᶠ t in 𝓝 (0 : Compare B), ∀ a b, ∀ w ∈ K, P t a b w := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_
    have compact : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    apply tube (B := B × MPt) compact (C := fun t w => P t a b w)
    intro w _
    let u₀ := ((0 : Compare B),w)
    let l : Compare B × Z → (B × MPt) × Z := fun u => (u.1.1,z)
    let r : Compare B × Z → (B × MPt) × Z := fun u => (other u.1,u.2)
    have cl : ContinuousAt l u₀ := (continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_const
    have ct : ContinuousAt (fun u : Compare B × Z => u.1) u₀ := continuousAt_fst
    have cr : ContinuousAt r u₀ := (ct.fst.fst.prodMk ct.snd).prodMk continuousAt_snd
    have hh := rd a b w
    by_cases eq : AtlasSame (s.O 0) (s.phi 0) (s.sky false false z) (s.sky a b w)
    · have ang := s.embedded.1 _ _ _ _ _ _ eq
      obtain ⟨e,de,near⟩ := h3angle (a := a) (b := b) (z := w)
        (a' := false) (b' := false) (z' := z)
        ⟨skySpinP1Same_symm ang.1,skySpinP1Same_symm ang.2⟩
      let g := skyAngularChange a b false false
      let R : Compare B × Z → (B × MPt) × Z := fun u => (other u.1,g u.2)
      have cR : Tendsto R (𝓝 u₀) (𝓝 (0,z)) := by
        have c : Tendsto R (𝓝 u₀) (𝓝 (0,g w)) :=
          cr.fst.tendsto.prodMk_nhds (de.continuousAt.tendsto.comp cr.snd.tendsto)
        exact (show ((0 : B × MPt),g w) = (0,z) from Prod.ext rfl e) ▸ c
      filter_upwards [cR.eventually first.1,cR.snd_nhds hv,cr.snd.tendsto.eventually near,
        cr.fst.tendsto.eventually hc] with u hu hy ha ht
      intro h
      have k := chain (fibre s _ ht.1) h (ht.2 _ _ _ _ _ _ ha)
      exact ⟨g u.2,hy,(same (fibre s _ ht.1) k hu).2⟩
    · let j := (s.sky a b w).1
      have mem (c d : Bool) (y : Z) : (s.sky c d y).2 ∈ s.U 0 (s.sky c d y).1 :=
        ((s.atlas 0 s.zero).2.1 _ _).2
          (s.compatible c d y c d y ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
      have e0 (c d : Bool) (y : Z) :
          coord s Q c d (s.sky c d y).1 (0,y) = (s.sky c d y).2 := by
        change atlasCoord (s.phi 0) (Q 0 c d y) (s.sky c d y).1 = _
        rw [zero]
        exact ((s.atlas 0 s.zero).2.2.1 _).2 _ (mem c d y)
      have apart := s.separated 0 s.zero i j _ (mem false false z) _ (mem a b w) eq
      let F := fun u : Compare B × Z =>
        ((l u).1.1,coord s Q false false i (l u),coord s Q a b j (r u))
      have c : ContinuousAt F u₀ := cl.fst.fst.prodMk
        ((ContinuousAt.comp (g := coord s Q false false i) (f := l) first.2.continuousAt cl).prodMk
          (ContinuousAt.comp (g := coord s Q a b j) (f := r) hh.2.continuousAt cr))
      have t : Tendsto F (𝓝 u₀) (𝓝 ((0 : B),(s.sky false false z).2,(s.sky a b w).2)) := by
        have eF : F u₀ = ((0 : B),(s.sky false false z).2,(s.sky a b w).2) :=
          Prod.ext rfl (Prod.ext (e0 false false z) (e0 a b w))
        rw [← eF]
        exact c.tendsto
      filter_upwards [cl.tendsto.eventually first.1,cr.tendsto.eventually hh.1,
        cl.fst.tendsto.eventually hc,t.eventually apart] with u hu hw ht sep
      intro k
      exact (sep (coordTransition s ht.1 k hu hw)).elim
  filter_upwards [all,comp.tendsto.eventually hc] with t ht h
  rintro ⟨a,b,u,k⟩
  obtain ⟨a',b',w,hw,ang⟩ := bounded a b u
  exact ht a' b' w hw (chain (fibre s _ h.1) k (h.2 _ _ _ _ _ _ ang))

private abbrev Ang := Fin 4 → Z
private abbrev Mark (B : Type) := (B × MPt) × Ang

/-- Coordinates of four points, with all their angular preimages allowed
to move. The passive coordinate is observed as well. -/
private theorem markedInverse [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (Q : Family B ι) (zero : Q 0 = s.sky)
    (rd : ∀ a b z, s.HolAt Q a b 0 z (s.sky a b z).1) (grid : Ang)
    (detect : ∀ v : MPt, (∀ j i, AtlasInChart (s.O 0) (s.sky false false (grid j)) i →
      skyKod (s.phi 0) (s.alpha 0) (fun x => Q (0,x)) 0 v false false (grid j) i = 0) → v = 0) :
    ∃ U ∈ 𝓝 ((0 : B × MPt),grid),
      InjOn (fun p : Mark B => (p.1.1,fun j => coord s Q false false (s.sky false false (grid j)).1
        (p.1,p.2 j))) U := by
  let c := fun j : Fin 4 => (s.sky false false (grid j)).1
  let F := fun j => coord s Q false false (c j)
  let p : Mark B := (0,grid)
  let step : Fin 4 → Mark B →L[ℂ] (B × MPt) × Z := fun j =>
    (ContinuousLinearMap.fst ℂ (B × MPt) Ang).prod
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ (B × MPt) Ang))
  let proj := (ContinuousLinearMap.fst ℂ B MPt).comp (ContinuousLinearMap.fst ℂ (B × MPt) Ang)
  let G : Mark B → B × (Fin 4 → Y) := fun u => (proj u, fun j => F j (step j u))
  let D := fun j => fderiv ℂ (F j) (0,grid j)
  let L := proj.prod (ContinuousLinearMap.pi (fun j => (D j).comp (step j)))
  have a (j : Fin 4) : AnalyticAt ℂ (F j) (step j p) := (rd false false (grid j)).2
  have an : AnalyticAt ℂ G p :=
    (proj.analyticAt _).prod (analyticAt_pi_iff.mpr fun j => (a j).comp ((step j).analyticAt p))
  have hg : HasFDerivAt G L p := by
    have dd : HasFDerivAt (fun u : Mark B => fun j => F j (step j u))
        (ContinuousLinearMap.pi (fun j => (D j).comp (step j))) p := by
      refine hasFDerivAt_pi.mpr fun j => ?_
      exact ((a j).differentiableAt.hasFDerivAt.comp p (step j).hasFDerivAt)
    exact proj.hasFDerivAt.prodMk dd
  have vis (j : Fin 4) : AtlasInChart (s.O 0) (s.sky false false (grid j)) (c j) :=
    (s.compatible false false (grid j) false false (grid j)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have angular (j : Fin 4) (w : Z) :
      D j (0,w) = fderiv ℂ (fun z => atlasCoord (s.phi 0) (s.sky false false z) (c j)) (grid j) w := by
    have d := ((a j).differentiableAt.hasFDerivAt.comp (grid j)
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B × MPt) (grid j))).fderiv
    rw [← zero]
    exact congrArg (fun T : Z →L[ℂ] Y => T w) d.symm
  have vertical (j : Fin 4) (v : MPt) :
      D j ((0,v),0) =
      fderiv ℂ (fun x => atlasCoord (s.phi 0) (Q (0,x) false false (grid j)) (c j)) 0 v := by
    have hj : HasFDerivAt (fun x : MPt => (((0 : B),x),grid j))
        ((ContinuousLinearMap.inr ℂ B MPt).prod 0) 0 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : B) 0).prodMk (hasFDerivAt_const (grid j) 0)
    exact congrArg (fun T : MPt →L[ℂ] Y => T v)
      ((a j).differentiableAt.hasFDerivAt.comp 0 hj).fderiv.symm
  apply localInverse an
  rw [hg.fderiv]
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨⟨ρ,v⟩,w⟩ h
  obtain rfl : ρ = 0 := congrArg Prod.fst h
  have van (j : Fin 4) : D j ((0,v),0) + D j (0,w j) = 0 := by
    rw [← map_add,Prod.mk_add_mk,zero_add,add_zero]
    exact congrFun (congrArg Prod.snd h) j
  have vx : v = 0 := by
    apply detect v
    intro j i hi
    have k := van j
    rw [vertical,angular] at k
    let f := s.alpha 0 (c j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (c j))
    have eq := congrArg f k
    dsimp only [f] at eq
    rw [map_add,s.legendrian _ _ _ _ (vis j),add_zero,map_zero] at eq
    unfold skyKod
    change s.alpha 0 i (atlasCoord (s.phi 0) (Q 0 false false (grid j)) i)
      (fderiv ℂ (fun y => atlasCoord (s.phi 0) (Q (0,y) false false (grid j)) i) 0 v) = 0
    rw [zero]
    have hol (A : ι) (hA : AtlasInChart (s.O 0) (s.sky false false (grid j)) A) :
        IsAtlasHolAt (s.O 0) (s.phi 0) (fun y => Q (0,y) false false (grid j)) 0 A := by
      have loc : AtlasInChart (s.O (0 : B × MPt).1)
          (Q 0 false false (grid j)) A := by rw [zero]; exact hA
      have g := fibreRead s Q false false 0 0 (grid j) A
        (allCharts s Q (t := 0) s.zero (i := c j) (rd false false (grid j)) loc)
      have d : DifferentiableAt ℂ (fun y : MPt => (y,grid j)) 0 :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact ⟨d.continuousAt.tendsto.eventually g.1,
        DifferentiableAt.comp (g := fun p : MPt × Z =>
          atlasCoord (s.phi 0) (Q (0,p.1) false false p.2) A)
          (f := fun y : MPt => (y,grid j)) 0 g.2 d⟩
    have cov := covariant (fibre s 0 s.zero) (hol _ (vis j)) (hol _ hi) v
    change s.alpha 0 i (atlasCoord (s.phi 0) (Q 0 false false (grid j)) i) _ =
      _ * s.alpha 0 (c j) (atlasCoord (s.phi 0) (Q 0 false false (grid j)) (c j)) _ at cov
    rw [zero] at cov
    exact cov.trans (mul_eq_zero.mpr (Or.inr eq))
  subst v
  have hw : w = 0 := by
    funext j
    apply s.embedded.2 _ _ _ _ (vis j)
    have h' := van j
    rw [show (((0 : B),(0 : MPt)),(0 : Z)) = 0 from rfl,map_zero,zero_add,angular] at h'
    exact h'.trans (map_zero _).symm
  rw [hw]
  rfl

/-- Four actual hits force equality of the point parameters even if the
two parametrizations differ. The four new angles need not be specified. -/
private theorem imageUnique [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (Q : Family B ι) (zero : Q 0 = s.sky)
    (hc : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧ IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (read : ∀ a b z i, AtlasInChart (s.O 0) (Q 0 a b z) i → s.HolAt Q a b 0 z i)
    (grid : Ang)
    (detect : ∀ v : MPt, (∀ j i, AtlasInChart (s.O 0) (s.sky false false (grid j)) i →
      skyKod (s.phi 0) (s.alpha 0) (fun x => Q (0,x)) 0 v false false (grid j) i = 0) → v = 0) :
    ∀ᶠ t in 𝓝 (0 : Compare B),
      (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
        (Q t.1 false false (grid j)) (Q (other t) a b z)) → t.1.2 = t.2 := by
  have rd (a b : Bool) (z : Z) : s.HolAt Q a b 0 z (s.sky a b z).1 := by
    apply read
    rw [zero]
    exact (s.compatible _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  obtain ⟨U,hU,inj⟩ := markedInverse s Q zero rd grid detect
  obtain ⟨W,hW,V,hV,sub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨r,hr,subr⟩ := Metric.mem_nhds_iff.mp hV
  have comp : ContinuousAt (fun t : Compare B => other t) 0 :=
    (continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_snd
  have step := Filter.eventually_all.mpr fun j : Fin 4 =>
    nearValue s Q zero hc rd (grid j) (Metric.ball (grid j) r) (Metric.ball_mem_nhds _ hr)
  filter_upwards [step,(continuous_fst.tendsto (0 : Compare B)) hW,comp.tendsto hW] with t ht h k
  intro hits
  choose w hw eq using fun j => ht j (hits j)
  have wmem : w ∈ V := subr ((dist_pi_lt_iff hr).mpr hw)
  have m : (t.1,grid) ∈ U := sub (show (t.1,grid) ∈ W ×ˢ V from ⟨h,mem_of_mem_nhds hV⟩)
  have n : (other t,w) ∈ U := sub (show (other t,w) ∈ W ×ˢ V from ⟨k,wmem⟩)
  have e : (t.1,grid) = (other t,w) := inj m n (Prod.ext rfl (funext eq))
  exact congrArg (fun p : Mark B => p.1.2) e

/-- The marked tangent section has the same derivative as the actual
glued chart, including at the original representatives. -/
private theorem centralInjective (s : RelativeContactSeed B ι) (Q : Family B ι)
    {I : Type} (U : I → Opens SkySpinPoint) (A : I → ι) (q : B × MPt → I → SkySpinPoint → Y)
    (grid : Fin 4 → Z) (C : Fin 4 → ι) (e : Fin 4 ≃ FixedTangent.Index)
    (cover : ∀ x, ∃ i, x ∈ U i)
    (center : ∀ i a b z, skySpinChart a b z ∈ U i →
      AtlasInChart (s.O 0) (s.sky a b z) (A i) ∧
      q 0 i (skySpinChart a b z) = atlasCoord (s.phi 0) (s.sky a b z) (A i))
    (vis : ∀ j, AtlasInChart (s.O 0) (s.sky false false (grid j)) (C j))
    (diff : ∀ v : MPt, ∃ w,
      IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) (s.O 0) (s.phi 0) s.sky w ∧
      (∀ i a b z, skySpinChart a b z ∈ U i →
        fderiv ℂ (fun t => q (0,t) i (skySpinChart a b z)) 0 v = w a b z (A i)) ∧
      ∀ j, s.alpha 0 (C j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (C j))
        (w false false (grid j) (C j)) = v (e j))
    (read : ∀ᶠ t in 𝓝 (0 : B × MPt), ∀ i a b z, skySpinChart a b z ∈ U i →
      AtlasInChart (s.O t.1) (Q t a b z) (A i) ∧
      atlasCoord (s.phi t.1) (Q t a b z) (A i) = q t i (skySpinChart a b z)) :
    ∀ v : MPt, (∀ j i, AtlasInChart (s.O 0) (s.sky false false (grid j)) i →
      skyKod (s.phi 0) (s.alpha 0) (fun u => Q (0,u)) 0 v false false (grid j) i = 0) → v = 0 := by
  intro v vanish
  obtain ⟨w,ambient,eq,values⟩ := diff v
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  obtain ⟨i,mem⟩ := cover (skySpinChart false false (grid j))
  have hi := (center i false false (grid j) mem).1
  have zeroAt := vanish j (A i) hi
  have inc : ContinuousAt (fun y : MPt => ((0 : B),y)) 0 := continuousAt_const.prodMk continuousAt_id
  have sameRead : (fun t => atlasCoord (s.phi 0) (Q (0,t) false false (grid j)) (A i))
      =ᶠ[𝓝 (0 : MPt)] fun t => q (0,t) i (skySpinChart false false (grid j)) :=
    (inc.tendsto.eventually read).mono fun _ h => (h i false false (grid j) mem).2
  change s.alpha 0 (A i) (atlasCoord (s.phi 0) (Q (0,0) false false (grid j)) (A i))
    (fderiv ℂ (fun t => atlasCoord (s.phi 0) (Q (0,t) false false (grid j)) (A i)) 0 v) = 0 at zeroAt
  have h0 : atlasCoord (s.phi 0) (Q (0,0) false false (grid j)) (A i) =
      q 0 i (skySpinChart false false (grid j)) := sameRead.self_of_nhds
  rw [sameRead.fderiv_eq,h0,(center i false false (grid j) mem).2,
    eq i false false (grid j) mem] at zeroAt
  have d := ambient.2.2 false false (grid j) false false (grid j) (A i) (C j)
    trivial ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ hi (vis j)
  have f := frame (fibre s 0 s.zero) hi (vis j)
  have h := (s.contact 0 s.zero).2.2.2.2 (A i) (C j)
    (atlasCoord (s.phi 0) (s.sky false false (grid j)) (A i)) f.1 (w false false (grid j) (A i))
  have eF : s.phi 0 (A i) (C j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (A i)) =
      atlasCoord (s.phi 0) (s.sky false false (grid j)) (C j) := f.2
  rw [d,eF,zeroAt,mul_zero,values j] at h
  exact h

/-- Assemble the actual chart, the persistent geometric conditions and
the rank calculation using the identical atlas-valued map throughout. -/
theorem S_h_3_relative_support_v4_v1 (family : T_h_3_relative_sup_family_v4)
    (embedding : T_h_3_relative_embedding_v4) (polarization : T_h_3_relative_polarization_v4)
    (fixed : T_h_3_complete_support_persistence_v4)
    (osgood : T_holo_osgood) (smooth : T_4_2_holo_map_smooth_germ)
    (neg : T_4_2_sky_p1_refined_section_zero) (dn : T_d_7_raw_central_density)
    (normal : T_h_3_raw_global_normal_v4) (complete : T_4_2_sky_normal_completeness) :
    T_h_3_relative_support_v4 := by
  intro B ι _ _ _ s
  let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
  obtain ⟨I,hI,U,A,q,C,e,cover,center,near,vis,diff,normalAtZero,chart⟩ := family B ι s
  obtain ⟨Q,zero,read,comp,localRead⟩ := glue osgood s U A q cover center near
  have hi := centralInjective s Q U A q grid C e cover center vis diff localRead
  have emb := embedding s Q zero read comp (fun v hv =>
    hi v fun j i h => hv false false (grid j) i h)
  have pol := polarization s Q zero read comp
  have base : ∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V :=
    (continuous_fst.tendsto (0 : B × MPt)) (s.op.mem_nhds s.zero)
  have atSky : ∀ᶠ t in 𝓝 (0 : B × MPt),
      IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 := by
    filter_upwards [base,read.eventually_nhds,comp.eventually_nhds,emb,pol] with t b r c h p
    exact incidenceAt s Q smooth neg fixed t.1 t.2 b r c h.1 p h.2
  have equiv := imageUnique s Q zero (base.and comp) read.self_of_nhds grid hi
  obtain ⟨p,mark,analytic,p0,values,forward,backward,classify⟩ := chart
  refine ⟨Q,zero,relativeIncidence s Q read atSky,?_,equiv,I,hI,U,A,q,C,e,cover,center,near,vis,
    diff,normalAtZero,p,mark,analytic,p0,values,?_,forward,backward,classify⟩
  · filter_upwards [base,read,read.eventually_nhds,atSky,atSky.eventually_nhds]
      with t bt rt nr sky ns
    have h₁ : ContinuousAt (fun y : MPt => (t.1,y)) t.2 :=
      continuousAt_const.prodMk continuousAt_id
    refine ⟨bt,sky,jets dn normal complete (fibre s t.1 bt) (fun x => Q (t.1,x)) t.2
      (h₁.tendsto.eventually ns) ?_,?_⟩
    · intro a b z i hv
      have h₂ : ContinuousAt (fun y : MPt × Z => ((t.1,y.1),y.2)) (t.2,z) :=
        (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
      have h₃ : ContinuousAt (fun y : MPt × Z => (t.1,y.1)) (t.2,z) :=
        continuousAt_const.prodMk continuousAt_fst
      filter_upwards [h₂.tendsto.eventually (rt a b z i hv).1,
        h₃.tendsto.eventually nr] with p hp hh
      exact fibreRead s Q a b t.1 p.1 p.2 i (hh a b p.2 i hp)
    intro a b z i vi
    have h := rt a b z i vi
    have onto := sky.2.2.2.2.2.2 a b z i vi
    exact ⟨h,onto,totalRank (fun y : (B × MPt) × Z =>
      atlasCoord (s.phi y.1.1) (Q y.1 a b y.2) i) t.1 t.2 z h.2 onto⟩
  · let slice : MPt → (Fin 4 ⊕ Fin 6) → ℂ := fun t => Sum.elim (fun j => t (e j)) (fun _ => 0)
    have c : Continuous slice := by
      apply continuous_pi
      intro j
      cases j with
      | inl k => exact continuous_apply (e k)
      | inr _ => exact continuous_const
    have z : slice 0 = 0 := by funext j; cases j <;> rfl
    have h : Tendsto (fun t : B × MPt => (t.1,slice t.2)) (𝓝 0) (𝓝 0) := by
      have ht := c.tendsto (0 : MPt)
      rw [z] at ht
      exact (continuous_fst.tendsto (0 : B × MPt)).prodMk_nhds
        (ht.comp (continuous_snd.tendsto (0 : B × MPt)))
    filter_upwards [h.eventually forward,localRead] with t ht r
    refine ⟨ht.2,?_⟩
    intro i a b w hw
    exact ⟨(r i a b w hw).1,(r i a b w hw).2.trans (values t i (skySpinChart a b w))⟩

end ProjectiveTwistorEinsteinGerms.Cards
