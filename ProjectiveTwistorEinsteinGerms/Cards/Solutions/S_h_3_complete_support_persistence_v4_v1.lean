module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_support_persistence_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_embedded_persistence_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_polarization_persistence_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_joint_submersion_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_support_gluing_v4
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

open Filter Topology Set Metric

variable {ι : Type}
private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev Sky (ι : Type) := Bool → Bool → Z → ι × Y
private abbrev Vis (s : RawCentralContactSeed ι) (Q : Sky ι) (a b : Bool) (z : Z) (i : ι) :=
  AtlasInChart s.O (Q a b z) i

private theorem same (s : RawCentralContactSeed ι) {p q : ι × Y} {i : ι}
    (h : AtlasSame s.O s.phi p q) (k : AtlasInChart s.O q i) :
    AtlasInChart s.O p i ∧ atlasCoord s.phi p i = atlasCoord s.phi q i := by
  have n : s.phi p.1 q.1 p.2 ∈ s.O q.1 i := by rw [h.2]; exact k
  obtain ⟨m,e⟩ := s.atlas.2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨m, e.symm.trans (congrArg (s.phi q.1 i) h.2)⟩

private theorem frame (s : RawCentralContactSeed ι) {p : ι × Y} {i j : ι}
    (a : AtlasInChart s.O p i) (b : AtlasInChart s.O p j) :
    atlasCoord s.phi p i ∈ s.O i j ∧ s.phi i j (atlasCoord s.phi p i) = atlasCoord s.phi p j :=
  same s (p := (i, atlasCoord s.phi p i)) (q := p)
    ⟨s.atlas.2.2.2.2.1 _ _ a,s.atlas.2.2.2.2.2.1 _ _ _ a⟩ b

private theorem covariant (s : RawCentralContactSeed ι)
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

private theorem contactDifferentiable (s : RawCentralContactSeed ι)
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
private theorem oneRuling (s : RawCentralContactSeed ι)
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

private theorem legendrian (s : RawCentralContactSeed ι)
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

private abbrev Joint (s : RawCentralContactSeed ι) (Q : MPt → Sky ι) (x : MPt) :=
  ∀ a b z i, Vis s (Q x) a b z i →
    ∀ᶠ p in 𝓝 (x,z), IsAtlasHolAt s.O s.phi (fun u : MPt × Z => Q u.1 a b u.2) p i

private theorem contactFormula (s : RawCentralContactSeed ι) {Q : MPt → Sky ι}
    {x : MPt} {a b : Bool} {z : Z} {i : ι}
    (h : IsAtlasHolAt s.O s.phi (fun u : MPt × Z => Q u.1 a b u.2) (x,z) i) (v : MPt) :
    skyKod s.phi s.alpha Q x v a b z i = s.alpha i (atlasCoord s.phi (Q x a b z) i)
        (fderiv ℂ (fun p : MPt × Z => atlasCoord s.phi (Q p.1 a b p.2) i) (x,z) (v,0)) := by
  have embed : HasFDerivAt (fun y : MPt => (y,z))
      ((ContinuousLinearMap.id ℂ MPt).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
  unfold skyKod
  exact congrArg (fun L : MPt →L[ℂ] Y => s.alpha i (atlasCoord s.phi (Q x a b z) i) (L v))
    (h.2.hasFDerivAt.comp x embed).fderiv

private theorem injectiveNear (s : RawCentralContactSeed ι)
    (smooth : T_4_2_holo_map_smooth_germ) (Q : MPt → Sky ι)
    (joint : Joint s Q 0)
    (hi : ∀ v : MPt, (∀ a b z i, Vis s (Q 0) a b z i → skyKod s.phi s.alpha Q 0 v a b z i = 0) →
      v = 0) :
    ∀ᶠ t in 𝓝 (0 : MPt), ∀ v : MPt, (∀ a b z i, Vis s (Q t) a b z i →
      skyKod s.phi s.alpha Q t v a b z i = 0) → v = 0 := by
  let D := {p : MPt × MPt | ∃ a b z i, Vis s (Q p.1) a b z i ∧
    skyKod s.phi s.alpha Q p.1 p.2 a b z i ≠ 0}
  have tube : ({0} : Set MPt) ×ˢ sphere (0 : MPt) 1 ⊆ interior D := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    obtain rfl : x = 0 := mem_singleton_iff.mp hx
    have nz : v ≠ 0 := by intro e; simp [e] at hv
    have h : ∃ a b z i, Vis s (Q 0) a b z i ∧ skyKod s.phi s.alpha Q 0 v a b z i ≠ 0 := by
      by_contra none
      apply nz
      apply hi
      intro a b z i vis
      by_contra ne
      exact none ⟨a,b,z,i,vis,ne⟩
    obtain ⟨a,b,z,i,vis,k⟩ := h
    let q := fun u : MPt × Z => atlasCoord s.phi (Q u.1 a b u.2) i
    have j := joint a b z i vis
    have m := (s.atlas.2.1 _ _).2 (frame s vis vis).1
    have ka : ContinuousAt (s.alpha i) (q (0,z)) :=
      ((s.contact.2.1 i).differentiableAt ((s.atlas.1 i).mem_nhds m)).continuousAt
    have c : ContinuousAt q (0,z) := j.self_of_nhds.2.continuousAt
    have d₂ := smooth _ _ q (0,z) (j.mono fun _ g => g.2) 2
    have d := (d₂.fderiv_right (m := 1) (by norm_num)).continuousAt
    have em : ContinuousAt (fun p : MPt × MPt => (p.1,z)) (0,v) :=
      continuousAt_fst.prodMk continuousAt_const
    have ct : ContinuousAt (fun p : MPt × MPt =>
        s.alpha i (q (p.1,z)) (fderiv ℂ q (p.1,z) (p.2,0))) (0,v) :=
      ((ka.comp (f := q) c).comp (f := fun p : MPt × MPt => (p.1,z)) em).clm_apply
        ((d.comp (f := fun p : MPt × MPt => (p.1,z)) em).clm_apply
          (continuousAt_snd.prodMk continuousAt_const))
    rw [contactFormula s (Q := Q) (a := a) (b := b) j.self_of_nhds] at k
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [em.tendsto.eventually j, ct.eventually (eventually_ne_nhds k)] with p hp kn
    refine ⟨a,b,z,i,hp.1.self_of_nhds,?_⟩
    rw [contactFormula s (Q := Q) (a := a) (b := b) (x := p.1) (z := z) hp]
    exact kn
  obtain ⟨B,E,op,_,cover,covered,inside⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior tube
  filter_upwards [op.mem_nhds (cover (mem_singleton 0))] with t ht
  intro v hv
  by_contra h
  let u := (‖v‖ : ℂ)⁻¹ • v
  have mem : u ∈ sphere (0 : MPt) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have ok : (t,u) ∈ D := interior_subset (inside ⟨ht,covered mem⟩)
  obtain ⟨a,b,z,i,vis,ne⟩ := ok
  have zero := hv a b z i vis
  unfold skyKod at zero ne
  apply ne
  change s.alpha i _ (fderiv ℂ (fun y => atlasCoord s.phi (Q y a b z) i) t u) = 0
  unfold u
  rw [map_smul,map_smul,zero,smul_zero]

private theorem kodSection (s : RawCentralContactSeed ι) (smooth : T_4_2_holo_map_smooth_germ)
    (Q : MPt → Sky ι) (t : MPt)
    (joint : Joint s Q t) (hc : ∀ᶠ u in 𝓝 t, IsSkyChartCompatible s.O s.phi (Q u))
    (v : MPt) : IsSkyLineSection s.O s.phi s.c (Q t) 0 0 (skyKod s.phi s.alpha Q t v) := by
  have fixed (a b : Bool) (z : Z) (i : ι) (h : Vis s (Q t) a b z i) :
      IsAtlasHolAt s.O s.phi (fun y => Q y a b z) t i := by
    have e : DifferentiableAt ℂ (fun y : MPt => (y,z)) t :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have f := (joint a b z i h).self_of_nhds
    exact ⟨e.continuousAt.tendsto.eventually f.1,
      DifferentiableAt.comp (f := fun y : MPt => (y,z))
        (g := fun u : MPt × Z => atlasCoord s.phi (Q u.1 a b u.2) i) t f.2 e⟩
  have eq (a b : Bool) (z : Z) (c d : Bool) (w : Z) (i : ι)
      (ang : P1P1Same a b z c d w) (h : Vis s (Q t) c d w i) :
      skyKod s.phi s.alpha Q t v a b z i = skyKod s.phi s.alpha Q t v c d w i := by
    have e : (fun y => atlasCoord s.phi (Q y a b z) i) =ᶠ[𝓝 t]
        (fun y => atlasCoord s.phi (Q y c d w) i) := by
      filter_upwards [hc,(fixed c d w i h).1] with y k hy
      exact (same s (k _ _ _ _ _ _ ang) hy).2
    unfold skyKod
    have sameAt : atlasCoord s.phi (Q t a b z) i = atlasCoord s.phi (Q t c d w) i := e.self_of_nhds
    rw [e.fderiv_eq, sameAt]
  refine ⟨?_, fun a b z i j hi hj => covariant s (fixed _ _ _ _ hi) (fixed _ _ _ _ hj) v, ?_, ?_⟩
  · intro a b i z hz
    have H := joint a b z i hz
    have e : DifferentiableAt ℂ (fun w : Z => (t,w)) z :=
      (differentiableAt_const t).prodMk differentiableAt_id
    have d := (contactDifferentiable s smooth H (v,0)).comp z e
    apply DifferentiableAt.differentiableWithinAt
    apply d.congr_of_eventuallyEq
    filter_upwards [e.continuousAt.tendsto.eventually H] with w hw
    exact contactFormula s (Q := Q) (a := a) (b := b) (x := t) (z := w) hw v
  · intro b z i nz _ h
    rw [zpow_zero,one_mul]
    exact eq false b z true b (z.1⁻¹,z.2) i ⟨Or.inr ⟨by decide,nz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ h
  · intro a z i nz _ h
    rw [zpow_zero,one_mul]
    exact eq a false z a true (z.1,z.2⁻¹) i ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,nz,rfl⟩⟩ h

private theorem kodSurj (dn : T_d_7_raw_central_density)
    (s : RawCentralContactSeed ι) (Q : MPt → Sky ι) (t : MPt)
    (center : Q t = s.sky)
    (inj : ∀ v, (∀ a b z i, Vis s (Q t) a b z i → skyKod s.phi s.alpha Q t v a b z i = 0) → v = 0)
    (kod : ∀ v, IsSkyLineSection s.O s.phi s.c (Q t) 0 0 (skyKod s.phi s.alpha Q t v)) :
    ∀ l, IsSkyLineSection s.O s.phi s.c (Q t) 0 0 l → ∃ v : MPt,
      ∀ a b z i, Vis s (Q t) a b z i → l a b z i = skyKod s.phi s.alpha Q t v a b z i := by
  classical
  obtain ⟨m,hm,mn⟩ := s.polarized
  let pol : RawCentralPolarization s := ⟨m,hm,mn⟩
  obtain ⟨mem,_,_,_,_,_,e,_,_⟩ := dn ι s pol
  let extend (l : RawCentralContactValues ι) : RawCentralContactValues ι :=
    fun a b z i => if Vis s (Q t) a b z i then l a b z i else 0
  have read (l : RawCentralContactValues ι) (a b : Bool) (z : Z) (i : ι) (h : Vis s (Q t) a b z i) :
      extend l a b z i = l a b z i := ite_eq_left h
  have belongs (l : RawCentralContactValues ι) (hl : IsSkyLineSection s.O s.phi s.c (Q t) 0 0 l) :
      extend l ∈ pol.contactH0 := by
    apply (mem _).mpr
    unfold RawCentralContactSeed.IsContactH0
    rw [← center]
    refine ⟨fun _ _ _ _ h => ite_eq_right h,?_,?_,?_,?_⟩
    · intro a b i
      exact (hl.1 a b i).congr (fun z hz => read l a b z i hz)
    · intro a b z i j hi hj
      rw [read l a b z i hi, read l a b z j hj]
      exact hl.2.1 _ _ _ _ _ hi hj
    · intro b z i nz h k
      rw [read l _ _ _ _ h, read l _ _ _ _ k]
      exact hl.2.2.1 _ _ _ nz h k
    · intro a z i nz h k
      rw [read l _ _ _ _ h, read l _ _ _ _ k]
      exact hl.2.2.2 _ _ _ nz h k
  let K : MPt →ₗ[ℂ] pol.contactH0 := {
    toFun := fun v => ⟨_,belongs _ (kod v)⟩
    map_add' := by
      intro v w
      apply Subtype.ext
      funext a b z i
      change extend (skyKod s.phi s.alpha Q t (v + w)) a b z i =
        extend (skyKod s.phi s.alpha Q t v) a b z i + extend (skyKod s.phi s.alpha Q t w) a b z i
      by_cases h : Vis s (Q t) a b z i
      · simp only [extend,ite_eq_left h,skyKod,map_add]
      · simp only [extend,ite_eq_right h,add_zero]
    map_smul' := by
      intro c v
      apply Subtype.ext
      funext a b z i
      change extend (skyKod s.phi s.alpha Q t (c • v)) a b z i =
        c • extend (skyKod s.phi s.alpha Q t v) a b z i
      by_cases h : Vis s (Q t) a b z i
      · simp only [extend,ite_eq_left h,skyKod,map_smul]
      · simp only [extend,ite_eq_right h,smul_zero] }
  have ik : Function.Injective K := by
    apply (injective_iff_map_eq_zero K).mpr
    intro v hv
    apply inj v
    intro a b z i h
    rw [← read (skyKod s.phi s.alpha Q t v) a b z i h]
    exact congrArg (fun f : pol.contactH0 => f.val a b z i) hv
  have dim : Module.finrank ℂ MPt = Module.finrank ℂ pol.contactH0 := by
    rw [← e.finrank_eq,Module.finrank_pi,Module.finrank_fin_fun,Fintype.card_prod,Fintype.card_fin]
  let : FiniteDimensional ℂ pol.contactH0 := Module.Finite.equiv e
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := K) dim).mp ik
  intro l hl
  obtain ⟨v,hv⟩ := onto ⟨_,belongs l hl⟩
  refine ⟨v,?_⟩
  intro a b z i h
  rw [← read l a b z i h, ← read (skyKod s.phi s.alpha Q t v) a b z i h]
  exact congrArg (fun f : pol.contactH0 => f.val a b z i) hv.symm

/-- Extend the marked rank conditions by compactness. On each resulting
embedded polarized sky the contact pullback vanishes on both rulings.
The actual contact Kodaira sections form all sections by injectivity
and the four-dimensional description for that very sky. -/
theorem S_h_3_complete_support_persistence_v4_v1
    (embedded : T_h_3_embedded_persistence_v4)
    (polarized : T_h_3_polarization_persistence_v4)
    (rank : T_h_3_raw_joint_submersion_v4)
    (rechart : T_4_2_ray_atlas_chart) (smooth : T_4_2_holo_map_smooth_germ)
    (neg : T_4_2_sky_p1_refined_section_zero) (dn : T_d_7_raw_central_density)
    (glue : T_h_3_support_gluing_v4) :
    T_h_3_complete_support_persistence_v4 := by
  have main :
    ∀ {ι : Type} (seed : RawCentralContactSeed ι)
      (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
      Q 0 = seed.sky →
      (∃ V ∈ 𝓝 (0 : MPt), ∀ a b,
        IsAtlasHolOn seed.O seed.phi (V ×ˢ Set.univ) (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2)) →
      (∀ᶠ t in 𝓝 (0 : MPt), IsSkyChartCompatible seed.O seed.phi (Q t)) →
      (∀ v : MPt, (∀ a b z i, AtlasInChart seed.O (seed.sky a b z) i →
        skyKod seed.phi seed.alpha Q 0 v a b z i = 0) → v = 0) →
      IsSkyIncidence seed.U seed.O seed.phi seed.alpha seed.c Q := by
    intro ι s Q zero hQ hc hi
    have emb := embedded s Q zero hQ hc (rank ι s Q zero hQ hc hi)
    have pol := polarized s Q zero hQ hc
    refine ⟨s.atlas,s.contact,hQ,?_⟩
    obtain ⟨V,hV,h⟩ := hQ
    have joint : ∀ᶠ t in 𝓝 (0 : MPt), Joint s Q t := by
      filter_upwards [(show ∀ᶠ t in 𝓝 (0 : MPt), t ∈ V from hV).eventually_nhds]
        with t ht
      intro a b z i vis
      obtain ⟨j,hj⟩ := h a b (t,z) ⟨ht.self_of_nhds,mem_univ z⟩
      have he := (rechart _ _ _ _ _ _ _ _ _ _ s.atlas hj vis).1
      filter_upwards [he.1,continuousAt_fst.tendsto.eventually ht] with p hp k
      obtain ⟨j',hj'⟩ := h a b p ⟨k,mem_univ _⟩
      exact (rechart _ _ _ _ _ _ _ _ _ _ s.atlas hj' hp).1
    have inj := injectiveNear s smooth Q joint.self_of_nhds (by
      intro v hv
      apply hi v
      intro a b z i h
      exact hv _ _ _ _ (by rwa [zero]))
    filter_upwards [emb,pol,joint,inj,hc.eventually_nhds] with t e p j k ct
    have hol (a b : Bool) (z : Z) (i : ι) (h : Vis s (Q t) a b z i) :
        IsAtlasHolAt s.O s.phi (Q t a b) z i := by
      have f := (j _ _ _ _ h).self_of_nhds
      have d : DifferentiableAt ℂ (fun w : Z => (t,w)) z :=
        (differentiableAt_const t).prodMk differentiableAt_id
      exact ⟨d.continuousAt.tendsto.eventually f.1,f.2.comp z d⟩
    have comp := ct.self_of_nhds
    obtain ⟨m,hm,mn⟩ := p
    have leg := legendrian s smooth neg hol comp hm mn
    let r : RawCentralContactSeed ι := {
      U := s.U, O := s.O, phi := s.phi, alpha := s.alpha, c := s.c, sky := Q t
      atlas := s.atlas, contact := s.contact
      holomorphic := by
        intro a b z _
        have vis := (comp a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
        exact ⟨_,hol _ _ _ _ vis⟩
      compatible := comp, embedded := e.1, legendrian := leg, polarized := ⟨m,hm,mn⟩ }
    exact ⟨comp,e.1,leg,⟨m,hm,mn⟩,k,kodSurj dn r Q t rfl k (kodSection s smooth Q t j ct),e.2⟩
  refine ⟨main,?_⟩
  intro ι I s U A q grid C e cover center near vis diff
  obtain ⟨Q,zero,joint,comp,read,derive⟩ := glue s U A q cover center near
  refine ⟨Q,zero,main s Q zero joint comp ?_,read⟩
  intro v vanish
  obtain ⟨w,ambient,eq,values⟩ := diff v
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  obtain ⟨i,mem⟩ := cover (skySpinChart false false (grid j))
  have hi := (center i false false (grid j) mem).1
  have zeroAt := vanish false false (grid j) (A i) hi
  rw [(derive i false false (grid j) mem).2 v, (center i false false (grid j) mem).2,
    eq i false false (grid j) mem] at zeroAt
  have d := ambient.2.2 false false (grid j) false false (grid j) (A i) (C j)
    trivial ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ hi (vis j)
  have f := frame s hi (vis j)
  have h := s.contact.2.2.2.2 (A i) (C j) _ f.1 (w false false (grid j) (A i))
  rw [d,f.2,zeroAt,mul_zero,values j] at h
  exact h

end ProjectiveTwistorEinsteinGerms.Cards
