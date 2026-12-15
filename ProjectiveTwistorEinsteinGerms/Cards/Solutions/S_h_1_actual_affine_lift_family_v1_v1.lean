module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_affine_lift_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_cousin_global
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_refined_section_zero
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

private theorem afSameChart {ι : Type} (C : CalibratedAffineTuple ι)
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × (Fin 5 → ℂ)}
    (same : AtlasSame C.O C.phi p q) (i : ι) :
    (AtlasInChart C.O p i ↔ AtlasInChart C.O q i) ∧
      (AtlasInChart C.O p i → atlasCoord C.phi p i = atlasCoord C.phi q i) := by
  have back : q.2 ∈ C.O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : C.phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := h.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ C.O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (C.phi q.1 i) same.2)

private theorem afPullSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : E) (r : ℂ) (D : Set (E × (ℂ × ℂ))) (f : E × (ℂ × ℂ) → ℂ)
    (h : DifferentiableOn ℂ f D) :
    DifferentiableOn ℂ (fun z => f (s,(r,z))) {z | (s,(r,z)) ∈ D} :=
  h.comp ((differentiableOn_const s).prodMk
    ((differentiableOn_const r).prodMk differentiableOn_id)) (fun _ hz => hz)

private theorem afCousin {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (hglobal : T_4_2_sky_p1_cousin_global) (hzero : T_4_2_sky_p1_refined_section_zero)
    (P : Set E) (W : Bool → Bool → ι → Set (E × (ℂ × ℂ)))
    (c : Bool → Bool → ι → ι → E × (ℂ × ℂ) → ℂ)
    (hP : IsOpen P) (hW : ∀ a b i, IsOpen (W a b i))
    (hbase : ∀ a b i p, p ∈ W a b i → p.1 ∈ P)
    (hcover : ∀ a b s, s ∈ P → ∀ r z : ℂ, ∃ i, (s,(r,z)) ∈ W a b i)
    (hfst : ∀ b i s (r z : ℂ), r ≠ 0 →
      ((s,(r,z)) ∈ W false b i ↔ (s,(r⁻¹,z)) ∈ W true b i))
    (hsnd : ∀ a i s (r z : ℂ), z ≠ 0 →
      ((s,(r,z)) ∈ W a false i ↔ (s,(r,z⁻¹)) ∈ W a true i))
    (hc : ∀ a b i j, DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j))
    (hdelta : ∀ a b i j k, ∀ p ∈ W a b i ∩ W a b j ∩ W a b k,
      c a b i j p + c a b j k p = c a b i k p)
    (hcFst : ∀ b i j s (r z : ℂ), r ≠ 0 → (s,(r,z)) ∈ W false b i →
      (s,(r,z)) ∈ W false b j → c false b i j (s,(r,z)) = r⁻¹ * c true b i j (s,(r⁻¹,z)))
    (hcSnd : ∀ a i j s (r z : ℂ), z ≠ 0 → (s,(r,z)) ∈ W a false i →
      (s,(r,z)) ∈ W a false j → c a false i j (s,(r,z)) = z⁻¹ * c a true i j (s,(r,z⁻¹))) :
    ∃ d : Bool → Bool → ι → E × (ℂ × ℂ) → ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) (W a b i)) ∧
      (∀ a b i j p, p ∈ W a b i → p ∈ W a b j → c a b i j p = d a b j p - d a b i p) ∧
      (∀ b i s (r z : ℂ), r ≠ 0 → (s,(r,z)) ∈ W false b i →
        d false b i (s,(r,z)) = r⁻¹ * d true b i (s,(r⁻¹,z))) ∧
      (∀ a i s (r z : ℂ), z ≠ 0 → (s,(r,z)) ∈ W a false i →
        d a false i (s,(r,z)) = z⁻¹ * d a true i (s,(r,z⁻¹))) := by
  let A (p : (E × ℂ) × ℂ) : E × (ℂ × ℂ) := (p.1.1,(p.1.2,p.2))
  let B (p : E × (ℂ × ℂ)) : (E × ℂ) × ℂ := ((p.1,p.2.1),p.2.2)
  have hA : Differentiable ℂ A :=
    (differentiable_fst.comp differentiable_fst).prodMk
      ((differentiable_snd.comp differentiable_fst).prodMk differentiable_snd)
  have hB : Differentiable ℂ B :=
    (differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd)).prodMk
      (differentiable_snd.comp differentiable_snd)
  let W' a b i := A ⁻¹' W a b i
  let c' a b i j := c a b i j ∘ A
  let P' : Set (E × ℂ) := P ×ˢ univ
  have step (a : Bool) := hglobal (E × ℂ) ι P' (W' a) (c' a)
    (hP.prod isOpen_univ) (fun b i => (hW a b i).preimage hA.continuous)
    (fun i t z hz => hsnd a i t.1 t.2 z hz)
    (fun b t ht z => hcover a b t.1 ht.1 t.2 z)
    (fun b i j => (hc a b i j).comp hA.differentiableOn (fun _ hp => hp))
    (fun b i j k p hp => hdelta a b i j k (A p) hp)
    (fun i j t z hz hi hj => hcSnd a i j t.1 t.2 z hz hi hj)
  choose d' hd' using step
  let d a b i := d' a b i ∘ B
  have hd a b i : DifferentiableOn ℂ (d a b i) (W a b i) :=
    ((hd' a).holo b i).comp hB.differentiableOn
      (fun p hp => ⟨hp,⟨hbase a b i p hp,mem_univ _⟩,mem_univ _⟩)
  have delta a b i j p (hi : p ∈ W a b i) (hj : p ∈ W a b j) :
      c a b i j p = d a b j p - d a b i p :=
    (hd' a).delta b i j (B p) ⟨⟨hi,hj⟩,⟨hbase a b i p hi,mem_univ _⟩,mem_univ _⟩
  have dSnd a i s r z (hz : z ≠ 0) (hi : (s,(r,z)) ∈ W a false i) :
      d a false i (s,(r,z)) = z⁻¹ * d a true i (s,(r,z⁻¹)) :=
    (hd' a).transition i (s,r) z ⟨hbase a false i _ hi,mem_univ _⟩ hz hi
  refine ⟨d, hd, delta, ?_, dSnd⟩
  intro b i s r z hr hi
  let U (b : Bool) (i : ι) : Set ℂ := {w | (s,(r,w)) ∈ W false b i}
  let g (b : Bool) (i : ι) (w : ℂ) := d false b i (s,(r,w)) - r⁻¹ * d true b i (s,(r⁻¹,w))
  have hU b i : IsOpen (U b i) := (hW false b i).preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hg b i : DifferentiableOn ℂ (g b i) (U b i) := by
    have L := afPullSlice s r (W false b i) (d false b i) (hd false b i)
    have R := (afPullSlice s r⁻¹ (W true b i) (d true b i) (hd true b i)).mono
      (fun w hw => (hfst b i s r w hr).mp hw)
    exact L.fun_sub ((differentiableOn_const (c := r⁻¹)).fun_mul R)
  have local_eq b i j w (hw : w ∈ U b i ∩ U b j) : g b i w = g b j w := by
    have dn := delta false b i j (s,(r,w)) hw.1 hw.2
    have ds := delta true b i j (s,(r⁻¹,w))
      ((hfst b i s r w hr).mp hw.1) ((hfst b j s r w hr).mp hw.2)
    have he := hcFst b i j s r w hr hw.1 hw.2
    dsimp [g]
    linear_combination dn - r⁻¹ * ds - he
  have tw i w (hw : w ≠ 0) (hi : w ∈ U false i) :
      g false i w = w⁻¹ * g true i w⁻¹ := by
    dsimp [g]
    rw [dSnd false i s r w hw hi, dSnd true i s r⁻¹ w hw ((hfst false i s r w hr).mp hi)]
    ring
  have hs : s ∈ P := hbase false b i (s,(r,z)) hi
  exact sub_eq_zero.mp (hzero ι U g hU (fun b w => hcover false b s hs r w)
    (fun i w hw => hsnd false i s r w hw) hg local_eq tw b i z hi)

private theorem afOldLiftAt {ι : Type} (C : CalibratedAffineTuple ι)
    (h : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau) :
    ∃ V ∈ 𝓝 (0 : MPt), IsOpen V ∧ ∀ x ∈ V,
      IsHoloAtlas 5 C.U C.O C.phi → IsSkyChartCompatible C.O C.phi (C.Q x) →
      H1ActualAffineSkyLiftAtV1 C x (C.tau x) := by
  let A := {x | (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
    DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 a b y.2 i) (x,z)) ∧
    (∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
      AtlasInChart C.O (C.Q x false b z) i → AtlasInChart C.O (C.Q x true b (z.1⁻¹,z.2)) i →
      C.tau x false b z i = C.tau x true b (z.1⁻¹,z.2) i) ∧
    (∀ (a : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
      AtlasInChart C.O (C.Q x a false z) i → AtlasInChart C.O (C.Q x a true (z.1,z.2⁻¹)) i →
      C.tau x a false z i = C.tau x a true (z.1,z.2⁻¹) i) ∧
    (∀ (a b : Bool) (z : ℂ × ℂ) (i j : ι), AtlasInChart C.O (C.Q x a b z) i →
      AtlasInChart C.O (C.Q x a b z) j →
      let y := atlasCoord C.phi (C.Q x a b z) i
      C.tau x a b z j = (C.c i j y)⁻¹ * C.tau x a b z i + C.a i j y)}
  have hA : A ∈ 𝓝 (0 : MPt) := h.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩
  refine ⟨interior A, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hA),
    isOpen_interior, ?_⟩
  intro x hx hAtlas hCompat
  have hAt : x ∈ A := interior_subset hx
  refine ⟨?_, ?_, ?_, hAt.2.2.2⟩
  · intro a b i z hz
    exact (((hAt.1 a b z i hz).comp z
      ((differentiableAt_const x).prodMk differentiableAt_id))).differentiableWithinAt
  · intro b z i hr hi
    have hSame := hCompat false b z true b (z.1⁻¹,z.2)
      ⟨Or.inr ⟨by decide,hr,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact hAt.2.1 b z i hr hi ((afSameChart C hAtlas hSame i).1.mp hi)
  · intro a z i hz hi
    have hSame := hCompat a false z a true (z.1,z.2⁻¹)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩
    exact hAt.2.2.1 a z i hz hi ((afSameChart C hAtlas hSame i).1.mp hi)

theorem S_h_1_actual_affine_lift_family_v1_v1
    (hglobal : T_4_2_sky_p1_cousin_global) (hzero : T_4_2_sky_p1_refined_section_zero) :
    T_h_1_actual_affine_lift_family_v1 := by
  intro E ι _ _ _ P C site μ h
  classical
  let W := h1ActualAffineSkyWindowV1 P C site
  let y (a b : Bool) (i : ι) (p : E × (ℂ × ℂ)) := atlasCoord (C p.1).phi ((C p.1).Q (site p.1) a b p.2) i
  have cover a b s (hs : s ∈ P) (r z : ℂ) : ∃ i, (s,(r,z)) ∈ W a b i := by
    let q := (C s).Q (site s) a b (r,z)
    exact ⟨q.1,hs,((h.compatible s hs) a b (r,z) a b (r,z) ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1⟩
  have ov a b i j p (hi : p ∈ W a b i) (hj : p ∈ W a b j) :
      y a b i p ∈ (C p.1).O i j ∧ (C p.1).phi i j (y a b i p) = y a b j p := by
    have hh : AtlasSame (C p.1).O (C p.1).phi ((C p.1).Q (site p.1) a b p.2) (i,y a b i p) :=
      ⟨hi.2,rfl⟩
    obtain ⟨vis,same⟩ := afSameChart (C p.1) (h.atlas p.1 hi.1) hh j
    exact ⟨vis.mp hj.2,(same hj.2).symm⟩
  have fst b i (s : E) (r z : ℂ) (hr : r ≠ 0) :
      ((s,(r,z)) ∈ W false b i ↔ (s,(r⁻¹,z)) ∈ W true b i) ∧
      ((s,(r,z)) ∈ W false b i → y false b i (s,(r,z)) = y true b i (s,(r⁻¹,z))) := by
    have go (hs : s ∈ P) :=
      afSameChart (C s) (h.atlas s hs)
        ((h.compatible s hs) false b (r,z) true b (r⁻¹,z)
          ⟨Or.inr ⟨by decide,hr,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩) i
    exact ⟨⟨fun hp => ⟨hp.1,(go hp.1).1.mp hp.2⟩,fun hp => ⟨hp.1,(go hp.1).1.mpr hp.2⟩⟩,
      fun hp => (go hp.1).2 hp.2⟩
  have snd a i (s : E) (r z : ℂ) (hz : z ≠ 0) :
      ((s,(r,z)) ∈ W a false i ↔ (s,(r,z⁻¹)) ∈ W a true i) ∧
      ((s,(r,z)) ∈ W a false i → y a false i (s,(r,z)) = y a true i (s,(r,z⁻¹))) := by
    have go (hs : s ∈ P) :=
      afSameChart (C s) (h.atlas s hs)
        ((h.compatible s hs) a false (r,z) a true (r,z⁻¹)
          ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩) i
    exact ⟨⟨fun hp => ⟨hp.1,(go hp.1).1.mp hp.2⟩,fun hp => ⟨hp.1,(go hp.1).1.mpr hp.2⟩⟩,
      fun hp => (go hp.1).2 hp.2⟩
  have mu_ne a b i p (hp : p ∈ W a b i) : μ a b i p ≠ 0 :=
    h.polar_nonzero p.1 hp.1 a b p.2 i hp.2
  have mu_ov a b i j p (hi : p ∈ W a b i) (hj : p ∈ W a b j) :
      μ a b j p = (C p.1).c i j (y a b i p) * μ a b i p :=
    (h.polar p.1 hi.1).2.1 a b p.2 i j hi.2 hj.2
  have mult_ne a b i j p (hi : p ∈ W a b i) (hj : p ∈ W a b j) :
      (C p.1).c i j (y a b i p) ≠ 0 := by
    intro hn
    exact mu_ne a b j p hj (by rw [mu_ov a b i j p hi hj,hn,zero_mul])
  have mu_fst b i (s : E) (r z : ℂ) (hr : r ≠ 0) (hi : (s,(r,z)) ∈ W false b i) :
      μ false b i (s,(r,z)) = r⁻¹ * μ true b i (s,(r⁻¹,z)) := by
    simpa only [zpow_neg_one] using (h.polar s hi.1).2.2.1 b (r,z) i hr hi.2
      (((fst b i s r z hr).1.mp hi).2)
  have mu_snd a i (s : E) (r z : ℂ) (hz : z ≠ 0) (hi : (s,(r,z)) ∈ W a false i) :
      μ a false i (s,(r,z)) = z⁻¹ * μ a true i (s,(r,z⁻¹)) := by
    simpa only [zpow_neg_one] using (h.polar s hi.1).2.2.2 a (r,z) i hz hi.2
      (((snd a i s r z hz).1.mp hi).2)
  let c a b i j (p : E × (ℂ × ℂ)) := μ a b j p * (C p.1).a i j (y a b i p)
  have c_an a b i j : DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j) :=
    ((h.polar_an a b j).mono inter_subset_right).fun_mul (h.shift_an a b i j)
  have c_sum a b i j k p (hp : p ∈ W a b i ∩ W a b j ∩ W a b k) :
      c a b i j p + c a b j k p = c a b i k p := by
    obtain ⟨hi,hij⟩ := ov a b i j p hp.1.1 hp.1.2
    have hj := (ov a b j k p hp.1.2 hp.2).1
    have he := (h.torsor p.1 hp.1.1.1).2.2 i j k (y a b i p) hi (by rwa [hij])
    rw [hij] at he
    dsimp [c]
    rw [he, mu_ov a b j k p hp.1.2 hp.2]
    field_simp [mult_ne a b j k p hp.1.2 hp.2]
    ring
  have c_fst b i j s (r z : ℂ) (hr : r ≠ 0) (hi : (s,(r,z)) ∈ W false b i) (hj : (s,(r,z)) ∈ W false b j) :
      c false b i j (s,(r,z)) = r⁻¹ * c true b i j (s,(r⁻¹,z)) := by
    dsimp [c]
    rw [mu_fst b j s r z hr hj, (fst b i s r z hr).2 hi, mul_assoc]
  have c_snd a i j s (r z : ℂ) (hz : z ≠ 0) (hi : (s,(r,z)) ∈ W a false i) (hj : (s,(r,z)) ∈ W a false j) :
      c a false i j (s,(r,z)) = z⁻¹ * c a true i j (s,(r,z⁻¹)) := by
    dsimp [c]
    rw [mu_snd a j s r z hz hj, (snd a i s r z hz).2 hi, mul_assoc]
  obtain ⟨d, d_an, d_eq, d_fst, d_snd⟩ := afCousin hglobal hzero P W c h.open_base h.open_window
    (fun _ _ _ _ hp => hp.1) cover (fun b i s r z hr => (fst b i s r z hr).1)
    (fun a i s r z hz => (snd a i s r z hz).1) c_an c_sum c_fst c_snd
  let T a b i (p : E × (ℂ × ℂ)) := d a b i p / μ a b i p
  have T_an a b i : DifferentiableOn ℂ (T a b i) (W a b i) := by
    unfold T
    simp_rw [div_eq_mul_inv]
    exact (d_an a b i).fun_mul ((h.polar_an a b i).inv (mu_ne a b i))
  have T_at s (hs : s ∈ P) :
      H1ActualAffineSkyLiftAtV1 (C s) (site s) (fun a b z i => T a b i (s,z)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b i
      exact (T_an a b i).comp ((differentiableOn_const s).prodMk differentiableOn_id)
        (fun z hz => ⟨hs,hz⟩)
    · rintro b ⟨r,z⟩ i hr hi
      dsimp [T]
      rw [d_fst b i s r z hr ⟨hs,hi⟩, mu_fst b i s r z hr ⟨hs,hi⟩,
        mul_div_mul_left _ _ (inv_ne_zero hr)]
    · rintro a ⟨r,z⟩ i hz hi
      dsimp [T]
      rw [d_snd a i s r z hz ⟨hs,hi⟩, mu_snd a i s r z hz ⟨hs,hi⟩,
        mul_div_mul_left _ _ (inv_ne_zero hz)]
    · intro a b z i j hi hj
      have he := d_eq a b i j (s,z) ⟨hs,hi⟩ ⟨hs,hj⟩
      change T a b j (s,z) = ((C s).c i j (y a b i (s,z)))⁻¹ * T a b i (s,z) +
        (C s).a i j (y a b i (s,z))
      dsimp [T]
      have dsum : d a b j (s,z) = d a b i (s,z) + μ a b j (s,z) * (C s).a i j (y a b i (s,z)) := by
        dsimp [c] at he
        linear_combination -he
      rw [dsum, mu_ov a b i j (s,z) ⟨hs,hi⟩ ⟨hs,hj⟩]
      field_simp [mult_ne a b i j (s,z) ⟨hs,hi⟩ ⟨hs,hj⟩, mu_ne a b i (s,z) ⟨hs,hi⟩]
  have T_same s (hs : s ∈ P) (hOld : H1ActualAffineSkyLiftAtV1 (C s) (site s) ((C s).tau (site s))) :
      ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
        T a b i (s,z) = (C s).tau (site s) a b z i := by
    intro a b z i hi
    let U (b : Bool) (i : ι) : Set ℂ := {w | (s,(z.1,w)) ∈ W a b i}
    let g (b : Bool) (i : ι) (w : ℂ) := μ a b i (s,(z.1,w)) *
      (T a b i (s,(z.1,w)) - (C s).tau (site s) a b (z.1,w) i)
    have hU b i : IsOpen (U b i) := (h.open_window a b i).preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hg b i : DifferentiableOn ℂ (g b i) (U b i) := by
      have hleft := afPullSlice s z.1 (W a b i) (μ a b i) (h.polar_an a b i)
      have hT := afPullSlice s z.1 (W a b i) (T a b i) (T_an a b i)
      have hτ := (hOld.holo a b i).comp
        ((differentiableOn_const z.1).prodMk differentiableOn_id) (fun w (hw : w ∈ U b i) => hw.2)
      exact hleft.fun_mul (hT.fun_sub hτ)
    have g_eq b i j w (hw : w ∈ U b i ∩ U b j) : g b i w = g b j w := by
      have h1 := (T_at s hs).overlap a b (z.1,w) i j hw.1.2 hw.2.2
      have h2 := hOld.overlap a b (z.1,w) i j hw.1.2 hw.2.2
      change T a b j (s,(z.1,w)) = _ at h1
      change (C s).tau (site s) a b (z.1,w) j = _ at h2
      dsimp [g]
      rw [h1, h2, mu_ov a b i j _ hw.1 hw.2]
      have hn := mult_ne a b i j (s,(z.1,w)) hw.1 hw.2
      calc
        _ = ((C s).c i j (y a b i (s,(z.1,w))) *
          ((C s).c i j (y a b i (s,(z.1,w))))⁻¹) *
          (μ a b i (s,(z.1,w)) * (T a b i (s,(z.1,w)) - (C s).tau (site s) a b (z.1,w) i)) := by
            rw [mul_inv_cancel₀ hn,one_mul]
        _ = _ := by ring
    have g_snd i w (hw : w ≠ 0) (hi : w ∈ U false i) : g false i w = w⁻¹ * g true i w⁻¹ := by
      have L := (T_at s hs).second a (z.1,w) i hw hi.2
      have R := hOld.second a (z.1,w) i hw hi.2
      change T a false i (s,(z.1,w)) = T a true i (s,(z.1,w⁻¹)) at L
      dsimp [g]
      rw [L, R, mu_snd a i s z.1 w hw hi, mul_assoc]
    have hz : z.2 ∈ U b i := ⟨hs,hi⟩
    have he := hzero ι U g hU (fun b w => cover a b s hs z.1 w)
      (fun i w hw => (snd a i s z.1 w hw).1) hg g_eq g_snd b i z.2 hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mu_ne a b i (s,z) ⟨hs,hi⟩))
  refine ⟨T, T_an, T_at, T_same, ?_⟩
  intro s hs hOld
  obtain ⟨V,hV,hVo,hAt⟩ := afOldLiftAt (C s) hOld
  exact ⟨V,hV,hVo,fun hsite => T_same s hs (hAt _ hsite (h.atlas s hs) (h.compatible s hs))⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
