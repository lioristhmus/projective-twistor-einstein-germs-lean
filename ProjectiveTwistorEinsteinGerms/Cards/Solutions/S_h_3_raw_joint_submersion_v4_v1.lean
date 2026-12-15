module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_joint_submersion_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_global_normal_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_global_ambient_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_density
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology
set_option maxHeartbeats 950000
variable {ι : Type}
private abbrev HmE (ι : Type) := Bool → Bool → ℂ × ℂ → ι → Fin 5 → ℂ
private abbrev HmA (s : RawCentralContactSeed ι) :=
  IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky
private abbrev hmProj (s : RawCentralContactSeed ι) (w : HmE ι) (a b : Bool) (x : ℂ × ℂ) (i : ι) :=
  (skyTangentRange s.phi s.sky a b x i).mkQ (w a b x i)

private theorem hmAdd (s : RawCentralContactSeed ι) {w u : HmE ι} (h : HmA s w) (k : HmA s u) :
    HmA s (w+u) ∧ HmA s (w-u) := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro a b z i hz
      simp only [Pi.add_apply,h.1 _ _ _ _ hz,k.1 _ _ _ _ hz,add_zero]
    · intro a b z i _ hv
      exact (h.2.1 a b z i trivial hv).add (k.2.1 a b z i trivial hv)
    · intro a b z c d y i j _ e hi hj
      simp only [Pi.add_apply,map_add,h.2.2 _ _ _ _ _ _ _ _ trivial e hi hj,
        k.2.2 _ _ _ _ _ _ _ _ trivial e hi hj]
  · refine ⟨?_,?_,?_⟩
    · intro a b z i hz
      simp only [Pi.sub_apply,h.1 _ _ _ _ hz,k.1 _ _ _ _ hz,sub_zero]
    · intro a b z i _ hv
      exact (h.2.1 a b z i trivial hv).sub (k.2.1 a b z i trivial hv)
    · intro a b z c d y i j _ e hi hj
      simp only [Pi.sub_apply,map_sub,h.2.2 _ _ _ _ _ _ _ _ trivial e hi hj,
        k.2.2 _ _ _ _ _ _ _ _ trivial e hi hj]

private theorem h1RayVerticalFinrank :
    Module.finrank ℂ (MPt × (ℂ × ℂ)) = Module.finrank ℂ ((Fin 5 → ℂ) × ℂ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_fin_fun, Module.finrank_self, Fintype.card_prod, Fintype.card_fin]

private theorem hjVariation (smooth : T_4_2_holo_map_smooth_germ)
    (S : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (x : MPt) {U O φ} (atlas : IsHoloAtlas 5 U O φ)
    (skies : ∀ᶠ y in 𝓝 x, IsSkyChartCompatible O φ (S y))
    (joint : ∀ a b z A, AtlasInChart O (S x a b z) A →
      ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x,z),
        IsAtlasHolAt O φ (fun u : MPt × (ℂ × ℂ) => S u.1 a b u.2) p A)
    (v : MPt) : ∃ w, IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) O φ (S x) w ∧
      ∀ a b z i, AtlasInChart O (S x a b z) i →
        w a b z i = fderiv ℂ (fun y => atlasCoord φ (S y a b z) i) x v := by
  classical
  let Q (a b : Bool) (A : ι) (p : MPt × (ℂ × ℂ)) := atlasCoord φ (S p.1 a b p.2) A
  let V (a b : Bool) (A : ι) (z : ℂ × ℂ) := fderiv ℂ (fun y => atlasCoord φ (S y a b z) A) x v
  let W (a b : Bool) (A : ι) (z : ℂ × ℂ) := fderiv ℂ (Q a b A) (x,z) (v,0)
  have injZ (z : ℂ × ℂ) : ContinuousAt (fun y : ℂ × ℂ => (x,y)) z :=
    continuousAt_const.prodMk continuousAt_id
  have partialX (a b z A) (hd : DifferentiableAt ℂ (Q a b A) (x,z)) :
      V a b A z = W a b A z := by
    have embed : HasFDerivAt (fun y : MPt => (y,z))
        ((ContinuousLinearMap.id ℂ MPt).prod 0) x :=
      hasFDerivAt_id x |>.prodMk (hasFDerivAt_const z x)
    exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) (hd.hasFDerivAt.comp x embed).fderiv
  let w : HmE ι := fun a b z i => if AtlasInChart O (S x a b z) i then V a b i z else 0
  have eq a b z i (h : AtlasInChart O (S x a b z) i) : w a b z i = V a b i z := by simp only [w, h, ↓reduceIte]
  refine ⟨w,⟨?_,?_,?_⟩,eq⟩
  · intro a b z i h
    have h0 : ¬ AtlasInChart O (S x a b z) i := fun hv => h ⟨trivial,hv⟩
    simp only [w, h0, ↓reduceIte]
  · intro a b z A _ hA
    have h := joint a b z A hA
    have C2 := smooth _ _ (Q a b A) (x,z) (h.mono fun _ hu => hu.2) 2
    have D := (C2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have DW : DifferentiableAt ℂ (W a b A) z :=
      (D.clm_apply (differentiableAt_const (v,(0 : ℂ × ℂ)))).comp z
        ((differentiableAt_const x).prodMk differentiableAt_id)
    apply DW.congr_of_eventuallyEq
    filter_upwards [(injZ z).tendsto.eventually h] with y hy
    exact (eq _ _ _ _ hy.1.self_of_nhds).trans (partialX _ _ _ _ hy.2)
  · intro a b z a' b' z' A B _ hs hA hB
    rw [eq _ _ _ _ hA,eq _ _ _ _ hB]
    let p := Q a b A (x,z)
    let ψ := φ A B
    have fixed (a b z A) (hA : AtlasInChart O (S x a b z) A) :
        ∀ᶠ y in 𝓝 x, AtlasInChart O (S y a b z) A :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        (joint a b z A hA).self_of_nhds.1
    have along : (fun y => ψ (Q a b A (y,z))) =ᶠ[𝓝 x] fun y => Q a' b' B (y,z') := by
      filter_upwards [skies,fixed a b z A hA,fixed a' b' z' B hB] with y family i j
      have same := family _ _ _ _ _ _ hs
      let q := S y a b z
      let q' := S y a' b' z'
      have comp := atlas.2.2.2.2.2.2.1 q.1 q'.1 B q.2 same.1 (by rw [same.2]; exact j)
      have back := atlas.2.2.2.2.2.1 q.1 A q.2 i
      have mem := atlas.2.2.2.2.1 q.1 A i
      have move := atlas.2.2.2.2.2.2.1 A q.1 B (φ q.1 A q.2) mem (by rw [back]; exact comp.1)
      rw [back] at move
      rw [same.2] at comp
      exact move.2.symm.trans comp.2.symm
    have inc : DifferentiableAt ℂ (fun y : MPt => (y,z)) x :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    have jointD : DifferentiableAt ℂ (Q a b A) (x,z) := (joint a b z A hA).self_of_nhds.2
    have dp : DifferentiableAt ℂ (fun y => Q a b A (y,z)) x :=
      DifferentiableAt.comp (f := fun y : MPt => (y,z)) (g := Q a b A) x jointD inc
    have tr : p ∈ O A B := by
      have same := skies.self_of_nhds _ _ _ _ _ _ hs
      let q := S x a b z
      let q' := S x a' b' z'
      have comp := atlas.2.2.2.2.2.2.1 q.1 q'.1 B q.2 same.1 (by rw [same.2]; exact hB)
      have back := atlas.2.2.2.2.2.1 q.1 A q.2 hA
      have mem := atlas.2.2.2.2.1 q.1 A hA
      exact (atlas.2.2.2.2.2.2.1 A q.1 B (φ q.1 A q.2) mem (by rw [back]; exact comp.1)).1
    have dψ : DifferentiableAt ℂ ψ p := (atlas.2.2.2.1 A B).differentiableAt ((atlas.2.1 A B).1.mem_nhds tr)
    have d : fderiv ℂ ψ p (V a b A z) = V a' b' B z' := by
      have H := along.fderiv_eq (𝕜 := ℂ)
      change fderiv ℂ (ψ ∘ (fun y => Q a b A (y,z))) x = _ at H
      rw [fderiv_comp x dψ dp] at H
      exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) H
    exact d


private theorem hjKernelWitness (s : RawCentralContactSeed ι)
    (norm : T_h_3_raw_global_normal_v4) (amb : T_h_3_raw_global_ambient_v4)
    (dn : T_d_7_raw_central_density) (a b : Bool) (z : ℂ × ℂ) (i : ι)
    (hi : AtlasInChart s.O (s.sky a b z) i) :
    ∃ a' b' z' j, AtlasInChart s.O (s.sky a' b' z') j ∧
      ∀ w, HmA s w → hmProj s w a b z i = 0 →
        s.alpha j (atlasCoord s.phi (s.sky a' b' z') j) (w a' b' z' j) = 0 →
        ∀ c d y k, AtlasInChart s.O (s.sky c d y) k →
          s.alpha k (atlasCoord s.phi (s.sky c d y) k) (w c d y k) = 0 := by
  classical
  obtain ⟨μ,hμ,hn⟩ := s.polarized
  let p : RawCentralPolarization s := ⟨μ,hμ,hn⟩
  obtain ⟨hL,_,_,_,_,_,e,_,_,_,hj⟩ := dn ι s p
  obtain ⟨_,nz,lead,jet,_⟩ := hj a b z i hi
  let g := rawBilinearKernelGen a b z
  have mark : ∃ c d y j, AtlasInChart s.O (s.sky c d y) j ∧ (e g).val c d y j ≠ 0 := by
    by_contra! h
    have he : e g = 0 := by
      apply Subtype.ext
      funext c d y j
      by_cases hv : AtlasInChart s.O (s.sky c d y) j
      · exact h c d y j hv
      · exact ((hL _).mp (e g).property).1 _ _ _ _ hv
    exact nz (e.injective (he.trans (map_zero e).symm))
  obtain ⟨c,d,y,j,hj,nj⟩ := mark
  refine ⟨c,d,y,j,hj,?_⟩
  intro w hw h0 hm
  obtain ⟨lift,proj,ker⟩ := norm ι s
  obtain ⟨pr,ev,_⟩ := amb ι s
  obtain ⟨l,hl,read⟩ := proj _ (pr _ hw)
  obtain ⟨n,hN,hR,hJ⟩ := lift _ hl
  obtain ⟨u,hu,eu⟩ := ev n hN
  subst n
  have ht := (hmAdd s hw hu).2
  have ht0 : hmProj s (w-u) = 0 := by
    apply ker _ (pr _ ht)
    intro f k t A ha v hv
    have h' : (skyTangentRange s.phi s.sky f k t A).mkQ (v + u f k t A) =
        hmProj s w f k t A := by
      change _ = (skyTangentRange _ _ _ _ _ _).mkQ ((w-u) f k t A) at hv
      rw [map_add,hv,← map_add,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_add_cancel]
    have h := (read _ _ _ _ ha _ h').trans (hR _ _ _ _ ha _ rfl).symm
    rw [map_add] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  have hz : hmProj s u a b z i = 0 := by
    have h := congrFun (congrFun (congrFun (congrFun ht0 a) b) z) i
    change (skyTangentRange _ _ a b z i).mkQ (w a b z i - u a b z i) = 0 at h
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).symm.trans h0
  obtain ⟨v,hv⟩ := e.surjective ⟨l,(hL _).mpr hl⟩
  have hv' : (e v).val = l := congrArg Subtype.val hv
  have zk := (lead v).mp ((jet v).mpr (by
    rw [hv']
    have h₁ := hR a b z i hi 0 ((map_zero _).trans hz.symm)
    rw [map_zero] at h₁
    refine ⟨h₁.symm,fun t => ?_⟩
    have h₂ := hJ a b z i hi 0 ((map_zero _).trans hz.symm) t
    simpa [formDeriv] using h₂.symm))
  have zm : (e v).val c d y j = 0 :=
    (congrFun (congrFun (congrFun (congrFun hv' c) d) y) j).trans
      ((read c d y j hj _ rfl).symm.trans hm)
  rw [zk,map_smul] at zm
  change rawBilinearLeading a b v * (e g).val c d y j = 0 at zm
  have v0 : v = 0 := zk.trans (by rw [(mul_eq_zero.mp zm).resolve_right nj,zero_smul])
  rw [v0,map_zero] at hv'
  intro f k t A ha
  rw [read _ _ _ _ ha _ rfl,← hv']
  rfl

theorem S_h_3_raw_joint_submersion_v4_v1
    (rechart : T_4_2_ray_atlas_chart) (smooth : T_4_2_holo_map_smooth_germ)
    (norm : T_h_3_raw_global_normal_v4) (amb : T_h_3_raw_global_ambient_v4)
    (dn : T_d_7_raw_central_density) : T_h_3_raw_joint_submersion_v4 := by
  intro ι s Q e hQ hc hinj a b z i hi
  obtain ⟨W,ho,h⟩ := hQ
  have joint : ∀ a b z A, AtlasInChart s.O (Q 0 a b z) A →
      ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (0,z),
        IsAtlasHolAt s.O s.phi (fun u : MPt × (ℂ × ℂ) => Q u.1 a b u.2) p A := by
    intro f g t A hs
    obtain ⟨B,hB⟩ := h f g (0,t) ⟨mem_of_mem_nhds ho,Set.mem_univ _⟩
    have hm := (rechart _ _ _ _ _ _ _ _ _ _ s.atlas hB hs).1
    filter_upwards [hm.1,(show ContinuousAt Prod.fst ((0:MPt),t) from continuousAt_fst).preimage_mem_nhds ho]
      with p hp hw
    obtain ⟨B',hB'⟩ := h f g p ⟨hw,Set.mem_univ _⟩
    exact (rechart _ _ _ _ _ _ _ _ _ _ s.atlas hB' hp).1
  have hi' : AtlasInChart s.O (Q 0 a b z) i := by rwa [e]
  let q := fun y : MPt × (ℂ × ℂ) => atlasCoord s.phi (Q y.1 a b y.2) i
  let D := fderiv ℂ q (0,z)
  have hq : DifferentiableAt ℂ q (0,z) := (joint a b z i hi').self_of_nhds.2
  let dz := fderiv ℂ (fun t => atlasCoord s.phi (s.sky a b t) i) z
  have dx (v : MPt) : fderiv ℂ (fun y => atlasCoord s.phi (Q y a b z) i) 0 v = D (v,0) := by
    have embed : HasFDerivAt (fun y : MPt => (y,z))
        ((ContinuousLinearMap.id ℂ MPt).prod 0) 0 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) (hq.hasFDerivAt.comp 0 embed).fderiv
  have dy (u : ℂ × ℂ) : dz u = D (0,u) := by
    have embed : HasFDerivAt (fun y : ℂ × ℂ => ((0 : MPt),y))
        ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ _)) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    unfold dz
    rw [← e]
    exact congrArg (fun L : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) => L u) (hq.hasFDerivAt.comp z embed).fderiv
  obtain ⟨c,d,y,j,hj,jet⟩ := hjKernelWitness s norm amb dn a b z i hi
  let E := (s.alpha j (atlasCoord s.phi (s.sky c d y) j)).comp
    ((fderiv ℂ (fun u => atlasCoord s.phi (Q u c d y) j) 0).comp
      (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)))
  let L := D.prod E
  have ker : ∀ w, L w = 0 → w = 0 := by
    rintro ⟨v,t⟩ h0
    have hD : D (v,t) = 0 := congrArg Prod.fst h0
    have hE : E (v,t) = 0 := congrArg Prod.snd h0
    have he : D (v,0) + D (0,t) = 0 := by rw [← map_add,Prod.mk_add_mk,add_zero,zero_add,hD]
    obtain ⟨u,hu,eu⟩ := hjVariation smooth Q 0 s.atlas hc joint v
    rw [e] at hu eu
    have h0' : hmProj s u a b z i = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨-t,?_⟩
      change dz (-t) = _
      rw [map_neg,dy,eu _ _ _ _ hi,dx]
      exact (eq_neg_of_add_eq_zero_left he).symm
    have hJ := jet u hu h0' (by rw [eu _ _ _ _ hj]; exact hE)
    have hv : v = 0 := hinj v (by
      intro f g r B hb
      unfold skyKod
      rw [e,← eu _ _ _ _ hb]
      exact hJ _ _ _ _ hb)
    subst v
    rw [show ((0:MPt),(0:ℂ × ℂ)) = 0 from rfl,map_zero,zero_add] at he
    have ht : t = 0 := s.embedded.2 _ _ _ _ hi ((dy t).trans (he.trans (map_zero dz).symm))
    rw [ht];rfl
  have inj : Function.Injective L := by
    intro u v huv
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,huv,sub_self]))
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) h1RayVerticalFinrank).mp inj
  intro w
  obtain ⟨u,hu⟩ := sur (w,0)
  exact ⟨u,congrArg Prod.fst hu⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
