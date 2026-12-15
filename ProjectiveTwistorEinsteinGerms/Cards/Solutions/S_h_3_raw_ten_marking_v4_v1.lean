module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_ten_marking_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_angular_marking_v4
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

variable {ι : Type}
private abbrev HmE (ι : Type) := Bool → Bool → ℂ × ℂ → ι → Fin 5 → ℂ
private abbrev HmA (s : RawCentralContactSeed ι) :=
  IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky
private abbrev hmR (s : RawCentralContactSeed ι) (x : ℂ × ℂ) := (s.sky false false x).1
private abbrev hmD (s : RawCentralContactSeed ι) (x : ℂ × ℂ) (i : ι) :=
  fderiv ℂ (fun y => atlasCoord s.phi (s.sky false false y) i) x
private abbrev hmL (s : RawCentralContactSeed ι) (x : ℂ × ℂ) :=
  s.alpha (hmR s x) (atlasCoord s.phi (s.sky false false x) (hmR s x))
private def hmQ : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
private def hmP : Fin 3 → ℂ × ℂ := fun i => (![1,-1,2] i,![1,-1,2] i)
private abbrev hmProj (s : RawCentralContactSeed ι) (w : HmE ι) (a b : Bool) (x : ℂ × ℂ) (i : ι) :=
  (skyTangentRange s.phi s.sky a b x i).mkQ (w a b x i)

private theorem hmVis (s : RawCentralContactSeed ι) (x : ℂ × ℂ) :
    AtlasInChart s.O (s.sky false false x) (hmR s x) :=
  (s.compatible _ _ _ _ _ _ ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩).1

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

private theorem hmGridEquiv (s : RawCentralContactSeed ι) (p : RawCentralPolarization s) :
    (∀ t : Fin 4 → ℂ, ∃ v : RawCentralBilinear,
      ∀ i, p.contactValue v false false (hmQ i) (hmR s (hmQ i)) = t i) ∧
    ∀ v : RawCentralBilinear,
      (∀ i, p.contactValue v false false (hmQ i) (hmR s (hmQ i)) = 0) → v = 0 := by
  classical
  let m := fun i => p.mu false false (hmQ i) (hmR s (hmQ i))
  have nz i : m i ≠ 0 := p.unit _ _ _ _ (hmVis s _)
  have eq v i : p.contactValue v false false (hmQ i) (hmR s (hmQ i)) =
      m i * rawBilinearValue false false v (hmQ i) := ite_eq_left (hmVis s _)
  constructor
  · intro t
    let a i := t i / m i
    refine ⟨![a 0,a 1 - a 0,a 2 - a 0,a 3 - a 1 - a 2 + a 0],fun i => ?_⟩
    rw [eq,← mul_div_cancel₀ (t i) (nz i)]
    change m i * _ = m i * a i
    congr 1
    fin_cases i <;> simp [rawBilinearValue,rawBilinearRechart,rawBilinearIndex,hmQ]; ring
  · intro v hv
    have h i : rawBilinearValue false false v (hmQ i) = 0 :=
      (mul_eq_zero.mp ((eq v i).symm.trans (hv i))).resolve_left (nz i)
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    simp [rawBilinearValue,rawBilinearRechart,rawBilinearIndex,hmQ] at h₀ h₁ h₂ h₃
    simp [h₀] at h₁ h₂
    simp [h₀,h₁,h₂] at h₃
    funext i
    fin_cases i <;> assumption

private theorem hmFour (s : RawCentralContactSeed ι) (dn : T_d_7_raw_central_density)
    (norm : T_h_3_raw_global_normal_v4) (amb : T_h_3_raw_global_ambient_v4) :
    (∀ t : Fin 4 → ℂ, ∃ w : HmE ι, HmA s w ∧
      ∀ i, hmL s (hmQ i) (w false false (hmQ i) (hmR s (hmQ i))) = t i) ∧
    ∀ w, HmA s w → ((∀ i, hmL s (hmQ i) (w false false (hmQ i) (hmR s (hmQ i))) = 0) ↔
      ∀ a b x A, AtlasInChart s.O (s.sky a b x) A → hmProj s w a b x A = 0) := by
  obtain ⟨mu,hmu,hne⟩ := s.polarized
  let p : RawCentralPolarization s := ⟨mu,hmu,hne⟩
  obtain ⟨hL,_,_,_,_,_,e,_,he,_⟩ := dn ι s p
  have real (v : RawCentralBilinear) : s.IsContactH0 (p.contactValue v) :=
    (hL _).mp (he v ▸ (e v).property)
  obtain ⟨ex,inj⟩ := hmGridEquiv s p
  obtain ⟨lift,proj,ker⟩ := norm ι s
  obtain ⟨pr,ev,_⟩ := amb ι s
  constructor
  · intro t
    obtain ⟨v,hv⟩ := ex t
    obtain ⟨n,h₁,h₂,_⟩ := lift _ (real v)
    obtain ⟨w,hw,e'⟩ := ev n h₁
    subst n
    exact ⟨w,hw,fun i => (h₂ _ _ _ _ (hmVis s (hmQ i)) _ rfl).trans (hv i)⟩
  intro w hw
  have hp := pr w hw
  constructor
  · intro h
    obtain ⟨l,hl,hp'⟩ := proj _ hp
    obtain ⟨v,hv⟩ := e.surjective ⟨l,(hL l).mpr hl⟩
    have heq : p.contactValue v = l := (he v).symm.trans (congrArg Subtype.val hv)
    have hv0 := inj v fun i => by rw [heq,← hp' _ _ _ _ (hmVis s (hmQ i)) _ rfl];exact h i
    have hzero : l = 0 := by
      rw [← heq,← he v,hv0,map_zero];rfl
    rw [hzero] at hp'
    intro a b x i _
    have hz := ker _ hp hp'
    exact congrFun (congrFun (congrFun (congrFun hz a) b) x) i
  · intro h i
    let z := hmQ i
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp (h _ _ _ _ (hmVis s z))
    have h' : hmD s z (hmR s z) u = w false false z (hmR s z) := hu
    change hmL s z (w false false z (hmR s z)) = 0
    rw [← h']
    exact s.legendrian _ _ _ _ (hmVis s z) u

private theorem hmSix (s : RawCentralContactSeed ι) (ang : T_h_3_angular_marking_v4)
    (amb : T_h_3_raw_global_ambient_v4) :
    ∃ L : Fin 3 → (Fin 5 → ℂ) →L[ℂ] (ℂ × ℂ),
      (∀ t : Fin 3 → ℂ × ℂ, ∃ w, HmA s w ∧ hmProj s w = 0 ∧
        ∀ j, L j (w false false (hmP j) (hmR s (hmP j))) = t j) ∧
      ∀ w, HmA s w → hmProj s w = 0 →
        (∀ j, L j (w false false (hmP j) (hmR s (hmP j))) = 0) → w = 0 := by
  have le (j : Fin 3) : ∃ L : (Fin 5 → ℂ) →L[ℂ] (ℂ × ℂ),
      ∀ v, L (hmD s (hmP j) (hmR s (hmP j)) v) = v := by
    have inj := s.embedded.2 _ _ _ _ (hmVis s (hmP j))
    obtain ⟨l,hl⟩ := (hmD s (hmP j) (hmR s (hmP j))).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr inj)
    exact ⟨l.toContinuousLinearMap, fun v => DFunLike.congr_fun hl v⟩
  choose L hL using le
  obtain ⟨_,_,hker,hpush⟩ := amb ι s
  obtain ⟨ex,inj⟩ := ang
  refine ⟨L,?_,?_⟩
  · intro v
    obtain ⟨t,ht,he⟩ := ex v
    obtain ⟨w,hw,hzero,eq⟩ := hpush t ht
    refine ⟨w,hw,hzero,fun j => ?_⟩
    rw [← eq _ _ _ _ (hmVis s (hmP j))]
    exact (hL j _).trans (he j)
  · intro w hw hz hv
    obtain ⟨t,ht,hp⟩ := hker _ hw hz
    have he := inj t ht fun i => by
      have h := hv i
      rw [← hp _ _ _ _ (hmVis s (hmP i))] at h
      exact (hL i _).symm.trans h
    funext a b x A
    by_cases hv : AtlasInChart s.O (s.sky a b x) A
    · rw [← hp _ _ _ _ hv,he]
      exact map_zero _
    exact hw.1 a b x A fun h => hv h.2

theorem S_h_3_raw_ten_marking_v4_v1 (ang : T_h_3_angular_marking_v4)
    (norm : T_h_3_raw_global_normal_v4) (amb : T_h_3_raw_global_ambient_v4)
    (dn : T_d_7_raw_central_density) : T_h_3_raw_ten_marking_v4 := by
  intro ι s M q
  obtain ⟨ex₄,ker₄⟩ := hmFour s dn norm amb
  obtain ⟨L,ex₆,inj₆⟩ := hmSix s ang amb
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let z : M → ℂ × ℂ := Sum.elim hmQ (fun j => Sum.elim hmP hmP (e.symm j))
  let A m := hmR s (z m)
  let f (j : Fin 3) := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (L j)
  let g (j : Fin 3) := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (L j)
  let ell : M → (Fin 5 → ℂ) →L[ℂ] ℂ := Sum.elim (fun j => hmL s (hmQ j))
    (fun j => Sum.elim f g (e.symm j))
  let eval (w : HmE ι) (m : M) := ell m (w false false (z m) (A m))
  let ix j := (Sum.inr (e (Sum.inl j)) : M)
  let iy j := (Sum.inr (e (Sum.inr j)) : M)
  have evPair w j : (eval w (ix j),eval w (iy j)) = L j (w false false (hmP j) (hmR s (hmP j))) := by
    simp only [eval,ix,iy,ell,A,z,Sum.elim_inr,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have tangent (w : HmE ι) (hw : HmA s w) :
      (∀ i : Fin 4, eval w (.inl i) = 0) ↔ hmProj s w = 0 := by
    constructor
    · intro h
      funext a b x i
      by_cases hv : AtlasInChart s.O (s.sky a b x) i
      · exact (ker₄ w hw).mp h a b x i hv
      unfold hmProj
      rw [hw.1 a b x i (fun g => hv g.2),map_zero]
      rfl
    · intro h
      apply (ker₄ w hw).mpr
      intro a b x i _
      rw [h]
      rfl
  have inj (w u : HmE ι) (hw : HmA s w) (hu : HmA s u) (he : ∀ m, eval w m = eval u m) : w = u := by
    have hz (m : M) : eval (w-u) m = 0 :=
      (map_sub (ell m) _ _).trans (sub_eq_zero.mpr (he m))
    have hd := (hmAdd s hw hu).2
    apply sub_eq_zero.mp
    apply inj₆ _ hd ((tangent _ hd).mp fun _ => hz _)
    intro j
    rw [← evPair,hz,hz];rfl
  refine ⟨fun _ => false,fun _ => false,z,A,ell,fun m => hmVis s (z m),?_,
    fun _ => ⟨rfl,rfl,rfl,rfl⟩,ker₄⟩
  intro t
  obtain ⟨u,hu,he⟩ := ex₄ fun j => t (.inl j)
  obtain ⟨v,hv,hv0,hs⟩ := ex₆ fun j => (t (ix j) - eval u (ix j),t (iy j) - eval u (iy j))
  have eq : ∀ m, eval (u+v) m = t m := by
    have ha m : eval (u+v) m = eval u m + eval v m := map_add _ _ _
    have hb j := (evPair v j).trans (hs j)
    rintro (i|i)
    · rw [ha,(tangent _ hv).mpr hv0,add_zero]; exact he i
    · obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j =>
        rw [ha]
        exact (congrArg (eval u (ix j) + ·) (congrArg Prod.fst (hb j))).trans 
          (show eval u (ix j) + (t (ix j) - eval u (ix j)) = t (ix j) by abel)
      | inr j =>
        rw [ha]
        exact (congrArg (eval u (iy j) + ·) (congrArg Prod.snd (hb j))).trans 
          (show eval u (iy j) + (t (iy j) - eval u (iy j)) = t (iy j) by abel)
  have h := (hmAdd s hu hv).1
  exact ⟨u+v,⟨h,eq⟩,fun w hw => inj _ _ hw.1 h fun m => (hw.2 m).trans (eq m).symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
