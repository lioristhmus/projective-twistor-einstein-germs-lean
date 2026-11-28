module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an19_conj_ray_object
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Proof solution for `T_6_2_an19_conj_ray_object` (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private theorem s_an19_localRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (F J : E → E) (a : E)
    (af : AnalyticAt ℂ F a) (aj : AnalyticAt ℂ J (F a))
    (left : ∀ᶠ x in 𝓝 a, J (F x) = x) :
    ∀ᶠ y in 𝓝 (F a), F (J y) = y := by
  have d := (aj.differentiableAt.hasFDerivAt.comp a af.differentiableAt.hasFDerivAt)
  have h : HasFDerivAt (id : E → E) ((fderiv ℂ J (F a)).comp (fderiv ℂ F a)) a :=
    d.congr_of_eventuallyEq (left.mono fun x hx => hx.symm)
  have e := h.unique (hasFDerivAt_id a)
  have inj : Function.Injective (fderiv ℂ F a) := by
    intro x y eq
    have l (v : E) : fderiv ℂ J (F a) (fderiv ℂ F a v) = v :=
      congrArg (fun L : E →L[ℂ] E => L v) e
    exact (l x).symm.trans ((congrArg (fderiv ℂ J (F a)) eq).trans (l y))
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ F a).toLinearMap) rfl).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ F a) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have strict : HasStrictFDerivAt F (L : E →L[ℂ] E) a := af.hasStrictFDerivAt
  rw [← strict.map_nhds_eq_of_equiv]
  exact left.mono fun x hx => congrArg F hx

section base

variable {ι : Type} {U V : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
  {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}

private theorem s_an19_imgLeft (C : AN19Conj U V M J) {j : ι} {w : Fin 5 → ℂ}
    (hw : w ∈ M j '' V j) : J j w ∈ V j ∧ M j (J j w) = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨(C.left j z hz).symm ▸ hz, congrArg (M j) (C.left j z hz)⟩

private theorem s_an19_imageOpen (C : AN19Conj U V M J) (j : ι) : IsOpen (M j '' V j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have l : ∀ᶠ y in 𝓝 x, J j (M j y) = y :=
    Filter.mem_of_superset ((C.isOpen j).mem_nhds hx) (fun y hy => C.left j y hy)
  have r := s_an19_localRight (M j) (J j) x (C.fwd j x hx) (C.inv j x hx) l
  have mem : J j (M j x) ∈ V j := (C.left j x hx).symm ▸ hx
  filter_upwards [r, (C.inv j x hx).continuousAt ((C.isOpen j).mem_nhds mem)] with y eq hy
  exact ⟨J j y, hy, eq⟩

private theorem s_an19_invAt (C : AN19Conj U V M J) {j : ι} {w : Fin 5 → ℂ}
    (hw : w ∈ M j '' V j) : AnalyticAt ℂ (J j) w := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact C.inv j z hz

private theorem s_an19_atlas (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J) :
    IsHoloAtlas 5 V (an19O V O φ M) (an19Phi φ M J) := by
  obtain ⟨_, op, diag, diff, target, back, cocycle, haus⟩ := atlas
  have read (j : ι) (y : Fin 5 → ℂ) (hy : y ∈ M j '' V j) :
      J j y ∈ V j ∧ M j (J j y) = y ∧ AnalyticAt ℂ (J j) y :=
    ⟨(s_an19_imgLeft C hy).1, (s_an19_imgLeft C hy).2, s_an19_invAt C hy⟩
  have opened (i j : ι) : IsOpen (an19O V O φ M i j) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, mid, dest⟩
    have f := (C.fwd i x hx).continuousAt
    have g := ((diff i j _ mid).differentiableAt ((op i j).1.mem_nhds mid)).continuousAt
    filter_upwards [(C.isOpen i).mem_nhds hx, f ((op i j).1.mem_nhds mid),
      (g.comp f) ((s_an19_imageOpen C j).mem_nhds dest)] with y vy oy iy
    exact ⟨vy, oy, iy⟩
  refine ⟨C.isOpen, fun i j => ⟨opened i j, fun _ h => h.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Set.Subset.antisymm (fun _ h => h.1) (fun x h => ?_), ?_⟩
    · have phys := C.into i h
      have same := (diag i).2 _ phys
      exact ⟨h, (diag i).1.symm ▸ phys, same.symm ▸ mem_image_of_mem (M i) h⟩
    · intro x hx
      exact (congrArg (J i) ((diag i).2 _ (C.into i hx))).trans (C.left i x hx)
  · intro i j x hx
    obtain ⟨vx, mid, dest⟩ := hx
    have inner := (C.fwd i x vx).differentiableAt
    have middle := (diff i j _ mid).differentiableAt ((op i j).1.mem_nhds mid)
    exact ((read j _ dest).2.2.differentiableAt.comp x (middle.comp x inner)).differentiableWithinAt
  · intro i j x hx
    obtain ⟨vx, mid, dest⟩ := hx
    obtain ⟨vy, ry, _⟩ := read j _ dest
    refine ⟨vy, ry.symm ▸ target i j mid, ?_⟩
    change φ j i (M j (J j (φ i j (M i x)))) ∈ M i '' V i
    rw [ry, back i j _ mid]
    exact mem_image_of_mem _ vx
  · intro i j x hx
    obtain ⟨vx, mid, dest⟩ := hx
    change J i (φ j i (M j (J j (φ i j (M i x))))) = x
    rw [(read j _ dest).2.1, back i j _ mid, C.left i x vx]
  · intro i j l x hx hy
    obtain ⟨vx, mid, dest⟩ := hx
    obtain ⟨_, next, last⟩ := hy
    have right : M j (an19Phi φ M J i j x) = φ i j (M i x) := (read j _ dest).2.1
    rw [right] at next last
    obtain ⟨inLast, eq⟩ := cocycle i j l _ mid next
    refine ⟨⟨vx, inLast, eq ▸ last⟩, ?_⟩
    exact congrArg (J l) ((congrArg (φ j l) right).trans eq)
  · intro i j x vx y vy seq
    obtain ⟨s, hs, sx, sy⟩ := seq
    have xlim := ((C.fwd i x vx).continuousAt.tendsto.comp sx)
    have ylim := ((C.fwd j y vy).continuousAt.tendsto.comp sy)
    have paths : (M j ∘ (fun n => an19Phi φ M J i j (s n))) = fun n => φ i j (M i (s n)) :=
      funext fun n => (read j _ (hs n).2.2).2.1
    rw [paths] at ylim
    obtain ⟨mem, eq⟩ := haus i j _ (C.into i vx) _ (C.into j vy)
      ⟨fun n => M i (s n), fun n => (hs n).2.1, xlim, ylim⟩
    exact ⟨⟨vx, mem, eq.symm ▸ mem_image_of_mem _ vy⟩, (congrArg (J j) eq).trans (C.left j y vy)⟩

private theorem s_an19_target (C : AN19Conj U V M J) {i j : ι} {z : Fin 5 → ℂ}
    (hz : z ∈ an19O V O φ M i j) :
    an19Phi φ M J i j z ∈ V j ∧ M j (an19Phi φ M J i j z) = φ i j (M i z) :=
  s_an19_imgLeft C hz.2.2

end base

section atlasGeneric

variable {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
  {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}

private theorem s_an19_pair (atlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  obtain ⟨_, _, _, _, maps, back, coc, _⟩ := atlas
  have h1 : φ p.1 i p.2 ∈ O i p.1 := maps p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) = p.2 := back p.1 i p.2 hi
  have hj' : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by
    rw [h2]
    exact hj
  obtain ⟨h3, h4⟩ := coc i p.1 j (φ p.1 i p.2) h1 hj'
  refine ⟨h3, ?_⟩
  show φ i j (φ p.1 i p.2) = φ p.1 j p.2
  rw [← h4, h2]

private theorem s_an19_sameCoord (atlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (h : AtlasSame O φ p q) {i : ι} (hq : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord φ p i = atlasCoord φ q i := by
  obtain ⟨_, _, _, _, _, _, coc, _⟩ := atlas
  obtain ⟨h1, h2⟩ := h
  have hq' : φ p.1 q.1 p.2 ∈ O q.1 i := by
    rw [h2]
    exact hq
  obtain ⟨h3, h4⟩ := coc p.1 q.1 i p.2 h1 hq'
  refine ⟨h3, ?_⟩
  show φ p.1 i p.2 = φ q.1 i q.2
  rw [← h4, h2]

private theorem s_an19_same_inChart (atlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (h : AtlasSame O φ p q) : AtlasInChart O q p.1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 := atlas.2.2.2.2.1 p.1 q.1 h1
  show q.2 ∈ O q.1 p.1
  rw [← h2]
  exact h3

private theorem s_an19_holChange {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (atlas : IsHoloAtlas n U O φ) {f : E → ι × (Fin n → ℂ)} {y : E} {i j : ι}
    (hi : IsAtlasHolAt O φ f y i) (hj : AtlasInChart O (f y) j) :
    (∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') j ∧
      atlasCoord φ (f y') j = φ i j (atlasCoord φ (f y') i)) ∧ IsAtlasHolAt O φ f y j := by
  obtain ⟨hmem, -⟩ := s_an19_pair atlas hi.1.self_of_nhds hj
  obtain ⟨_, op, _, diff, _, _, coc, _⟩ := atlas
  obtain ⟨hev, hd⟩ := hi
  have hdφ : DifferentiableAt ℂ (φ i j) (atlasCoord φ (f y) i) :=
    (diff i j _ hmem).differentiableAt ((op i j).1.mem_nhds hmem)
  have hev2 : ∀ᶠ y' in 𝓝 y, atlasCoord φ (f y') i ∈ O i j :=
    hd.continuousAt.preimage_mem_nhds ((op i j).1.mem_nhds hmem)
  have key : ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') j ∧
      atlasCoord φ (f y') j = φ i j (atlasCoord φ (f y') i) := by
    filter_upwards [hev, hev2] with y' h1 h2
    obtain ⟨h3, h4⟩ := coc (f y').1 i j (f y').2 h1 h2
    exact ⟨h3, h4.symm⟩
  refine ⟨key, key.mono fun _ h => h.1, ?_⟩
  have hcomp : DifferentiableAt ℂ (fun y' => φ i j (atlasCoord φ (f y') i)) y :=
    hdφ.comp y hd
  exact hcomp.congr_of_eventuallyEq (key.mono fun _ h => h.2)

end atlasGeneric

section read

variable {ι : Type} {U V : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
  {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}

private theorem s_an19_pt_inChart (C : AN19Conj U V M J) {p : ι × (Fin 5 → ℂ)}
    (hp : p.2 ∈ M p.1 '' V p.1) {j : ι} :
    AtlasInChart (an19O V O φ M) (an19Pt J p) j ↔
      AtlasInChart O p j ∧ atlasCoord φ p j ∈ M j '' V j := by
  obtain ⟨hV, hM⟩ := s_an19_imgLeft C hp
  show (J p.1 p.2 ∈ V p.1 ∧ M p.1 (J p.1 p.2) ∈ O p.1 j ∧
      φ p.1 j (M p.1 (J p.1 p.2)) ∈ M j '' V j) ↔ (p.2 ∈ O p.1 j ∧ φ p.1 j p.2 ∈ M j '' V j)
  rw [hM]
  exact ⟨fun h => h.2, fun h => ⟨hV, h⟩⟩

private theorem s_an19_pt_coord (C : AN19Conj U V M J) {p : ι × (Fin 5 → ℂ)}
    (hp : p.2 ∈ M p.1 '' V p.1) (j : ι) :
    atlasCoord (an19Phi φ M J) (an19Pt J p) j = J j (atlasCoord φ p j) := by
  obtain ⟨_, hM⟩ := s_an19_imgLeft C hp
  show J j (φ p.1 j (M p.1 (J p.1 p.2))) = J j (φ p.1 j p.2)
  rw [hM]

private theorem s_an19_pt_own (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ M p.1 '' V p.1) :
    AtlasInChart (an19O V O φ M) (an19Pt J p) p.1 := by
  show J p.1 p.2 ∈ an19O V O φ M p.1 p.1
  rw [((s_an19_atlas atlas C).2.2.1 p.1).1]
  exact (s_an19_imgLeft C hp).1

private theorem s_an19_same_iff (C : AN19Conj U V M J) {p q : ι × (Fin 5 → ℂ)}
    (hp : p.2 ∈ M p.1 '' V p.1) (hq : q.2 ∈ M q.1 '' V q.1) :
    AtlasSame (an19O V O φ M) (an19Phi φ M J) (an19Pt J p) (an19Pt J q) ↔ AtlasSame O φ p q := by
  show (AtlasInChart (an19O V O φ M) (an19Pt J p) q.1 ∧
      atlasCoord (an19Phi φ M J) (an19Pt J p) q.1 = J q.1 q.2) ↔
    (AtlasInChart O p q.1 ∧ atlasCoord φ p q.1 = q.2)
  rw [s_an19_pt_inChart C hp, s_an19_pt_coord C hp]
  constructor
  · rintro ⟨⟨hA, hc⟩, he⟩
    refine ⟨hA, ?_⟩
    have h2 := congrArg (M q.1) he
    rwa [(s_an19_imgLeft C hc).2, (s_an19_imgLeft C hq).2] at h2
  · rintro ⟨hA, he⟩
    refine ⟨⟨hA, ?_⟩, ?_⟩
    · rw [he]
      exact hq
    · rw [he]

private theorem s_an19_dMdJ (C : AN19Conj U V M J) {j : ι} {w : Fin 5 → ℂ} (hw : w ∈ M j '' V j)
    (v : Fin 5 → ℂ) : fderiv ℂ (M j) (J j w) (fderiv ℂ (J j) w v) = v := by
  obtain ⟨hV, _⟩ := s_an19_imgLeft C hw
  have hJ : DifferentiableAt ℂ (J j) w := (s_an19_invAt C hw).differentiableAt
  have hMd : DifferentiableAt ℂ (M j) (J j w) := (C.fwd j _ hV).differentiableAt
  have d : HasFDerivAt (fun w' => M j (J j w')) ((fderiv ℂ (M j) (J j w)).comp
      (fderiv ℂ (J j) w)) w := hMd.hasFDerivAt.comp w hJ.hasFDerivAt
  have e : (id : (Fin 5 → ℂ) → (Fin 5 → ℂ)) =ᶠ[𝓝 w] fun w' => M j (J j w') := by
    filter_upwards [(s_an19_imageOpen C j).mem_nhds hw] with w' hw'
    exact ((s_an19_imgLeft C hw').2).symm
  have h := (d.congr_of_eventuallyEq e).unique (hasFDerivAt_id w)
  exact congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) h

private theorem s_an19_dJdM (C : AN19Conj U V M J) {j : ι} {z : Fin 5 → ℂ} (hz : z ∈ V j)
    (v : Fin 5 → ℂ) : fderiv ℂ (J j) (M j z) (fderiv ℂ (M j) z v) = v := by
  have hJ : DifferentiableAt ℂ (J j) (M j z) := (C.inv j z hz).differentiableAt
  have hMd : DifferentiableAt ℂ (M j) z := (C.fwd j z hz).differentiableAt
  have d : HasFDerivAt (fun z' => J j (M j z')) ((fderiv ℂ (J j) (M j z)).comp
      (fderiv ℂ (M j) z)) z := hJ.hasFDerivAt.comp z hMd.hasFDerivAt
  have e : (id : (Fin 5 → ℂ) → (Fin 5 → ℂ)) =ᶠ[𝓝 z] fun z' => J j (M j z') := by
    filter_upwards [(C.isOpen j).mem_nhds hz] with z' hz'
    exact (C.left j z' hz').symm
  have h := (d.congr_of_eventuallyEq e).unique (hasFDerivAt_id z)
  exact congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) h

private theorem s_an19_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J) {f : E → ι × (Fin 5 → ℂ)} {y : E}
    {i j : ι} (hol : IsAtlasHolAt O φ f y i)
    (cover : ∀ᶠ y' in 𝓝 y, (f y').2 ∈ M (f y').1 '' V (f y').1)
    (hj : AtlasInChart (an19O V O φ M) (an19Pt J (f y)) j) :
    IsAtlasHolAt O φ f y j ∧ atlasCoord φ (f y) j ∈ M j '' V j ∧
    ∀ᶠ y' in 𝓝 y, AtlasInChart (an19O V O φ M) (an19Pt J (f y')) j ∧
      atlasCoord (an19Phi φ M J) (an19Pt J (f y')) j = J j (atlasCoord φ (f y') j) := by
  obtain ⟨hpj, hcj⟩ := (s_an19_pt_inChart C cover.self_of_nhds).1 hj
  obtain ⟨-, hholj⟩ := s_an19_holChange atlas hol hpj
  refine ⟨hholj, hcj, ?_⟩
  have himg : ∀ᶠ y' in 𝓝 y, atlasCoord φ (f y') j ∈ M j '' V j :=
    hholj.2.continuousAt.preimage_mem_nhds ((s_an19_imageOpen C j).mem_nhds hcj)
  filter_upwards [cover, hholj.1, himg] with y' h1 h2 h3
  exact ⟨(s_an19_pt_inChart C h1).2 ⟨h2, h3⟩, s_an19_pt_coord C h1 j⟩

end read

private theorem s_an19_fderiv_eq {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → G} {h : E → F} {K : F → G} {y : E} (hK : DifferentiableAt ℂ K (h y))
    (hh : DifferentiableAt ℂ h y) (e : g =ᶠ[𝓝 y] fun y' => K (h y')) :
    DifferentiableAt ℂ g y ∧ fderiv ℂ g y = (fderiv ℂ K (h y)).comp (fderiv ℂ h y) := by
  have d : HasFDerivAt (fun y' => K (h y')) ((fderiv ℂ K (h y)).comp (fderiv ℂ h y)) y :=
    hK.hasFDerivAt.comp y hh.hasFDerivAt
  have d2 := d.congr_of_eventuallyEq e
  exact ⟨d2.differentiableAt, d2.fderiv⟩

private theorem s_an19_sliceDeriv {E E' F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → G} {h : E → F} {K : F → G} {s : E' → E} {t : E'}
    (hs : DifferentiableAt ℂ s t) (hK : DifferentiableAt ℂ K (h (s t)))
    (hh : DifferentiableAt ℂ h (s t)) (e : g =ᶠ[𝓝 (s t)] fun y' => K (h y')) :
    DifferentiableAt ℂ (fun t' => g (s t')) t ∧
    fderiv ℂ (fun t' => g (s t')) t =
      (fderiv ℂ K (h (s t))).comp (fderiv ℂ (fun t' => h (s t')) t) := by
  have e2 : (fun t' => g (s t')) =ᶠ[𝓝 t] fun t' => K (h (s t')) :=
    hs.continuousAt.tendsto.eventually e
  have hhs : DifferentiableAt ℂ (fun t' => h (s t')) t := hh.comp t hs
  exact s_an19_fderiv_eq (h := fun t' => h (s t')) (y := t) hK hhs e2

private theorem s_an19_alg {A B mi mj ml : ℂ} (hmj : mj ≠ 0) :
    A * mj / ml * (B * mi / mj) = A * B * mi / ml := by
  calc A * mj / ml * (B * mi / mj) = A * B * mi / ml * (mj / mj) := by ring
    _ = A * B * mi / ml := by rw [div_self hmj, mul_one]

section contact

variable {ι : Type} {U V : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
  {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}

private theorem s_an19_contact (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    (α' : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c' : ι → ι → (Fin 5 → ℂ) → ℂ)
    (m : ι → (Fin 5 → ℂ) → ℂ) (cont : IsHoloContact U O φ α c)
    (hm : ∀ i, DifferentiableOn ℂ (m i) (V i)) (hm0 : ∀ i, ∀ z ∈ V i, m i z ≠ 0)
    (hα : ∀ i, ∀ z ∈ V i, ∀ v, α i (M i z) (fderiv ℂ (M i) z v) = m i z * α' i z v)
    (hα'd : ∀ i, DifferentiableOn ℂ (α' i) (V i)) (hα'0 : ∀ i, ∀ z ∈ V i, α' i z ≠ 0)
    (hα'nd : ∀ i, ∀ z ∈ V i, ∀ v, α' i z v = 0 →
      (∀ w, α' i z w = 0 → formDeriv (α' i) z v w = 0) → v = 0)
    (hc' : ∀ i j, ∀ z ∈ an19O V O φ M i j,
      c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z)) :
    IsHoloContact V (an19O V O φ M) (an19Phi φ M J) α' c' := by
  have A' := s_an19_atlas atlas C
  obtain ⟨⟨cd, c1, ccoc⟩, -, -, -, claw⟩ := cont
  obtain ⟨_, op, _, diff, _, _, _, _⟩ := atlas
  obtain ⟨_, op', diag', diff', maps', _, coc', _⟩ := A'
  refine ⟨⟨fun i j => ?_, fun i z hz => ?_, fun i j l z hz hy => ?_⟩, hα'd, hα'0, hα'nd,
    fun i j z hz v => ?_⟩
  · have hφ' : DifferentiableOn ℂ (an19Phi φ M J i j) (an19O V O φ M i j) := diff' i j
    have h1 : DifferentiableOn ℂ (fun z => c i j (M i z)) (an19O V O φ M i j) :=
      (cd i j).comp (fun z hz => (C.fwd i z hz.1).differentiableAt.differentiableWithinAt)
        (fun z hz => hz.2.1)
    have h2 : DifferentiableOn ℂ (m i) (an19O V O φ M i j) := (hm i).mono (fun z hz => hz.1)
    have h3 : DifferentiableOn ℂ (fun z => m j (an19Phi φ M J i j z)) (an19O V O φ M i j) :=
      (hm j).comp hφ' (fun z hz => (op' j i).2 (maps' i j hz))
    have h4 : DifferentiableOn ℂ (fun z => c i j (M i z) * m i z / m j (an19Phi φ M J i j z))
        (an19O V O φ M i j) := by
      have h0 := (h1.fun_mul h2).fun_mul (h3.fun_inv fun z hz => hm0 j _ ((op' j i).2 (maps' i j hz)))
      simpa only [div_eq_mul_inv] using h0
    exact h4.congr (fun z hz => hc' i j z hz)
  · have hz' : z ∈ an19O V O φ M i i := by
      rw [(diag' i).1]
      exact hz
    rw [hc' i i z hz', (diag' i).2 z hz, c1 i _ (C.into i hz), one_mul, div_self (hm0 i z hz)]
  · obtain ⟨hzl, heq⟩ := coc' i j l z hz hy
    have hT := (s_an19_target C hz).2
    have hy2 : φ i j (M i z) ∈ O j l := by
      rw [← hT]
      exact hy.2.1
    have hp := ccoc i j l (M i z) hz.2.1 hy2
    have hmj := hm0 j _ (s_an19_target C hz).1
    rw [hc' j l _ hy, hc' i j z hz, hc' i l z hzl, heq, hT, ← hp]
    exact s_an19_alg hmj
  · have hT := s_an19_target C hz
    have hO : an19O V O φ M i j ∈ 𝓝 z := (op' i j).1.mem_nhds hz
    have hφ'd : DifferentiableAt ℂ (an19Phi φ M J i j) z := (diff' i j z hz).differentiableAt hO
    have hMj : DifferentiableAt ℂ (M j) (an19Phi φ M J i j z) := (C.fwd j _ hT.1).differentiableAt
    have hMi : DifferentiableAt ℂ (M i) z := (C.fwd i z hz.1).differentiableAt
    have hφd : DifferentiableAt ℂ (φ i j) (M i z) :=
      (diff i j _ hz.2.1).differentiableAt ((op i j).1.mem_nhds hz.2.1)
    have e1 : (fun z' => M j (an19Phi φ M J i j z')) =ᶠ[𝓝 z] fun z' => φ i j (M i z') := by
      filter_upwards [hO] with z' hz'
      exact (s_an19_target C hz').2
    have d1 : fderiv ℂ (fun z' => M j (an19Phi φ M J i j z')) z =
        (fderiv ℂ (M j) (an19Phi φ M J i j z)).comp (fderiv ℂ (an19Phi φ M J i j) z) :=
      (s_an19_fderiv_eq hMj hφ'd Filter.EventuallyEq.rfl).2
    have d2 : fderiv ℂ (fun z' => φ i j (M i z')) z =
        (fderiv ℂ (φ i j) (M i z)).comp (fderiv ℂ (M i) z) :=
      (s_an19_fderiv_eq hφd hMi Filter.EventuallyEq.rfl).2
    have key : fderiv ℂ (M j) (an19Phi φ M J i j z) (fderiv ℂ (an19Phi φ M J i j) z v) =
        fderiv ℂ (φ i j) (M i z) (fderiv ℂ (M i) z v) := by
      have h3 := e1.fderiv_eq (𝕜 := ℂ)
      rw [d1, d2] at h3
      exact congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) h3
    have h := hα j _ hT.1 (fderiv ℂ (an19Phi φ M J i j) z v)
    rw [key, hT.2, claw i j (M i z) hz.2.1, hα i z hz.1 v] at h
    have hmj := hm0 j _ hT.1
    rw [hc' i j z hz, div_mul_eq_mul_div, eq_div_iff hmj]
    linear_combination -h

private theorem s_an19_bundleData (Λ : ℂ) (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ} {I X T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    (bundle : IsHoloBundle U O φ 6 G) (quad : IsBundleQuadForm U O φ G H)
    (sect : IsBundleSectionOn O φ G U I) (line : IsAffineLineSubbundle U O φ G X T)
    (vI : ∀ i, ∀ y ∈ U i, bundleForm (H i y) (I i y) (I i y) = -Λ / 3)
    (vals : ∀ i, ∀ y ∈ U i,
      bundleForm (H i y) (X i y) (X i y) = 0 ∧ bundleForm (H i y) (X i y) (T i y) = 0 ∧
      bundleForm (H i y) (T i y) (T i y) = 0 ∧ bundleForm (H i y) (I i y) (X i y) = 1 ∧
      bundleForm (H i y) (I i y) (T i y) = 0) :
    IsHoloBundle V (an19O V O φ M) (an19Phi φ M J) 6 (an19G M G) ∧
      IsBundleQuadForm V (an19O V O φ M) (an19Phi φ M J) (an19G M G) (an19H M H) ∧
      IsBundleSectionOn (an19O V O φ M) (an19Phi φ M J) (an19G M G) V (an19W M I) ∧
      IsAffineLineSubbundle V (an19O V O φ M) (an19Phi φ M J) (an19G M G) (an19W M X)
        (an19W M T) ∧
      (∀ i, ∀ y ∈ V i, bundleForm (an19H M H i y) (an19W M I i y) (an19W M I i y) = -Λ / 3) ∧
      (∀ i, ∀ y ∈ V i,
        bundleForm (an19H M H i y) (an19W M X i y) (an19W M X i y) = 0 ∧
        bundleForm (an19H M H i y) (an19W M X i y) (an19W M T i y) = 0 ∧
        bundleForm (an19H M H i y) (an19W M T i y) (an19W M T i y) = 0 ∧
        bundleForm (an19H M H i y) (an19W M I i y) (an19W M X i y) = 1 ∧
        bundleForm (an19H M H i y) (an19W M I i y) (an19W M T i y) = 0) := by
  have dMon : ∀ i, DifferentiableOn ℂ (M i) (V i) :=
    fun i z hz => (C.fwd i z hz).differentiableAt.differentiableWithinAt
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j a b
    exact (bundle.1 i j a b).comp ((dMon i).mono (fun x hx => hx.1)) (fun x hx => hx.2.1)
  · intro i x hx
    exact bundle.2.1 i _ (C.into i hx)
  · intro i j l x hx hy
    have hM := (s_an19_target C hx).2
    have h1 : M j (an19Phi φ M J i j x) ∈ O j l := hy.2.1
    rw [hM] at h1
    show G j l (M j (an19Phi φ M J i j x)) * G i j (M i x) = G i l (M i x)
    rw [hM]
    exact bundle.2.2 i j l _ hx.2.1 h1
  · intro i a b
    exact (quad.1 i a b).comp (dMon i) (C.into i)
  · intro i x hx
    exact quad.2.1 i _ (C.into i hx)
  · intro i j x hx
    have hM := (s_an19_target C hx).2
    show (G i j (M i x)).transpose * H j (M j (an19Phi φ M J i j x)) * G i j (M i x) = H i (M i x)
    rw [hM]
    exact quad.2.2 i j _ hx.2.1
  · intro i
    exact (sect.1 i).comp (dMon i) (C.into i)
  · intro i j x hx hxi _
    have hM := (s_an19_target C hx).2
    have hUj : φ i j (M i x) ∈ U j := (atlas.2.1 j i).2 (atlas.2.2.2.2.1 i j hx.2.1)
    show I j (M j (an19Phi φ M J i j x)) = (G i j (M i x)).mulVec (I i (M i x))
    rw [hM]
    exact sect.2 i j _ hx.2.1 (C.into i hxi) hUj
  · intro i
    exact ⟨(line.1 i).1.comp (dMon i) (C.into i), (line.1 i).2.comp (dMon i) (C.into i)⟩
  · intro i x hx
    exact line.2.1 i _ (C.into i hx)
  · intro i j x hx
    have hM := (s_an19_target C hx).2
    show ∃ a e : ℂ, e ≠ 0 ∧
      (G i j (M i x)).mulVec (T i (M i x)) = e • T j (M j (an19Phi φ M J i j x)) ∧
      (G i j (M i x)).mulVec (X i (M i x)) =
        X j (M j (an19Phi φ M J i j x)) + a • T j (M j (an19Phi φ M J i j x))
    rw [hM]
    exact line.2.2 i j _ hx.2.1
  · intro i y hy
    exact vI i _ (C.into i hy)
  · intro i y hy
    exact vals i _ (C.into i hy)

end contact

private def s_AN19Good {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (V : ι → Set (Fin 5 → ℂ))
    (M : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (x : MPt) : Prop :=
  ∀ (a b : Bool) (u : ℂ × ℂ),
    (∃ i, IsAtlasHolAt O φ (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2) (x, u) i) ∧
    ∀ᶠ y in 𝓝 (x, u), (Q y.1 a b y.2).2 ∈ M (Q y.1 a b y.2).1 '' V (Q y.1 a b y.2).1

private theorem s_an19_alg2 {A S mi mj : ℂ} (hmi : mi ≠ 0) :
    A * S / mj = A * mi / mj * (S / mi) := by
  calc A * S / mj = A * S / mj * (mi / mi) := by rw [div_self hmi, mul_one]
    _ = A * mi / mj * (S / mi) := by ring

private theorem s_an19_alg3 {A B Cc mk mi S : ℂ} (hmi : mi ≠ 0) (h : A * B = Cc) :
    Cc * mk * S = A * mi * (B * mk / mi * S) := by
  rw [← h]
  calc A * B * mk * S = A * B * mk * S * (mi / mi) := by rw [div_self hmi, mul_one]
    _ = A * mi * (B * mk / mi * S) := by ring

private theorem s_an19_sliceU (x : MPt) (u : ℂ × ℂ) :
    DifferentiableAt ℂ (fun u' : ℂ × ℂ => ((x, u') : MPt × (ℂ × ℂ))) u :=
  (differentiableAt_const x).prodMk differentiableAt_id

private theorem s_an19_sliceX (x : MPt) (u : ℂ × ℂ) :
    DifferentiableAt ℂ (fun x' : MPt => ((x', u) : MPt × (ℂ × ℂ))) x :=
  differentiableAt_id.prodMk (differentiableAt_const u)

private def s_an19Ext {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (m : ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (x : MPt)
    (s' : Bool → Bool → ℂ × ℂ → ι → ℂ) : Bool → Bool → ℂ × ℂ → ι → ℂ :=
  fun a b z j => c (Q x a b z).1 j (atlasCoord φ (Q x a b z) (Q x a b z).1) *
    m (Q x a b z).1 (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) (Q x a b z).1) *
      s' a b z (Q x a b z).1

section sky

variable {ι : Type} {U V : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
  {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
  {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}

private theorem s_an19_cov (good : s_AN19Good O φ V M Q x) (a b : Bool) (u : ℂ × ℂ) :
    (Q x a b u).2 ∈ M (Q x a b u).1 '' V (Q x a b u).1 :=
  (good a b u).2.self_of_nhds

private theorem s_an19_oldInChart (C : AN19Conj U V M J) (good : s_AN19Good O φ V M Q x)
    {a b : Bool} {u : ℂ × ℂ} {j : ι} (hj : AtlasInChart (an19O V O φ M) (an19Q J Q x a b u) j) :
    AtlasInChart O (Q x a b u) j ∧ atlasCoord φ (Q x a b u) j ∈ M j '' V j :=
  (s_an19_pt_inChart C (s_an19_cov good a b u)).1 hj

private theorem s_an19_own (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    (good : s_AN19Good O φ V M Q x) (a b : Bool) (u : ℂ × ℂ) :
    AtlasInChart (an19O V O φ M) (an19Q J Q x a b u) (Q x a b u).1 :=
  s_an19_pt_own atlas C (s_an19_cov good a b u)

private theorem s_an19_skyDeriv (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    (good : s_AN19Good O φ V M Q x) {a b : Bool} {u : ℂ × ℂ} {j : ι}
    (hj : AtlasInChart (an19O V O φ M) (an19Q J Q x a b u) j) :
    IsAtlasHolAt O φ (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2) (x, u) j ∧
    atlasCoord φ (Q x a b u) j ∈ M j '' V j ∧
    atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) j = J j (atlasCoord φ (Q x a b u) j) ∧
    (∀ᶠ u' in 𝓝 u, AtlasInChart (an19O V O φ M) (an19Q J Q x a b u') j) ∧
    DifferentiableAt ℂ (fun u' => atlasCoord (an19Phi φ M J) (an19Q J Q x a b u') j) u ∧
    fderiv ℂ (fun u' => atlasCoord (an19Phi φ M J) (an19Q J Q x a b u') j) u =
      (fderiv ℂ (J j) (atlasCoord φ (Q x a b u) j)).comp
        (fderiv ℂ (fun u' => atlasCoord φ (Q x a b u') j) u) ∧
    fderiv ℂ (fun x' => atlasCoord (an19Phi φ M J) (an19Q J Q x' a b u) j) x =
      (fderiv ℂ (J j) (atlasCoord φ (Q x a b u) j)).comp
        (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b u) j) x) ∧
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord (an19Phi φ M J) (an19Q J Q y.1 a b y.2) j)
        (x, u) =
      (fderiv ℂ (J j) (atlasCoord φ (Q x a b u) j)).comp
        (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (x, u)) := by
  obtain ⟨⟨i, hi⟩, hcov⟩ := good a b u
  obtain ⟨hol, hc, hev⟩ := s_an19_read atlas C (f := fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)
    (y := (x, u)) hi hcov hj
  have hK : DifferentiableAt ℂ (J j) (atlasCoord φ (Q x a b u) j) :=
    (s_an19_invAt C hc).differentiableAt
  have hh : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
      (x, u) := hol.2
  have e : (fun y : MPt × (ℂ × ℂ) => atlasCoord (an19Phi φ M J) (an19Q J Q y.1 a b y.2) j)
      =ᶠ[𝓝 (x, u)] fun y => J j (atlasCoord φ (Q y.1 a b y.2) j) := hev.mono fun _ h => h.2
  have su := s_an19_sliceDeriv (h := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
    (g := fun y : MPt × (ℂ × ℂ) => atlasCoord (an19Phi φ M J) (an19Q J Q y.1 a b y.2) j)
    (K := J j) (s_an19_sliceU x u) hK hh e
  have sx := s_an19_sliceDeriv (h := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
    (g := fun y : MPt × (ℂ × ℂ) => atlasCoord (an19Phi φ M J) (an19Q J Q y.1 a b y.2) j)
    (K := J j) (s_an19_sliceX x u) hK hh e
  have ev : ∀ᶠ u' in 𝓝 u, AtlasInChart (an19O V O φ M) (an19Q J Q x a b u') j :=
    (s_an19_sliceU x u).continuousAt.tendsto.eventually (hev.mono fun _ h => h.1)
  exact ⟨hol, hc, hev.self_of_nhds.2, ev, su.1, su.2, sx.2, (s_an19_fderiv_eq
    (h := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (y := (x, u)) hK hh e).2⟩

private theorem s_an19_kod (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {α α' : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {m : ι → (Fin 5 → ℂ) → ℂ}
    (hα : ∀ i, ∀ z ∈ V i, ∀ v, α i (M i z) (fderiv ℂ (M i) z v) = m i z * α' i z v)
    (good : s_AN19Good O φ V M Q x) {a b : Bool} {u : ℂ × ℂ} {j : ι}
    (hj : AtlasInChart (an19O V O φ M) (an19Q J Q x a b u) j) (v : MPt) :
    m j (atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) j) *
        skyKod (an19Phi φ M J) α' (an19Q J Q) x v a b u j = skyKod φ α Q x v a b u j := by
  obtain ⟨-, hc, hco, -, -, -, hx, -⟩ := s_an19_skyDeriv atlas C good hj
  unfold skyKod
  rw [hx, hco, ContinuousLinearMap.comp_apply]
  have h := hα j _ (s_an19_imgLeft C hc).1 (fderiv ℂ (J j) (atlasCoord φ (Q x a b u) j)
    (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b u) j) x v))
  rw [(s_an19_imgLeft C hc).2, s_an19_dMdJ C hc] at h
  exact h.symm

private theorem s_an19_kodChange (atlas : IsHoloAtlas 5 U O φ)
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    (claw : ∀ i j, ∀ y ∈ O i j, ∀ v, α j (φ i j y) (fderiv ℂ (φ i j) y v) = c i j y * α i y v)
    {a b : Bool} {u : ℂ × ℂ} {i j : ι}
    (hi : IsAtlasHolAt O φ (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2) (x, u) i)
    (hj : AtlasInChart O (Q x a b u) j) (v : MPt) :
    skyKod φ α Q x v a b u j = c i j (atlasCoord φ (Q x a b u) i) * skyKod φ α Q x v a b u i := by
  have hin : AtlasInChart O (Q x a b u) i := hi.1.self_of_nhds
  obtain ⟨hmem, hpe⟩ := s_an19_pair atlas hin hj
  obtain ⟨hev, -⟩ := s_an19_holChange atlas hi hj
  have hK : DifferentiableAt ℂ (φ i j) (atlasCoord φ (Q x a b u) i) :=
    (atlas.2.2.2.1 i j _ hmem).differentiableAt ((atlas.2.1 i j).1.mem_nhds hmem)
  have hh : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i)
      (x, u) := hi.2
  have e : (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
      =ᶠ[𝓝 (x, u)] fun y => φ i j (atlasCoord φ (Q y.1 a b y.2) i) := hev.mono fun _ h => h.2
  have sx := s_an19_sliceDeriv (h := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i)
    (g := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
    (K := φ i j) (s_an19_sliceX x u) hK hh e
  unfold skyKod
  have sx2 : fderiv ℂ (fun x' => atlasCoord φ (Q x' a b u) j) x =
      (fderiv ℂ (φ i j) (atlasCoord φ (Q x a b u) i)).comp
        (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b u) i) x) := sx.2
  rw [sx2, ContinuousLinearMap.comp_apply, ← hpe]
  exact claw i j _ hmem _

private theorem s_an19_lineSection (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {c c' : ι → ι → (Fin 5 → ℂ) → ℂ} {m : ι → (Fin 5 → ℂ) → ℂ}
    (hm : ∀ i, DifferentiableOn ℂ (m i) (V i)) (hm0 : ∀ i, ∀ z ∈ V i, m i z ≠ 0)
    (hc' : ∀ i j, ∀ z ∈ an19O V O φ M i j,
      c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z))
    (good : s_AN19Good O φ V M Q x) (compat : IsSkyChartCompatible O φ (Q x)) {k l : ℤ}
    {s : Bool → Bool → ℂ × ℂ → ι → ℂ} (hs : IsSkyLineSection O φ c (Q x) k l s) :
    IsSkyLineSection (an19O V O φ M) (an19Phi φ M J) c' (an19Q J Q x) k l
      (fun a b u i => s a b u i / m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) i)) := by
  have A' := s_an19_atlas atlas C
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have mco : ∀ a b u i, AtlasInChart (an19O V O φ M) (an19Q J Q x a b u) i →
      m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) i) =
        m i (J i (atlasCoord φ (Q x a b u) i)) := by
    intro a b u i hi
    rw [(s_an19_skyDeriv atlas C good hi).2.2.1]
  refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi hj => ?_,
    fun a z i hz hi hj => ?_⟩
  · intro z hz
    obtain ⟨hol, hc, hco, -, hdF, -⟩ := s_an19_skyDeriv atlas C good hz
    have hV : atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i ∈ V i := by
      rw [hco]
      exact (s_an19_imgLeft C hc).1
    have hmd : DifferentiableAt ℂ (m i) (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i) :=
      (hm i).differentiableAt ((C.isOpen i).mem_nhds hV)
    have hm2 : DifferentiableAt ℂ (fun z' => m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z') i))
        z := hmd.comp z hdF
    have hnb : {z' | AtlasInChart O (Q x a b z') i} ∈ 𝓝 z :=
      (s_an19_sliceU x z).continuousAt.tendsto.eventually hol.1
    have hsd : DifferentiableAt ℂ (fun z' => s a b z' i) z := (h1 a b i).differentiableAt hnb
    have hall : DifferentiableAt ℂ (fun z' => s a b z' i /
        m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z') i)) z := by
      have h0 := hsd.fun_mul (hm2.fun_inv (hm0 i _ hV))
      simpa only [div_eq_mul_inv] using h0
    exact hall.differentiableWithinAt
  · obtain ⟨hpi, hci⟩ := s_an19_oldInChart C good hi
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    obtain ⟨hmem, hpe⟩ := s_an19_pair A' hi hj
    have hco := (s_an19_skyDeriv atlas C good hi).2.2.1
    have hMi : M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i) = atlasCoord φ (Q x a b z) i := by
      rw [hco]
      exact (s_an19_imgLeft C hci).2
    have hVi : atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i ∈ V i := by
      rw [hco]
      exact (s_an19_imgLeft C hci).1
    show s a b z j / m j (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) j) =
      c' i j (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i) *
        (s a b z i / m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i))
    rw [hc' i j _ hmem, hpe, hMi, h2 a b z i j hpi hpj]
    exact s_an19_alg2 (hm0 i _ hVi)
  · have hp1 : P1P1Same false b z true b (z.1⁻¹, z.2) :=
      ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨hpi, -⟩ := s_an19_oldInChart C good hi
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    have hsame := (s_an19_sameCoord atlas (compat _ _ _ _ _ _ hp1) hpj).2
    show s false b z i / m i (atlasCoord (an19Phi φ M J) (an19Q J Q x false b z) i) =
      z.1 ^ k * (s true b (z.1⁻¹, z.2) i /
        m i (atlasCoord (an19Phi φ M J) (an19Q J Q x true b (z.1⁻¹, z.2)) i))
    rw [mco _ _ _ _ hi, mco _ _ _ _ hj, hsame, h3 b z i hz hpi hpj, mul_div_assoc]
  · have hp1 : P1P1Same a false z a true (z.1, z.2⁻¹) :=
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
    obtain ⟨hpi, -⟩ := s_an19_oldInChart C good hi
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    have hsame := (s_an19_sameCoord atlas (compat _ _ _ _ _ _ hp1) hpj).2
    show s a false z i / m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a false z) i) =
      z.2 ^ l * (s a true (z.1, z.2⁻¹) i /
        m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a true (z.1, z.2⁻¹)) i))
    rw [mco _ _ _ _ hi, mco _ _ _ _ hj, hsame, h4 a z i hz hpi hpj, mul_div_assoc]

private theorem s_an19_coordV (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    (good : s_AN19Good O φ V M Q x) {a b : Bool} {u : ℂ × ℂ} {j : ι}
    (hj : AtlasInChart (an19O V O φ M) (an19Q J Q x a b u) j) :
    atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) j ∈ V j ∧
      M j (atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) j) = atlasCoord φ (Q x a b u) j := by
  obtain ⟨-, hc, hco, -⟩ := s_an19_skyDeriv atlas C good hj
  rw [hco]
  exact s_an19_imgLeft C hc

private theorem s_an19_coordJ (C : AN19Conj U V M J) (good : s_AN19Good O φ V M Q x) (a b : Bool)
    (u : ℂ × ℂ) (j : ι) :
    atlasCoord (an19Phi φ M J) (an19Q J Q x a b u) j = J j (atlasCoord φ (Q x a b u) j) :=
  s_an19_pt_coord C (s_an19_cov good a b u) j

private theorem s_an19_ext_formula (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {c c' : ι → ι → (Fin 5 → ℂ) → ℂ} {m : ι → (Fin 5 → ℂ) → ℂ}
    (ccoc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l → c j l (φ i j y) * c i j y = c i l y)
    (hm0 : ∀ i, ∀ z ∈ V i, m i z ≠ 0)
    (hc' : ∀ i j, ∀ z ∈ an19O V O φ M i j,
      c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z))
    (good : s_AN19Good O φ V M Q x) {s' : Bool → Bool → ℂ × ℂ → ι → ℂ}
    (hs'2 : ∀ a b z i j, AtlasInChart (an19O V O φ M) (an19Q J Q x a b z) i →
      AtlasInChart (an19O V O φ M) (an19Q J Q x a b z) j →
      s' a b z j = c' i j (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i) * s' a b z i)
    {a b : Bool} {z : ℂ × ℂ} {i j : ι}
    (hi : AtlasInChart (an19O V O φ M) (an19Q J Q x a b z) i)
    (hj : AtlasInChart O (Q x a b z) j) :
    s_an19Ext φ M J c m Q x s' a b z j =
      c i j (atlasCoord φ (Q x a b z) i) *
        m i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i) * s' a b z i := by
  have A' := s_an19_atlas atlas C
  have hk := s_an19_own atlas C good a b z
  have hpk := (s_an19_oldInChart C good hk).1
  have hpi := (s_an19_oldInChart C good hi).1
  obtain ⟨hmem', hpe'⟩ := s_an19_pair A' hk hi
  have hMk := (s_an19_coordV atlas C good hk).2
  obtain ⟨hmki, hpeki⟩ := s_an19_pair atlas hpk hpi
  obtain ⟨hmij, -⟩ := s_an19_pair atlas hpi hj
  have hmij' : φ (Q x a b z).1 i (atlasCoord φ (Q x a b z) (Q x a b z).1) ∈ O i j := by
    rw [hpeki]
    exact hmij
  have hcoc := ccoc _ i j _ hmki hmij'
  rw [hpeki] at hcoc
  have hs := hs'2 a b z _ i hk hi
  rw [hc' _ i _ hmem', hpe', hMk] at hs
  show c (Q x a b z).1 j (atlasCoord φ (Q x a b z) (Q x a b z).1) *
      m (Q x a b z).1 (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) (Q x a b z).1) *
        s' a b z (Q x a b z).1 = _
  rw [hs]
  exact s_an19_alg3 (hm0 i _ (s_an19_coordV atlas C good hi).1) hcoc

private theorem s_an19_ext_section (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {c c' : ι → ι → (Fin 5 → ℂ) → ℂ} {m : ι → (Fin 5 → ℂ) → ℂ}
    (cd : ∀ i j, DifferentiableOn ℂ (c i j) (O i j))
    (ccoc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l → c j l (φ i j y) * c i j y = c i l y)
    (hm : ∀ i, DifferentiableOn ℂ (m i) (V i)) (hm0 : ∀ i, ∀ z ∈ V i, m i z ≠ 0)
    (hc' : ∀ i j, ∀ z ∈ an19O V O φ M i j,
      c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z))
    (good : s_AN19Good O φ V M Q x) (compat : IsSkyChartCompatible O φ (Q x))
    {s' : Bool → Bool → ℂ × ℂ → ι → ℂ}
    (hs' : IsSkyLineSection (an19O V O φ M) (an19Phi φ M J) c' (an19Q J Q x) 0 0 s') :
    IsSkyLineSection O φ c (Q x) 0 0 (s_an19Ext φ M J c m Q x s') := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs'
  refine ⟨fun a b j => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi hj => ?_,
    fun a z i hz hi hj => ?_⟩
  · intro z hz
    have hk := s_an19_own atlas C good a b z
    obtain ⟨hol, -, -, hev, hdF, -⟩ := s_an19_skyDeriv atlas C good hk
    have hpk := (s_an19_oldInChart C good hk).1
    obtain ⟨hevj, -⟩ := s_an19_holChange atlas hol hz
    have evj : ∀ᶠ z' in 𝓝 z, AtlasInChart O (Q x a b z') j :=
      (s_an19_sliceU x z).continuousAt.tendsto.eventually (hevj.mono fun _ h => h.1)
    have eqv : (fun z' => s_an19Ext φ M J c m Q x s' a b z' j) =ᶠ[𝓝 z] fun z' =>
        c (Q x a b z).1 j (atlasCoord φ (Q x a b z') (Q x a b z).1) *
          m (Q x a b z).1 (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z') (Q x a b z).1) *
            s' a b z' (Q x a b z).1 := by
      filter_upwards [hev, evj] with z' h1 h2
      exact s_an19_ext_formula atlas C ccoc hm0 hc' good hs2 h1 h2
    have hmkj := (s_an19_pair atlas hpk hz).1
    have hcd : DifferentiableAt ℂ (c (Q x a b z).1 j)
        (atlasCoord φ (Q x a b z) (Q x a b z).1) :=
      (cd _ j).differentiableAt ((atlas.2.1 _ j).1.mem_nhds hmkj)
    have hcoord : DifferentiableAt ℂ (fun z' => atlasCoord φ (Q x a b z') (Q x a b z).1) z :=
      hol.2.comp z (s_an19_sliceU x z)
    have hV := (s_an19_coordV atlas C good hk).1
    have hmc : DifferentiableAt ℂ (fun z' => m (Q x a b z).1
        (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z') (Q x a b z).1)) z :=
      ((hm _).differentiableAt ((C.isOpen _).mem_nhds hV)).comp z hdF
    have hsd : DifferentiableAt ℂ (fun z' => s' a b z' (Q x a b z).1) z :=
      (hs1 a b _).differentiableAt hev
    have hall : DifferentiableAt ℂ (fun z' =>
        c (Q x a b z).1 j (atlasCoord φ (Q x a b z') (Q x a b z).1) *
          m (Q x a b z).1 (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z') (Q x a b z).1) *
            s' a b z' (Q x a b z).1) z :=
      ((hcd.comp z hcoord).fun_mul hmc).fun_mul hsd
    exact (hall.congr_of_eventuallyEq eqv).differentiableWithinAt
  · have hk := s_an19_own atlas C good a b z
    have hpk := (s_an19_oldInChart C good hk).1
    obtain ⟨hmki, hpeki⟩ := s_an19_pair atlas hpk hi
    obtain ⟨hmij, -⟩ := s_an19_pair atlas hi hj
    have hmij' : φ (Q x a b z).1 i (atlasCoord φ (Q x a b z) (Q x a b z).1) ∈ O i j := by
      rw [hpeki]
      exact hmij
    have hcoc := ccoc _ i j _ hmki hmij'
    rw [hpeki] at hcoc
    show c (Q x a b z).1 j (atlasCoord φ (Q x a b z) (Q x a b z).1) *
        m (Q x a b z).1 (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) (Q x a b z).1) *
          s' a b z (Q x a b z).1 =
      c i j (atlasCoord φ (Q x a b z) i) *
        (c (Q x a b z).1 i (atlasCoord φ (Q x a b z) (Q x a b z).1) *
          m (Q x a b z).1 (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) (Q x a b z).1) *
            s' a b z (Q x a b z).1)
    rw [← hcoc]
    ring
  · rw [zpow_zero, one_mul]
    have hp1 : P1P1Same false b z true b (z.1⁻¹, z.2) :=
      ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hsame := compat _ _ _ _ _ _ hp1
    have hk1 := s_an19_own atlas C good false b z
    have hk1old := s_an19_oldInChart C good hk1
    have h2in : AtlasInChart O (Q x true b (z.1⁻¹, z.2)) (Q x false b z).1 :=
      s_an19_same_inChart atlas hsame
    have hco12 := (s_an19_sameCoord atlas hsame h2in).2
    have hk2 : AtlasInChart (an19O V O φ M) (an19Q J Q x true b (z.1⁻¹, z.2))
        (Q x false b z).1 := by
      refine (s_an19_pt_inChart C (s_an19_cov good true b (z.1⁻¹, z.2))).2 ⟨h2in, ?_⟩
      rw [← hco12]
      exact hk1old.2
    have hrel := hs3 b z _ hz hk1 hk2
    rw [zpow_zero, one_mul] at hrel
    rw [s_an19_ext_formula atlas C ccoc hm0 hc' good hs2 hk2 hj]
    show c (Q x false b z).1 i (atlasCoord φ (Q x false b z) (Q x false b z).1) *
        m (Q x false b z).1
          (atlasCoord (an19Phi φ M J) (an19Q J Q x false b z) (Q x false b z).1) *
          s' false b z (Q x false b z).1 = _
    rw [s_an19_coordJ C good, s_an19_coordJ C good, hco12, hrel]
  · rw [zpow_zero, one_mul]
    have hp1 : P1P1Same a false z a true (z.1, z.2⁻¹) :=
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩
    have hsame := compat _ _ _ _ _ _ hp1
    have hk1 := s_an19_own atlas C good a false z
    have hk1old := s_an19_oldInChart C good hk1
    have h2in : AtlasInChart O (Q x a true (z.1, z.2⁻¹)) (Q x a false z).1 :=
      s_an19_same_inChart atlas hsame
    have hco12 := (s_an19_sameCoord atlas hsame h2in).2
    have hk2 : AtlasInChart (an19O V O φ M) (an19Q J Q x a true (z.1, z.2⁻¹))
        (Q x a false z).1 := by
      refine (s_an19_pt_inChart C (s_an19_cov good a true (z.1, z.2⁻¹))).2 ⟨h2in, ?_⟩
      rw [← hco12]
      exact hk1old.2
    have hrel := hs4 a z _ hz hk1 hk2
    rw [zpow_zero, one_mul] at hrel
    rw [s_an19_ext_formula atlas C ccoc hm0 hc' good hs2 hk2 hj]
    show c (Q x a false z).1 i (atlasCoord φ (Q x a false z) (Q x a false z).1) *
        m (Q x a false z).1
          (atlasCoord (an19Phi φ M J) (an19Q J Q x a false z) (Q x a false z).1) *
          s' a false z (Q x a false z).1 = _
    rw [s_an19_coordJ C good, s_an19_coordJ C good, hco12, hrel]

private theorem s_an19_skyAt (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {α α' : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c c' : ι → ι → (Fin 5 → ℂ) → ℂ}
    {m : ι → (Fin 5 → ℂ) → ℂ} (cont : IsHoloContact U O φ α c)
    (hm : ∀ i, DifferentiableOn ℂ (m i) (V i)) (hm0 : ∀ i, ∀ z ∈ V i, m i z ≠ 0)
    (hα : ∀ i, ∀ z ∈ V i, ∀ v, α i (M i z) (fderiv ℂ (M i) z v) = m i z * α' i z v)
    (hc' : ∀ i j, ∀ z ∈ an19O V O φ M i j,
      c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z))
    (good : s_AN19Good O φ V M Q x) (h : IsSkyAt O φ α c Q x) :
    IsSkyAt (an19O V O φ M) (an19Phi φ M J) α' c' (an19Q J Q) x := by
  obtain ⟨⟨cd, c1, ccoc⟩, -, -, -, claw⟩ := cont
  obtain ⟨h1, h2, h3, ⟨s, hs, hsz⟩, h5, h6, h7⟩ := h
  refine ⟨fun a b z a' b' z' hp => ?_, ⟨fun a b z a' b' z' hsm => ?_, fun a b z j hj => ?_⟩,
    fun a b z j hj w => ?_,
    ⟨_, s_an19_lineSection atlas C hm hm0 hc' good h1 hs, fun a b z i hi => ?_⟩,
    fun v hv => ?_, fun s' hs' => ?_, fun a b z j hj => ?_⟩
  · exact (s_an19_same_iff C (s_an19_cov good a b z) (s_an19_cov good a' b' z')).2
      (h1 a b z a' b' z' hp)
  · exact h2.1 a b z a' b' z'
      ((s_an19_same_iff C (s_an19_cov good a b z) (s_an19_cov good a' b' z')).1 hsm)
  · obtain ⟨-, hc, -, -, -, hu, -⟩ := s_an19_skyDeriv atlas C good hj
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    rw [hu]
    intro p q hpq
    apply h2.2 a b z j hpj
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hpq
    have e := congrArg (fderiv ℂ (M j) (J j (atlasCoord φ (Q x a b z) j))) hpq
    rwa [s_an19_dMdJ C hc, s_an19_dMdJ C hc] at e
  · obtain ⟨-, hc, hco, -, -, hu, -⟩ := s_an19_skyDeriv atlas C good hj
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    rw [hu, hco, ContinuousLinearMap.comp_apply]
    have e := hα j _ (s_an19_imgLeft C hc).1 (fderiv ℂ (J j) (atlasCoord φ (Q x a b z) j)
      (fderiv ℂ (fun z' => atlasCoord φ (Q x a b z') j) z w))
    rw [(s_an19_imgLeft C hc).2, s_an19_dMdJ C hc, h3 a b z j hpj w] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (hm0 j _ (s_an19_imgLeft C hc).1)
  · exact div_ne_zero (hsz a b z i (s_an19_oldInChart C good hi).1)
      (hm0 i _ (s_an19_coordV atlas C good hi).1)
  · apply h5 v
    intro a b z j hj
    have hk := s_an19_own atlas C good a b z
    have hkod := s_an19_kod atlas C hα good hk v
    rw [hv a b z _ hk, mul_zero] at hkod
    obtain ⟨hol, -⟩ := s_an19_skyDeriv atlas C good hk
    rw [s_an19_kodChange atlas claw hol hj v, ← hkod, mul_zero]
  · obtain ⟨v, hv⟩ := h6 _ (s_an19_ext_section atlas C cd ccoc hm hm0 hc' good h1 hs')
    refine ⟨v, fun a b z j hj => ?_⟩
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    have e1 := s_an19_ext_formula atlas C ccoc hm0 hc' good hs'.2.1 hj hpj
    have hU : atlasCoord φ (Q x a b z) j ∈ U j :=
      (atlas.2.1 j _).2 (atlas.2.2.2.2.1 _ j hpj)
    rw [c1 j _ hU, one_mul, hv a b z j hpj] at e1
    have hkod := s_an19_kod atlas C hα good hj v
    have hmz := hm0 j _ (s_an19_coordV atlas C good hj).1
    exact mul_left_cancel₀ hmz (e1.symm.trans hkod.symm)
  · obtain ⟨-, hc, -, -, -, -, -, hjoint⟩ := s_an19_skyDeriv atlas C good hj
    obtain ⟨hpj, -⟩ := s_an19_oldInChart C good hj
    rw [hjoint]
    intro q
    obtain ⟨r, hr⟩ := h7 a b z j hpj (fderiv ℂ (M j) (J j (atlasCoord φ (Q x a b z) j)) q)
    refine ⟨r, ?_⟩
    rw [ContinuousLinearMap.comp_apply, hr]
    have e := s_an19_dJdM C (s_an19_imgLeft C hc).1 q
    rw [(s_an19_imgLeft C hc).2] at e
    exact e

private theorem s_an19_familyHol (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {W W₀ : Set MPt} (hW₀ : IsOpen W₀)
    (fam : ∀ a b, IsAtlasHolOn O φ (W ×ˢ univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2))
    (cover : ∀ x ∈ W₀, ∀ a b u, (Q x a b u).2 ∈ M (Q x a b u).1 '' V (Q x a b u).1) :
    (∀ x ∈ W ∩ W₀, s_AN19Good O φ V M Q x) ∧
    ∀ a b, IsAtlasHolOn (an19O V O φ M) (an19Phi φ M J) ((W ∩ W₀) ×ˢ univ)
      (fun y : MPt × (ℂ × ℂ) => an19Q J Q y.1 a b y.2) := by
  have good : ∀ x ∈ W ∩ W₀, s_AN19Good O φ V M Q x := by
    intro x hx a b u
    refine ⟨fam a b (x, u) ⟨hx.1, mem_univ _⟩, ?_⟩
    have hn : W₀ ×ˢ (univ : Set (ℂ × ℂ)) ∈ 𝓝 (x, u) :=
      (hW₀.prod isOpen_univ).mem_nhds ⟨hx.2, mem_univ _⟩
    filter_upwards [hn] with y hy
    exact cover y.1 hy.1 a b y.2
  refine ⟨good, fun a b y hy => ?_⟩
  have g := good y.1 hy.1
  obtain ⟨⟨i, hi⟩, hcov⟩ := g a b y.2
  have hk := s_an19_own atlas C g a b y.2
  obtain ⟨hol, hc, hev⟩ := s_an19_read atlas C (f := fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)
    (y := (y.1, y.2)) hi hcov hk
  refine ⟨(Q y.1 a b y.2).1, hev.mono fun _ h => h.1, ?_⟩
  have hK : DifferentiableAt ℂ (J (Q y.1 a b y.2).1)
      (atlasCoord φ (Q y.1 a b y.2) (Q y.1 a b y.2).1) := (s_an19_invAt C hc).differentiableAt
  exact (s_an19_fderiv_eq
    (g := fun y' : MPt × (ℂ × ℂ) => atlasCoord (an19Phi φ M J) (an19Q J Q y'.1 a b y'.2)
      (Q y.1 a b y.2).1)
    (h := fun y' : MPt × (ℂ × ℂ) => atlasCoord φ (Q y'.1 a b y'.2) (Q y.1 a b y.2).1)
    (K := J (Q y.1 a b y.2).1) hK hol.2 (hev.mono fun _ h => h.2)).1

private theorem s_an19_rayKod_smul_left (r : ℂ) (lam π : Fin 2 → ℂ) (v : MPt) :
    rayKodModel (r • lam) π v = r * rayKodModel lam π v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem s_an19_rayKod_smul_right (r : ℂ) (lam π : Fin 2 → ℂ) (v : MPt) :
    rayKodModel lam (r • π) v = r * rayKodModel lam π v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem s_an19_vecSection (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    (good : s_AN19Good O φ V M Q x) {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {k l : ℤ} {s : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    (hs : IsSkyVecSection O φ G (Q x) k l s) :
    IsSkyVecSection (an19O V O φ M) (an19Phi φ M J) (an19G M G) (an19Q J Q x) k l s := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun a b i => (h1 a b i).mono fun z hz => (s_an19_oldInChart C good hz).1,
    fun a b z i j hi hj => ?_, fun b z i hz hi hj => h3 b z i hz (s_an19_oldInChart C good hi).1
      (s_an19_oldInChart C good hj).1,
    fun a z i hz hi hj => h4 a z i hz (s_an19_oldInChart C good hi).1
      (s_an19_oldInChart C good hj).1⟩
  show s a b z j = (G i j (M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i))).mulVec (s a b z i)
  rw [(s_an19_coordV atlas C good hi).2]
  exact h2 a b z i j (s_an19_oldInChart C good hi).1 (s_an19_oldInChart C good hj).1

private theorem s_an19_frameAt (Λ : ℂ) (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    (good : s_AN19Good O φ V M Q x) {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ} {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    {A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)} {ιI ξ : MPt → (Fin 6 → ℂ)}
    {Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ}
    (h : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧ IsRegularNormalAt Λ A ιI ξ Hm x) :
    IsRayFrameAt (an19O V O φ M) (an19Phi φ M J) (an19Q J Q) (an19G M G) (an19H M H)
        (an19W M I) (an19W M Y) (an19W M T) E A ιI ξ Hm x ∧
      IsRegularNormalAt Λ A ιI ξ Hm x := by
  obtain ⟨⟨hsec, hξ, hA, hpt⟩, hreg⟩ := h
  refine ⟨⟨fun k => s_an19_vecSection atlas C good (hsec k), hξ, hA, fun a b z i hi => ?_⟩, hreg⟩
  obtain ⟨hpi, -⟩ := s_an19_oldInChart C good hi
  obtain ⟨li, hd, hI, hY, hH, hder⟩ := hpt a b z i hpi
  have hM := (s_an19_coordV atlas C good hi).2
  refine ⟨li, hd, ?_, ?_, ?_, fun v w hvw k => hder v w ?_ k⟩
  · show I i (M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i)) = _
    rw [hM]
    exact hI
  · show ∃ t : ℂ, _ = Y i (M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i)) +
      t • T i (M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i))
    rw [hM]
    exact hY
  · show ∀ k l, Hm x k l = bundleForm (H i (M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i)))
      (E x k a b z i) (E x l a b z i)
    rw [hM]
    exact hH
  · obtain ⟨-, hc, -, -, -, -, -, hjoint⟩ := s_an19_skyDeriv atlas C good hi
    rw [hjoint, ContinuousLinearMap.comp_apply] at hvw
    have e := congrArg (fderiv ℂ (M i) (J i (atlasCoord φ (Q x a b z) i))) hvw
    rwa [s_an19_dMdJ C hc, map_zero] at e

private theorem s_an19_rayObject (Λ : ℂ) {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ} {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ} {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    (h : IsRayObject Λ U O φ α c Q G H I Y T) (C : AN19Conj U V M J)
    (α' : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c' : ι → ι → (Fin 5 → ℂ) → ℂ)
    (m : ι → (Fin 5 → ℂ) → ℂ)
    (hm : ∀ i, DifferentiableOn ℂ (m i) (V i)) (hm0 : ∀ i, ∀ z ∈ V i, m i z ≠ 0)
    (hα : ∀ i, ∀ z ∈ V i, ∀ v, α i (M i z) (fderiv ℂ (M i) z v) = m i z * α' i z v)
    (hα'd : ∀ i, DifferentiableOn ℂ (α' i) (V i)) (hα'0 : ∀ i, ∀ z ∈ V i, α' i z ≠ 0)
    (hα'nd : ∀ i, ∀ z ∈ V i, ∀ v, α' i z v = 0 →
      (∀ w, α' i z w = 0 → formDeriv (α' i) z v w = 0) → v = 0)
    (hc' : ∀ i j, ∀ z ∈ an19O V O φ M i j,
      c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z))
    {W₀ : Set MPt} (hW₀ : IsOpen W₀) (h0 : (0 : MPt) ∈ W₀)
    (cover : ∀ x ∈ W₀, ∀ a b u, (Q x a b u).2 ∈ M (Q x a b u).1 '' V (Q x a b u).1) :
    IsRayObject Λ V (an19O V O φ M) (an19Phi φ M J) α' c' (an19Q J Q) (an19G M G) (an19H M H)
      (an19W M I) (an19W M Y) (an19W M T) := by
  obtain ⟨⟨⟨atlas, cont, ⟨W, hW, fam⟩, skyEv⟩, bundle, quad, sect, line, vI, vals,
    ⟨E, hEs, hEi⟩, tEv⟩, ⟨Ef, A, ιI, ξ, Hm, frEv, metric⟩, K1, K2⟩ := h
  obtain ⟨goodOn, famHol⟩ := s_an19_familyHol (V := V) (M := M) (J := J) atlas C hW₀ fam cover
  have goodEv : ∀ᶠ x in 𝓝 (0 : MPt), s_AN19Good O φ V M Q x := by
    filter_upwards [hW, hW₀.mem_nhds h0] with x h1 h2
    exact goodOn x ⟨h1, h2⟩
  have good0 : s_AN19Good O φ V M Q 0 := goodEv.self_of_nhds
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := s_an19_bundleData Λ atlas C bundle quad sect line vI vals
  refine ⟨⟨⟨s_an19_atlas atlas C,
      s_an19_contact atlas C α' c' m cont hm hm0 hα hα'd hα'0 hα'nd hc',
      ⟨W ∩ W₀, inter_mem hW (hW₀.mem_nhds h0), famHol⟩,
      (skyEv.and goodEv).mono fun x hx => s_an19_skyAt atlas C cont hm hm0 hα hc' hx.2 hx.1⟩,
    b1, b2, b3, b4, b5, b6,
    ⟨E, fun k => s_an19_vecSection atlas C good0 (hEs k),
      fun a b z i hi => hEi a b z i (s_an19_oldInChart C good0 hi).1⟩,
    (tEv.and goodEv).mono fun x hx => ?_⟩,
    ⟨Ef, A, ιI, ξ, Hm, (frEv.and goodEv).mono fun x hx => s_an19_frameAt Λ atlas C hx.2 hx.1,
      metric⟩, fun b z₂ => ?_, fun a z₁ => ?_⟩
  · obtain ⟨⟨t, ht, htz, htT⟩, g⟩ := hx
    refine ⟨t, s_an19_vecSection atlas C g ht, fun a b z i hi => htz a b z i
      (s_an19_oldInChart C g hi).1, fun a b z i hi => ?_⟩
    obtain ⟨u, hu⟩ := htT a b z i (s_an19_oldInChart C g hi).1
    refine ⟨u, ?_⟩
    show t a b z i = u • T i (M i (atlasCoord (an19Phi φ M J) (an19Q J Q x a b z) i))
    rw [(s_an19_coordV atlas C g hi).2]
    exact hu
  · obtain ⟨π, hπ, hK⟩ := K1 b z₂
    refine ⟨π, hπ, fun a z₁ j hj => ?_⟩
    obtain ⟨lam, hlam⟩ := hK a z₁ j (s_an19_oldInChart C good0 hj).1
    have hmz := hm0 j _ (s_an19_coordV atlas C good0 hj).1
    refine ⟨(m j (atlasCoord (an19Phi φ M J) (an19Q J Q 0 a b (z₁, z₂)) j))⁻¹ • lam, fun v => ?_⟩
    have hk := s_an19_kod atlas C hα good0 hj v
    rw [hlam v] at hk
    rw [s_an19_rayKod_smul_left, ← hk, ← mul_assoc, inv_mul_cancel₀ hmz, one_mul]
  · obtain ⟨lam, hlam, hK⟩ := K2 a z₁
    refine ⟨lam, hlam, fun b z₂ j hj => ?_⟩
    obtain ⟨π, hπ⟩ := hK b z₂ j (s_an19_oldInChart C good0 hj).1
    have hmz := hm0 j _ (s_an19_coordV atlas C good0 hj).1
    refine ⟨(m j (atlasCoord (an19Phi φ M J) (an19Q J Q 0 a b (z₁, z₂)) j))⁻¹ • π, fun v => ?_⟩
    have hk := s_an19_kod atlas C hα good0 hj v
    rw [hπ v] at hk
    rw [s_an19_rayKod_smul_right, ← hk, ← mul_assoc, inv_mul_cancel₀ hmz, one_mul]

end sky

/-- Unconditional proof of `T_6_2_an19_conj_ray_object` (0 `uses`). -/
theorem S_6_2_an19_conj_ray_object_v1 : T_6_2_an19_conj_ray_object := by
  refine ⟨fun atlas C => s_an19_atlas atlas C, ?_⟩
  intro _ Λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h C α' c' m hm hm0 hα hα'd hα'0 hα'nd hc' _ hW₀ h0 cover
  exact s_an19_rayObject Λ h C α' c' m hm hm0 hα hα'd hα'0 hα'nd hc' hW₀ h0 cover

end ProjectiveTwistorEinsteinGerms.Cards
