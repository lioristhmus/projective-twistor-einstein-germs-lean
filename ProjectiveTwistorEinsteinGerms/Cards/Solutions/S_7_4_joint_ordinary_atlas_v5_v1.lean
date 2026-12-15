module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_ordinary_atlas_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_cochain_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_same_ordinary_atlas_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 5000000
set_option maxRecDepth 6400

private abbrev AX := Fin 3 → ℂ

private lemma commonChart {ι : Type} {W : OrdinaryTuple ι}
    (h : IsHoloAtlas 3 W.U W.O W.φ) {p q : ι × AX} {i : ι}
    (hp : AtlasInChart W.O p i) (hq : AtlasInChart W.O q i)
    (e : atlasCoord W.φ p i = atlasCoord W.φ q i) :
    AtlasSame W.O W.φ p q := by
  have hi : W.φ p.1 i p.2 ∈ W.O i q.1 := by
    change atlasCoord W.φ p i ∈ W.O i q.1
    rw [e]
    exact h.2.2.2.2.1 _ _ hq
  have ht := h.2.2.2.2.2.2.1 _ _ _ _ hp hi
  refine ⟨ht.1,?_⟩
  rw [← ht.2]
  change W.φ i q.1 (atlasCoord W.φ p i) = q.2
  rw [e]
  exact h.2.2.2.2.2.1 _ _ _ hq

private theorem reverseClass {u v A B a b d e : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : v * a = b * u) (hd : A - u ^ 6 * B = a ^ 6 * e - d) :
    u⁻¹ ^ 6 * A - B = b ^ 6 * (v⁻¹ ^ 6 * e) - u⁻¹ ^ 6 * d := by
  have he : u⁻¹ * a = b * v⁻¹ := by
    field_simp
    linear_combination h
  have e₁ := congrArg (fun x : ℂ => x ^ 6) he
  simp only [mul_pow] at e₁
  calc
    _ = u⁻¹ ^ 6 * (A - u ^ 6 * B) := by
      rw [mul_sub,← mul_assoc,← mul_pow,inv_mul_cancel₀ hu,one_pow,one_mul]
    _ = _ := by rw [hd,mul_sub,← mul_assoc,e₁,mul_assoc]

private theorem analyticAtlas (hglue : T_7_4_same_ordinary_atlas_v5)
    (osg : T_holo_osgood) :
  ∀ {ι : Type} {Λ₀ : ℂ} (A : OrdinaryTuple Bool) (Z₀ : OrdinaryTuple ι)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (X : Point → Point)
    (σ : Bool → Point × ℂ → ℂ)
    (Ys : Bool → (Fin 3 → ℂ) → ι × (Fin 3 → ℂ))
    (Ds : Bool → ι → Set (Fin 3 → ℂ))
    (Ns ds : Bool → ι → (Fin 3 → ℂ) → ℂ)
    (ρ : Bool → ι → ℂ → (Fin 3 → ℂ) → ℂ),
    IsOrdinaryTuple Λ₀ A → IsOrdinaryTuple Λ₀ Z₀ → A.ℓ = e1QuotientSkyLine H →
    let c := fun z : ℂ => (![0,0,z] : Fin 3 → ℂ)
    let F := fun a i y => atlasCoord Z₀.φ (Ys a y) i
    (∀ a (z : ℂ), ‖z‖ ≤ 1 → H a (0,z) = c z ∧ ContinuousAt (H a) (0,z) ∧
      Ys a (c z) = Z₀.ℓ 0 a z ∧ (∃ i, c z ∈ Ds a i) ∧
      ∀ᶠ u in 𝓝 ((0 : Point),z), ‖u.2‖ ≤ 1 →
        AtlasSame Z₀.O Z₀.φ (Ys a (H a u)) (Z₀.ℓ (X u.1) a (σ a u))) →
    (∀ a i, IsOpen (Ds a i) ∧ ∀ y ∈ Ds a i, AtlasInChart Z₀.O (Ys a y) i) →
    (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ Ds a i →
      A.κ a z a = Ns a i (c z) * Z₀.κ a z i ∧
      ∃ I : (Fin 3 → ℂ) → (Fin 3 → ℂ),
        (∀ᶠ w in 𝓝 (F a i (c z)), DifferentiableAt ℂ I w ∧ F a i (I w) = w) ∧
        ∀ᶠ y in 𝓝 (c z), I (F a i y) = y ∧ y ∈ A.U a ∧
          DifferentiableAt ℂ (F a i) y ∧ DifferentiableAt ℂ (Ns a i) y ∧
          DifferentiableAt ℂ (ds a i) y ∧ Ns a i y ≠ 0 ∧
          Z₀.aK i (F a i y) * (transJac (F a i) y).det = Ns a i y ^ 4 * A.aK a y ∧
          ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = Ns a i y ^ 2 * A.τ a y w) →
    (∀ a i j (z : ℂ), ‖z‖ ≤ 1 → c z ∈ Ds a i → c z ∈ Ds a j →
      ∀ᶠ y in 𝓝 (c z), Ns a j y = Z₀.lam i j (F a i y) * Ns a i y ∧
        0 - Ns a i y ^ 6 * Z₀.β i j (F a i y) = ds a j y - ds a i y) →
    (∀ z : ℂ, ‖z‖ = 1 → ∀ i j, c z ∈ Ds false i → c z⁻¹ ∈ Ds true j →
      ∀ᶠ y in 𝓝 (c z), let w := A.φ false true y
        F false i y ∈ Z₀.O i j ∧ Z₀.φ i j (F false i y) = F true j w ∧
        Ns true j w * A.lam false true y = Z₀.lam i j (F false i y) * Ns false i y ∧
        A.β false true y - Ns false i y ^ 6 * Z₀.β i j (F false i y) =
          A.lam false true y ^ 6 * ds true j w - ds false i y) →
    (∀ a i z, ‖z‖ ≤ (1 : ℝ) → c z ∈ Ds a i →
      ∀ᶠ y in 𝓝 (c z), ρ a i z y = Ns a i y) →
    let f := fun t : Bool × (Fin 3 → ℂ) => Ys t.1 t.2
    ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
      (f' : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
      (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
      (∀ a i (z : ℂ), ‖z‖ ≤ 1 → c z ∈ Ds a i →
        (∀ᶠ y in 𝓝 (c z), y ∈ V a ∧ L a i y = Ns a i y ∧ v a i y = ds a i y ∧
          L a i y = ρ a i z y) ∧
        let w₀ := atlasCoord Z₀.φ (Ys a (c z)) i
        ∀ I : (Fin 3 → ℂ) → (Fin 3 → ℂ), ContinuousAt I w₀ → I w₀ = c z →
          (∀ᶠ w in 𝓝 w₀, atlasCoord Z₀.φ (Ys a (I w)) i = w) →
          ∀ᶠ w in 𝓝 w₀, w ∈ V' i ∧ AtlasSame A.O A.φ (f' (i,w)) (a,I w) ∧
            L a i (I w) = Ns a i (I w) ∧ v a i (I w) = ds a i (I w) ∧
            (L a i (I w))⁻¹ = (ρ a i z (I w))⁻¹ ∧
            (L a i (I w))⁻¹ ^ 6 * v a i (I w) =
              (ρ a i z (I w))⁻¹ ^ 6 * ds a i (I w)) ∧
      IsAtlasNbhd A.U A.O A.φ V {p | ∃ a ζ, p = A.ℓ 0 a ζ} ∧
      IsAtlasNbhd Z₀.U Z₀.O Z₀.φ V' {q | ∃ a ζ, q = Z₀.ℓ 0 a ζ} ∧
      IsAtlasMapOn A.O A.φ Z₀.O Z₀.φ V f ∧ IsAtlasMapOn Z₀.O Z₀.φ A.O A.φ V' f' ∧
      (∀ y z, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z → AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y) ∧
      (∀ y z, AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y → AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∃ d : Bool → ℂ → Bool × ℂ, ∀ a ζ,
        AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ x a ζ) (Z₀.ℓ (X x) (d a ζ).1 (d a ζ).2)) ∧
      (∀ a ζ, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ 0 a ζ) (Z₀.ℓ 0 a ζ)) ∧
      let D := fun a i => {y | y ∈ V a ∧ AtlasInChart Z₀.O (f (a,y)) i}
      let F := fun a i y => atlasCoord Z₀.φ (f (a,y)) i
      (∀ a i, IsOpen (D a i) ∧ AnalyticOnNhd ℂ (F a i) (D a i) ∧
        AnalyticOnNhd ℂ (L a i) (D a i) ∧ AnalyticOnNhd ℂ (v a i) (D a i) ∧
        AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) ∧
        ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ y ∈ C,
          ‖v a i y‖ ≤ M ∧ ‖(L a i y)⁻¹ ^ 6 * v a i y‖ ≤ M) ∧
      (∀ a b i j y z, y ∈ D a i → z ∈ D b j → AtlasSame A.O A.φ (a,y) (b,z) →
        L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y) ∧
      (∀ a i, ∀ y ∈ D a i, L a i y ≠ 0 ∧
        Z₀.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * A.aK a y ∧
        ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * A.τ a y w) ∧
      (∀ c ζ a i, AtlasInChart A.O (A.ℓ 0 c ζ) a →
        atlasCoord A.φ (A.ℓ 0 c ζ) a ∈ D a i → AtlasInChart Z₀.O (Z₀.ℓ 0 c ζ) i →
        A.κ c ζ a = L a i (atlasCoord A.φ (A.ℓ 0 c ζ) a) * Z₀.κ c ζ i) ∧
      ∀ a b i j y, y ∈ A.O a b → y ∈ D a i → A.φ a b y ∈ D b j →
        let z := A.φ a b y
        A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y) =
          A.lam a b y ^ 6 * v b j z - v a i y ∧
        (L a i y)⁻¹ ^ 6 * A.β a b y - Z₀.β i j (F a i y) =
          Z₀.lam i j (F a i y) ^ 6 * ((L b j z)⁻¹ ^ 6 * v b j z) -
            (L a i y)⁻¹ ^ 6 * v a i y := by
  intro ι Λ₀ A Z₀ H X σ Ys Ds Ns ds ρ ha hz hs c F hc hd hl ho ht hρ f
  obtain ⟨V,V',f',L,v,hV,hV',hf,hf',he,hm,h0,hg,hu,htrans,hcal⟩ :=
    hglue A Z₀ H X σ Ys Ds Ns ds ha hz hs hc hd hl ho ht
  refine ⟨V,V',f',L,v,?_,hV,hV',hf,hf',fun y z => (he y z).mp,
    fun y z => (he y z).mpr,hm,h0,?_⟩
  · intro a i z h hi
    obtain ⟨hy,hi'⟩ := hg a i z h hi
    refine ⟨?_,?_⟩
    · filter_upwards [hy,hρ a i z h hi] with y hv hr
      exact ⟨hv.1,hv.2.1,hv.2.2,hv.2.1.trans hr.symm⟩
    intro w₀ I hI hI₀ hiw
    have ct : Tendsto I (𝓝 w₀) (𝓝 (c z)) := by
      simpa only [hI₀] using hI.tendsto
    filter_upwards [hi' I hI hI₀ hiw,ct.eventually (hρ a i z h hi)] with w hw hr
    obtain ⟨hw',hs',hn,hd'⟩ := hw
    have e := hn.trans hr.symm
    exact ⟨hw',hs',hn,hd',congrArg Inv.inv e,by rw [e,hd']⟩
  intro D Fc
  have hp (a i) := (hu a i).2.2.2.2
  refine ⟨?_,fun a b i j y z hy hz' e => (htrans a b i j y z hy hz' e).1,hp,hcal,?_⟩
  · intro a i
    obtain ⟨op,hF,hL,hv,_⟩ := hu a i
    have al := osg _ _ (L a i) op hL
    have av := osg _ _ (v a i) op hv
    have ai : AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) :=
      fun y hy => (((al y hy).inv (hp a i y hy).1).pow 6).mul (av y hy)
    refine ⟨op,?_,al,av,ai,?_⟩
    · intro y hy
      refine AnalyticAt.pi fun j => osg _ _ (fun z => Fc a i z j) op ?_ y hy
      intro z hz'
      exact ((ContinuousLinearMap.proj j : AX →L[ℂ] ℂ).differentiableAt.comp z
        (hF.differentiableAt (op.mem_nhds hz'))).differentiableWithinAt
    · intro C hc' hs'
      obtain ⟨u,hu'⟩ := hc'.exists_bound_of_continuousOn (av.continuousOn.mono hs')
      obtain ⟨w,hw⟩ := hc'.exists_bound_of_continuousOn (ai.continuousOn.mono hs')
      exact ⟨max u w,fun y hy =>
        ⟨(hu' y hy).trans (le_max_left _ _),(hw y hy).trans (le_max_right _ _)⟩⟩
  · intro a b i j y hO hy hz'
    obtain ⟨he',hb⟩ := htrans a b i j y (A.φ a b y) hy hz' ⟨hO,rfl⟩
    exact ⟨hb,reverseClass (hp a i y hy).1 (hp b j _ hz').1 he' hb⟩

/-- Restrict the jointly holomorphic comparison data to the retained fibre.
The atlas construction uses these very restrictions in every visible chart. -/
theorem S_7_4_joint_ordinary_atlas_v5_v1
    (hT : T_7_4_ordinary_cochain_family_v5)
    (hglue : T_7_4_same_ordinary_atlas_v5)
    (osg : T_holo_osgood) : T_7_4_joint_ordinary_atlas_v5 := by
  classical
  intro P k ι Ω W₀ hw K hK he hs
  obtain ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,hout⟩ := hT P W₀ hw K hK he hs
  refine ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,?_⟩
  intro Wc hc Tc ht hT' W K' Λ g E ψ
  obtain ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,rX,χ,hx,hX,hbX,
    ⟨R₀,r₁,ε,H,Γ,hε,hn,hH,hG,hsplit,hFam⟩,hreg⟩,hforms⟩ := hout Wc hc Tc ht hT'
  refine ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,rX,χ,hx,hX,hbX,
    ⟨R₀,r₁,ε,H,Γ,hε,hn,hH,hG,hsplit,?_⟩,hreg⟩,hforms⟩
  intro p hp₀ Wp Zp U ψp
  obtain ⟨B,l,ax,ab,init,r₀,F₀,b,V,hr₀,hV,hcv,hF,hb',R,hR,heR,hC,hψ',
    δ,v,hδ,hδU,hv,hvF,hD,hDc,Λ₁,hHit,hInv,hOver,hEq⟩ := hFam p hp₀
  refine ⟨B,l,ax,ab,init,?_⟩
  intro L K₀ C
  refine ⟨r₀,F₀,b,V,hr₀,hV,hcv,hF,hb',R,hR,heR,hC,hψ',?_⟩
  intro hit Y Yc
  refine ⟨δ,v,hδ,hδU,hv,hvF,?_⟩
  intro D d
  refine ⟨hD,hDc,?_⟩
  intro N
  refine ⟨Λ₁,hHit,hInv,hOver,hEq,?_⟩
  intro A Z₀ X Ys Ds Ns ds ρ c
  have hJp := hKJ hp₀
  have hA : IsOrdinaryTuple (a.label p) A := (hreg p hJp).2.1
  have hW : IsOrdinaryTuple (a.label p) Z₀ := (hobj p (hJa hJp)).1
  have hE := (hn p hJp).2.2.2.2.2.2.1
  let σ := fun (a : Bool) (u : Point × ℂ) => spinMobius (B (p,u.1)) a u.2
  have cov (a) (z : ℂ) (hz : ‖z‖ ≤ 1) : ∃ i, c z ∈ Ds a i := by
    have hy : c z ∈ e1QuotientBox δ (11/10) := by
      refine ⟨?_,?_,?_⟩
      · change ‖(0 : ℂ)‖ < δ
        rwa [norm_zero]
      · change ‖(0 : ℂ)‖ < δ
        rwa [norm_zero]
      · exact lt_of_le_of_lt hz (by norm_num : (1 : ℝ) < 11/10)
    exact hDc a (p,c z) ⟨mem_ball_self hδ,hy⟩
  have vis (a i) (y) (hy : y ∈ Ds a i) : AtlasInChart Z₀.O (Ys a y) i :=
    (hV a i).2 (hit a p y) hy.2
  have agree (a i z) (hz : ‖z‖ ≤ (1 : ℝ)) (hi : c z ∈ Ds a i) :
      ∀ᶠ y in 𝓝 (c z), ρ a i z y = Ns a i y :=
    (hInv a i z hz hi).2.1.self_of_nhds
  let ιp := fun y : AX => (p,y)
  have cp : Continuous ιp := continuous_const.prodMk continuous_id
  have ap (y) : AnalyticAt ℂ ιp y := analyticAt_const.prod analyticAt_id
  refine analyticAtlas hglue osg A Z₀ (H p) X σ Ys Ds Ns ds ρ hA hW
    (hn p hJp).1 ?_ ?_ ?_ ?_ ?_ agree
  · intro a z hz
    obtain ⟨i,hi⟩ := cov a z hz
    have hsky := hE.2.2.2.2.2.2.2.2.2.1 a z (mem_ball_zero_iff.mpr
      (lt_of_le_of_lt hz (by norm_num : (1 : ℝ) < 4/3)))
    let t := fun u : Point × ℂ => ((p,u.1),u.2)
    have ht₀ : AnalyticAt ℂ t (0,z) :=
      (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    have haH : AnalyticAt ℂ (H p a) (0,z) :=
      (hE.2.2.2.2.2.1 a).2.1 (0,z)
        ⟨mem_ball_self (lt_trans hε hE.2.2.1),
          mem_ball_zero_iff.mpr (lt_of_le_of_lt hz (by norm_num : (1 : ℝ) < 2))⟩
    exact ⟨hsky.1,haH.continuousAt,
      ((hInv a i z hz hi).1.self_of_nhds hz).1,⟨i,hi⟩,by
        filter_upwards [ht₀.continuousAt.tendsto.eventually (hHit a i z hz hi)] with u hu
        intro h
        obtain ⟨h₁,h₂,h₃⟩ := hu h
        exact commonChart (W := Z₀) hW.1.1.1 (vis a i (H p a u) h₂)
          ((hV a i).2 (t u) h₁) h₃.symm⟩
  · intro a i
    exact ⟨(hD a i).1.preimage cp,vis a i⟩
  · intro a i z hz hi
    obtain ⟨hcen,_,I,P₀,Q₀,op,hP,oq,hQ,_,_,left,right,af,ar,ad,ai,_,_,vals⟩ :=
      hInv a i z hz hi
    have agr : (fun y => ρ a i z y) =ᶠ[𝓝 (c z)] Ns a i := agree a i z hz hi
    refine ⟨((hcen.self_of_nhds hz).2.trans
      (congrArg (fun x => x * Z₀.κ a z i) agr.eq_of_nhds)),fun w => I (p,w),?_,?_⟩
    · have ct : Tendsto ιp (𝓝 (Yc a i p (c z))) (𝓝 (p,Yc a i p (c z))) := cp.continuousAt
      filter_upwards [ct.eventually (oq.eventually_mem hQ)] with w hw'
      exact ⟨((ai _ hw').comp (f := ιp) (ap w)).differentiableAt,
        congrArg Prod.snd (right hw')⟩
    · have ct : Tendsto ιp (𝓝 (c z)) (𝓝 (p,c z)) := cp.continuousAt
      filter_upwards [ct.eventually (op.eventually_mem hP),agr.eventuallyEq_nhds]
        with y hy hr'
      have er : (fun w => ρ a i z w) =ᶠ[𝓝 y] Ns a i := hr'
      have an : AnalyticAt ℂ (Ns a i) y :=
        ((ar _ hy).comp (f := ιp) (ap y)).congr er
      obtain ⟨_,hy',_,hne,_,hak,hτ⟩ := vals _ hy
      refine ⟨congrArg Prod.snd (left hy),hy',
        ((af _ hy).comp (f := ιp) (ap y)).differentiableAt,an.differentiableAt,
        ((ad _ hy).comp (f := ιp) (ap y)).differentiableAt,?_⟩
      rw [← er.eq_of_nhds]
      exact ⟨hne,hak,hτ⟩
  · intro a i j z hz hi hj
    have ct : Tendsto ιp (𝓝 (c z)) (𝓝 (p,c z)) := cp.continuousAt
    filter_upwards [ct.eventually (hOver a i j z hz hi hj),
      agree a i z hz hi,agree a j z hz hj] with y hy ei ej
    rw [← ei,← ej]
    exact ⟨hy.2.2.2.2.1,hy.2.2.2.2.2.1⟩
  · intro z hz i j hi hj
    have hz' : ‖z⁻¹‖ ≤ (1 : ℝ) := by rw [norm_inv,hz,inv_one]
    have htr := hE.2.2.2.2.2.2.2.2.2.2 z (by rw [hz];norm_num) (by rw [hz];norm_num)
    have t : Tendsto (A.φ false true) (𝓝 (c z)) (𝓝 (c z⁻¹)) := by
      have eq : A.φ false true (c z) = c z⁻¹ := htr.2
      rw [← eq]
      exact ((hA.1.1.1.2.2.2.1 false true).differentiableAt
        ((hA.1.1.1.2.1 false true).1.mem_nhds htr.1)).continuousAt
    have ct : Tendsto ιp (𝓝 (c z)) (𝓝 (p,c z)) := cp.continuousAt
    filter_upwards [ct.eventually (hEq z hz i j hi hj),agree false i z hz.le hi,
      t.eventually (agree true j z⁻¹ hz' hj)] with y hy ei ej
    obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄,_⟩ := hy
    intro w
    refine ⟨h₁,h₂,?_⟩
    dsimp only [w]
    rw [← ei,← ej]
    exact ⟨h₃,h₄⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
