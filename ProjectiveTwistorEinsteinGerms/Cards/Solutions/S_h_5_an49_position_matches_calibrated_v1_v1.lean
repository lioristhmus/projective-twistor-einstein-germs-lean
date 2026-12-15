module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_position_matches_calibrated_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology BigOperators

private theorem atlasSame_symm_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]
    exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]
    exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private theorem atlasInChart_of_atlasSame_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hq' : AtlasSame O φ q (j, atlasCoord φ q j) := ⟨hq, rfl⟩
  have h := atlasSame_trans_p81 hA hpq hq'
  exact ⟨h.1, h.2⟩

private theorem p81_p1_untwisted {F : Type} {P : Bool → ℂ → Prop}
    {e : Bool → ℂ → F} {a b : Bool} {z w : ℂ}
    (hchange : ∀ z, z ≠ 0 → P false z → P true z⁻¹ → e false z = e true z⁻¹)
    (he : P1Same a z b w) (hz : P a z) (hw : P b w) : e a z = e b w := by
  rcases he with ⟨rfl, rfl⟩ | ⟨hab, hn, rfl⟩
  · rfl
  · cases a <;> cases b
    · exact (hab rfl).elim
    · exact hchange z hn hz hw
    · have hv := hchange z⁻¹ (inv_ne_zero hn) hw
      rw [inv_inv] at hv
      exact (hv hz).symm
    · exact (hab rfl).elim

private theorem p81_untwisted_eval {ι : Type} {U O φ G}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {e : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    (ha : IsHoloAtlas 5 U O φ) (hσ : IsSkyChartCompatible O φ σ)
    (he : IsSkyVecSection O φ G σ 0 0 e)
    {a b a' b' : Bool} {z z' : ℂ × ℂ} {i j : ι}
    (hp : P1P1Same a b z a' b' z') (hi : AtlasInChart O (σ a b z) i)
    (hj : AtlasInChart O (σ a' b' z') j) :
    e a' b' z' j = (G i j (atlasCoord φ (σ a b z) i)).mulVec (e a b z i) := by
  have hrep := atlasInChart_of_atlasSame_p81 ha (atlasSame_symm_p81 ha (hσ a b z a' b' z' hp)) hi
  have hmid := (atlasInChart_of_atlasSame_p81 ha
    (atlasSame_symm_p81 ha (hσ a b z a' b (z'.1, z.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩)) hi).1
  have hfirst : e a b z i = e a' b (z'.1, z.2) i := by
    have h := p81_p1_untwisted
      (P := fun a u => AtlasInChart O (σ a b (u, z.2)) i)
      (e := fun a u => e a b (u, z.2) i)
      (fun u hu h₁ h₂ => by
        simpa only [zpow_zero, one_smul] using he.2.2.1 b (u, z.2) i hu h₁ h₂)
      hp.1 (by simpa only [Prod.mk.eta] using hi) hmid
    simpa only [Prod.mk.eta] using h
  have hsecond : e a' b (z'.1, z.2) i = e a' b' z' i := by
    have h := p81_p1_untwisted
      (P := fun b v => AtlasInChart O (σ a' b (z'.1, v)) i)
      (e := fun b v => e a' b (z'.1, v) i)
      (fun v hv h₁ h₂ => by
        simpa only [zpow_zero, one_smul] using he.2.2.2 a' (z'.1, v) i hv h₁ h₂)
      hp.2 hmid (by simpa only [Prod.mk.eta] using hrep.1)
    simpa only [Prod.mk.eta] using h
  rw [he.2.1 a' b' z' i j hrep.1 hj, ← hrep.2, ← hsecond, ← hfirst]

private def ComparedPosition (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S S₀ : RayTuple K5Chart) : Prop :=
    match S, S₀ with
    | (_, O, φ, _, _, Q, G, H, I, Ysec, Tr),
      (_, O₀, φ₀, _, _, Q₀, G₀, H₀, I₀, Ysec₀, Tr₀) =>
      ∀ (E E₀ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → K5Chart → (Fin 6 → ℂ))
        (A A₀ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (ιI ξ ιI₀ ξ₀ : MPt → (Fin 6 → ℂ))
        (Hm Hm₀ : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x) →
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₀ φ₀ Q₀ G₀ H₀ I₀ Ysec₀ Tr₀ E₀ A₀ ιI₀ ξ₀ Hm₀ x) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ i (a b : Bool) (q : ℂ × ℂ) (y : P9Pt),
          y ∈ D.chart i → AtlasSame O φ (Q x a b q) (i,y) →
          ∀ (a₀ b₀ : Bool) (q₀ : ℂ × ℂ),
            let X := storedEval Y true x
            AtlasSame O₀ φ₀ (Q₀ X a₀ b₀ q₀) (i,storedMoser Y i false y) →
            (∑ l, ξ x l • E x l a b q i) = ∑ l, ξ₀ X l • E₀ X l a₀ b₀ q₀ i

private theorem compared_position
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (Λ : ℂ) (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S S₀ : RayTuple K5Chart)
    (hS : IsRayObjectT Λ S) (hS₀ : IsRayObjectT Λ S₀)
    (hGeometry : IsStoredRayGeometry D Y S)
    (hMoser : IsPrescribedMoser P (generationRayForms S₀) D Y)
    (hNormalized : IsLaunchChartNormalization P D Y S₀ S)
    (hCmp : IsRayComparisonT S S₀ (an49Comparison D Y S₀.2.2.2.2.2.2.1)) :
    ComparedPosition D Y S S₀ := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Ysec, Tr⟩
  rcases S₀ with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Ysec₀, Tr₀⟩
  let M := fun i => storedMoser Y i false
  let m := an20ChartUnit Y
  let ψ := storedEval Y true
  let f := fun p : K5Chart × P9Pt => (p.1, M p.1 p.2)
  let B := fun i j z => G₀ i j (M i z)
  have hU : U = D.chart := hGeometry.1
  have hAtl₀ : IsHoloAtlas 5 U₀ O₀ φ₀ := hS₀.1.1.1
  have hMap (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i) : M i z ∈ U₀ i := by
    have hSelf : z ∈ O i i := by rw [(hS.1.1.1.2.2.1 i).1,hU]; exact hz
    have hw := (hNormalized.2.1 i i z hSelf).1
    rwa [(hAtl₀.2.2.1 i).1] at hw
  have hSelfChart : ∀ i z, z ∈ D.chart i → AtlasInChart O₀ (f (i,z)) i := by
    intro i z hz
    change M i z ∈ O₀ i i
    rw [(hAtl₀.2.2.1 i).1]
    exact hMap i z hz
  have hCoord : ∀ i z, z ∈ D.chart i → atlasCoord φ₀ (f (i,z)) i = M i z := by
    intro i z hz
    exact (hAtl₀.2.2.1 i).2 _ (hMap i z hz)
  have hBId : ∀ i z, z ∈ D.chart i → B i i z = 1 :=
    fun i z hz => hS₀.1.2.1.2.1 i _ (hMap i z hz)
  obtain ⟨_, _, hMos⟩ := hMoser
  have hSignSq (i : K5Chart) : generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
    rcases i with ⟨i,j⟩
    cases i <;> cases j <;> norm_num [generationHilbertFrameSign]
  have hSignNe (i : K5Chart) : generationHilbertFrameSign i ≠ 0 :=
    fun h0 => by simpa only [h0, zero_mul, zero_ne_one] using hSignSq i
  have hMultiplier : ∀ i z, z ∈ D.chart i → m i z ≠ 0 := by
    intro i z hz
    have hμ := (hMos i z hz).2.2.2.2.1
    have hNe : Y (.moserMultiplier i false) z ≠ 0 := fun h0 => by
      simp only [h0, zero_mul, zero_ne_one] at hμ
    exact mul_ne_zero (hSignNe i) hNe
  have hAlpha (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i) (v : P9Pt) :
      α₀ i (M i z) (fderiv ℂ (M i) z v) = m i z * α i z v := by
    have hF := (hMos i z hz).2.2.2.1 v
    have hT := congrArg (fun s => generationHilbertFrameSign i * s) hF
    have hEqAlpha := hNormalized.1 i z (by simpa only [hU] using hz)
    rw [← mul_assoc, hSignSq, one_mul] at hT
    simpa only [m, an20ChartUnit, an20Unit, ← hEqAlpha, M, generationRayForms, mul_assoc] using hT
  have hLoc : ∀ i (z : P9Pt), z ∈ D.chart i → AtlasInChart O₀ (f (i,z)) i →
      m i z ≠ 0 ∧ ∀ v,
      let K := fun w => atlasCoord φ₀ (f (i,w)) i
      α₀ i (K z) (fderiv ℂ K z v) = m i z * α i z v := by
    intro i z hz _ 
    let K := fun w => atlasCoord φ₀ (f (i,w)) i
    have hEv : K =ᶠ[𝓝 z] M i :=
      eventually_of_mem ((hS.1.1.1.1 i).mem_nhds (by simpa only [hU] using hz))
        (fun w hw => hCoord i w (hU ▸ hw))
    refine ⟨hMultiplier i z hz, ?_⟩
    intro v
    change α₀ i (K z) (fderiv ℂ K z v) = m i z * α i z v
    have hK : K z = M i z := hCoord i z hz
    rw [hEv.fderiv_eq, hK]
    exact hAlpha i z hz v
  unfold ComparedPosition
  intro E E₀ A A₀ ιI ξ ιI₀ ξ₀ Hm Hm₀ hFr hFr₀
  have hψCont : ContinuousAt ψ 0 := hCmp.1.continuousAt
  have hψ0 : ψ 0 = 0 := hCmp.2.1
  have hψT : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (ψ 0)) := hψCont
  rw [hψ0] at hψT
  have hSky := hψT.eventually hS₀.1.1.2.2.2
  have hFrPull := hψT.eventually hFr₀
  have hPhen (i : K5Chart) := hPull.2 Λ K5Chart K5Chart _ _ _ hS hS₀ hCmp E A ιI ξ Hm
    E₀ A₀ ιI₀ ξ₀ Hm₀ hFr hFr₀ i i (m i) (hLoc i)
  filter_upwards [Filter.eventually_all.mpr hPhen,hSky,hFrPull] with x hAt hSky hFrx
  intro i a b q y hy hOn a₀ b₀ q₀ X hPhysical
  have hY : atlasCoord φ (Q x a b q) i = y := hOn.2
  obtain ⟨a₁,b₁,q₁,hSame,hIn,hPos,_⟩ :=
    hAt i a b q hOn.1 (hY.symm ▸ hy) (hY.symm ▸ hSelfChart i y hy)
  change AtlasSame O₀ φ₀ (f (i,atlasCoord φ (Q x a b q) i)) (Q₀ X a₁ b₁ q₁) at hSame
  change (B i i (atlasCoord φ (Q x a b q) i)).mulVec (∑ l, ξ x l • E x l a b q i) =
    ∑ l, ξ₀ X l • E₀ X l a₁ b₁ q₁ i at hPos
  rw [hY,hBId i y hy,Matrix.one_mulVec] at hPos
  rw [hY] at hSame
  have hsameQ : AtlasSame O₀ φ₀ (Q₀ X a₀ b₀ q₀) (Q₀ X a₁ b₁ q₁) :=
    atlasSame_trans_p81 hAtl₀ hPhysical hSame
  have hp : P1P1Same a₀ b₀ q₀ a₁ b₁ q₁ := hSky.2.1.1 _ _ _ _ _ _ hsameQ
  have hDi : G₀ i i (atlasCoord φ₀ (Q₀ X a₀ b₀ q₀) i) = 1 := by
    have hCoordPhysical : atlasCoord φ₀ (Q₀ X a₀ b₀ q₀) i = M i y := hPhysical.2
    rw [hCoordPhysical]
    exact hBId i y hy
  have hEq (l : Fin 6) : E₀ X l a₁ b₁ q₁ i = E₀ X l a₀ b₀ q₀ i := by
    have he := p81_untwisted_eval hAtl₀ hSky.1 (hFrx.1 l) hp hPhysical.1 hIn
    rwa [hDi,Matrix.one_mulVec] at he
  simpa only [hEq] using hPos

theorem S_h_5_an49_position_matches_calibrated_v1_v1
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hFrame : T_4_2_ray_frame_core)
    (hConst : T_4_2_tractor_const_data) :
    T_h_5_an49_position_matches_calibrated_v1 := by
  intro k P a W B hW hB p hp ε hε Y S S₀ hComplete hCmpEq C
  let Λ := ε * a.label p
  let g := W.metric p ε
  let F := W.frame p ε
  let γ := W.geodesic p ε
  let A₀ := W.parallelTractor p ε
  let e := P.physicalChart
  let R := W.chartRadius
  let T := W.timeRadius
  let φ₀ := hitTransition F γ T R e
  let E₀ := skyFrame F γ A₀ T R e φ₀
  have hWdata := hW.2.2.2.2.2 p (hB.1.2.2 hp) ε
    (closedBall_subset_closedBall hB.2.2.2.1.le hε)
  obtain ⟨_,_,_,hFlow,hTr,hHit,hRay,_,hPhys,_⟩ := hWdata
  have hP0 : S₀ = generationRayTupleWithFrame P Λ g F γ A₀ R T := hRay
  have hData := hB.2.2.2.2.2.2.2.2 p hp ε hε
  have hNorm := hData.2.2.1
  have hGeometry := hData.2.2.2.2.1
  have hObj : IsRayObjectT Λ S := hData.2.2.2.2.2.2.2.2.1
  have hMoser := hData.2.1
  have hCmp : IsRayComparisonT S S₀ (an49Comparison B.D Y S₀.2.2.2.2.2.2.1) := by
    rw [← hCmpEq]
    exact hData.2.2.2.2.2.2.2.2.2.1
  have hTransport := compared_position hPull Λ P B.D Y S S₀ hObj hPhys hGeometry hMoser hNorm hCmp
  generalize hS : S = S' at hObj hComplete hTransport ⊢
  rcases S' with ⟨U,O,φ,α,c,Q,G,H,I,Ysec,Tr⟩
  rw [hP0] at hComplete hTransport ⊢
  intro hQnear hTau
  obtain ⟨E,A,ιI,ξ,Hm,hFull,_⟩ := hObj.2.1
  have hFr : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Ysec Tr E A ιI ξ Hm x :=
    hFull.mono fun _ hx => hx.1
  have hFr₀ := eventually_of_mem (ball_mem_nhds (0 : MPt) (by linarith [hFlow.1] : 0 < R/5))
    fun x hx => hFrame Λ g F γ A₀ W.radius R W.velocityBound T R T K5Chart e φ₀ hFlow hTr
      hFlow.1 le_rfl hFlow.2.1 le_rfl hHit x (mem_ball_zero_iff.mp hx)
  unfold ComparedPosition at hTransport
  have hCompare := hTransport E E₀ A (trConnCLM Λ g) ιI ξ (fun _ => trI Λ) (fun _ => trX)
    Hm (fun x => trFormMatAt (g x)) hFr hFr₀
  have hA := hObj.1.1.1
  have hY (i : K5Chart) (z : P9Pt) : Ysec i z = trX :=
    congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.2.2.1) hComplete) i) z
  have hT (i : K5Chart) (z : P9Pt) : Tr i z = tractorT e i (storedMoser Y i false z) :=
    congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.2.2.2) hComplete) i) z
  obtain ⟨_,_,hMos⟩ := hMoser
  filter_upwards [hCompare,hQnear,hTau E A ιI ξ Hm hFr] with x hx hQx hTx
  intro i q X u z w e' F' γ' A' φ' E' hz hCin hQmodel hQphys hPosition
  have hC : atlasCoord φ (C.Q x i.2 i.1 q) i = z :=
    (atlasSame_trans_p81 hA (hQx i.2 i.1 q) hQmodel).2
  have hPositionEq := hx i i.2 i.1 q z hz hQmodel (e i).1 (e i).2 (-q.1,-q.2) hQphys
  have hCoeff := hTx i.2 i.1 q i hCin
  simp only [hC,hY,hT] at hCoeff
  change (∑ l, ξ x l • E x l i.2 i.1 q i) =
    trX + C.tau x i.2 i.1 q i • ((an20ChartUnit Y i z)⁻¹ • tractorT e i w) at hCoeff
  have hClock := (hCoeff.symm.trans hPositionEq).trans hPosition
  have hSign : generationHilbertFrameSign i ≠ 0 := by
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [generationHilbertFrameSign]
  have hm : Y (.moserMultiplier i false) z * Y (.moserMultiplier i true) z = 1 :=
    (hMos i z hz).2.2.2.2.1
  have hμ : Y (.moserMultiplier i false) z ≠ 0 := by
    intro h0
    simp only [h0,zero_mul,zero_ne_one] at hm
  have hNe : tractorT e i w ≠ 0 :=
    (hConst.2.2.2.2.2 Λ (e i) (hitDir w)).2.2.2.2.2.2
  exact smul_left_injective ℂ
    (smul_ne_zero (inv_ne_zero (mul_ne_zero hSign hμ)) hNe) (add_left_cancel hClock)

end ProjectiveTwistorEinsteinGerms.Cards
end
