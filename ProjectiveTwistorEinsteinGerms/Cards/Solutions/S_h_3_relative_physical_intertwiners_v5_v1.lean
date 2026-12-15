module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_physical_intertwiners_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fibre_germ_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_germ_ratio_cocycle_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_nonzero_descent_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

theorem S_h_3_relative_physical_intertwiners_v5_v1
    (ratio : T_h_3_fibre_germ_comparison_v5)
    (cocycle : T_h_3_germ_ratio_cocycle_v5)
    (desc : T_h_3_nonzero_descent_v5) :
    T_h_3_relative_physical_intertwiners_v5 := by
  classical
  intro E D ι α _ _ _ _ S O p o Z q lab N A Q J U Y x rep sym c solves
    os hZ cover cont actual symbol
  have read (s) (hs : s ∈ S) (i j) (z) (hz : z ∈ U i ∩ U j) (R) (hR :
      H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) R (J s i j)) :
      H3FibreGermRatioV5 (Y s) (x s) (lab i) (lab j) (A s i) (A s j) (q i z) R (J s i j) := by
    obtain ⟨ha,hy,_,hφ,h₂,_,hStd,fit,edge,_⟩ := actual s hs
    exact ratio O (p s) _ _ _ _ _ _ _ _ _ ha hy hStd.2.1 h₂ hStd (hφ _ _)
      (fit i).1 (fit j).1 ((fit i).2 z hz.1)
      (by rw [(edge i j z hz).1]; exact (fit j).2 z hz.2) hR
  have germ (s) (hs : s ∈ S) (i j) (z) (hz : z ∈ U i ∩ U j) :=
    read s hs i j z hz (Q s i j z) (((actual s hs).2.2.2.2.2.2.2.2.1 i j z hz).2)
  have mul (s) (hs : s ∈ S) (i j k) (z) (hz : z ∈ U i ∩ U j ∩ U k) :
      c s i j z * c s j k z = c s i k z := by
    obtain ⟨_,_,hq,_,_,h₃,hStd,fit,edge,tr⟩ := actual s hs
    have ij := hz.1
    have jk : z ∈ U j ∩ U k := ⟨hz.1.2,hz.2⟩
    have ik : z ∈ U i ∩ U k := ⟨hz.1.1,hz.2⟩
    have e := (edge i j z ij).1
    have v := cocycle O (p s) (lab i) (lab j) (lab k) _ _ _ _ _ _
      (q i z) (Q s i j z) (Q s j k z) (Q s i k z) (J s i j) (J s j k) (J s i k)
      hq hStd (h₃ _ _ _) (fit i).1 (fit j).1 (fit k).1
      (by rw [e,(edge j k z jk).1,(edge i k z ik).1]) (germ s hs i j z ij)
      (by rw [e]; exact germ s hs j k z jk) (germ s hs i k z ik) (tr i j k z hz)
    rw [e] at v
    exact v
  have an i j z (hz : z ∈ U i ∩ U j) : AnalyticOnNhd ℂ (fun s => c s i j z) S := by
    intro s hs
    exact ((symbol i j z hz).1 s hs).div ((symbol i j z hz).2 s hs)
      (germ s hs i j z hz).2.2.2.1
  have lc s (hs : s ∈ S) i j z (hz : z ∈ U i ∩ U j) :
      ∀ᶠ y in 𝓝[U i ∩ U j] z, c s i j y = c s i j z := by
    have ht : Tendsto (q i) (𝓝[U i ∩ U j] z) (𝓝 (q i z)) :=
      (cont i z hz.1).mono inter_subset_left
    exact ht.eventually (germ s hs i j z hz).2.1
  refine ⟨an,mul,?_⟩
  intro f g hf hg ne
  obtain ⟨a,ana,law⟩ := desc S Z o c os hZ cover
    (fun s hs i j => ⟨fun z hz => (germ s hs i j z hz).1, lc s hs i j,mul s hs i j⟩) an
  let b := fun s i => g s / f s * a s i
  have nz s (hs : s ∈ S) i : b s i ≠ 0 :=
    mul_ne_zero (div_ne_zero (ne s hs).2 (ne s hs).1) ((law s hs).2.1 i)
  have hb s (hs : s ∈ S) : solves s (b s) := by
    intro i j z hz
    change g s / f s * a s i * c s i j z = g s / f s * a s j
    rw [mul_assoc,(law s hs).2.2.1 i j z hz]
  have hab i : AnalyticOnNhd ℂ (fun s => b s i) S :=
    fun s hs => ((hg s hs).div (hf s hs) (ne s hs).1).mul (ana i s hs)
  refine ⟨b,fun i => ⟨hab i,fun s hs => (hab i s hs).inv (nz s hs i)⟩,?_⟩
  intro s hs
  refine ⟨?_,nz s hs,hb s hs,?_,fun i =>
    ⟨inv_mul_cancel₀ (nz s hs i),mul_inv_cancel₀ (nz s hs i)⟩,?_⟩
  · dsimp only [b]
    rw [(law s hs).1,mul_one,div_mul_cancel₀ _ (ne s hs).1]
  · intro r hr ho
    funext i
    have he := (eq_div_iff (ne s hs).1).mpr ho
    exact ((law s hs).2.2.2 r hr i).trans (congrArg (· * a s i) he)
  · intro i j z hz R hR u w T W hT hu hW hw
    obtain ⟨X,B,hX,hx,hXT,hB,hw',hBW,hij,hji,han,hcmp,hlin⟩ :=
      (read s hs i j z hz R hR).2.2.2.2 T W hT hu hW hw
    refine ⟨X,B,hX,hx,hXT,hB,hw',hBW,hij,hji,han,?_⟩
    intro d v hv k y hy
    rw [hlin d (b s j) v hv k y hy]
    change b s i * ((A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back v))) k y.1 y.2 =
      b s j * R v k y.1 y.2
    rw [hcmp d v hv k y hy]
    change b s i * (c s i j z * R v k y.1 y.2) = b s j * R v k y.1 y.2
    rw [← mul_assoc,hb s hs i j z hz]

end ProjectiveTwistorEinsteinGerms.Cards
end
