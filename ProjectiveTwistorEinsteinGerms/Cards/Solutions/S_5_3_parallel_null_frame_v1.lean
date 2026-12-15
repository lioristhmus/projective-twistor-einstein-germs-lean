module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_null_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_tangent_projection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private abbrev Mat := Matrix Index Index ℂ
private theorem gramEntry (B M : Mat) (i j : Index) :
    (B.transpose*M*B) i j = metricPair M (B.col i) (B.col j) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem transportForm (A G : Matrix (Fin 6) (Fin 6) ℂ) (v w : Fin 6 → ℂ) :
    bundleForm (A.transpose*G*A) v w = bundleForm G (A.mulVec v) (A.mulVec w) := by
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

private theorem muTheta (v : Point) : trMu (trTheta v) = v := by
  funext p
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl

theorem S_5_3_parallel_null_frame_v1 (existsP : T_4_2_tractor_transport_exists)
    (parallel : T_4_2_tractor_transport_parallel) (null : T_4_2_tractor_transport_null)
    (linear : T_4_2_tractor_linear) (project : T_5_3_parallel_tangent_projection) :
    T_5_3_parallel_null_frame := by
  intro g F γ ρ R K T h x B hx hk hb hgram k
  obtain ⟨P,hP⟩ := existsP 0 g F γ ρ R K T h
  obtain ⟨hR,hRT,hRρ,hK,hball,hF,hflow,hdir,hρ,_⟩ := h
  have nullK : metricPair (g x) k k = 0 := by
    rw [← gramEntry B (g x) (0,0) (0,0),hgram]
    simp [Equiv.swap_apply_def]
  have htform := (parallel 0 g γ P ρ R K T hball hflow hP hρ x k hx hk).1
  have hvel := null 0 g γ P ρ R K T hball hflow hP hρ x k hx hk nullK
  let U : Index → ℂ → (Fin 6 → ℂ) := fun i t => (P x k t).mulVec (trTheta (B.col i))
  let H : ℂ → Mat := fun t => Matrix.of fun l i => trMu (U i t) l
  have pc := fun i => project g γ P R K T hP x k (B.col i) hx hk
  have init : H 0 = B := by
    ext l i
    exact congrFun (pc i).1 l
  refine ⟨H,init,?_⟩
  intro t ht
  have vel : (H t).col (0,0) = deriv (γ x k) t := by
    change trMu ((P x k t).mulVec (trTheta k)) = _
    rw [(hvel t ht).2.1,muTheta]
  have gram : (H t).transpose * g (γ x k t) * H t = B.transpose * g x * B := by
    ext i j
    rw [gramEntry,gramEntry]
    have hcol (j : Index) : (H t).col j = trMu (U j t) := by funext l; rfl
    rw [hcol,hcol]
    have e := congrArg (fun M => bundleForm M (trTheta (B.col i)) (trTheta (B.col j))) (htform t ht)
    rw [transportForm,linear.2.1,linear.2.1] at e
    change trFormAt _ (U i t) (U j t) = trFormAt _ (trTheta _) (trTheta _) at e
    have hi : U i t 5 = 0 := ((pc i).2 t ht).1
    have hj : U j t 5 = 0 := ((pc j).2 t ht).1
    simpa only [trFormAt,hi,hj,mul_zero,zero_mul,zero_add,muTheta,
      show ∀ w : Point, trTheta w 5 = 0 from fun _ => rfl] using e
  have hdet : (H t).det ≠ 0 := by
    intro hz
    have e := congrArg Matrix.det gram
    simp only [Matrix.det_mul,Matrix.det_transpose,hz,zero_mul] at e
    exact (mul_ne_zero (mul_ne_zero hb (hball x (hx.trans hRρ)).2.2) hb) e.symm
  exact ⟨vel,hdet,gram,fun i => ((pc i).2 t ht).2⟩

end ProjectiveTwistorEinsteinGerms.Cards
