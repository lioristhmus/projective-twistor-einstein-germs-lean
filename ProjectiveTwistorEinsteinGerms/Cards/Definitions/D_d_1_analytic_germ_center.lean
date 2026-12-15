module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology
noncomputable section

/-- Evaluation of a scalar holomorphic germ at its center. -/
def d1_analyticGerm_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) :
    D1AnalyticGerm x →+* ℂ where
  toFun g := g.val.liftOn (fun f => f x) (fun _ _ h => h.self_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g,hg,rfl⟩ := d1_analyticGerm_exists_rep b
    rfl
  map_mul' a b := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g,hg,rfl⟩ := d1_analyticGerm_exists_rep b
    rfl

end
end ProjectiveTwistorEinsteinGerms.Cards
