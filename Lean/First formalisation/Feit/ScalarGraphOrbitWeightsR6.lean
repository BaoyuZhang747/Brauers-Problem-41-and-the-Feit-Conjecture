import Feit.WeightedScalarStabilizerR6

/-! Actual integer weights on an exchanged pair of scalar-subgroup orbits.
This group calculation supplies one and minus one on the pair and zero off it; graph
inversion reverses the weights and the full scalar subgroup preserves them. -/

noncomputable section
open scoped Classical
namespace Feit.ScalarGraphOrbitWeightsR6

variable {G : Type*} [CommGroup G] (H : Subgroup G) (z a : G)

def weights (x : G) : ℤ :=
  (if a⁻¹*x∈H then 1 else 0) - (if (z*a⁻¹)⁻¹*x∈H then 1 else 0)

theorem graph_mem_swap (x : G) :
    a⁻¹*(z*x⁻¹)∈H ↔ (z*a⁻¹)⁻¹*x∈H := by
  have he : (z*a⁻¹)⁻¹*x=(a⁻¹*(z*x⁻¹))⁻¹ := by
    simp only [mul_inv_rev,inv_inv]
    ac_rfl
  rw [he]
  exact H.inv_mem_iff.symm

theorem graph_weights (x : G) : weights H z a (z*x⁻¹) = -weights H z a x := by
  unfold weights
  rw [graph_mem_swap H z a x,graph_mem_swap H z (z*a⁻¹) x]
  have he : z*(z*a⁻¹)⁻¹=a := by simp
  rw [he]
  ring

theorem orbit_scalar_iff (c : G) (hc : c∈H) (x : G) :
    a⁻¹*(c*x)∈H ↔ a⁻¹*x∈H := by
  have he : a⁻¹*(c*x)=c*(a⁻¹*x) := by ac_rfl
  rw [he]
  constructor
  · intro hx
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hc) hx
  · exact fun hx => H.mul_mem hc hx

theorem scalar_weights (c : G) (hc : c∈H) (x : G) :
    weights H z a (c*x)=weights H z a x := by
  simp only [weights,orbit_scalar_iff H a c hc,orbit_scalar_iff H (z*a⁻¹) c hc]

theorem weights_values (x : G) :
    weights H z a x=1 ∨ weights H z a x=0 ∨ weights H z a x= -1 := by
  unfold weights
  split_ifs <;> norm_num

theorem weight_at_first (hne : a⁻¹*(z*a⁻¹)∉H) : weights H z a a=1 := by
  have hn : (z*a⁻¹)⁻¹*a∉H := by
    have he : (z*a⁻¹)⁻¹*a=(a⁻¹*(z*a⁻¹))⁻¹ := by simp
    rwa [he,H.inv_mem_iff]
  unfold weights
  rw [if_pos (by simp),if_neg hn]
  norm_num

theorem weight_at_second (hne : a⁻¹*(z*a⁻¹)∉H) : weights H z a (z*a⁻¹)= -1 := by
  rw [graph_weights,weight_at_first H z a hne]

end Feit.ScalarGraphOrbitWeightsR6
