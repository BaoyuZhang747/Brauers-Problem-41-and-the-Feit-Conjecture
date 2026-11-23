import Feit.WreathCentralizer
import Feit.SubgroupIndex

/-!
# Indices and properness of actual powers and wreath subgroups

The indices are the cardinalities of genuine coset quotients. The strict
properness assertions require a nonempty coordinate set; in the finite
case this is exactly the positive-number-of-factors convention. Quotient
indices are preserved by the actual quotient homomorphism when its normal
kernel lies in the smaller subgroup.
-/

namespace Feit

universe u v w
variable {T : Type u} {I : Type v} [Group T]

/-- The actual full power of a subgroup. -/
def powerSubgroup (M : Subgroup T) : Subgroup (I → T) :=
  Subgroup.pi Set.univ (fun _ : I => M)

@[simp] theorem mem_powerSubgroup (M : Subgroup T) (f : I → T) :
    f ∈ powerSubgroup M ↔ ∀ i, f i ∈ M := by
  simp [powerSubgroup, Subgroup.mem_pi]

/-- The product-index formula, with no prescribed numeric index input. -/
theorem powerSubgroup_index [Fintype I] (M : Subgroup T) :
    (powerSubgroup (I := I) M).index = M.index ^ Fintype.card I := by
  simp [powerSubgroup, Subgroup.index_pi]

/-- A positive number of factors preserves strict properness. -/
theorem powerSubgroup_lt_top [Nonempty I] (M : Subgroup T) (hM : M < ⊤) :
    powerSubgroup (I := I) M < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro hp
  apply ne_of_lt hM
  apply top_unique
  intro t _
  have ht : (fun _ : I => t) ∈ powerSubgroup M := by rw [hp]; trivial
  exact (mem_powerSubgroup M _).mp ht (Classical.choice inferInstance)

/-- Finite proper powers have actual index greater than one. -/
theorem powerSubgroup_index_gt_one [Finite T] [Finite I] [Nonempty I]
    (M : Subgroup T) (hM : M < ⊤) : 1 < (powerSubgroup (I := I) M).index := by
  classical
  let := Fintype.ofFinite T
  let := Fintype.ofFinite I
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  exact ⟨Subgroup.index_ne_zero_of_finite,
    fun h => ne_of_lt (powerSubgroup_lt_top M hM) (Subgroup.index_eq_one.mp h)⟩

/-- Quotienting by an actual contained normal subgroup preserves the index. -/
theorem powerSubgroup_quotient_index (M : Subgroup T) (W : Subgroup (I → T))
    [W.Normal] (hW : W ≤ powerSubgroup M) :
    ((powerSubgroup M).map (QuotientGroup.mk' W)).index = (powerSubgroup (I := I) M).index := by
  apply Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective W)
  simpa using hW

theorem powerSubgroup_quotient_index_eq_pow [Fintype I]
    (M : Subgroup T) (W : Subgroup (I → T)) [W.Normal] (hW : W ≤ powerSubgroup M) :
    ((powerSubgroup M).map (QuotientGroup.mk' W)).index = M.index ^ Fintype.card I := by
  rw [powerSubgroup_quotient_index M W hW, powerSubgroup_index]

/-- Strict properness survives the quotient; no finiteness is needed. -/
theorem powerSubgroup_quotient_lt_top [Nonempty I]
    (M : Subgroup T) (hM : M < ⊤) (W : Subgroup (I → T)) [W.Normal]
    (hW : W ≤ powerSubgroup M) :
    (powerSubgroup M).map (QuotientGroup.mk' W) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro heq
  have hi : ((powerSubgroup M).map (QuotientGroup.mk' W)).index = 1 := by
    rw [heq, Subgroup.index_top]
  rw [powerSubgroup_quotient_index M W hW] at hi
  exact ne_of_lt (powerSubgroup_lt_top M hM) (Subgroup.index_eq_one.mp hi)

namespace PermutationWreathProduct

variable {A : Type w} [Group A] {rho : A →* Equiv.Perm I}

/-- Pulling the actual coefficient subgroup back to the base gives exactly M^I. -/
theorem coefficientSubgroup_comap_base (M : Subgroup T) :
    (coefficientSubgroup (rho := rho) M).comap baseEmbedding = powerSubgroup M := by
  ext f
  simp [powerSubgroup, Subgroup.mem_pi]

/-- Every wreath element is a base element times an element of the actual
coefficient subgroup (whose permutation component is unrestricted). -/
theorem coefficientSubgroup_factor (M : Subgroup T) (x : PermutationWreathProduct T rho) :
    ∃ f : I → T, ∃ y : coefficientSubgroup (rho := rho) M,
      x = baseEmbedding f * (y : PermutationWreathProduct T rho) := by
  refine ⟨fun i => x.left (rho x.right⁻¹ i),
    ⟨permutationEmbedding x.right, fun _ => M.one_mem⟩, ?_⟩
  apply PermutationWreathProduct.ext
  · funext i
    change x.left i = x.left (rho x.right⁻¹ (rho x.right i)) * 1
    rw [map_inv, mul_one]
    exact congrArg x.left ((rho x.right).symm_apply_apply i).symm
  · simp only [mul_right, baseEmbedding_right, permutationEmbedding_right, one_mul]

/-- The same actual power index is the index of M^I wr A inside T^I wr A. -/
theorem coefficientSubgroup_index (M : Subgroup T) :
    (coefficientSubgroup (rho := rho) M).index = (powerSubgroup (I := I) M).index := by
  rw [← coefficientSubgroup_comap_base (rho := rho) M]
  exact (index_comap_eq_of_factor (baseEmbedding (H := T) (rho := rho))
    (coefficientSubgroup (rho := rho) M)
    (coefficientSubgroup_factor (rho := rho) M)).symm

theorem coefficientSubgroup_index_eq_pow [Fintype I] (M : Subgroup T) :
    (coefficientSubgroup (rho := rho) M).index = M.index ^ Fintype.card I := by
  rw [coefficientSubgroup_index, powerSubgroup_index]

theorem coefficientSubgroup_lt_top [Nonempty I] (M : Subgroup T) (hM : M < ⊤) :
    coefficientSubgroup (rho := rho) M < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro heq
  have hi : (coefficientSubgroup (rho := rho) M).index = 1 := by
    rw [heq, Subgroup.index_top]
  rw [coefficientSubgroup_index] at hi
  exact ne_of_lt (powerSubgroup_lt_top M hM) (Subgroup.index_eq_one.mp hi)

/-- Exact quotient index for a normal subgroup contained in the actual lower wreath. -/
theorem coefficientSubgroup_quotient_index (M : Subgroup T)
    (W : Subgroup (PermutationWreathProduct T rho)) [W.Normal]
    (hW : W ≤ coefficientSubgroup M) :
    ((coefficientSubgroup M).map (QuotientGroup.mk' W)).index =
      (powerSubgroup (I := I) M).index := by
  rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective W) (by simpa using hW)]
  exact coefficientSubgroup_index M

theorem coefficientSubgroup_quotient_index_eq_pow [Fintype I] (M : Subgroup T)
    (W : Subgroup (PermutationWreathProduct T rho)) [W.Normal]
    (hW : W ≤ coefficientSubgroup M) :
    ((coefficientSubgroup M).map (QuotientGroup.mk' W)).index =
      M.index ^ Fintype.card I := by
  rw [coefficientSubgroup_quotient_index M W hW, powerSubgroup_index]

theorem coefficientSubgroup_quotient_lt_top [Nonempty I]
    (M : Subgroup T) (hM : M < ⊤) (W : Subgroup (PermutationWreathProduct T rho))
    [W.Normal] (hW : W ≤ coefficientSubgroup M) :
    (coefficientSubgroup M).map (QuotientGroup.mk' W) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro heq
  have hi : ((coefficientSubgroup M).map (QuotientGroup.mk' W)).index = 1 := by
    rw [heq, Subgroup.index_top]
  rw [coefficientSubgroup_quotient_index M W hW] at hi
  exact ne_of_lt (powerSubgroup_lt_top M hM) (Subgroup.index_eq_one.mp hi)

end PermutationWreathProduct
end Feit
