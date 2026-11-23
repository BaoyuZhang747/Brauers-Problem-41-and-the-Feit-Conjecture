import Feit.E6A5ComponentGenerationR44
import Mathlib.Data.Matrix.Basis

/-! The rank-one factor of the original E6 tensor presentation is central.
On an actual split matrix component it is therefore scalar, and the original
quadratic relation forces the two scalar branches p and -1. The split matrix
component equivalence remains the precise published structural input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.E6RankOneComponentBranchR44
open E6A5ComponentGenerationR44

variable {K A C : Type*} [Field K] [Ring A] [Algebra K A]
  [Ring C] [Algebra K C] (p : K)

abbrev rankOneGenerator : CoxeterHeckePresentationR2.TypeA K 2 p :=
  CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0

theorem generator_commutes (b : CoxeterHeckePresentationR2.TypeA K 2 p) :
    Commute (rankOneGenerator p) b := by
  apply CoxeterHeckePresentationR2.generator_induction K (CoxeterMatrix.A 1) (fun _ => p)
    (P := fun b => Commute (rankOneGenerator p) b) ?_ ?_ ?_ ?_ b
  · intro s
    exact (Algebra.commutes s _).symm
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Commute.refl _
  · intro x y hx hy
    exact hx.add_right hy
  · intro x y hx hy
    exact hx.mul_right hy

variable (E : A ⊗[K] CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] C)

theorem right_left_commute (a : A) :
    Commute (right E (rankOneGenerator p)) (left E a) := by
  change E (1 ⊗ₜ[K] rankOneGenerator p) * E (a ⊗ₜ[K] 1) =
    E (a ⊗ₜ[K] 1) * E (1 ⊗ₜ[K] rankOneGenerator p)
  rw [← map_mul, ← map_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem image_generator_commutes (hE : Function.Surjective E) (z : C) :
    Commute (right E (rankOneGenerator p)) z := by
  obtain ⟨x, rfl⟩ := hE z
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Commute.zero_right _
  | tmul a b =>
    rw [image_tmul]
    exact (right_left_commute p E a).mul_right ((generator_commutes p b).map (right E))
  | add x y hx hy =>
    rw [map_add]
    exact hx.add_right hy

section SplitComponent
variable {n : Type*} [Fintype n] [DecidableEq n]
  (hE : Function.Surjective E) (S : C ≃ₐ[K] Matrix n n K)

include hE S in
theorem exists_scalar : ∃ r : K, right E (rankOneGenerator p) = r • (1 : C) := by
  have hm : ∀ i j : n,
      Commute (Matrix.single i j 1) (S (right E (rankOneGenerator p))) := by
    intro i j
    obtain ⟨x, hx⟩ := S.surjective (Matrix.single i j 1)
    simpa only [hx] using ((image_generator_commutes p E hE x).symm.map S)
  obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr hm
  refine ⟨r, S.injective ?_⟩
  rw [map_smul, map_one, ← hr]
  ext i j
  simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]

include hE S in
theorem left_surjective_of_split_component : Function.Surjective (left E) := by
  obtain ⟨r, hr⟩ := exists_scalar p E hE S
  exact left_surjective_of_rankOne p E r hr hE

variable [Nontrivial C]

theorem scalar_branch (r : K) (hr : right E (rankOneGenerator p) = r • (1 : C)) :
    r = p ∨ r = -1 := by
  have hquad := congrArg (right E)
    (CoxeterHeckePresentationR2.quadratic K (CoxeterMatrix.A 1) (fun _ => p) 0)
  have hscalar : right E (rankOneGenerator p) = algebraMap K C r := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hr
  have hz : algebraMap K C ((r - p) * (r + 1)) = 0 := by
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes,
      hscalar] using hquad
  have hz' : (r - p) * (r + 1) = 0 :=
    (FaithfulSMul.algebraMap_injective K C) (by simpa using hz)
  rcases mul_eq_zero.mp hz' with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

include hE S in
theorem exists_scalar_branch : ∃ r : K,
    (r = p ∨ r = -1) ∧ right E (rankOneGenerator p) = r • (1 : C) := by
  obtain ⟨r, hr⟩ := exists_scalar p E hE S
  exact ⟨r, scalar_branch p E r hr, hr⟩


end SplitComponent
end Feit.E6RankOneComponentBranchR44
