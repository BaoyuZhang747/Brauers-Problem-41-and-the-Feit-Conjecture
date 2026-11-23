import Feit.E6OriginalHeckeIrreducibleR43
import Feit.HeckeCommutingFactorsTensorR19

/-! The actual A5 generator map is onto the selected A5*A1 component once
the original A1 generator has its chosen scalar value. The full tensor
presentation and component projection remain explicit. We derive surjectivity
of the A5 map; neither component-line independence nor this desired
surjectivity is an input. This includes one-dimensional components. -/
noncomputable section
open scoped TensorProduct
namespace Feit.E6A5ComponentGenerationR44

section Tensor
variable {K A B C : Type*} [Field K] [Ring A] [Algebra K A]
  [Ring B] [Algebra K B] [Ring C] [Algebra K C]
  (E : A ⊗[K] B →ₐ[K] C)

def left : A →ₐ[K] C := E.comp Algebra.TensorProduct.includeLeft
def right : B →ₐ[K] C := E.comp Algebra.TensorProduct.includeRight

theorem image_tmul (a : A) (b : B) : E (a ⊗ₜ[K] b) = left E a * right E b := by
  change E (a ⊗ₜ[K] b) = E (a ⊗ₜ[K] 1) * E (1 ⊗ₜ[K] b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem left_surjective (hE : Function.Surjective E)
    (hscalar : ∀ b : B, ∃ r : K, right E b = r • (1 : C)) :
    Function.Surjective (left E) := by
  intro z
  obtain ⟨x, rfl⟩ := hE z
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp [left]⟩
  | tmul a b =>
    obtain ⟨r, hr⟩ := hscalar b
    refine ⟨r • a, ?_⟩
    rw [map_smul, image_tmul, hr, mul_smul_comm, mul_one]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

end Tensor

section RankOne
variable {K A C : Type*} [Field K] [Ring A] [Algebra K A]
  [Ring C] [Algebra K C] (p : K)
  (E : A ⊗[K] CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] C)
  (r : K)
  (hgen : right E (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) =
    r • (1 : C))

include hgen in
theorem right_scalar (b : CoxeterHeckePresentationR2.TypeA K 2 p) :
    ∃ s : K, right E b = s • (1 : C) := by
  apply CoxeterHeckePresentationR2.generator_induction K (CoxeterMatrix.A 1) (fun _ => p)
    (P := fun b => ∃ s : K, right E b = s • (1 : C)) ?_ ?_ ?_ ?_ b
  · intro s
    exact ⟨s, ((right E).commutes s).trans (Algebra.algebraMap_eq_smul_one s)⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨r, hgen⟩
  · intro x y hx hy
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by rw [map_add, hs, ht, add_smul]⟩
  · intro x y hx hy
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s * t, by rw [map_mul, hs, ht, smul_mul_smul_comm, one_mul]⟩

include hgen in
theorem left_surjective_of_rankOne (hE : Function.Surjective E) :
    Function.Surjective (left E) :=
  left_surjective E hE (right_scalar p E r hgen)

end RankOne

section E6
variable {K C : Type*} [Field K] [Ring C] [Algebra K C] (q p : K)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] C)

/-- The map used by the saved E6 same-range joint extension. -/
abbrev a5Map : CoxeterHeckePresentationR2.TypeA K 6 q →ₐ[K] C := left E

theorem a5Map_simple (i : Fin 5) :
    a5Map q p E (TypeA5FullTwistProductR43.simple q i) =
      E (TypeA5FullTwistProductR43.simple q i ⊗ₜ[K] 1) := rfl

theorem a5Map_surjective (hE : Function.Surjective E) (r : K)
    (hgen : E (1 ⊗ₜ[K]
      CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : C)) :
    Function.Surjective (a5Map q p E) :=
  left_surjective_of_rankOne p E r hgen hE

end E6
end Feit.E6A5ComponentGenerationR44
