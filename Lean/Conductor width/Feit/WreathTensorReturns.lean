import Feit.WreathTensor

/-!
# Scalar returns on the actual wreath tensor representation

The product of a base linear character is an actual linear character of the
wreath group. A uniform scalar intertwiner extends to every place permutation.
This supplies the tensor-return step of round-08 `red:components`; it does not
assume that the tensor representations already satisfy a return equation.
-/

noncomputable section
namespace Feit.WreathTensor

open scoped BigOperators TensorProduct

variable {K H A I E F : Type*} [Field K] [Group H] [Group A] [Fintype I]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  (a : A →* Equiv.Perm I)

/-- The product linear character, trivial on all place permutations. -/
def scalarCharacter (χ : H →* Kˣ) : PermutationWreathProduct H a →* Kˣ where
  toFun x := ∏ i, χ (x.left i)
  map_one' := by simp
  map_mul' x y := by
    simp only [PermutationWreathProduct.mul_left, map_mul, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp (a y.right) (fun i => χ (x.left i))]

@[simp]
theorem scalarCharacter_apply (χ : H →* Kˣ) (x : PermutationWreathProduct H a) :
    scalarCharacter a χ x = ∏ i, χ (x.left i) := rfl

@[simp]
theorem scalarCharacter_permutation (χ : H →* Kˣ) (g : A) :
    scalarCharacter a χ (PermutationWreathProduct.permutationEmbedding g) = 1 := by
  simp [scalarCharacter]

/-- Twisting actual linear operators by a linear character. -/
def scalarTwist {G V : Type*} [Group G] [AddCommGroup V] [Module K V]
    (χ : G →* Kˣ) (S : Representation K G V) : Representation K G V where
  toFun g := (χ g : K) • S g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [Module.End.mul_apply, smul_smul, mul_comm]

@[simp]
theorem scalarTwist_apply {G V : Type*} [Group G] [AddCommGroup V] [Module K V]
    (χ : G →* Kˣ) (S : Representation K G V) (g : G) (v : V) :
    scalarTwist χ S g v = (χ g : K) • S g v := rfl

/-- The tensor of a uniform scalar intertwiner intertwines the whole wreath
group, including elements with nontrivial permutation coordinate. -/
def uniformScalarEquiv (χ : H →* Kˣ)
    (R : Representation K H E) (S : Representation K H F)
    (e : E ≃ₗ[K] F)
    (he : ∀ h v, e (R h v) = (χ h : K) • S h (e v)) :
    Representation.Equiv (representation a R)
      (scalarTwist (scalarCharacter a χ) (representation a S)) where
  toLinearEquiv := PiTensorProduct.congr (fun _ : I => e)
  isIntertwining' x := by
    apply PiTensorProduct.ext
    ext v
    change (PiTensorProduct.congr (fun _ : I => e))
      (representation a R x (PiTensorProduct.tprod K v)) =
      (scalarCharacter a χ x : K) • representation a S x
        ((PiTensorProduct.congr (fun _ : I => e)) (PiTensorProduct.tprod K v))
    simp only [representation_tprod, PiTensorProduct.congr_tprod, he]
    rw [(PiTensorProduct.tprod K).map_smul_univ]
    congr 1
    rw [Equiv.prod_comp (a x.right).symm (fun i => (χ (x.left i) : K))]
    simp [scalarCharacter]

end Feit.WreathTensor
