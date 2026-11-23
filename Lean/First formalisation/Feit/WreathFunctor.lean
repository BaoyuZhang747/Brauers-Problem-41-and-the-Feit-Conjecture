import Feit.WreathTensor
import Feit.WreathCentralizer

/-!
# Actual coefficient maps and subgroup inclusions for wreath products

These maps connect the two ambient wreath groups in the component matched
pair. Subgroup embeddings are genuine multiplicative equivalences onto the
coefficient subgroup, and tensor actions commute with coefficient pullback.
-/

noncomputable section
namespace Feit.PermutationWreathProduct

variable {H L A I : Type*} [Group H] [Group L] [Group A]
  (a : A →* Equiv.Perm I)

/-- Apply one homomorphism in every base coordinate, retaining permutations. -/
def mapCoefficients (f : H →* L) :
    PermutationWreathProduct H a →* PermutationWreathProduct L a where
  toFun x := ⟨fun i => f (x.left i), x.right⟩
  map_one' := by ext i <;> simp
  map_mul' x y := by ext i <;> simp

@[simp] theorem mapCoefficients_left (f : H →* L)
    (x : PermutationWreathProduct H a) (i : I) :
    (mapCoefficients a f x).left i = f (x.left i) := rfl

@[simp] theorem mapCoefficients_right (f : H →* L)
    (x : PermutationWreathProduct H a) :
    (mapCoefficients a f x).right = x.right := rfl

theorem mapCoefficients_injective (f : H →* L) (hf : Function.Injective f) :
    Function.Injective (mapCoefficients a f) := by
  intro x y h
  apply PermutationWreathProduct.ext
  · funext i
    exact hf (congrArg (fun z => z.left i) h)
  · exact congrArg (fun z : PermutationWreathProduct L a => z.right) h

theorem mapCoefficients_surjective (f : H →* L) (hf : Function.Surjective f) :
    Function.Surjective (mapCoefficients a f) := by
  intro y
  choose x hx using fun i => hf (y.left i)
  exact ⟨⟨x, y.right⟩, by ext i; exact hx i; rfl⟩

/-- The coefficient-map range is the literal coefficient subgroup. -/
theorem mapCoefficients_range (f : H →* L) :
    (mapCoefficients a f).range = coefficientSubgroup f.range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x.left i, rfl⟩
  · intro hy
    choose x hx using hy
    exact ⟨⟨x, y.right⟩, by ext i; exact hx i; rfl⟩

/-- The wreath product of a subgroup is exactly its coefficient subgroup in
the ambient wreath group, with the actual inclusion on all coordinates. -/
def coefficientSubgroupEquiv (B : Subgroup H) :
    PermutationWreathProduct B a ≃* coefficientSubgroup (rho := a) B where
  toFun x := ⟨mapCoefficients a B.subtype x, fun i => (x.left i).property⟩
  invFun x := ⟨fun i => ⟨x.val.left i, x.property i⟩, x.val.right⟩
  left_inv x := by ext i <;> rfl
  right_inv x := by apply Subtype.ext; ext i <;> rfl
  map_mul' x y := by apply Subtype.ext; exact map_mul (mapCoefficients a B.subtype) x y

/-- Tensor actions pull back through the actual coefficient homomorphism. -/
theorem tensorRepresentation_comp {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] (f : H →* L) (R : Representation K L E) :
    (WreathTensor.representation a R).comp (mapCoefficients a f) =
      WreathTensor.representation a (R.comp f) := by
  apply MonoidHom.ext
  intro x
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, MonoidHom.comp_apply,
    WreathTensor.representation_tprod, mapCoefficients_left, mapCoefficients_right]

end Feit.PermutationWreathProduct
