import Feit.FiniteFieldScalarDescent

/-! Descent of actual units-valued characters along the algebraic closure
embedding. This works for every abelian character domain X. Its forward
map is literal postcomposition by algebraMap, and it commutes with the
verified A7/E7 character restriction map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable (k : Type*) [Field k] [Fintype k]
variable {X : Type*} [AddCommGroup X]

def finiteFixedUnitEvaluation
    (t : characterFixedPoints (finiteFieldClosureFrobenius k) X) :
    X →+ Additive (finiteClosureFixedUnits k) where
  toFun x := Additive.ofMul ⟨(t.1 x).toMul,
    congrArg (fun a : X →+ Additive (AlgebraicClosure k)ˣ => (a x).toMul) t.2⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul (map_zero t.1)
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul (map_add t.1 x y)

def finiteFieldCharacterMap : (X →+ Additive kˣ) →+
    characterFixedPoints (finiteFieldClosureFrobenius k) X where
  toFun t := ⟨fieldPointMap (algebraMap k (AlgebraicClosure k)) t,
    finiteFieldPoint_fixed k t⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' s t := by apply Subtype.ext; exact map_add _ _ _

theorem finiteFieldCharacterMap_injective :
    Function.Injective (finiteFieldCharacterMap (X := X) k) := by
  intro s t h
  exact fieldPointMap_injective (algebraMap k (AlgebraicClosure k))
    (congrArg Subtype.val h)

theorem finiteFieldCharacterMap_surjective :
    Function.Surjective (finiteFieldCharacterMap (X := X) k) := by
  intro t
  let s : X →+ Additive kˣ :=
    (finiteClosureUnitEquiv k).symm.toAdditive.toAddMonoidHom.comp
      (finiteFixedUnitEvaluation k t)
  refine ⟨s, ?_⟩
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  exact congrArg Subtype.val ((finiteClosureUnitEquiv k).apply_symm_apply
    (finiteFixedUnitEvaluation k t x).toMul)

/-- Actual Hom(X,k^units) equals the q-Frobenius-fixed closure-valued points. -/
def finiteFieldCharacterEquiv : (X →+ Additive kˣ) ≃+
    characterFixedPoints (finiteFieldClosureFrobenius k) X :=
  AddEquiv.ofBijective (finiteFieldCharacterMap k)
    ⟨finiteFieldCharacterMap_injective k, finiteFieldCharacterMap_surjective k⟩

@[simp] theorem finiteFieldCharacterEquiv_apply (t : X →+ Additive kˣ) :
    (finiteFieldCharacterEquiv k t).1 =
      fieldPointMap (algebraMap k (AlgebraicClosure k)) t := rfl

theorem finiteFieldCharacterEquiv_natural (t : ACharacterTorus k) :
    fixedCharacterPointMap (finiteFieldClosureFrobenius k) (finiteFieldCharacterEquiv k t) =
      finiteFieldCharacterEquiv k (characterPointMap t) := by
  apply Subtype.ext
  exact characterPointMap_natural _ _

theorem finiteFieldCharacterEquiv_symm_natural
    (t : characterFixedPoints (finiteFieldClosureFrobenius k) ACharacter) :
    (finiteFieldCharacterEquiv k).symm
      (fixedCharacterPointMap (finiteFieldClosureFrobenius k) t) =
        characterPointMap ((finiteFieldCharacterEquiv k).symm t) := by
  apply (finiteFieldCharacterEquiv k).injective
  rw [AddEquiv.apply_symm_apply, ← finiteFieldCharacterEquiv_natural,
    AddEquiv.apply_symm_apply]

end Feit.E7CoordinateLattice
