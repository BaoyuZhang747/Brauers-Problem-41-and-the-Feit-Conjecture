import Feit.FiniteFieldCharacterDescent

/-! Descent on the literal diagonal determinant-one subgroup of SL8.
The forward equivalence is actual entrywise algebraMap; compatibility
with character descent and the actual torus point map is proved. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable {K : Type*} [Field K]

def diagonalFixedPoints (f : K →+* K) : Subgroup (diagonalSL K) :=
  (diagonalFieldMap f).eqLocus (MonoidHom.id _)

def fixedDiagonalCharacterMap (f : K →+* K) :
    diagonalFixedPoints f →* Multiplicative (characterFixedPoints f ECharacter) where
  toFun g := Multiplicative.ofAdd ⟨(diagonalCharacterMap K g.1).toAdd, by
    have h := congrArg Multiplicative.toAdd (diagonalCharacterMap_natural f g.1)
    rw [show diagonalFieldMap f g.1 = g.1 from g.2] at h
    exact h.symm⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact congrArg Multiplicative.toAdd (map_one (diagonalCharacterMap K))
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact congrArg Multiplicative.toAdd (map_mul (diagonalCharacterMap K) g.1 h.1)

variable (k : Type*) [Field k] [Fintype k]

def finiteFieldDiagonalMap : diagonalSL k →*
    diagonalFixedPoints (finiteFieldClosureFrobenius k) where
  toFun g := ⟨diagonalFieldMap (algebraMap k (AlgebraicClosure k)) g, by
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (algebraMap k (AlgebraicClosure k) (g.1 i j)) ^ Fintype.card k =
      algebraMap k (AlgebraicClosure k) (g.1 i j)
    rw [← map_pow, FiniteField.pow_card]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' g h := by apply Subtype.ext; exact map_mul _ _ _

theorem finiteFieldDiagonalMap_injective : Function.Injective (finiteFieldDiagonalMap k) := by
  intro g h he
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply (algebraMap k (AlgebraicClosure k)).injective
  exact congrArg (fun a : diagonalFixedPoints (finiteFieldClosureFrobenius k) =>
    a.1.1 i j) he

theorem finiteFieldDiagonalMap_surjective : Function.Surjective (finiteFieldDiagonalMap k) := by
  intro g
  let t : characterFixedPoints (finiteFieldClosureFrobenius k) ACharacter :=
    ⟨((characterDiagonalEquiv (AlgebraicClosure k)).symm g.1).toAdd, by
      have h := congrArg Multiplicative.toAdd
        (characterDiagonalEquiv_symm_natural (finiteFieldClosureFrobenius k) g.1)
      rw [show diagonalFieldMap (finiteFieldClosureFrobenius k) g.1 = g.1 from g.2] at h
      exact h.symm⟩
  let s := (finiteFieldCharacterEquiv k).symm t
  have hs : fieldPointMap (algebraMap k (AlgebraicClosure k)) s = t.1 :=
    congrArg Subtype.val ((finiteFieldCharacterEquiv k).apply_symm_apply t)
  refine ⟨characterDiagonalEquiv k (Multiplicative.ofAdd s), ?_⟩
  apply Subtype.ext
  change diagonalFieldMap (algebraMap k (AlgebraicClosure k))
    (characterDiagonalEquiv k (Multiplicative.ofAdd s)) = g.1
  rw [characterDiagonalEquiv_natural]
  change characterDiagonalEquiv (AlgebraicClosure k)
    (Multiplicative.ofAdd (fieldPointMap (algebraMap k (AlgebraicClosure k)) s)) = g.1
  rw [hs]
  exact (characterDiagonalEquiv (AlgebraicClosure k)).apply_symm_apply g.1

def finiteFieldDiagonalEquiv : diagonalSL k ≃*
    diagonalFixedPoints (finiteFieldClosureFrobenius k) :=
  MulEquiv.ofBijective (finiteFieldDiagonalMap k)
    ⟨finiteFieldDiagonalMap_injective k, finiteFieldDiagonalMap_surjective k⟩

@[simp] theorem finiteFieldDiagonalEquiv_apply (g : diagonalSL k) :
    (finiteFieldDiagonalEquiv k g).1 =
      diagonalFieldMap (algebraMap k (AlgebraicClosure k)) g := rfl

theorem finiteFieldDiagonalEquiv_entry (g : diagonalSL k) (i j : Fin 8) :
    (finiteFieldDiagonalEquiv k g).1.1 i j =
      algebraMap k (AlgebraicClosure k) (g.1 i j) := rfl

theorem finiteFieldDiagonalEquiv_character (t : Multiplicative (ACharacterTorus k)) :
    (finiteFieldDiagonalEquiv k (characterDiagonalEquiv k t)).1 =
      characterDiagonalEquiv (AlgebraicClosure k)
        (Multiplicative.ofAdd (finiteFieldCharacterEquiv k t.toAdd).1) :=
  characterDiagonalEquiv_natural _ _

theorem finiteFieldDiagonalEquiv_natural (g : diagonalSL k) :
    fixedDiagonalCharacterMap (finiteFieldClosureFrobenius k) (finiteFieldDiagonalEquiv k g) =
      Multiplicative.ofAdd (finiteFieldCharacterEquiv k (diagonalCharacterMap k g).toAdd) := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact congrArg Multiplicative.toAdd (diagonalCharacterMap_natural _ g)

end Feit.E7CoordinateLattice
