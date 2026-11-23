import Feit.ConductorWidthMonomialGroup
import Feit.InducedRepresentation
import Feit.LinearCharacters

/-! # Explicit induction of the signed monomial representation from a line

The subgroup is the actual kernel of the permutation coordinate. Evaluation
at coordinate one produces equivariant functions; evaluation at the pure
permutations gives its explicit inverse.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

variable (m : ℕ) [NeZero m] {S : Type*}
  (signs : S → UnitIndex m → rootsOfUnity 2 ℂ)

def signedRightProjection : signedGroup m signs →* UnitIndex m :=
  PermutationWreathProduct.projection.comp (signedGroup m signs).subtype

def signedDiagonalKernel : Subgroup (signedGroup m signs) :=
  (signedRightProjection m signs).ker

theorem signedDiagonalKernel_right (h : signedDiagonalKernel m signs) :
    h.val.val.right = 1 := h.property

def signedPermutation (b : UnitIndex m) : signedGroup m signs :=
  ⟨permutation m b, permutation_mem m signs b⟩

def diagonalLinearCharacter : signedDiagonalKernel m signs →* ℂˣ where
  toFun h := coefficient m (h.val.val.left 1)
  map_one' := by simp [coefficient]
  map_mul' h k := by
    change coefficient m ((h.val.val * k.val.val).left 1) = _
    rw [PermutationWreathProduct.mul_left, signedDiagonalKernel_right m signs k]
    simp

def diagonalLine : Representation ℂ (signedDiagonalKernel m signs) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (diagonalLinearCharacter m signs))

@[simp] theorem diagonalLine_apply (h : signedDiagonalKernel m signs) (v : ℂ) :
    diagonalLine m signs h v = (coefficient m (h.val.val.left 1) : ℂ) * v := rfl

theorem signedRepresentation_kernel_one (h : signedDiagonalKernel m signs)
    (v : UnitIndex m → ℂ) :
    signedRepresentation m signs h.val v 1 = diagonalLine m signs h (v 1) := by
  change (coefficient m (h.val.val.left (h.val.val.right⁻¹ * 1)) : ℂ) *
    v (h.val.val.right⁻¹ * 1) = _
  rw [signedDiagonalKernel_right m signs h]
  simp

def signedToCoind : (UnitIndex m → ℂ) →ₗ[ℂ]
    Representation.coindV (signedDiagonalKernel m signs).subtype (diagonalLine m signs) where
  toFun v := ⟨fun g => signedRepresentation m signs g v 1, by
    intro h g
    change signedRepresentation m signs (h.val * g) v 1 = _
    rw [map_mul, Module.End.mul_apply]
    exact signedRepresentation_kernel_one m signs h _⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    exact congrFun (map_add (signedRepresentation m signs g) v w) 1
  map_smul' r v := by
    apply Subtype.ext
    funext g
    exact congrFun (map_smul (signedRepresentation m signs g) r v) 1

@[simp] theorem signedToCoind_apply (v : UnitIndex m → ℂ) (g : signedGroup m signs) :
    (signedToCoind m signs v).val g = signedRepresentation m signs g v 1 := rfl

def signedFromCoind :
    Representation.coindV (signedDiagonalKernel m signs).subtype (diagonalLine m signs) →ₗ[ℂ]
      (UnitIndex m → ℂ) where
  toFun f i := f.val (signedPermutation m signs i⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem signedFromTo (v : UnitIndex m → ℂ) :
    signedFromCoind m signs (signedToCoind m signs v) = v := by
  ext i
  change representation (regularAction (UnitIndex m)) (coefficient m)
    (permutation m i⁻¹) v 1 = v i
  rw [permutation, representation_permutation]
  change v ((i⁻¹)⁻¹ * 1) = v i
  simp

def diagonalFactor (g : signedGroup m signs) : signedDiagonalKernel m signs :=
  ⟨g * (signedPermutation m signs g.val.right)⁻¹, by
    change (g.val * (permutation m g.val.right)⁻¹).right = 1
    simp [permutation]⟩

theorem diagonalFactor_mul_permutation (g : signedGroup m signs) :
    (diagonalFactor m signs g : signedGroup m signs) *
      signedPermutation m signs g.val.right = g := by
  exact inv_mul_cancel_right _ _

theorem diagonalFactor_scalar (g : signedGroup m signs) :
    diagonalLinearCharacter m signs (diagonalFactor m signs g) =
      coefficient m (g.val.left g.val.right⁻¹) := by
  change coefficient m ((g.val * (permutation m g.val.right)⁻¹).left 1) = _
  simp [permutation]

theorem signedToFrom (f :
    Representation.coindV (signedDiagonalKernel m signs).subtype (diagonalLine m signs)) :
    signedToCoind m signs (signedFromCoind m signs f) = f := by
  apply Subtype.ext
  funext g
  have hf := f.property (diagonalFactor m signs g)
    (signedPermutation m signs g.val.right)
  change f.val ((diagonalFactor m signs g : signedGroup m signs) *
    signedPermutation m signs g.val.right) = _ at hf
  rw [diagonalFactor_mul_permutation] at hf
  change (coefficient m (g.val.left (g.val.right⁻¹ * 1)) : ℂ) *
    f.val (signedPermutation m signs (g.val.right⁻¹ * 1)⁻¹) = f.val g
  rw [mul_one, inv_inv]
  rw [hf]
  change _ = (diagonalLinearCharacter m signs (diagonalFactor m signs g) : ℂ) * _
  rw [diagonalFactor_scalar]

def signedCoindLinearEquiv : (UnitIndex m → ℂ) ≃ₗ[ℂ]
    Representation.coindV (signedDiagonalKernel m signs).subtype (diagonalLine m signs) where
  __ := signedToCoind m signs
  invFun := signedFromCoind m signs
  left_inv := signedFromTo m signs
  right_inv := signedToFrom m signs

def signedCoindEquiv : (signedRepresentation m signs).Equiv
    (Representation.coind (signedDiagonalKernel m signs).subtype (diagonalLine m signs)) :=
  Representation.Equiv.mk (signedCoindLinearEquiv m signs) fun g => by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change signedRepresentation m signs x (signedRepresentation m signs g v) 1 =
      signedRepresentation m signs (x * g) v 1
    rw [map_mul, Module.End.mul_apply]

theorem diagonalLine_character : (diagonalLine m signs).character =
    fun h => (diagonalLinearCharacter m signs h : ℂ) := by
  funext h
  change LinearMap.trace ℂ ℂ ((diagonalLinearCharacter m signs h : ℂ) •
    (1 : Module.End ℂ ℂ)) = _
  simp

theorem signedCharacter_induced :
    (signedRepresentation m signs).character =
      inducedCharacterFunction (signedDiagonalKernel m signs)
        (fun h => (diagonalLinearCharacter m signs h : ℂ)) := by
  classical
  letI := Fintype.ofFinite (signedGroup m signs)
  rw [← diagonalLine_character]
  exact (Representation.char_iso (signedCoindEquiv m signs)).trans
    (coind_character_eq_inducedCharacterFunction _ _)

/-- A literal ordinary irreducible character of degree one induces the
actual signed monomial character. -/
theorem signedCharacter_induced_linear :
    ∃ H : Subgroup (signedGroup m signs), ∃ ψ : OrdinaryIrreducibleCharacter H,
      ψ.degree = 1 ∧ (signedRepresentation m signs).character =
        inducedCharacterFunction H ψ.character := by
  refine ⟨signedDiagonalKernel m signs,
    OrdinaryIrreducibleCharacter.ofLinearCharacter (diagonalLinearCharacter m signs),
    rfl, ?_⟩
  have heq : (OrdinaryIrreducibleCharacter.ofLinearCharacter
      (diagonalLinearCharacter m signs)).character =
      fun h => (diagonalLinearCharacter m signs h : ℂ) :=
    funext fun h => OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ h
  rw [heq]
  exact signedCharacter_induced m signs

end Feit.ConductorWidth.Monomial
