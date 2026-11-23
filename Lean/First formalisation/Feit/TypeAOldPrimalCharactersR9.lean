import Feit.TypeAOldPrimalTorusHomR9
import Feit.FiniteCharacterSeparationR9

/-! Every complex character of the actual old primal torus is an integral
lattice monomial with the SAME psi. Coordinate monomials separate points;
finite abelian duality supplies surjectivity without a new pairing input. -/
noncomputable section
open scoped Classical IsMulCommutative
namespace Feit.TypeAOldPrimalCharactersR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldPrimalTorusHomR9
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (p : ℕ) (psi : SourceFiniteFieldConventionR5.Convention L p)

def characterHom : Multiplicative (Character (Fin D.n))→*
    (torusPoints F L D lower T→*ℂˣ) where
  toFun x := complexCharacter F L D lower T p psi x.toAdd
  map_one' := by
    apply MonoidHom.ext
    intro t
    change (psi (Additive.toMul (evaluate (Fin D.n) Lˣ
      (coordinatesHom F L D lower T t) 0))).val=1
    rw [map_zero]
    exact congrArg Subtype.val (psi.map_one)
  map_mul' x y := by
    apply MonoidHom.ext
    intro t
    change (psi (Additive.toMul (evaluate (Fin D.n) Lˣ
      (coordinatesHom F L D lower T t) (x.toAdd+y.toAdd)))).val=
      (psi (Additive.toMul (evaluate (Fin D.n) Lˣ
        (coordinatesHom F L D lower T t) x.toAdd))).val*
      (psi (Additive.toMul (evaluate (Fin D.n) Lˣ
        (coordinatesHom F L D lower T t) y.toAdd))).val
    rw [map_add]
    exact congrArg Subtype.val (psi.map_mul _ _)

theorem coordinate_value (i : Fin D.n) (t : torusPoints F L D lower T) :
    complexCharacter F L D lower T p psi
      (classOf (Fin D.n) (Pi.single i 1)) t=
      (psi ((coordinatesHom F L D lower T t).val i)).val := by
  simp [complexCharacter_value,evaluate_class,Pi.single_apply,coordinatesHom]

theorem characters_separate (t : torusPoints F L D lower T)
    (ht : ∀x:Character (Fin D.n),complexCharacter F L D lower T p psi x t=1) : t=1 := by
  apply coordinatesHom_injective F L D lower T
  rw [map_one]
  apply Subtype.ext
  funext i
  change (coordinatesHom F L D lower T t).val i=1
  apply psi.injective
  apply Subtype.ext
  have hi := ht (classOf (Fin D.n) (Pi.single i 1))
  rw [coordinate_value] at hi
  simpa only [map_one,OneMemClass.coe_one] using hi

theorem complexCharacter_surjective :
    Function.Surjective (complexCharacter F L D lower T p psi) := by
  letI : IsMulCommutative (torusPoints F L D lower T) := .of_comm (fun a b=>by
    apply coordinatesHom_injective F L D lower T
    simp only [map_mul,mul_comm])
  intro chi
  obtain ⟨x,hx⟩ := FiniteCharacterSeparationR9.surjective_of_separates
    (torusPoints F L D lower T) (Multiplicative (Character (Fin D.n)))
    (characterHom F L D lower T p psi)
    (fun t ht=>characters_separate F L D lower T p psi t
      (fun a=>ht (Multiplicative.ofAdd a))) chi
  exact ⟨x.toAdd,hx⟩

end Feit.TypeAOldPrimalCharactersR9
