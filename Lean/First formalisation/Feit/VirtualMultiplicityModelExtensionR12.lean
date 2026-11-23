import Feit.VirtualMultiplicityDeterminantR12
import Feit.ScalarCliffordExtensionR12
import Feit.AbsoluteInvariantDescentR12
import Feit.CharacterTypes

/-! The extension half of cla:virtual-field-model, once its actual
absolutely irreducible model over the prescribed field has been constructed.
The signed multiplicities are the literal complex character pairings of
the supplied representations; no projective factor is an assumption. -/
noncomputable section
open scoped BigOperators
namespace Feit.VirtualMultiplicityModelExtensionR12

variable {K A J : Type*} [Field K] [Group A] [Finite A] [Fintype J]
  (φ : K →+* ℂ) (N : Subgroup A) [N.Normal]
  (n : ℕ) (R : Representation K N (Fin n → K))
  [Representation.IsIrreducible R]
  [Representation.IsIrreducible (coordinateScalarExtension φ R)]
  (d : J → ℕ) (S : ∀ j, Representation K A (Fin (d j) → K)) (a : J → ℤ)

theorem exists_extension
    (hinv : ∀ g : A, ∀ x : N,
      (coordinateScalarExtension φ R).character (conjugationAction N g x) =
        (coordinateScalarExtension φ R).character x)
    (h : ∑ j, (a j : ℂ) * characterInnerProduct
      (coordinateScalarExtension φ R).character
      (coordinateScalarExtension φ ((S j).comp N.subtype)).character = 1) :
    ∃ T : Representation K A (Fin n → K), T.comp N.subtype = R := by
  classical
  letI : Fintype N := Fintype.ofFinite N
  letI : Nontrivial R.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K N) R.asModule
  letI : Nontrivial (Fin n → K) := R.asModuleEquiv.symm.toEquiv.nontrivial
  have hd := ScalarCommutantDimensionR12.finrank_self_intertwiner φ R
  have hi := AbsoluteInvariantDescentR12.invariant_equiv φ N R hinv
  let P := ScalarCliffordExtensionR12.extension N R hd hi
  have hdim : ∑ j, a j * (Module.finrank K
      (CliffordHom.Extension.Multiplicity (ρ := R) (S j)) : ℤ) = 1 := by
    have hc := h
    simp_rw [characterInnerProduct_eq_finrank, finrank_intertwiningMap_map] at hc
    exact_mod_cast hc
  exact VirtualMultiplicityDeterminantR12.exists_extension N R P
    (fun j => Fin (d j) → K) S a hdim

end Feit.VirtualMultiplicityModelExtensionR12
