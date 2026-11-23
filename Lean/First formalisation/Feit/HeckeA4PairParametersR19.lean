import Feit.HeckeDiagramAutomorphismR18
import Mathlib.Tactic.FinCases

/-! Parameter propagation for the same eight labeled generators. Odd-edge
equality determines the left A4 chain; the given generator permutation
and its parameter invariance determine the right chain. Only one actual
degree calculation is needed. This does not construct the E8 labeling,
prove its matrix/action dictionary, or assume constant parameters. -/
namespace Feit.HeckeA4PairParametersR19

variable {ι : Type*} (M : CoxeterMatrix ι) (param : ι → ℚ)
  (ell : (Fin 4 ⊕ Fin 4) ≃ ι)
  (hleft : ∀ i j : Fin 4,
    M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
  (hodd : ∀ i j, ¬Even (M i j) → param i = param j)

include hleft hodd in
theorem left_parameter_eq_anchor (i : Fin 4) :
    param (ell (Sum.inl i)) = param (ell (Sum.inl 0)) := by
  have h01 : param (ell (Sum.inl 0)) = param (ell (Sum.inl 1)) :=
    hodd _ _ (by rw [hleft]; decide)
  have h12 : param (ell (Sum.inl 1)) = param (ell (Sum.inl 2)) :=
    hodd _ _ (by rw [hleft]; decide)
  have h23 : param (ell (Sum.inl 2)) = param (ell (Sum.inl 3)) :=
    hodd _ _ (by rw [hleft]; decide)
  fin_cases i
  · rfl
  · exact h01.symm
  · exact (h01.trans h12).symm
  · exact ((h01.trans h12).trans h23).symm

variable (tau : Equiv.Perm ι)
  (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
  (hparam : ∀ i, param (tau i) = param i)

include hleft hodd htau hparam in
theorem parameter_eq_anchor (a : Fin 4 ⊕ Fin 4) :
    param (ell a) = param (ell (Sum.inl 0)) := by
  cases a with
  | inl i => exact left_parameter_eq_anchor M param ell hleft hodd i
  | inr i =>
      calc
        param (ell (Sum.inr i)) = param (tau (ell (Sum.inr i))) :=
          (hparam (ell (Sum.inr i))).symm
        _ = param (ell (Sum.inl i)) := congrArg param (htau i)
        _ = param (ell (Sum.inl 0)) :=
          left_parameter_eq_anchor M param ell hleft hodd i

include hleft hodd htau hparam in
theorem parameter_eq_of_anchor (q : ℚ)
    (hanchor : param (ell (Sum.inl 0)) = q) (i : ι) : param i = q := by
  obtain ⟨a, rfl⟩ := ell.surjective i
  exact (parameter_eq_anchor M param ell hleft hodd tau htau hparam a).trans hanchor

end Feit.HeckeA4PairParametersR19
