import Feit.OddUnitaryRegularDiagonalizationR7
import Feit.MatrixPermutationConjugationR3
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs

/-! For an odd source cycle, multiplication by two permutes its actual
indices. Reindexing the constructed q-squared eigenbasis therefore gives
the original inverse-Frobenius tuple, with the SAME embedding and Grove
isometry. No cycle-order or diagonal-conjugacy premise is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.OddUnitaryInverseCycleDiagonalizationR7
open Matrix FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

def doubleIndex (r : ℕ) (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(2 * i.val) % r, Nat.mod_lt _ hr⟩

theorem doubleIndex_injective (r : ℕ) (hr : 0 < r) (ho : Odd r) :
    Function.Injective (doubleIndex r hr) := by
  intro i j hij
  have hm : Nat.ModEq r (2 * i.val) (2 * j.val) := congrArg Fin.val hij
  have he := Nat.ModEq.cancel_left_of_coprime ho.coprime_two_right hm
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he

def doublePermutation (r : ℕ) (hr : 0 < r) (ho : Odd r) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (doubleIndex r hr)
    ⟨doubleIndex_injective r hr ho, Finite.surjective_of_injective (doubleIndex_injective r hr ho)⟩

theorem square_iterate {T : Type*} [CommGroup T] (phi : MulAut T)
    (r : ℕ) (hr : 0 < r) (ho : Odd r) (x : fixedTorus phi r) (i : Fin r) :
    ((phi ^ 2 : MulAut T) : T → T)^[i.val] x.val =
      (phi : T → T)^[((doublePermutation r hr ho) i).val] x.val := by
  change ((phi ^ 2 : MulAut T) : T → T)^[i.val] x.val =
    (phi : T → T)^[(2 * i.val) % r] x.val
  calc
    _ = ((phi ^ 2) ^ i.val) x.val := (aut_pow_apply (phi ^ 2) i.val x.val).symm
    _ = (phi ^ (2 * i.val)) x.val := congrArg (fun a : MulAut T => a x.val) (pow_mul phi 2 i.val).symm
    _ = (phi : T → T)^[2 * i.val] x.val := aut_pow_apply phi (2 * i.val) x.val
    _ = _ := ((show Function.IsPeriodicPt (phi : T → T) r x.val from x.property).iterate_mod_apply (2 * i.val)).symm

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (r : ℕ) (hr : 0 < r) (ho : Odd r)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

theorem diagonal_reindex (x : fixedTorus (inverseFrobenius F L) r) :
    permutationUnit L (doublePermutation r hr ho) *
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
        (fun j => (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[j.val] x.val) *
      (permutationUnit L (doublePermutation r hr ho))⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
        (fun j => (inverseFrobenius F L)^[j.val] x.val) := by
  have ht : ∀ i : Fin r,
      (QuadraticScalarFrobeniusR6.frobenius F K L hquad e)^[((doublePermutation r hr ho).symm i).val] x.val =
        (inverseFrobenius F L)^[i.val] x.val := by
    intro i
    rw [← QuadraticScalarFrobeniusR6.square_eq F K L hquad e,
      square_iterate (inverseFrobenius F L) r hr ho x, Equiv.apply_symm_apply]
  rw [← reindex_units_eq_conjugation]
  apply Units.ext
  change Matrix.reindex _ _ (Matrix.diagonal _) = Matrix.diagonal _
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, if_pos rfl]
    exact congrArg Units.val (ht i)
  · have he := (doublePermutation r hr ho).symm.injective.ne hij
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, hij, he]

def conjugator : GeneralLinearGroup (Fin r) L :=
  permutationUnit L (doublePermutation r hr ho) *
    OddUnitaryRegularDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove

theorem embedding_conjugation (x : fixedTorus (inverseFrobenius F L) r) :
    conjugator F K L hquad e r hr ho hGrove *
      unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.embedding F K L hquad e r hr ho hGrove x).val *
        (conjugator F K L hquad e r hr ho hGrove)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin r)
        (fun j => (inverseFrobenius F L)^[j.val] x.val) := by
  unfold conjugator
  calc
    _ = permutationUnit L (doublePermutation r hr ho) *
        (OddUnitaryRegularDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove *
          unitEmbedding e.toRingHom (OddUnitaryStandardEmbeddingR6.embedding F K L hquad e r hr ho hGrove x).val *
            (OddUnitaryRegularDiagonalizationR7.conjugator F K L hquad e r hr ho hGrove)⁻¹) *
        (permutationUnit L (doublePermutation r hr ho))⁻¹ := by group
    _ = _ := by
      rw [OddUnitaryRegularDiagonalizationR7.embedding_conjugation]
      exact diagonal_reindex F K L hquad e r hr ho x

end Feit.OddUnitaryInverseCycleDiagonalizationR7
