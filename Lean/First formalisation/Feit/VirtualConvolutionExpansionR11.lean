import Feit.CharacterConvolutionR11
import Feit.VirtualDeterminant

/-! The literal scalar combination of integral virtual characters decomposes
in the actual convolution idempotents. Its coefficients are the actual finite
character pairings, without a supplied expansion or orthogonality premise. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.VirtualConvolutionExpansionR11
open CharacterConvolutionR11

variable {H J : Type*} [Group H] [Finite H] [Fintype J]

theorem virtual_values (v : VirtualCharacter H) (E : Finset (Irr H))
    (hv : v.support ⊆ E) (x : H) :
    VirtualCharacter.character v x = ∑ chi : E, (v chi.val : ℂ) * chi.val x := by
  calc
    VirtualCharacter.character v x = ∑ chi ∈ E, (v chi : ℂ) * chi x :=
      Finsupp.sum_of_support_subset v hv _ (fun _ _ => by simp)
    _ = ∑ chi : E, (v chi.val : ℂ) * chi.val x :=
      (Finset.sum_coe_sort E (fun chi : Irr H => (v chi : ℂ) * chi x)).symm

def linearCombination (c : J → ℂ) (v : J → VirtualCharacter H) : H → ℂ :=
  fun x => ∑ j, c j * VirtualCharacter.character (v j) x

def eigenvalue (c : J → ℂ) (v : J → VirtualCharacter H) (chi : Irr H) : ℂ :=
  ((Nat.card H : ℂ) / (chi.degree : ℂ)) * ∑ j, c j * (v j chi : ℂ)

theorem eigenvalue_eq_pairing (c : J → ℂ) (v : J → VirtualCharacter H)
    (chi : Irr H) :
    eigenvalue c v chi = ((Nat.card H : ℂ) / (chi.degree : ℂ)) *
      ∑ j, c j * characterInnerProduct (chi : H → ℂ) (VirtualCharacter.character (v j)) := by
  simp only [eigenvalue, VirtualCharacter.coefficient_eq_pairing]

/-- The finite spectral expansion is derived from the given virtual characters. -/
theorem expansion (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Finset (Irr H)) (hv : ∀ j, (v j).support ⊆ E) :
    ofFunction (linearCombination c v) =
      ∑ chi : E, eigenvalue c v chi.val • idempotent chi.val := by
  ext x
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul_apply, idempotent_coeff, ofFunction_coeff, smul_eq_mul]
  change (∑ j, c j * VirtualCharacter.character (v j) x) = _
  simp_rw [virtual_values _ E (hv _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro chi _
  have hd : (chi.val.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chi.val.degree_pos.ne'
  have hn : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc
    (∑ j, c j * ((v j chi.val : ℂ) * chi.val x)) =
        (∑ j, c j * (v j chi.val : ℂ)) * chi.val x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    _ = eigenvalue c v chi.val *
        (((chi.val.degree : ℂ) / (Nat.card H : ℂ)) * chi.val x) := by
      unfold eigenvalue
      field_simp [hd, hn] <;> ring

end Feit.VirtualConvolutionExpansionR11
