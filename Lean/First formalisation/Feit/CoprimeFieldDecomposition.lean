import Feit.CyclotomicIntersectionDegree

/-! A genuine relative primary-separation lemma. Coprimality is imposed on
the degrees over the common base, not on absolute degrees. -/

noncomputable section
namespace Feit.CoprimeFieldDecomposition
open CyclotomicIntersectionDegree

theorem intersection_relative_degree_dvd_other
    (K A B F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A]
    [FiniteDimensional ℚ B] [IsGalois ℚ B]
    [FiniteDimensional ℚ F] [IsGalois ℚ F]
    (hKA : K ≤ A) (hKB : K ≤ B) (hF : F ≤ A ⊔ B) :
    (F ⊓ A).relfinrank F ∣ K.relfinrank B := by
  rw [← relative_sup_degree F A]
  have hFA : F ⊔ A ≤ A ⊔ B := sup_le hF le_sup_left
  have hd : A.relfinrank (F ⊔ A) ∣ A.relfinrank (A ⊔ B) :=
    ⟨_, (IntermediateField.relfinrank_mul_relfinrank le_sup_right hFA).symm⟩
  have heq : A.relfinrank (A ⊔ B) = (B ⊓ A).relfinrank B := by
    simpa only [sup_comm] using relative_sup_degree B A
  rw [heq] at hd
  exact hd.trans (IntermediateField.relfinrank_dvd_of_le_left B (le_inf hKB hKA))

/-- Every finite Galois subfield of A compositum B decomposes into its two
intersections if the relative ambient degrees over K are coprime. -/
theorem eq_sup_intersections
    (K A B F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A]
    [FiniteDimensional ℚ B] [IsGalois ℚ A] [IsGalois ℚ B]
    [FiniteDimensional ℚ F] [IsGalois ℚ F]
    (hKA : K ≤ A) (hKB : K ≤ B) (hF : F ≤ A ⊔ B)
    (hcop : Nat.Coprime (K.relfinrank A) (K.relfinrank B)) :
    F = (F ⊓ A) ⊔ (F ⊓ B) := by
  let J := (F ⊓ A) ⊔ (F ⊓ B)
  have hJA : J.relfinrank F ∣ K.relfinrank A :=
    (IntermediateField.relfinrank_dvd_of_le_left F
      (show F ⊓ B ≤ J from le_sup_right)).trans
      (intersection_relative_degree_dvd_other K B A F hKB hKA (by simpa only [sup_comm] using hF))
  have hJB : J.relfinrank F ∣ K.relfinrank B :=
    (IntermediateField.relfinrank_dvd_of_le_left F
      (show F ⊓ A ≤ J from le_sup_left)).trans
      (intersection_relative_degree_dvd_other K A B F hKA hKB hF)
  have hone : J.relfinrank F = 1 := Nat.eq_one_of_dvd_coprimes hcop hJA hJB
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp hone)
    (sup_le inf_le_left inf_le_left)

end Feit.CoprimeFieldDecomposition
