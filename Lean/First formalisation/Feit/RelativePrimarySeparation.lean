import Feit.CoprimeFieldDecomposition
import Feit.AbelianFieldModularity

/-! Relative primary separation inside an actual finite abelian extension.
The common base is retained, which avoids the false assertion that arbitrary
abelian fields split into their absolute primary intersections. -/

noncomputable section
namespace Feit.RelativePrimarySeparation

theorem finite_of_le {E F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (h : F ≤ E) : FiniteDimensional ℚ F :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem abelian_of_le {E F : IntermediateField ℚ ℂ} [IsAbelianGalois ℚ E]
    (h : F ≤ E) : IsAbelianGalois ℚ F :=
  @IsAbelianGalois.of_algHom ℚ F E _ _ _ _ _ (IntermediateField.inclusion h)
    ‹IsAbelianGalois ℚ E›

theorem two_factors {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (K A B F : IntermediateField ℚ ℂ)
    (hKE : K ≤ E) (hAE : A ≤ E) (hBE : B ≤ E) (hFE : F ≤ E)
    (hKF : K ≤ F) (hF : F ≤ K ⊔ A ⊔ B)
    (hcop : Nat.Coprime (K.relfinrank (K ⊔ A)) (K.relfinrank (K ⊔ B))) :
    F = K ⊔ (F ⊓ A) ⊔ (F ⊓ B) := by
  letI : FiniteDimensional ℚ F := finite_of_le hFE
  letI : FiniteDimensional ℚ (K ⊔ A : IntermediateField ℚ ℂ) :=
    finite_of_le (sup_le hKE hAE)
  letI : FiniteDimensional ℚ (K ⊔ B : IntermediateField ℚ ℂ) :=
    finite_of_le (sup_le hKE hBE)
  letI : IsAbelianGalois ℚ F := abelian_of_le hFE
  letI : IsAbelianGalois ℚ (K ⊔ A : IntermediateField ℚ ℂ) := abelian_of_le (sup_le hKE hAE)
  letI : IsAbelianGalois ℚ (K ⊔ B : IntermediateField ℚ ℂ) := abelian_of_le (sup_le hKE hBE)
  have h := CoprimeFieldDecomposition.eq_sup_intersections K (K ⊔ A) (K ⊔ B) F
    le_sup_left le_sup_left (by simpa only [sup_assoc, sup_left_comm, sup_left_idem] using hF) hcop
  rw [← AbelianFieldModularity.sup_inf_eq_in_complex K F A hKE hFE hAE hKF,
    ← AbelianFieldModularity.sup_inf_eq_in_complex K F B hKE hFE hBE hKF] at h
  simpa only [sup_assoc, sup_left_comm, sup_left_idem] using h

end Feit.RelativePrimarySeparation
