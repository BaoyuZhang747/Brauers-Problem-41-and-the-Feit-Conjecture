import Feit.RationalConjugatorCorrectionR8
import Feit.SourceOptionalWordMatrixR8
import Feit.ProjectiveMatrixFrobeniusR7
import Feit.SpecialLinearConjugateCoordinatesR7

/-! Actual matrix conjugation between two monomial Frobenius models.
The matrix intertwining equation is retained explicitly. Both the fixed
SL group and the fixed PGL group are literal subgroups; the inverse of the
latter is the contravariant dual map when used for duality. No character,
series, source normalization or compatibility oracle is asserted. -/
noncomputable section
namespace Feit.MatrixFrobeniusConjugacyR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open WeightCentralizerFrobeniusPowerR6 LangFixedTransporterR3

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
  (e p : Equiv.Perm I) (b : Bool) (sigma : L ≃+* L)
  (C : GeneralLinearGroup I L)
  (hC : permutationUnit L e * matrixAction L sigma b C = C * permutationUnit L p)

include hC in
theorem matrix_square (g : GeneralLinearGroup I L) :
    ambient I L e b sigma (C*g*C⁻¹) = C*ambient I L p b sigma g*C⁻¹ := by
  simp only [SourceOptionalWordMatrixR8.ambient_eq]
  exact RationalConjugatorCorrectionR8.conjugation_equivariant
    (matrixAction L sigma b) (permutationUnit L p) (permutationUnit L e) C hC g

include hC in
theorem fixed_iff (g : GeneralLinearGroup I L) :
    C*g*C⁻¹ ∈ fixedSubgroup (ambient I L e b sigma) ↔
      g ∈ fixedSubgroup (ambient I L p b sigma) := by
  change ambient I L e b sigma (C*g*C⁻¹)=C*g*C⁻¹ ↔ ambient I L p b sigma g=g
  rw [matrix_square I L e p b sigma C hC]
  exact (MulAut.conj C).injective.eq_iff

def specialFixed (e : Equiv.Perm I) (b : Bool) (sigma : L ≃+* L) :
    Subgroup (GeneralLinearGroup I L) :=
  GeneralLinearGroup.det.ker ⊓ fixedSubgroup (ambient I L e b sigma)

include hC in
theorem special_fixed_iff (g : GeneralLinearGroup I L) :
    C*g*C⁻¹ ∈ specialFixed I L e b sigma ↔ g ∈ specialFixed I L p b sigma := by
  change (GeneralLinearGroup.det (C*g*C⁻¹)=1 ∧ _) ↔
    (GeneralLinearGroup.det g=1 ∧ _)
  have hd : GeneralLinearGroup.det (C*g*C⁻¹)=GeneralLinearGroup.det g := by
    rw [map_mul,map_mul,map_inv]
    simp [mul_comm,mul_left_comm,mul_assoc]
  rw [hd]
  constructor
  · rintro ⟨hd,hg⟩
    exact ⟨hd,(fixed_iff I L e p b sigma C hC g).mp hg⟩
  · rintro ⟨hd,hg⟩
    exact ⟨hd,(fixed_iff I L e p b sigma C hC g).mpr hg⟩

def specialEquiv : specialFixed I L p b sigma ≃* specialFixed I L e b sigma where
  toFun g := ⟨C*g.val*C⁻¹,(special_fixed_iff I L e p b sigma C hC g.val).mpr g.property⟩
  invFun g := ⟨(MulAut.conj C).symm g.val,by
    apply (special_fixed_iff I L e p b sigma C hC _).mp
    change (MulAut.conj C) ((MulAut.conj C).symm g.val) ∈ specialFixed I L e b sigma
    rw [MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext ((MulAut.conj C).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((MulAut.conj C).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((MulAut.conj C).map_mul g.val k.val)

theorem specialEquiv_val (g : specialFixed I L p b sigma) :
    (specialEquiv I L e p b sigma C hC g).val=C*g.val*C⁻¹ := rfl

theorem specialEquiv_symm_val (g : specialFixed I L e b sigma) :
    ((specialEquiv I L e p b sigma C hC).symm g).val=C⁻¹*g.val*C := rfl

include hC in
theorem projective_square (x : ProjGenLinGroup I L) :
    ProjectiveMatrixFrobeniusR7.action I L e b sigma
      (ProjGenLinGroup.mk C*x*(ProjGenLinGroup.mk C)⁻¹) =
    ProjGenLinGroup.mk C*ProjectiveMatrixFrobeniusR7.action I L p b sigma x*
      (ProjGenLinGroup.mk C)⁻¹ := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hm (y : GeneralLinearGroup I L) :
      ProjGenLinGroup.mk C*ProjGenLinGroup.mk y*(ProjGenLinGroup.mk C)⁻¹ =
        ProjGenLinGroup.mk (C*y*C⁻¹) := by rw [map_mul,map_mul,map_inv]
  rw [hm,ProjectiveMatrixFrobeniusR7.action_mk,matrix_square I L e p b sigma C hC,
    ProjectiveMatrixFrobeniusR7.action_mk,hm]

include hC in
theorem projective_fixed_iff (x : ProjGenLinGroup I L) :
    ProjGenLinGroup.mk C*x*(ProjGenLinGroup.mk C)⁻¹ ∈
      fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L e b sigma) ↔
    x ∈ fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L p b sigma) := by
  change ProjectiveMatrixFrobeniusR7.action I L e b sigma _=_ ↔
    ProjectiveMatrixFrobeniusR7.action I L p b sigma x=x
  rw [projective_square I L e p b sigma C hC]
  change (MulAut.conj (ProjGenLinGroup.mk C))
      (ProjectiveMatrixFrobeniusR7.action I L p b sigma x)=
      (MulAut.conj (ProjGenLinGroup.mk C)) x ↔ _
  exact (MulAut.conj (ProjGenLinGroup.mk C)).injective.eq_iff

def projectiveEquiv :
    fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L p b sigma) ≃*
      fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L e b sigma) where
  toFun x := ⟨(MulAut.conj (ProjGenLinGroup.mk C)) x.val,
    (projective_fixed_iff I L e p b sigma C hC x.val).mpr x.property⟩
  invFun x := ⟨(MulAut.conj (ProjGenLinGroup.mk C)).symm x.val,by
    apply (projective_fixed_iff I L e p b sigma C hC _).mp
    change (MulAut.conj (ProjGenLinGroup.mk C))
      ((MulAut.conj (ProjGenLinGroup.mk C)).symm x.val) ∈
        fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L e b sigma)
    rw [MulEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((MulAut.conj (ProjGenLinGroup.mk C)).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((MulAut.conj (ProjGenLinGroup.mk C)).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext ((MulAut.conj (ProjGenLinGroup.mk C)).map_mul x.val y.val)

theorem projectiveEquiv_val
    (x : fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L p b sigma)) :
    (projectiveEquiv I L e p b sigma C hC x).val=
      ProjGenLinGroup.mk C*x.val*(ProjGenLinGroup.mk C)⁻¹ := rfl

theorem projectiveEquiv_symm_val
    (x : fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L e b sigma)) :
    ((projectiveEquiv I L e p b sigma C hC).symm x).val=
      (ProjGenLinGroup.mk C)⁻¹*x.val*ProjGenLinGroup.mk C := rfl

section AllRings
variable (R S : Type*) [CommRing R] [CommRing S]

theorem conjugation_map (f : R →+* S) (C g : GeneralLinearGroup I R) :
    GeneralLinearGroup.map f (C*g*C⁻¹)=
      GeneralLinearGroup.map f C*GeneralLinearGroup.map f g*(GeneralLinearGroup.map f C)⁻¹ := by
  rw [map_mul,map_mul,map_inv]

end AllRings
end Feit.MatrixFrobeniusConjugacyR8
