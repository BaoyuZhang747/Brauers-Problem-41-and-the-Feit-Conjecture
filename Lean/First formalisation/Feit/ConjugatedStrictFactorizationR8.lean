import Feit.GroupSchemeProductFactorizationR8
import Feit.SpecialLinearStrictIntersectionPointsR8
import Feit.SpecialLinearConjugateStrictQuotientR8
import Feit.SpecialLinearInnerGraphSchemeR8

/-! Actual all-algebra entry predicates for a conjugated strict subgroup.
The inverse here is an actual inner automorphism, never Frobenius. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConjugatedStrictFactorizationR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearAmbientSchemeR6
variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (w : I → ℤ) (C : GeneralLinearGroup I K) (A : CommAlgCat K)
local notation "S" => (algSpec (CommRingCat.of K)).obj (op A)
def innerIso : (ambientGroup K I).X ≅ (ambientGroup K I).X :=
  (Grp.forget (Over (Spec (CommRingCat.of K)))).mapIso
    (SpecialLinearInnerSchemeR8.schemeIso K I C)
local notation "e" => innerIso K I C
local notation "c" => SpecialLinearConjugateCoordinatesR7.conjugation I A
  (GeneralLinearInnerSchemeR7.baseMatrix K I C A)

theorem inverse_inner_point (g : S ⟶ (ambientGroup K I).X) :
    ambientPointEquiv K I A (g ≫ (e).inv)=(c).symm (ambientPointEquiv K I A g) := by
  apply (c).injective
  rw [MulEquiv.apply_symm_apply]
  have h := SpecialLinearInnerGraphSchemeR8.inner_point K I C A (g ≫ (e).inv)
  change ambientPointEquiv K I A ((g ≫ (e).inv) ≫ (e).hom)=
    (c) (ambientPointEquiv K I A (g ≫ (e).inv)) at h
  have hid : (g ≫ (e).inv) ≫ (e).hom=g := by
    rw [Category.assoc,(e).inv_hom_id,Category.comp_id]
  rw [hid] at h
  exact h.symm

theorem strict_factor_iff (g : S ⟶ (ambientGroup K I).X) :
    (∃x : S ⟶ (strictGroup K I w).X,
      x ≫ (SpecialLinearConjugateStrictQuotientR8.inclusion K I w C).hom.hom=g) ↔
    ∀i j,w i≤w j → ((c).symm (ambientPointEquiv K I A g)).val i j=(1 : Matrix I I A) i j := by
  change (∃x : S ⟶ (strictGroup K I w).X,
    x ≫ (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom ≫ (e).hom=g) ↔ _
  refine (GroupSchemeProductFactorizationR8.post_iso_factor_iff
    (SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom (e) g).trans ?_
  have h := SpecialLinearStrictIntersectionPointsR8.strict_factor_iff K I w A (g ≫ (e).inv)
  rw [inverse_inner_point K I C A g] at h
  exact h

end Feit.ConjugatedStrictFactorizationR8
