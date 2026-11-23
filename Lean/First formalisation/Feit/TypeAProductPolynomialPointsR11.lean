import Feit.TypeAProductCorrectedPointsR10
import Feit.TypeAFramePolynomialConjugationR9

/-! The represented corrected SL product word on every test algebra,
including every positive iterate. The formulas use the actual projections
of the finite product scheme and the existing polynomial matrix word. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductPolynomialPointsR11
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open TypeAProductSpecialPointsR10 TypeAProductCorrectedFixedR10
open HomogeneousQuotientProductNaturalityR8
variable (L J I : Type) [Field L] [IsAlgClosed L] [Fintype J]
  [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] [CharP L p]
  (s : Equiv.Perm J) (step : J → ℕ) (graph : J → Bool)
  (perm : J → Equiv.Perm I) (H : J → GeneralLinearGroup I L)
local notation "Gs" => (fun _ : J => specialScheme L I)
local notation "c" => TypeAFramePolynomialConjugationR9.inner J I L p step graph perm s H
local notation "Phi" => schemeWord L J I p s step graph perm c

/-- Actual product projections followed by the represented SL point dictionary. -/
def matrixTuple (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (∏ᶜ Gs).X) :
    J → GeneralLinearGroup I A := fun j =>
  SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I A
    (x ≫ (Pi.π Gs j).hom.hom))

theorem point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (∏ᶜ Gs).X) :
    matrixTuple L J I A (x ≫ (Phi).hom.hom) =
      TypeAFramePolynomialConjugationR9.polynomial J I L p step graph perm s H A
        (matrixTuple L J I A x) := by
  funext j
  have hp : (Phi).hom.hom ≫ (Pi.π Gs j).hom.hom =
      (Pi.π Gs (s j)).hom.hom ≫
        (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p
          (step j) (graph j) (perm j) (c j)).hom.hom :=
    congrArg (fun f => f.hom.hom)
      (groupMap_projection L J Gs Gs s
        (fun j => SpecialLinearCorrectedPrimeSchemeR8.morphism L I p
          (step j) (graph j) (perm j) (c j)) j)
  change SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I A
    ((x ≫ (Phi).hom.hom) ≫ (Pi.π Gs j).hom.hom)) = _
  rw [Category.assoc, hp, ← Category.assoc,
    SpecialLinearCorrectedPrimeSchemeR8.point_toGL] <;> rfl

theorem iterate_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (∏ᶜ Gs).X) (m : ℕ) :
    matrixTuple L J I A (x ≫ (Phi ^ m).hom.hom) =
      (TypeAFramePolynomialConjugationR9.polynomial J I L p step graph perm s H A)^[m]
        (matrixTuple L J I A x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', End.mul_def]
    change matrixTuple L J I A ((x ≫ (Phi ^ m).hom.hom) ≫ (Phi).hom.hom) = _
    rw [point, ih, Function.iterate_succ_apply']

end Feit.TypeAProductPolynomialPointsR11
