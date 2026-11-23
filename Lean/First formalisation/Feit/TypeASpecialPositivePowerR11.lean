import Feit.TypeAOrderedSpecialSchemeReturnR11
import Feit.TypeAFiniteFramedWordPeriodR9

/-! The actual corrected SL product endomorphism has a positive power
equal to a positive coefficient Frobenius morphism. The power is derived
from the finite base and actual frames, uniformly over every test algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeASpecialPositivePowerR11
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open TypeAProductSpecialPointsR10 TypeAProductPolynomialPointsR11
variable (L J I : Type) [Field L] [Fintype J] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "Gs" => (fun _ : J => specialScheme L I)

def coefficientWord (t : ℕ) : End (∏ᶜ Gs) :=
  CategoryTheory.Limits.Pi.map (fun _ : J => SpecialLinearPolynomialSchemeR8.power L I p t)

theorem coefficient_point (t : ℕ) (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (∏ᶜ Gs).X) :
    matrixTuple L J I A (x ≫ (coefficientWord L J I p t).hom.hom) =
      fun j => GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p t A)
        (matrixTuple L J I A x j) := by
  funext j
  have hp : (coefficientWord L J I p t).hom.hom ≫ (Pi.π Gs j).hom.hom =
      (Pi.π Gs j).hom.hom ≫ (SpecialLinearPolynomialSchemeR8.power L I p t).hom.hom :=
    congrArg (fun f => f.hom.hom)
      (Pi.map_π (fun _ : J => SpecialLinearPolynomialSchemeR8.power L I p t) j)
  change SpecialLinearGroup.toGL (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I A
    ((x ≫ (coefficientWord L J I p t).hom.hom) ≫ (Pi.π Gs j).hom.hom)) = _
  rw [Category.assoc, hp, ← Category.assoc, SpecialLinearPolynomialSchemeR8.power_point] <;>
    exact Units.ext rfl

variable [IsAlgClosed L] [DecidableEq J]
  (F : Type) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (k : ℕ) (hk : 0 < k) (s : Equiv.Perm J) (b : J → Bool)
  (e : J → Equiv.Perm I) (H : J → GeneralLinearGroup I L)
local notation "Phi" => TypeAProductCorrectedFixedR10.schemeWord L J I p s
  (fun _ => k) b e (TypeAFramePolynomialConjugationR9.inner J I L p (fun _ => k) b e s H)

include F hk in
theorem exists_positive_power :
    ∃ m t : ℕ, 0 < m ∧ 0 < t ∧ (Phi) ^ m = coefficientWord L J I p t := by
  obtain ⟨m,t,hm,ht,hpow⟩ :=
    TypeAFiniteFramedWordPeriodR9.exists_positive_power F L J I p k hk s b e H
  refine ⟨m,t,hm,ht,?_⟩
  letI : IsAffine (∏ᶜ Gs).X.left :=
    GroupSchemeFiniteProductGeometryR8.isAffine L J Gs (fun _ => by
      change IsAffine (Spec (CommRingCat.of
        (SpecialLinearCentralizerCoordinateR6.SpecialRing L I (fun _ => 0))))
      infer_instance)
  apply Grp.hom_ext
  apply TypeAOrderedSpecialSchemeReturnR11.affine_hom_ext L
  intro A x
  apply GroupSchemeProductNormalizerR8.underlying_hom_ext L J Gs
  intro j
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv L I A).injective
  apply SpecialLinearGroup.toGL_injective
  have hi := congrFun (iterate_point L J I p s (fun _ => k) b e H A x m) j
  have hc := congrFun (coefficient_point L J I p t A x) j
  exact hi.trans ((congrFun (hpow A (matrixTuple L J I A x)) j).trans hc.symm)

end Feit.TypeASpecialPositivePowerR11
