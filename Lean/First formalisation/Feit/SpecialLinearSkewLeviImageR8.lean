import Feit.SpecialLinearLeviPrimeImageR8
import Feit.AffineFiniteProductInjectionR8
import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.CategoricalSkewRotationR8
import Feit.SpecialLinearStrictAlgebraicR8

/-! The full constant-product schematic image of an actual
corrected prime word on the SAME conjugated Levi. The only generic action
square is for a literal lower automorphism; original source consumers
will discharge it with the existing B00 Levi action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSkewLeviImageR8
local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance
open CyclicEndomorphismFixedR8 SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
theorem productMap_appTop_injective (K : Type) [Field K]
    (M N : Grp (Over (Spec (CommRingCat.of K)))) (f : M ⟶ N) (m : ℕ)
    (hOver : Function.Injective
      (CategoryTheory.Limits.Pi.map (fun _ : Fin m=>f.hom.hom)).left.appTop) :
    Function.Injective (productMap f m).hom.hom.left.appTop := by
  let E0 := GroupSchemeFiniteProductGeometryR8.overIso K (Fin m) (fun _=>M)
  let E1 := GroupSchemeFiniteProductGeometryR8.overIso K (Fin m) (fun _=>N)
  have hs : (productMap f m).hom.hom ≫ E1.hom =
      E0.hom ≫ CategoryTheory.Limits.Pi.map (fun _ : Fin m=>f.hom.hom) :=
    GroupSchemeFiniteProductGeometryR8.inclusion_comparison K (Fin m)
      (fun _=>N) (fun _=>M) (fun _=>f)
  have he : (productMap f m).hom.hom =
      E0.hom ≫ CategoryTheory.Limits.Pi.map (fun _ : Fin m=>f.hom.hom) ≫ E1.inv := by
    rw [←Category.assoc,←hs]
    simp only [Category.assoc,E1.hom_inv_id,Category.comp_id]
  letI : IsIso E0.hom.left := by
    change IsIso ((Over.forget _).mapIso E0).hom
    infer_instance
  letI : IsIso E1.inv.left := by
    change IsIso ((Over.forget _).mapIso E1).inv
    infer_instance
  have he' := congrArg (fun a=>a.left) he
  change (productMap f m).hom.hom.left = E0.hom.left ≫
    (CategoryTheory.Limits.Pi.map (fun _ : Fin m=>f.hom.hom)).left ≫ E1.inv.left at he'
  rw [he']
  exact (ConcreteCategory.bijective_of_isIso E0.hom.left.appTop).1.comp
    (hOver.comp (ConcreteCategory.bijective_of_isIso E1.inv.left.appTop).1)


variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (b : Bool) (v : Equiv.Perm I)
  (hv : ∀ i j,w (v i)=w (v j) ↔ w i=w j)
  (D : GeneralLinearGroup I L)
  (hD : D∈GeneralLinearWeightCentralizerR6.centralizer I w L)
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
  (e : Equiv.Perm I) (Y C : GeneralLinearGroup I L)
  (hC : Y*MatrixPermutationConjugationR3.permutationUnit L e*
    StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b C=
      C*D*MatrixPermutationConjugationR3.permutationUnit L v)
  (i₀ : I)
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L I w
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C
local notation "lower" => SpecialLinearLeviPrimeWordR8.lowerWord L I p k b e v Y C D hC w hD hv
local notation "psi" => SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y

include i₀ in
theorem diagonal_appTop_injective (r : ℕ) :
    Function.Injective (productMap lower (r+1)).hom.hom.left.appTop := by
  let A : (CommAlgCat L)ᵒᵖ := op (CommAlgCat.of L
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w))
  let f : A ⟶ A := (CommAlgCat.ofHom
    (SpecialLinearLeviPrimeImageR8.wordPullback L I w b v hv D hD p k)).op
  have hf : Function.Injective f.unop.hom :=
    SpecialLinearLeviPrimeImageR8.wordPullback_injective L I w b v hv D hD p k i₀
  have hUnder : (lower).hom.hom=(algSpec (CommRingCat.of L)).map f := by
    apply Over.OverMorphism.ext
    exact SpecialLinearLeviPrimeImageR8.lowerWord_underlying L I w b v hv D hD p k e Y C hC
  apply productMap_appTop_injective L M M lower (r+1)
  rw [hUnder]
  exact AffineFiniteProductInjectionR8.specProduct_appTop_injective L (Fin (r+1))
    (fun _=>A) (fun _=>A) (fun _=>f) (fun _=>hf)

variable (r : ℕ)
  (sigma : Aut (SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)))
  (sigmaM : Aut (SpecialLinearCentralizerSchemeR6.specialGroup L I w))
  (hsigma : SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C ≫ sigma.hom=
    sigmaM.hom ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C)

include i₀ in
theorem skew_appTop_injective :
    Function.Injective (skewEnd M sigmaM lower (r+1)).hom.hom.left.appTop := by
  let E := CategoricalSkewRotationR8.rotation M sigmaM r
  letI : IsIso E.inv.hom.hom.left := by
    change IsIso (((Grp.forget (Over (Spec (CommRingCat.of L)))) ⋙ Over.forget _).mapIso E).inv
    infer_instance
  rw [CategoricalSkewRotationR8.skew_factor]
  exact (diagonal_appTop_injective L I w b v hv D hD p k e Y C hC i₀ r).comp
    (ConcreteCategory.bijective_of_isIso E.inv.hom.hom.left.appTop).1

include hsigma in
theorem product_square :
    productMap j (r+1) ≫ skewEnd G sigma psi (r+1)=
      skewEnd M sigmaM lower (r+1) ≫ productMap j (r+1) :=
  productMap_skew j sigmaM sigma lower psi hsigma
    (SpecialLinearLeviPrimeWordR8.lowerWord_square L I p k b e v Y C D hC w hD hv).symm (r+1)

include hC hD hv i₀ hsigma in
theorem image_kernel :
    ((productMap j (r+1)).hom.hom.left ≫
      (skewEnd G sigma psi (r+1)).hom.hom.left).ker=
      (productMap j (r+1)).hom.hom.left.ker := by
  letI := GroupSchemeFiniteProductGeometryR8.isAffine L (Fin (r+1)) (fun _=>G)
    (fun _=>SpecialLinearStrictAlgebraicR8.ambient_isAffine L I)
  have hs := congrArg (fun a : product M (r+1) ⟶ product G (r+1)=>a.hom.hom.left)
    (product_square L I w b v hv D hD p k e Y C hC r sigma sigmaM hsigma)
  change (productMap j (r+1)).hom.hom.left ≫ (skewEnd G sigma psi (r+1)).hom.hom.left=
    (skewEnd M sigmaM lower (r+1)).hom.hom.left ≫ (productMap j (r+1)).hom.hom.left at hs
  rw [hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (skew_appTop_injective L I w b v hv D hD p k e Y C hC i₀ r sigmaM)

end Feit.SpecialLinearSkewLeviImageR8
