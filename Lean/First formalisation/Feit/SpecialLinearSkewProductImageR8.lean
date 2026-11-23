import Feit.AffineFiniteProductInjectionR8
import Feit.SpecialLinearSkewStrictFamilyR8
import Feit.CategoricalSkewRotationR8
import Feit.HomogeneousQuotientSkewWordR8
import Feit.GroupSchemeFrobeniusImageR8

/-! The actual constant product image of the corrected prime word. The
head inclusion is j1 followed by sigma inverse; all other inclusions are
j1. The transition is the product of the genuine first transitions followed
by backward rotation. Tensor-coordinate injectivity proves its full image.
The initial conjugator C0 remains arbitrary and literal throughout. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSkewProductImageR8
local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of K)))) where
  out _ := inferInstance
open SpecialLinearSkewStrictFamilyR8 CyclicEndomorphismFixedR8
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
private theorem productMap_appTop_injective (K : Type) [Field K]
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
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (e : Equiv.Perm I) (Y C0 : GeneralLinearGroup I L)
local notation "G" => SpecialLinearStrictAlgebraicR8.ambientGroup L I
local notation "U0" => group L I w b e 0
local notation "U1" => group L I w b e 1
local notation "j0" => inclusion L I p w k b e Y C0 0
local notation "j1" => inclusion L I p w k b e Y C0 1
local notation "s" => transition L I p w k b e 0
local notation "psi" => SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y
variable (r : ℕ) (sigma : Aut (SpecialLinearStrictAlgebraicR8.ambientGroup L I))

def sourceInclusion : product U0 (r+1) ⟶ product G (r+1) :=
  productMap j0 (r+1)

def targetFactor : (i : Fin (r+1)) → U1 ⟶ G :=
  Fin.cases (j1 ≫ sigma.inv) (fun _ => j1)

def targetInclusion : product U1 (r+1) ⟶ product G (r+1) :=
  HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1))
    (fun _=>G) (fun _=>U1) (targetFactor L I p w k b e Y C0 r sigma)

def productTransition : product U0 (r+1) ⟶ product U1 (r+1) :=
  productMap s (r+1) ≫ (CategoricalSkewRotationR8.rotation U1 (1:Aut U1) r).inv

theorem transition_groupMap :
    productTransition L I p w k b e r =
      HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (r+1))
        (fun _=>U0) (fun _=>U1) (HomogeneousQuotientSkewWordR8.predecessor r) (fun _=>s) := by
  have hOne : (1 : Aut U1).inv=𝟙 U1 := rfl
  apply Pi.hom_ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [productTransition,CategoricalSkewRotationR8.rotation,
      CategoricalSkewRotationR8.backward,productMap,
      HomogeneousQuotientProductNaturalityR8.groupMap,
      HomogeneousQuotientSkewWordR8.predecessor,Category.assoc,hOne]
  · simp [productTransition,CategoricalSkewRotationR8.rotation,
      CategoricalSkewRotationR8.backward,productMap,
      HomogeneousQuotientProductNaturalityR8.groupMap,
      HomogeneousQuotientSkewWordR8.predecessor,Category.assoc,hOne]

theorem transition_square :
    sourceInclusion L I p w k b e Y C0 r ≫ skewEnd G sigma psi (r+1)=
      productTransition L I p w k b e r ≫
        targetInclusion L I p w k b e Y C0 r sigma := by
  have hs (d : Fin (r+1)) :
      j0 ≫ HomogeneousQuotientSkewWordR8.ambientStep L r G sigma psi d =
        s ≫ targetFactor L I p w k b e Y C0 r sigma d := by
    refine Fin.cases ?_ (fun _=>?_) d
    · simpa only [HomogeneousQuotientSkewWordR8.ambientStep,targetFactor,
        Fin.cases_zero,Category.assoc] using
        congrArg (fun a=>a ≫ sigma.inv)
          (SpecialLinearSkewStrictFamilyR8.transition_square L I p w k b e Y C0 0)
    · exact SpecialLinearSkewStrictFamilyR8.transition_square L I p w k b e Y C0 0
  rw [transition_groupMap]
  simpa only [sourceInclusion,targetInclusion,productMap,
    HomogeneousQuotientSkewWordR8.groupMap_eq_skew,
    HomogeneousQuotientFiniteProductR8.inclusion] using
    HomogeneousQuotientProductNaturalityR8.inclusion_square L (Fin (r+1))
    (fun _=>G) (fun _=>U0) (fun _=>G) (fun _=>U1)
    (fun _=>j0) (targetFactor L I p w k b e Y C0 r sigma)
    (HomogeneousQuotientSkewWordR8.predecessor r)
    (HomogeneousQuotientSkewWordR8.ambientStep L r G sigma psi)
    (fun _=>s) hs

theorem diagonal_appTop_injective :
    Function.Injective (productMap s (r+1)).hom.hom.left.appTop := by
  let A : (CommAlgCat L)ᵒᵖ := op (CommAlgCat.of L
    (SpecialLinearStrictCoordinateR6.KernelRing L I w))
  let B : (CommAlgCat L)ᵒᵖ := op (CommAlgCat.of L
    (SpecialLinearStrictCoordinateR6.KernelRing L I
      (SpecialLinearStrictPolynomialR8.targetWeight I w b e)))
  let f : A ⟶ B := (CommAlgCat.ofHom
    (SpecialLinearStrictCoordinateWordR8.pullback L I p w k b e)).op
  have hf : Function.Injective f.unop.hom :=
    SpecialLinearStrictCoordinateWordR8.pullback_injective L I p w k b e
  have hOver : Function.Injective
      (CategoryTheory.Limits.Pi.map (fun _ : Fin (r+1)=>(s).hom.hom)).left.appTop :=
    AffineFiniteProductInjectionR8.specProduct_appTop_injective L (Fin (r+1))
      (fun _=>A) (fun _=>B) (fun _=>f) (fun _=>hf)
  exact productMap_appTop_injective L U0 U1 s (r+1) hOver

theorem transition_appTop_injective :
    Function.Injective (productTransition L I p w k b e r).hom.hom.left.appTop := by
  let E := CategoricalSkewRotationR8.rotation U1 (1:Aut U1) r
  letI : IsIso E.inv.hom.hom.left := by
    change IsIso (((Grp.forget (Over (Spec (CommRingCat.of L)))) ⋙ Over.forget _).mapIso E).inv
    infer_instance
  exact (diagonal_appTop_injective L I p w k b e r).comp
    (ConcreteCategory.bijective_of_isIso E.inv.hom.hom.left.appTop).1

theorem target_closed :
    IsClosedImmersion (targetInclusion L I p w k b e Y C0 r sigma).hom.hom.left := by
  apply GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion
  intro i
  letI := inclusion_closed L I p w k b e Y C0 1
  refine Fin.cases ?_ (fun j=>?_) i
  · change IsClosedImmersion ((j1).hom.hom.left ≫ sigma.inv.hom.hom.left)
    infer_instance
  · exact inclusion_closed L I p w k b e Y C0 1

theorem image_kernel :
    ((sourceInclusion L I p w k b e Y C0 r).hom.hom.left ≫
      (skewEnd G sigma psi (r+1)).hom.hom.left).ker =
        (targetInclusion L I p w k b e Y C0 r sigma).hom.hom.left.ker := by
  letI := GroupSchemeFiniteProductGeometryR8.isAffine L (Fin (r+1)) (fun _=>G)
    (fun _=>SpecialLinearStrictAlgebraicR8.ambient_isAffine L I)
  have hs := congrArg (fun a : product U0 (r+1) ⟶ product G (r+1)=>a.hom.hom.left)
    (transition_square L I p w k b e Y C0 r sigma)
  change (sourceInclusion L I p w k b e Y C0 r).hom.hom.left ≫
    (skewEnd G sigma psi (r+1)).hom.hom.left =
      (productTransition L I p w k b e r).hom.hom.left ≫
        (targetInclusion L I p w k b e Y C0 r sigma).hom.hom.left at hs
  rw [hs]
  exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective _ _
    (transition_appTop_injective L I p w k b e r)

def imageIso :
    ((sourceInclusion L I p w k b e Y C0 r).hom.hom.left ≫
      (skewEnd G sigma psi (r+1)).hom.hom.left).image ≅ (product U1 (r+1)).X.left := by
  letI := target_closed L I p w k b e Y C0 r sigma
  exact eqToIso (congrArg (fun J=>J.subscheme) (image_kernel L I p w k b e Y C0 r sigma)) ≪≫
    (asIso (targetInclusion L I p w k b e Y C0 r sigma).hom.hom.left.toImage).symm

variable (sigma0 : Aut (group L I w b e 0))
  (hsigma0 : inclusion L I p w k b e Y C0 0 ≫ sigma.hom=
    sigma0.hom ≫ inclusion L I p w k b e Y C0 0)
  (hcomm : sigma.hom ≫ SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y=
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y ≫ sigma.hom)

def firstImageAutomorphism : Aut U1 := by
  letI := inclusion_closed L I p w k b e Y C0 1
  have hImage : (j0 ≫ psi).hom.hom.left.ker=(j1).hom.hom.left.ker := by
    have h := SpecialLinearSkewStrictFamilyR8.image_kernel L I p w k b e Y C0 1
    rw [pow_one] at h
    change ((j0).hom.hom.left ≫ (psi).hom.hom.left).ker=(j1).hom.hom.left.ker at h
    change ((j0).hom.hom.left ≫ (psi).hom.hom.left).ker=(j1).hom.hom.left.ker
    exact h
  exact GroupSchemeFrobeniusImageR8.automorphism L j0 j1 psi hImage
    sigma sigma0 hsigma0 hcomm

theorem firstImageAutomorphism_square :
    j1 ≫ sigma.hom=
      (firstImageAutomorphism L I p w k b e Y C0 sigma sigma0 hsigma0 hcomm).hom ≫ j1 := by
  letI := inclusion_closed L I p w k b e Y C0 1
  exact GroupSchemeFrobeniusImageR8.automorphism_square L j0 j1 psi _
    sigma sigma0 hsigma0 hcomm

theorem head_square :
    j1 ≫ sigma.inv=
      (firstImageAutomorphism L I p w k b e Y C0 sigma sigma0 hsigma0 hcomm).inv ≫ j1 :=
  SkewEndomorphismNaturalityR8.inverse_square j1 _ sigma
    (firstImageAutomorphism_square L I p w k b e Y C0 sigma sigma0 hsigma0 hcomm)

end Feit.SpecialLinearSkewProductImageR8
