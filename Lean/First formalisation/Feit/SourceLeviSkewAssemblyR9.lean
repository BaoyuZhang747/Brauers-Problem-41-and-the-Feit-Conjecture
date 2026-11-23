import Feit.HomogeneousSkewFixedPointsR8
import Feit.SkewFaithfulRestrictionR8

/-! Composition of a concrete original lower fixed-group equivalence with
the skew fixed-group equivalence, through the same faithful inclusion.
The lower power and commutation equations are derived from upper equations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviSkewAssemblyR9
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
variable (L : Type) [Field L]
variable (N M0 : Type*) [Group N] [Group M0]
variable (M G : Grp (Over (Spec (CommRingCat.of L))))
  (j : M ⟶ G) [Mono j]
  (sigmaM : Aut M) (sigmaG : Aut G)
  (psiM FM : End M) (psiG FG : End G)
  (hsigma : j ≫ sigmaG.hom=sigmaM.hom ≫ j)
  (hpsi : j ≫ psiG=psiM ≫ j) (hF : j ≫ FG=FM ≫ j)
  (m : ℕ) (hpower : psiG^(m+1)=FG ≫ sigmaG.hom)
  (hcomm : sigmaG.hom ≫ psiG=psiG ≫ sigmaG.hom)
  (e0 : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L FM)
  (eta : N →* (AlgebraicSchemeActionR8.base L ⟶ G.X)) (incl : M0 →* N)
  (hpoint : ∀g,(e0 g).val ≫ j.hom.hom=eta (incl g))

include hsigma hpsi hF hpower hcomm hpoint in
theorem assemble :
    psiM^(m+1)=FM ≫ sigmaM.hom ∧ sigmaM.hom ≫ psiM=psiM ≫ sigmaM.hom ∧
    ∃eM : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L
      (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
        (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
        (HomogeneousQuotientSkewWordR8.ambientStep L m M sigmaM psiM)),
      (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val) ∧
      (∀q,(e0 (eM.symm q)).val=
        GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
      (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
        HomogeneousSkewLangTranslationR8.pointTuple L m G psiG (eta (incl g))) := by
  have hpM := SkewFaithfulRestrictionR8.lower_power j sigmaM sigmaG psiM psiG FM FG
    hsigma hpsi hF (m+1) hpower
  have hcM := SkewFaithfulRestrictionR8.lower_commute j sigmaM sigmaG psiM psiG
    hsigma hpsi hcomm
  let eM := e0.trans (HomogeneousSkewFixedPointsR8.fixedIso L m M sigmaM psiM FM hpM)
  refine ⟨hpM,hcM,eM,?_,?_,?_⟩
  · intro g
    rfl
  · intro q
    change (e0 (e0.symm ((HomogeneousSkewFixedPointsR8.fixedIso L m M sigmaM psiM FM hpM).symm q))).val=_
    rw [MulEquiv.apply_symm_apply]
    rfl
  · intro g
    change HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val ≫
      (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=_
    calc
      _ = HomogeneousSkewLangTranslationR8.pointTuple L m G psiG ((e0 g).val ≫ j.hom.hom) := by
        change ((e0 g).val ≫ (CyclicEndomorphismFixedR8.diagonal M psiM (m+1)).hom.hom) ≫
          (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
          ((e0 g).val ≫ j.hom.hom) ≫ (CyclicEndomorphismFixedR8.diagonal G psiG (m+1)).hom.hom
        rw [Category.assoc,Category.assoc]
        exact congrArg (fun a : M ⟶ CyclicEndomorphismFixedR8.product G (m+1)=>(e0 g).val ≫ a.hom.hom)
          (SkewEndomorphismNaturalityR8.diagonal_natural j psiM psiG hpsi (m+1))
      _ = _ := by rw [hpoint]
end Feit.SourceLeviSkewAssemblyR9
