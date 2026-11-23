import Feit.SourceLeviSkewUpperAssemblyR10

/-! The exact lower fixed-group conclusion is named before concrete source
objects are substituted. The equality bridge retains every clause and the
assembly uses the previously proved actual upper-equivalence composition. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviSkewNamedResultR10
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
  (eG : N ≃* GroupSchemeFixedPointActionR8.fixedPoints L
    (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
      (fun _=>G) (fun _=>G) (HomogeneousQuotientSkewWordR8.predecessor m)
      (HomogeneousQuotientSkewWordR8.ambientStep L m G sigmaG psiG)))
  (hupper : ∀g,(eG g).val=HomogeneousSkewLangTranslationR8.pointTuple L m G psiG (eta g))

def Result : Prop :=
    psiM^(m+1)=FM ≫ sigmaM.hom ∧ sigmaM.hom ≫ psiM=psiM ≫ sigmaM.hom ∧
    ∃eM : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L
      (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
        (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
        (HomogeneousQuotientSkewWordR8.ambientStep L m M sigmaM psiM)),
      (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val) ∧
      (∀q,(e0 (eM.symm q)).val=
        GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
      (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
        (eG (incl g)).val)

theorem result_eq : Result (L:=L) (N:=N) (M0:=M0) (M:=M) (G:=G) (j:=j)
      (sigmaM:=sigmaM) (sigmaG:=sigmaG) (psiM:=psiM) (FM:=FM) (psiG:=psiG)
      (m:=m) (e0:=e0) (incl:=incl) (eG:=eG) = (
    psiM^(m+1)=FM ≫ sigmaM.hom ∧ sigmaM.hom ≫ psiM=psiM ≫ sigmaM.hom ∧
    ∃eM : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L
      (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
        (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
        (HomogeneousQuotientSkewWordR8.ambientStep L m M sigmaM psiM)),
      (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val) ∧
      (∀q,(e0 (eM.symm q)).val=
        GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
      (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
        (eG (incl g)).val)) := rfl

include hsigma hpsi hF hpower hcomm hpoint hupper in
theorem assemble_result : Result (L:=L) (N:=N) (M0:=M0) (M:=M) (G:=G) (j:=j)
      (sigmaM:=sigmaM) (sigmaG:=sigmaG) (psiM:=psiM) (FM:=FM) (psiG:=psiG)
      (m:=m) (e0:=e0) (incl:=incl) (eG:=eG) := by
  exact Eq.mpr (result_eq (L:=L) (N:=N) (M0:=M0) (M:=M) (G:=G) (j:=j)
      (sigmaM:=sigmaM) (sigmaG:=sigmaG) (psiM:=psiM) (FM:=FM) (psiG:=psiG)
      (m:=m) (e0:=e0) (incl:=incl) (eG:=eG))
    (SourceLeviSkewUpperAssemblyR10.assemble_with_upper
      L N M0 M G j sigmaM sigmaG psiM FM psiG FG
      hsigma hpsi hF m hpower hcomm e0 eta incl hpoint eG hupper)

attribute [irreducible] Result
end Feit.SourceLeviSkewNamedResultR10
