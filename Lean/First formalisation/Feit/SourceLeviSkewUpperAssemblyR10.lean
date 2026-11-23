import Feit.SourceLeviSkewAssemblyR9

/-! Work-only adapter for the exact final upper-value conversion. The actual
upper equivalence and its literal point formula are explicit parameters, so
the composition with the lower inclusion is proved before a concrete source
telescope is substituted. No power, commutation or inclusion premise is added
to the underlying assembly. This draft has not been compiled. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviSkewUpperAssemblyR10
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

include hsigma hpsi hF hpower hcomm hpoint hupper in
theorem assemble_with_upper :
    psiM^(m+1)=FM ≫ sigmaM.hom ∧ sigmaM.hom ≫ psiM=psiM ≫ sigmaM.hom ∧
    ∃eM : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L
      (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
        (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
        (HomogeneousQuotientSkewWordR8.ambientStep L m M sigmaM psiM)),
      (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val) ∧
      (∀q,(e0 (eM.symm q)).val=
        GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
      (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
        (eG (incl g)).val) := by
  obtain ⟨hp,hc,eM,hval,hinv,hinc⟩ :=
    SourceLeviSkewAssemblyR9.assemble L N M0 M G j sigmaM sigmaG psiM FM psiG FG
      hsigma hpsi hF m hpower hcomm e0 eta incl hpoint
  exact ⟨hp,hc,eM,hval,hinv,fun g => (hinc g).trans (hupper (incl g)).symm⟩

end Feit.SourceLeviSkewUpperAssemblyR10
