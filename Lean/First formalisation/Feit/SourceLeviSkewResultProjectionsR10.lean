import Feit.SourceLeviSkewNamedResultR10

/-! Exact consequences of the complete named lower result. One chosen
equivalence is shared by the forward, inverse and upper-inclusion formulas.
The named result still contains every original clause; only its abstract
elimination is performed here, before concrete source objects are inserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviSkewResultProjectionsR10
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
  (psiM FM : End M) (psiG : End G) (m : ℕ)
  (e0 : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L FM)
  (incl : M0 →* N)
  (eG : N ≃* GroupSchemeFixedPointActionR8.fixedPoints L
    (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
      (fun _=>G) (fun _=>G) (HomogeneousQuotientSkewWordR8.predecessor m)
      (HomogeneousQuotientSkewWordR8.ambientStep L m G sigmaG psiG)))
  (h : SourceLeviSkewNamedResultR10.Result
    L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG)

include h in
private theorem unpack :
    psiM^(m+1)=FM ≫ sigmaM.hom ∧ sigmaM.hom ≫ psiM=psiM ≫ sigmaM.hom ∧
    ∃eM : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L
      (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
        (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
        (HomogeneousQuotientSkewWordR8.ambientStep L m M sigmaM psiM)),
      (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val) ∧
      (∀q,(e0 (eM.symm q)).val=
        GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
      (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
        (eG (incl g)).val) :=
  Eq.mp (SourceLeviSkewNamedResultR10.result_eq
    L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG) h

def fixedEquiv : M0 ≃* GroupSchemeFixedPointActionR8.fixedPoints L
    (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
      (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
      (HomogeneousQuotientSkewWordR8.ambientStep L m M sigmaM psiM)) :=
  Classical.choose (unpack L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).2.2

include h in
theorem power : psiM^(m+1)=FM ≫ sigmaM.hom :=
  (unpack L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).1

include h in
theorem commutation : sigmaM.hom ≫ psiM=psiM ≫ sigmaM.hom :=
  (unpack L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).2.1

theorem fixedEquiv_value (g : M0) :
    (fixedEquiv L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h g).val=
      HomogeneousSkewLangTranslationR8.pointTuple L m M psiM (e0 g).val :=
  (Classical.choose_spec (unpack L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).2.2).1 g

theorem fixedEquiv_inverse (q) :
    (e0 ((fixedEquiv L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).symm q)).val=
      GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val :=
  (Classical.choose_spec (unpack L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).2.2).2.1 q

theorem fixedEquiv_inclusion (g : M0) :
    (fixedEquiv L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h g).val ≫
      (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=(eG (incl g)).val :=
  (Classical.choose_spec (unpack L N M0 M G j sigmaM sigmaG psiM FM psiG m e0 incl eG h).2.2).2.2 g

end Feit.SourceLeviSkewResultProjectionsR10
