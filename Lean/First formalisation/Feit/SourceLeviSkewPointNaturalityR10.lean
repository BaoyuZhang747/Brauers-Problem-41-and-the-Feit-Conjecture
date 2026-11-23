import Feit.SourceLeviSkewAssemblyR9

/-! Point-tuple naturality at abstract carriers. These equations let a
concrete inclusion law consume an already proved forward-value formula. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviSkewPointNaturalityR10
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
variable (L : Type) [Field L]
  (M G : Grp (Over (Spec (CommRingCat.of L)))) (j : M ⟶ G)
  (psiM : End M) (psiG : End G) (hpsi : j ≫ psiG=psiM ≫ j) (m : ℕ)

include hpsi in
theorem pointTuple_natural (u : AlgebraicSchemeActionR8.base L ⟶ M.X) :
    HomogeneousSkewLangTranslationR8.pointTuple L m M psiM u ≫
      (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
    HomogeneousSkewLangTranslationR8.pointTuple L m G psiG (u ≫ j.hom.hom) := by
  change (u ≫ (CyclicEndomorphismFixedR8.diagonal M psiM (m+1)).hom.hom) ≫
    (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
    (u ≫ j.hom.hom) ≫ (CyclicEndomorphismFixedR8.diagonal G psiG (m+1)).hom.hom
  rw [Category.assoc,Category.assoc]
  exact congrArg (fun a : M ⟶ CyclicEndomorphismFixedR8.product G (m+1)=>u ≫ a.hom.hom)
    (SkewEndomorphismNaturalityR8.diagonal_natural j psiM psiG hpsi (m+1))

include hpsi in
theorem inclusion_of_value
    (q : AlgebraicSchemeActionR8.base L ⟶ (CyclicEndomorphismFixedR8.product M (m+1)).X)
    (u : AlgebraicSchemeActionR8.base L ⟶ M.X)
    (v : AlgebraicSchemeActionR8.base L ⟶ G.X)
    (w : AlgebraicSchemeActionR8.base L ⟶ (CyclicEndomorphismFixedR8.product G (m+1)).X)
    (hq : q=HomogeneousSkewLangTranslationR8.pointTuple L m M psiM u)
    (hu : u ≫ j.hom.hom=v)
    (hw : w=HomogeneousSkewLangTranslationR8.pointTuple L m G psiG v) :
    q ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=w := by
  rw [hq,pointTuple_natural L M G j psiM psiG hpsi m,hu]
  exact hw.symm

end Feit.SourceLeviSkewPointNaturalityR10
