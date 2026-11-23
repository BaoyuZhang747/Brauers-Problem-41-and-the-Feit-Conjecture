import Feit.EvenDOriginalDLVarietyR57
import Feit.GroupSchemeImageNormalizerR8

/-! Construct the original Levi action on the SAME radical from the existing
all-test-scheme normality in ParabolicData.radical. Closed immersion gives
unique lifts, their group laws, inverses and coherence. No supplied radical
automorphism or normalization square remains in this constructor. Original
parabolic/finite-group interpretation, graph action and BDR inputs remain
separate. This is not a construction of a new radical or parabolic. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalLeviRadicalActionR57
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GeneralReductiveDLSourceR57 EvenDOriginalDLVarietyR57
open HomogeneousQuotientTranslationsR8

local instance overFiniteLimits (K : Type) [Field K] :
    HasFiniteLimits (Over (Spec (CommRingCat.of K))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

section Restriction
variable {K : Type} [Field K]
  {U P : Grp (Over (Spec (CommRingCat.of K)))}
  (i : U ⟶ P) (hi : IsClosedImmersion i.hom.hom.left)
  (hn : NormalIn i)

private def conjugateLift (b : base K ⟶ P.X) : U.X ⟶ U.X :=
  Classical.choose (hn U.X (baseMap K U.X ≫ b) (𝟙 U.X))

private theorem conjugateLift_fac (b : base K ⟶ P.X) :
    conjugateLift i hn b ≫ i.hom.hom =
      (i ≫ (GroupSchemeImageNormalizerR8.innerHom K P b).hom).hom.hom := by
  have h := Classical.choose_spec (hn U.X (baseMap K U.X ≫ b) (𝟙 U.X))
  simp only [Category.id_comp] at h
  exact h.trans (GroupSchemeImageNormalizerR8.inner_point K P b U.X i.hom.hom).symm

private def conjugateHom (b : base K ⟶ P.X) : U ⟶ U := by
  letI := hi
  letI : Mono i.hom.hom := GroupSchemeImageAutomorphismR8.inclusion_mono_over K i
  letI : IsMonHom (conjugateLift i hn b) := by
    constructor
    · apply (cancel_mono i.hom.hom).mp
      rw [Category.assoc, conjugateLift_fac, IsMonHom.one_hom, IsMonHom.one_hom]
    · apply (cancel_mono i.hom.hom).mp
      rw [Category.assoc, conjugateLift_fac, IsMonHom.mul_hom,
        Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
        tensorHom_comp_tensorHom, conjugateLift_fac]
  exact Grp.homMk (conjugateLift i hn b)

private theorem conjugateHom_fac (b : base K ⟶ P.X) :
    conjugateHom i hi hn b ≫ i = i ≫ (GroupSchemeImageNormalizerR8.innerHom K P b).hom := by
  apply Grp.hom_ext
  exact conjugateLift_fac i hn b

private theorem conjugateHom_inverse (b : base K ⟶ P.X) :
    conjugateHom i hi hn b ≫ conjugateHom i hi hn b⁻¹ = 𝟙 U := by
  letI := hi
  letI : Mono i := GroupSchemeImageAutomorphismR8.inclusion_mono K i
  apply (cancel_mono i).mp
  rw [Category.assoc, conjugateHom_fac, ← Category.assoc, conjugateHom_fac,
    Category.assoc, map_inv]
  let a : P ≅ P := GroupSchemeImageNormalizerR8.innerHom K P b
  change i ≫ (a.hom ≫ a.inv) = (𝟙 U) ≫ i
  exact (congrArg (fun f : P ⟶ P => i ≫ f) a.hom_inv_id).trans
    ((Category.comp_id i).trans (Category.id_comp i).symm)

private def conjugateAut (b : base K ⟶ P.X) : Aut U where
  hom := conjugateHom i hi hn b
  inv := conjugateHom i hi hn b⁻¹
  hom_inv_id := conjugateHom_inverse i hi hn b
  inv_hom_id := by
    simpa only [inv_inv] using conjugateHom_inverse i hi hn b⁻¹

include hi hn in
private theorem inner_normalizes (b : base K ⟶ P.X) :
    GroupSchemeImageNormalizerR8.innerHom K P b ∈
      SchemeAutomorphismNormalizerR8.normalizer i :=
  ⟨conjugateAut i hi hn b, (conjugateHom_fac i hi hn b).symm⟩

private def normalAction : (base K ⟶ P.X) →* Aut U := by
  letI := hi
  letI : Mono i := GroupSchemeImageAutomorphismR8.inclusion_mono K i
  exact SchemeAutomorphismRestrictionR8.action i
    (GroupSchemeImageNormalizerR8.innerHom K P) (inner_normalizes i hi hn)

private theorem normalAction_square (b : base K ⟶ P.X) :
    i ≫ (GroupSchemeImageNormalizerR8.innerHom K P b).hom =
      (normalAction i hi hn b).hom ≫ i := by
  letI := hi
  letI : Mono i := GroupSchemeImageAutomorphismR8.inclusion_mono K i
  exact SchemeAutomorphismRestrictionR8.action_square i
    (GroupSchemeImageNormalizerR8.innerHom K P) (inner_normalizes i hi hn) b
end Restriction

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  (D : EvenDTrialityVaryingImagesR55.Data K) (sigma : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement K)
  (E : ParabolicData (F := F) D sigma hQuotient)

private def leviPoint : fixedPoints K E.sigmaM →* (base K ⟶ E.P.X) where
  toFun m := m.val ≫ E.iM.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' m n := MonObj.mul_comp m.val n.val _

/-- The original rational Levi gives a coherent group action on its actual radical. -/
def leviRadical : fixedPoints K E.sigmaM →* Aut D.U :=
  (normalAction E.iU E.radical.1 E.radical.2.2.2.1).comp (leviPoint D sigma hQuotient E)

/-- The normalization square uses the literal original ambient inclusion. -/
theorem leviRadical_normalizes (m : fixedPoints K E.sigmaM) :
    Normalizes K (i := D.i) (m.val ≫ (E.iM ≫ E.iP).hom.hom)
      (leviRadical D sigma hQuotient E m).hom := by
  apply (GroupSchemeImageNormalizerR8.normalizes_iff_square K D.i _ _).mpr
  have hu := normalAction_square E.iU E.radical.1 E.radical.2.2.2.1
    (leviPoint D sigma hQuotient E m)
  change E.iU ≫ (GroupSchemeImageNormalizerR8.innerHom K E.P
    (m.val ≫ E.iM.hom.hom)).hom =
      (leviRadical D sigma hQuotient E m).hom ≫ E.iU at hu
  have hp : (GroupSchemeImageNormalizerR8.innerHom K E.P
      (m.val ≫ E.iM.hom.hom)).hom ≫ E.iP =
      E.iP ≫ (GroupSchemeImageNormalizerR8.innerHom K D.G
        (m.val ≫ (E.iM ≫ E.iP).hom.hom)).hom := by
    simpa only [Category.assoc, Grp.comp_hom_hom] using
      GroupSchemeImageNormalizerR8.inner_natural K E.iP (m.val ≫ E.iM.hom.hom)
  rw [← E.factor, Category.assoc, ← hp, ← Category.assoc, hu, Category.assoc]

/-- Any formerly supplied radical automorphism with this same square is
the constructed one. Equality follows from the actual closed inclusion. -/
theorem leviRadical_unique (m : fixedPoints K E.sigmaM) (c : Aut D.U)
    (hc : Normalizes K (i := D.i) (m.val ≫ (E.iM ≫ E.iP).hom.hom) c.hom) :
    c = leviRadical D sigma hQuotient E m := by
  letI := D.hi
  letI : Mono D.i := GroupSchemeImageAutomorphismR8.inclusion_mono K D.i
  apply Iso.ext
  apply (cancel_mono D.i).mp
  exact ((GroupSchemeImageNormalizerR8.normalizes_iff_square K D.i _ c).mp hc).symm.trans
    ((GroupSchemeImageNormalizerR8.normalizes_iff_square K D.i _ _).mp
      (leviRadical_normalizes D sigma hQuotient E m))

end Feit.EvenDOriginalLeviRadicalActionR57
