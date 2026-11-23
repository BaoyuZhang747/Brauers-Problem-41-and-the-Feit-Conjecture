import Feit.TrialityOriginalChosenSchemeR51
import Feit.TrialityOriginalCountedRadicalR50

/-! The counted original parabolic selects the actual stable radical used
for primitive scheme data. The universal quotient geometry contains only
the image and homogeneous quotients/locus, never the desired finite action
or SchemeData. Ambient and rational-point equations use the same original
normal and lower primary preimages throughout. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalCountedSchemeR51
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousLangFiberR8 E6O7AlgebraicSeriesPairR45
open TrialityOriginalChosenSchemeR51 TrialityOriginalPrimarySchemeSourceR50
open TrialityCoprimeOriginalComplementR45

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- Primitive homogeneous quotient data for one radical and its actual image.
There is no finite-group action, character, trace, source or extension field. -/
structure QuotientGeometry (G U : Grp (Over (Spec (CommRingCat.of k))))
    (i : U ⟶ G) (F : End G) where
  V : Grp (Over (Spec (CommRingCat.of k)))
  j : V ⟶ G
  closed : IsClosedImmersion j.hom.hom.left
  image_kernel : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker
  Q : QuotientData k G U i
  R : QuotientData k G V j
  W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j)
  orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient
  orbit_square : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap
  finiteType : letI := closed
    LocallyOfFiniteType (locus k Q R F
      (imageStep k i F j image_kernel) (imageStep_square k i F j image_kernel) orbit).hom
  quasiCompact : letI := closed
    QuasiCompact (locus k Q R F
      (imageStep k i F j image_kernel) (imageStep_square k i F j image_kernel) orbit).hom
  closedDiagonal : letI := closed
    IsClosedImmersion (pullback.diagonal (locus k Q R F
      (imageStep k i F j image_kernel) (imageStep_square k i F j image_kernel) orbit).hom)

def fromChosenQuotients
    {A X : Type} [Group A] (N B : Subgroup A) [N.Normal] [MulAction B X]
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (D : LeviImages k G (X := X)) (ambient : B →* Aut G)
    (himage : ∀ b y, (D.inclusion (b • y)).hom.hom.left.ker =
      (D.inclusion y ≫ (ambient b).hom).hom.hom.left.ker)
    (x : X) (hx : ∀ b : B, b • x = x)
    (F : End G) (hcomm : ∀ b, (ambient b).hom ≫ F = F ≫ (ambient b).hom)
    (q : QuotientGeometry k G (D.group x) (D.inclusion x) F)
    (point : N →* (base k ⟶ G.X))
    (hcov : ∀ b n, point n ≫ (ambient b).hom.hom.hom =
      point (SkewLeviFiberProduct.action N B b n))
    (hfixed : ∀ n, point n ≫ F.hom.hom = point n)
    (hinner : ∀ m : (N ⊓ B : Subgroup A),
      (ambient (Subgroup.inclusion inf_le_right m)).hom.hom.hom =
        SchemeGroupTranslationsR8.translate k G
          (point (Subgroup.inclusion inf_le_left m))
          (point (Subgroup.inclusion inf_le_left m))) : SchemeData k N B := by
  letI := q.closed
  exact originalChosenScheme k N B G D ambient himage x hx F hcomm q.j q.image_kernel
    q.Q q.R q.W q.orbit q.orbit_square q.finiteType q.quasiCompact q.closedDiagonal
    point hcov hfixed hinner

theorem original_counted_scheme
    {A : Type} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] (E3 : Subgroup (A ⧸ N))
    (hcover : N ⊔ H = ⊤) (a f : ℕ) (hcard : Nat.card E3 = 3^a)
    {P Rad : Type} [Finite P] [MulAction (actualLower N H E3) P]
    [MulAction (actualLower N H E3) Rad]
    (hcount : Nat.card P = 32^f ∨ Nat.card P = 2^f)
    {Gpoints : Type} [Group Gpoints]
    (parabolic : P → Subgroup Gpoints) (hfaithful : Function.Injective parabolic)
    (iota : (actualNormal N E3).subgroupOf (actualLower N H E3) →* Gpoints)
    (hcontains : ∀ (x : P) l, iota l ∈ parabolic x)
    (hinnerParabolic : ∀ (l : (actualNormal N E3).subgroupOf (actualLower N H E3)) (x : P),
      parabolic ((l : actualLower N H E3) • x) =
        (parabolic x).map (MulAut.conj (iota l)).toMonoidHom)
    (radical : P → Rad)
    (hradical : ∀ (u : actualLower N H E3) x, radical (u • x) = u • radical x)
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (D : LeviImages k G (X := Rad)) (ambient : actualLower N H E3 →* Aut G)
    (himage : ∀ b y, (D.inclusion (b • y)).hom.hom.left.ker =
      (D.inclusion y ≫ (ambient b).hom).hom.hom.left.ker)
    (F : End G) (hcomm : ∀ b, (ambient b).hom ≫ F = F ≫ (ambient b).hom)
    (quotients : ∀ y : Rad, QuotientGeometry k G (D.group y) (D.inclusion y) F)
    (point : actualNormal N E3 →* (base k ⟶ G.X))
    (hcov : ∀ b n, point n ≫ (ambient b).hom.hom.hom =
      point (SkewLeviFiberProduct.action (actualNormal N E3) (actualLower N H E3) b n))
    (hfixed : ∀ n, point n ≫ F.hom.hom = point n)
    (hinner : ∀ m : (actualNormal N E3 ⊓ actualLower N H E3 : Subgroup (actualUpper N E3)),
      (ambient (Subgroup.inclusion inf_le_right m)).hom.hom.hom =
        SchemeGroupTranslationsR8.translate k G
          (point (Subgroup.inclusion inf_le_left m))
          (point (Subgroup.inclusion inf_le_left m))) :
    ∃ x : P, (∀ u : actualLower N H E3, u • x = x) ∧
      (∀ u : actualLower N H E3, u • radical x = radical x) ∧
      ∃ data : SchemeData k (actualNormal N E3) (actualLower N H E3),
        data.G = G ∧ data.U = D.group (radical x) := by
  obtain ⟨x, hx, hr⟩ := TrialityOriginalPrimaryRadicalR50.original_stable_radical
    N H E3 hcover a f hcard hcount parabolic hfaithful iota hcontains hinnerParabolic
    radical hradical
  refine ⟨x, hx, hr, fromChosenQuotients k (actualNormal N E3) (actualLower N H E3)
    G D ambient himage (radical x) hr F hcomm (quotients (radical x))
    point hcov hfixed hinner, ?_, ?_⟩ <;> rfl

#check fromChosenQuotients
set_option pp.maxSteps 20000 in
#check original_counted_scheme
end Feit.TrialityOriginalCountedSchemeR51
