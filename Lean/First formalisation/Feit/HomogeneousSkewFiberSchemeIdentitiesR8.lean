import Feit.HomogeneousSkewOriginalPointCovarianceR8
import Feit.GroupSchemeTranslationNaturalityR8
import Feit.CoprimeMultiplicitySourceGeometryR2
import Feit.SkewLeviFiberEquiv

/-! Inner and scalar actions on the original nonsplit product are derived
from the literal subgroup scheme actions. All shifted coordinates use
the actual conjugates a^i m a^-i and the same forward-power tuple.
Equality is proved through categorical product projections, not points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewFiberSchemeIdentitiesR8
open AlgebraicSchemeActionR8 GroupSchemeProductNormalizerR8
open HomogeneousSkewOriginalPointCovarianceR8 CategoricalSkewAmbientActionR8
open CoprimeMultiplicitySourceGeometryR2

section Subgroups
variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal]
  (H : Subgroup B) [H.Normal]

def intersectionToN : (N ⊓ B : Subgroup A) →* N := Subgroup.inclusion inf_le_left
def intersectionToB : (N ⊓ B : Subgroup A) →* B := Subgroup.inclusion inf_le_right

def intersectionIntoH (hNH : N.subgroupOf B ≤ H) : (N ⊓ B : Subgroup A) →* H :=
  (Subgroup.inclusion hNH).comp (intersectionEquiv N B).symm.toMonoidHom

theorem intersectionIntoH_conjugation (hNH : N.subgroupOf B ≤ H)
    (a : B) (i : ℕ) (m : (N ⊓ B : Subgroup A)) :
    intersectionIntoH N B H hNH ((intersectionAction N B a ^ i) m)=
      (conjugationAction H a ^ i) (intersectionIntoH N B H hNH m) := by
  rw [←map_pow,←map_pow]
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem intersectionToN_conjugation (a : B) (i : ℕ) (m : (N ⊓ B : Subgroup A)) :
    intersectionToN N B ((intersectionAction N B a ^ i) m)=
      (SkewLeviFiberProduct.action N B a ^ i) (intersectionToN N B m) := by
  rw [←map_pow,←map_pow]
  apply Subtype.ext
  rfl
end Subgroups

section Schemes
variable (k : Type) [Field k] (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable (G : Grp (Over (Spec (CommRingCat.of k)))) (psi : End G)
variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal]
variable (H : Subgroup B) [H.Normal] (a : B) (K : H →* Aut G)
variable (horder : orderOf (QuotientGroup.mk' H a)=r+1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤)
variable (hNH : N.subgroupOf B ≤ H)
variable (eta : N →* (base k ⟶ G.X))
variable (ha : ∀n,eta n ≫ psi.hom.hom=eta (SkewLeviFiberProduct.action N B a n))

include ha in
theorem tuple_intersection_coordinate (m : (N ⊓ B : Subgroup A)) (d : Fin (r+1)) :
    pointProjection k (Fin (r+1)) (fun _=>G) d
      (tuple k r G psi eta (intersectionToN N B m))=
        eta (intersectionToN N B ((intersectionAction N B a ^ d.val) m)) := by
  rw [tuple_coordinate,power_point k G psi eta (SkewLeviFiberProduct.action N B) a ha,
    intersectionToN_conjugation]

include ha in
theorem product_inner
    (hi : ∀m : (N ⊓ B : Subgroup A),
      (K (intersectionIntoH N B H hNH m)).hom.hom.hom=
        SchemeGroupTranslationsR8.translate k G (eta (intersectionToN N B m))
          (eta (intersectionToN N B m)))
    (m : (N ⊓ B : Subgroup A)) :
    (ambientAction G H a K r horder hgen (intersectionToB N B m)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate k (∏ᶜ fun _ : Fin (r+1)=>G)
        (tuple k r G psi eta (intersectionToN N B m))
        (tuple k r G psi eta (intersectionToN N B m)) := by
  change (ambientAction G H a K r horder hgen
    ((intersectionIntoH N B H hNH m : H) : B)).hom.hom.hom=_
  rw [ambient_subgroup]
  apply underlying_hom_ext k (Fin (r+1)) (fun _=>G)
  intro d
  have hp := congrArg (fun f=>f.hom.hom) (subgroup_projection G H a K r
    (intersectionIntoH N B H hNH m) d)
  change (subgroupAction G H a K r (intersectionIntoH N B H hNH m)).hom.hom.hom ≫
      (Pi.π (fun _ : Fin (r+1)=>G) d).hom.hom=
    (Pi.π (fun _ : Fin (r+1)=>G) d).hom.hom ≫
      (K ((conjugationAction H a ^ d.val) (intersectionIntoH N B H hNH m))).hom.hom.hom at hp
  rw [hp,←intersectionIntoH_conjugation N B H hNH a d.val m,hi,
    GroupSchemeTranslationNaturalityR8.natural]
  have he := tuple_intersection_coordinate k r G psi N B a eta ha m d
  change tuple k r G psi eta (intersectionToN N B m) ≫
      (Pi.π (fun _ : Fin (r+1)=>G) d).hom.hom=_ at he
  rw [he]

theorem product_kernel
    (hzero : ∀m : (N ⊓ B : Subgroup A),K (intersectionIntoH N B H hNH m)=1)
    (m : (N ⊓ B : Subgroup A)) :
    ambientAction G H a K r horder hgen (intersectionToB N B m)=1 := by
  change ambientAction G H a K r horder hgen
    ((intersectionIntoH N B H hNH m : H) : B)=1
  rw [ambient_subgroup]
  apply Aut.ext
  apply Pi.hom_ext
  intro d
  rw [subgroup_projection,←intersectionIntoH_conjugation N B H hNH a d.val m,hzero]
  change (Pi.π (fun _ : Fin (r+1)=>G) d) ≫ 𝟙 G=
    (𝟙 (∏ᶜ fun _ : Fin (r+1)=>G)) ≫ Pi.π (fun _ : Fin (r+1)=>G) d
  simp only [Category.comp_id,Category.id_comp]
end Schemes
end Feit.HomogeneousSkewFiberSchemeIdentitiesR8
