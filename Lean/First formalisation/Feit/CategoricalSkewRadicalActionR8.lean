import Feit.CategoricalSkewAmbientCommutationR8
import Feit.SchemeAutomorphismNormalizerR8

/-! The genuine nonsplit product action preserves the constant radical
product. Both its twisted subgroup action and its rotation are restricted
using the SAME original inclusion squares; closure uses the actual quotient
relations. No preservation of a varying radical family is assumed here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.CategoricalSkewRadicalActionR8
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension CategoricalSkewRotationR8
open CategoricalSkewAmbientActionR8 CategoricalSkewAmbientCommutationR8
open SkewEndomorphismNaturalityR8 SchemeAutomorphismNormalizerR8
variable {U G : C} (i : U ⟶ G)
variable {B : Type*} [Group B] (H : Subgroup B) [H.Normal] (a : B)
  (K : H →* Aut G) (s : H → Aut U)
  (hs : ∀h,i ≫ (K h).hom=(s h).hom ≫ i) (r : ℕ)
local notation "sigma" => K (powerElement H a)

def subgroupRestriction (h : H) : Aut (product U (r+1)) :=
  FiniteProductAutomorphismActionR8.automorphism (fun _ : Fin (r+1)=>U)
    (fun j=>s ((conjugationAction H a ^ j.val) h))

include hs in
theorem subgroup_square (h : H) :
    productMap i (r+1) ≫ (subgroupAction G H a K r h).hom =
      (subgroupRestriction H a s r h).hom ≫ productMap i (r+1) := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc,subgroup_projection,productMap_projection_assoc,
    productMap_projection]
  change Pi.π (fun _ : Fin (r+1)=>U) j ≫ i ≫ (K ((conjugationAction H a ^ j.val) h)).hom =
    (FiniteProductAutomorphismActionR8.automorphism (fun _ : Fin (r+1)=>U)
      (fun t=>s ((conjugationAction H a ^ t.val) h))).hom ≫
      Pi.π (fun _ : Fin (r+1)=>U) j ≫ i
  have hp := congrArg (fun f => f ≫ i)
    (FiniteProductAutomorphismActionR8.automorphism_projection
      (fun _ : Fin (r+1)=>U)
      (fun t=>s ((conjugationAction H a ^ t.val) h)) j)
  simp only [Category.assoc] at hp
  rw [hs]
  exact hp.symm

include hs in
theorem rotation_square :
    productMap i (r+1) ≫ (rotation G sigma r).hom =
      (rotation U (s (powerElement H a)) r).hom ≫ productMap i (r+1) := by
  apply Pi.hom_ext
  intro j
  change (productMap i (r+1) ≫ forward G sigma r) ≫ _=
    (forward U (s (powerElement H a)) r ≫ productMap i (r+1)) ≫ _
  cases j using Fin.lastCases with
  | last =>
    simp only [Category.assoc,forward_last,productMap_projection_assoc,
      productMap_projection,forward_last_assoc]
    rw [hs]
  | cast t =>
    simp only [Category.assoc,forward_cast,productMap_projection,
      forward_cast_assoc]

include hs in
theorem ambient_normalizes (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) (b : B) :
    ambientAction G H a K r horder hgen b∈normalizer (productMap i (r+1)) := by
  exact extend_mem H a (subgroupAction G H a K r) (rotation G sigma r)
    (generator_conjugation G H a K r horder) hgen (generator_power G H a K r horder)
    (normalizer (productMap i (r+1)))
    (fun h=>⟨subgroupRestriction H a s r h,subgroup_square i H a K s hs r h⟩)
    ⟨rotation U (s (powerElement H a)) r,rotation_square i H a K s hs r⟩ b

def radicalRestriction (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) (b : B) : Aut (product U (r+1)) :=
  Classical.choose (ambient_normalizes i H a K s hs r horder hgen b)

theorem radical_square (horder : orderOf (QuotientGroup.mk' H a)=r+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤) (b : B) :
    productMap i (r+1) ≫ (ambientAction G H a K r horder hgen b).hom =
      (radicalRestriction i H a K s hs r horder hgen b).hom ≫ productMap i (r+1) :=
  Classical.choose_spec (ambient_normalizes i H a K s hs r horder hgen b)

end Feit.CategoricalSkewRadicalActionR8
