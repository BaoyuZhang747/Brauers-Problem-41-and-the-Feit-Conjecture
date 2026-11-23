import Feit.VirtualMultiplicity

/-!
# Multiplicity representations are independent of actual realization choices

Actual equivalences on the two ambient representations induce an equivalence
of the quotient multiplicity representations, by conjugating the genuine
normal intertwiners. In particular their quotient traces agree.
-/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {K G V W V' W' : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
  (N : Subgroup G) [N.Normal]
  {R : Representation K G V} {S : Representation K G W}
  {R' : Representation K G V'} {S' : Representation K G W'}
  (eR : Representation.Equiv R R') (eS : Representation.Equiv S S')

/-- Transport a normal intertwiner along actual ambient equivalences. -/
def homForward (f : Space N R S) : Space N R' S' where
  toLinearMap := eS.toLinearEquiv.toLinearMap.comp
    (f.toLinearMap.comp eR.toLinearEquiv.symm.toLinearMap)
  isIntertwining' n := by
    apply LinearMap.ext
    intro x
    change eS (f (eR.symm (R' (n : G) x))) = S' (n : G) (eS (f (eR.symm x)))
    have hr : eR.symm (R' (n : G) x) = R (n : G) (eR.symm x) :=
      Representation.IntertwiningMap.isIntertwining R' R eR.symm.toIntertwiningMap _ _
    rw [hr]
    have hf : f (R (n : G) (eR.symm x)) = S (n : G) (f (eR.symm x)) :=
      Representation.IntertwiningMap.isIntertwining (R.comp N.subtype) (S.comp N.subtype) f n _
    rw [hf]
    exact Representation.IntertwiningMap.isIntertwining S S' eS.toIntertwiningMap _ _

omit [N.Normal] in
@[simp] theorem homForward_apply (f : Space N R S) (x : V') :
    homForward N eR eS f x = eS (f (eR.symm x)) := rfl

/-- The genuine Hom-space equivalence from ambient equivalences. -/
def homCongr : Space N R S ≃ₗ[K] Space N R' S' where
  toFun := homForward N eR eS
  invFun := homForward N eR.symm eS.symm
  left_inv f := by ext x; simp [homForward_apply]
  right_inv f := by ext x; simp [homForward_apply]
  map_add' f k := by ext x; simp [homForward_apply]
  map_smul' a f := by ext x; simp [homForward_apply]

omit [N.Normal] in
@[simp] theorem homCongr_apply (f : Space N R S) (x : V') :
    homCongr N eR eS f x = eS (f (eR.symm x)) := rfl

/-- This equivalence intertwines every quotient multiplicity operator. -/
theorem homCongr_intertwines (q : G ⧸ N) (f : Space N R S) :
    homCongr N eR eS (representation N R S q f) =
      representation N R' S' q (homCongr N eR eS f) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change eS ((representation N R S (QuotientGroup.mk' N g) f) (eR.symm x)) =
    representation N R' S' (QuotientGroup.mk' N g) (homCongr N eR eS f) x
  rw [representation_mk, representation_mk]
  change eS (S g (f (R g⁻¹ (eR.symm x)))) = S' g (eS (f (eR.symm (R' g⁻¹ x))))
  have hr : eR.symm (R' g⁻¹ x) = R g⁻¹ (eR.symm x) :=
    Representation.IntertwiningMap.isIntertwining R' R eR.symm.toIntertwiningMap _ _
  rw [hr]
  exact Representation.IntertwiningMap.isIntertwining S S' eS.toIntertwiningMap _ _

/-- An actual quotient representation equivalence, with no character premise. -/
def representationCongr : Representation.Equiv (representation N R S) (representation N R' S') :=
  .mk (homCongr N eR eS) (fun q => by
    apply LinearMap.ext
    intro f
    exact homCongr_intertwines N eR eS q f)

include eR eS in
/-- Quotient multiplicity characters do not depend on the chosen ambient realizations. -/
theorem character_congr [FiniteDimensional K V] [FiniteDimensional K W]
    [FiniteDimensional K V'] [FiniteDimensional K W'] :
    (representation N R S).character = (representation N R' S').character :=
  Representation.char_iso (representationCongr N eR eS)

end Feit.VirtualMultiplicity
