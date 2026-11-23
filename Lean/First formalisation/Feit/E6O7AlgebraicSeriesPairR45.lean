import Feit.E6O7RegularLiftSchemeActionR44
import Feit.OrdinaryCharacterAction

/-! The actual algebraic-Levi / WHOLE-rational-series pair carrier.
Levi labels are faithful labels of closed schematic images in G; they are
not finite subgroups or characters. The ambient finite actor acts on these
labels by the schematic image of its chosen positive isogeny representative.
That universal source interpretation is explicit, and no scheme inverse to
Frobenius or homomorphism from the finite field group to Aut G is used.

The chosen Levi stabilizer is literal. Its actual lower-group action gives
the stabilizer of the entire set of irreducible characters in a rational
series. Universal isogeny covariance and a rational dual conjugacy equation
derive membership; neither desired word membership nor series stability is
an input. The original E6 source interpretation of the labels, representatives,
lower action and duality remains an explicit application obligation.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7AlgebraicSeriesPairR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {A X : Type} [Group A] [MulAction A X]

/-- Faithful actual algebraic subgroup images; closedness is retained. -/
structure LeviImages where
  group : X → Grp (Over (Spec (CommRingCat.of k)))
  inclusion : (x : X) → group x ⟶ G
  closed : ∀ x, IsClosedImmersion (inclusion x).hom.hom.left
  faithful : Function.Injective (fun x => (inclusion x).hom.hom.left.ker)

variable (D : LeviImages k G (X := X))
  (representative : A → End G)
  (himage : ∀ a x, (D.inclusion (a • x)).hom.hom.left.ker =
    (D.inclusion x ≫ representative a).hom.hom.left.ker)

include himage in
theorem levi_mem_of_square (x : X) (a : A) (psi : End (D.group x))
    (hsquare : D.inclusion x ≫ representative a = psi ≫ D.inclusion x)
    (hsource : (psi ≫ D.inclusion x).hom.hom.left.ker =
      (D.inclusion x).hom.hom.left.ker) :
    a ∈ MulAction.stabilizer A x := by
  change a • x = x
  apply D.faithful
  change (D.inclusion (a • x)).hom.hom.left.ker = (D.inclusion x).hom.hom.left.ker
  rw [himage, hsquare]
  exact hsource

include himage in
theorem levi_mem_of_automorphism_square (x : X) (a : A)
    (alpha : Aut (D.group x))
    (hsquare : D.inclusion x ≫ representative a = alpha.hom ≫ D.inclusion x) :
    a ∈ MulAction.stabilizer A x := by
  apply levi_mem_of_square k G D representative himage x a alpha.hom hsquare
  exact Scheme.Hom.ker_comp_of_isIso alpha.hom.hom.hom.left
    (D.inclusion x).hom.hom.left

section Series
variable {H M : Type} [Group H] [Group M]
  (lowerAction : H →* MulAut M) (series : Set (Irr M))

/-- Setwise stabilizer of the whole actual rational series. -/
def wholeSeriesStabilizer : Subgroup H where
  carrier := {h | ∀ chi, chi ∈ series ↔ Irr.automorphism (lowerAction h) chi ∈ series}
  one_mem' := by intro chi; rw [map_one, Irr.automorphism_one]
  mul_mem' := by
    intro a b ha hb chi
    rw [map_mul, Irr.automorphism_mul]
    exact (hb chi).trans (ha (Irr.automorphism (lowerAction b) chi))
  inv_mem' := by
    intro a ha chi
    have h := ha (Irr.automorphism (lowerAction a⁻¹) chi)
    rw [← Irr.automorphism_mul, ← map_mul, mul_inv_cancel,
      map_one, Irr.automorphism_one] at h
    exact h.symm

end Series

variable (x : X) {M : Type} [Group M]
  (lowerAction : MulAction.stabilizer A x →* MulAut M)
  (series : Set (Irr M))

/-- Literal pair stabilizer in the original ambient actor. -/
def pairStabilizer : Subgroup A :=
  (wholeSeriesStabilizer lowerAction series).map (MulAction.stabilizer A x).subtype

theorem pair_le_levi : pairStabilizer x lowerAction series ≤ MulAction.stabilizer A x := by
  rintro a ⟨b, hb, rfl⟩
  exact b.property

theorem mem_pair_iff (a : A) :
    a ∈ pairStabilizer x lowerAction series ↔
      ∃ ha : a ∈ MulAction.stabilizer A x,
        ∀ chi, chi ∈ series ↔ Irr.automorphism (lowerAction ⟨a, ha⟩) chi ∈ series := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.property, hb⟩
  · rintro ⟨ha, hseries⟩
    exact ⟨⟨a, ha⟩, hseries, rfl⟩

/-- Universal rational-series covariance, then the actual dual rational
conjugacy equation, give the original pair membership. -/
theorem mem_pair_of_dual_conjugacy
    {T : Type} [Group T] (F : T →* T)
    (rationalSeries : T → Set (Irr M))
    (dual : MulAction.stabilizer A x → T → T)
    (hcovariance : ∀ h t chi, chi ∈ rationalSeries t ↔
      Irr.automorphism (lowerAction h) chi ∈ rationalSeries (dual h t))
    (hrational : ∀ z, F z = z → ∀ t,
      rationalSeries (z * t * z⁻¹) = rationalSeries t)
    (t : T) (a : A) (ha : a ∈ MulAction.stabilizer A x)
    (z : T) (hz : F z = z) (hdual : dual ⟨a, ha⟩ t = z * t * z⁻¹) :
    a ∈ pairStabilizer x lowerAction (rationalSeries t) := by
  apply (mem_pair_iff x lowerAction (rationalSeries t) a).mpr
  refine ⟨ha, ?_⟩
  intro chi
  have h := hcovariance ⟨a, ha⟩ t chi
  rw [hdual, hrational z hz t] at h
  exact h

end Feit.E6O7AlgebraicSeriesPairR45
