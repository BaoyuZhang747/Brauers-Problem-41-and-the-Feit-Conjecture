import Feit.VirtualMultiplicityScalar
import Feit.VirtualMultiplicityCharacter
import Feit.VirtualInflation

/-!
# Determinant of inflated virtual multiplicity at a scalar element

If g is trivial on the quotient from which beta is inflated and acts by a
unit scalar on the chosen extension, it acts by the inverse scalar on every
actual multiplicity space. The integral determinant is that inverse scalar
raised to the actual virtual multiplicity degree, including negative terms.
-/

noncomputable section
namespace Feit

section CoordinateDeterminant
variable {G W : Type*} [Group G] [Finite G]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem determinant_ofRepresentation (R : Representation ℂ G W)
    (hR : Representation.IsIrreducible R) (g : G) :
    ((Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation R hR)).determinant g : ℂ) =
      LinearMap.det (R g) := by
  rw [Irr.determinant_ofOrdinary]
  change LinearMap.det (((Module.finBasis ℂ W).equivFun.toLinearMap).comp
    ((R g).comp (Module.finBasis ℂ W).equivFun.symm.toLinearMap)) = _
  exact LinearMap.det_conj (R g) (Module.finBasis ℂ W).equivFun

end CoordinateDeterminant

namespace VirtualMultiplicity

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup G) [N.Normal] (R : Representation ℂ G V)
  [Representation.IsIrreducible (R.comp N.subtype)]

theorem determinant_characterMap_single_scalar (χ : Irr G) (n : ℤ) (g : G) (a : ℂˣ)
    (hR : R g = (a : ℂ) • (1 : Module.End ℂ V))
    (hχ : χ.realization.representation g = 1) :
    (VirtualCharacter.determinant (characterMap N R (Finsupp.single χ n))
      (QuotientGroup.mk' N g) : ℂ) =
      ((a : ℂ)⁻¹) ^ VirtualCharacter.degree (characterMap N R (Finsupp.single χ n)) := by
  rw [characterMap_single]
  unfold irreducibleTerm
  split_ifs with hh
  · simp only [Finsupp.smul_single, smul_eq_mul, mul_one,
      VirtualCharacter.determinant_single, VirtualCharacter.degree_single,
      MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val,
      Irr.degree_ofOrdinary, OrdinaryIrreducibleCharacter.ofRepresentation_degree]
    rw [determinant_ofRepresentation, determinant_representation_scalar N R _ g a hR hχ]
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  · simp

/-- Triviality of every inflated summand is derived from the actual quotient map. -/
theorem determinant_characterMap_inflate_scalar {H : Type*} [Group H]
    (π : G →* H) (hπ : Function.Surjective π)
    (β : VirtualCharacter H) (g : G) (hg : π g = 1) (a : ℂˣ)
    (hR : R g = (a : ℂ) • (1 : Module.End ℂ V)) :
    (VirtualCharacter.determinant (characterMap N R (VirtualCharacter.inflate π hπ β))
      (QuotientGroup.mk' N g) : ℂ) =
      ((a : ℂ)⁻¹) ^ VirtualCharacter.degree
        (characterMap N R (VirtualCharacter.inflate π hπ β)) := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ =>
    rw [VirtualCharacter.inflate_add, map_add, VirtualCharacter.determinant_add,
      VirtualCharacter.degree_add, MonoidHom.mul_apply, Units.val_mul, hβ, hγ,
      zpow_add₀ (inv_ne_zero (Units.ne_zero a))]
  | single χ n =>
    rw [VirtualCharacter.inflate_single]
    exact determinant_characterMap_single_scalar N R _ n g a hR
      (VirtualCharacter.inflateIrr_representation_eq_one π hπ χ g hg)

theorem determinant_characterMap_inflate_scalar_of_degree_one {H : Type*} [Group H]
    (π : G →* H) (hπ : Function.Surjective π)
    (β : VirtualCharacter H) (g : G) (hg : π g = 1) (a : ℂˣ)
    (hR : R g = (a : ℂ) • (1 : Module.End ℂ V))
    (hdegree : VirtualCharacter.degree (characterMap N R (VirtualCharacter.inflate π hπ β)) = 1) :
    (VirtualCharacter.determinant (characterMap N R (VirtualCharacter.inflate π hπ β))
      (QuotientGroup.mk' N g) : ℂ) = (a : ℂ)⁻¹ := by
  rw [determinant_characterMap_inflate_scalar N R π hπ β g hg a hR, hdegree, zpow_one]

end VirtualMultiplicity
end Feit
