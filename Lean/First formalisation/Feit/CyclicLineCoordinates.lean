import Feit.LinearCharacterGalois
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Scalar coordinates for actual cyclic quotient characters

The coordinates are a genuine group equivalence from complex linear
characters of a finite cyclic group to the additive group of Z/m. Every
coefficient automorphism acts in these coordinates by its actual exponent
on a primitive m-th root in the cyclotomic closure. No abstract scalar
compatibility premise is used.
-/

noncomputable section
namespace Feit.CyclicLineCoordinates

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

/-- Coordinates on the actual quotient-character group. -/
def coordinates : (G →* ℂˣ) ≃* Multiplicative (ZMod (Nat.card G)) := by
  letI : HasEnoughRootsOfUnity ℂ (Nat.card G) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  exact (IsCyclic.monoidHom_equiv_self G ℂ).some.trans
    (zmodCyclicMulEquiv (G := G) inferInstance).symm

omit [IsCyclic G] in
/-- Every value of an actual linear character is an m-th root. -/
theorem closure_pow_card (ℓ : G →* ℂˣ) (g : G) :
    (LinearCharacterGalois.closure ℓ g : cyclotomicClosure) ^ Nat.card G = 1 := by
  have h := congrArg (fun z : cyclotomicClosureˣ => (z : cyclotomicClosure))
    (map_pow (LinearCharacterGalois.closure ℓ) g (Nat.card G))
  simpa only [pow_card_eq_one', map_one, Units.val_one, Units.val_pow_eq_pow_val] using h.symm

omit [IsCyclic G] in
/-- The action on every quotient line is the same literal power action
as on one primitive root. -/
theorem coefficient_eq_pow {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : G →* ℂˣ) :
    LinearCharacterGalois.coefficient σ ℓ =
      ℓ ^ (hζ.autToPow ℚ σ : ZMod (Nat.card G)).val := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one (closure_pow_card ℓ g)
  have hs : σ (LinearCharacterGalois.closure ℓ g : cyclotomicClosure) =
      (LinearCharacterGalois.closure ℓ g : cyclotomicClosure) ^
        (hζ.autToPow ℚ σ : ZMod (Nat.card G)).val := by
    rw [← hi, map_pow, ← hζ.autToPow_spec ℚ σ, pow_right_comm]
  simpa only [IntermediateField.coe_pow, LinearCharacterGalois.closure_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hs

/-- The scalar compatibility required by the extension cocycle is
derived from actual character values, for any choice of cyclic coordinates. -/
theorem coordinates_coefficient {ζ : cyclotomicClosure}
    (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : G →* ℂˣ) :
    (coordinates (LinearCharacterGalois.coefficient σ ℓ)).toAdd =
      (hζ.autToPow ℚ σ : ZMod (Nat.card G)) * (coordinates ℓ).toAdd := by
  rw [coefficient_eq_pow hζ, map_pow (coordinates (G := G)), toAdd_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

end Feit.CyclicLineCoordinates
