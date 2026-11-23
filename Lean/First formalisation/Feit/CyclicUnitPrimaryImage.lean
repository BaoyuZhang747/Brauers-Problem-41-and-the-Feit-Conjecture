import Feit.CyclotomicNormCRT
import Mathlib.Data.Nat.Totient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The primary image of a subgroup of modular units

If a subgroup of the units modulo a coprime product is trivial on the second
factor, its projection to the first factor is injective.  In the dyadic case,
the specified order then makes this projection surjective.  These are literal
finite-group statements; no inertia or field hypotheses are used.
-/

noncomputable section
namespace Feit.CyclicUnitPrimaryImage

open CyclotomicNormUnit

/-- The actual reduction homomorphism on a subgroup of modular units. -/
def reduction {d m : ℕ} (U : Subgroup (ZMod (d * m))ˣ) : U →* (ZMod d)ˣ :=
  (ZMod.unitsMap (dvd_mul_right d m)).comp U.subtype

theorem reduction_injective {d m : ℕ} (hcop : d.Coprime m)
    (U : Subgroup (ZMod (d * m))ˣ)
    (htrivial : ∀ u : U, ZMod.unitsMap (dvd_mul_left m d) (u : (ZMod (d * m))ˣ) = 1) :
    Function.Injective (reduction U) := by
  intro u v huv
  apply Subtype.ext
  apply (crtEquiv hcop).injective
  apply Prod.ext
  · simpa only [crtEquiv_fst, reduction, MonoidHom.comp_apply,
      Subgroup.subtype_apply] using huv
  · rw [crtEquiv_snd, crtEquiv_snd, htrivial u, htrivial v]

/-- The exact size of the dyadic unit group, also when `c = 0`. -/
theorem card_two_power_units (c : ℕ) : Nat.card (ZMod (2 ^ (c + 1)))ˣ = 2 ^ c := by
  haveI : NeZero (2 ^ (c + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  letI := Fintype.ofFinite (ZMod (2 ^ (c + 1)))ˣ
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- CRT injectivity and the given order identify the full dyadic image. -/
theorem reduction_bijective {c m : ℕ} (hm : Odd m)
    (U : Subgroup (ZMod (2 ^ (c + 1) * m))ˣ)
    (hcard : Nat.card U = 2 ^ c)
    (htrivial : ∀ u : U,
      ZMod.unitsMap (dvd_mul_left m (2 ^ (c + 1)))
        (u : (ZMod (2 ^ (c + 1) * m))ˣ) = 1) :
    Function.Bijective (reduction U) := by
  haveI : NeZero (2 ^ (c + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  apply (Nat.bijective_iff_injective_and_card (reduction U)).mpr
  exact ⟨reduction_injective ((Nat.coprime_two_left.mpr hm).pow_left _) U htrivial,
    hcard.trans (card_two_power_units c).symm⟩

theorem reduction_surjective {c m : ℕ} (hm : Odd m)
    (U : Subgroup (ZMod (2 ^ (c + 1) * m))ˣ)
    (hcard : Nat.card U = 2 ^ c)
    (htrivial : ∀ u : U,
      ZMod.unitsMap (dvd_mul_left m (2 ^ (c + 1)))
        (u : (ZMod (2 ^ (c + 1) * m))ˣ) = 1) :
    Function.Surjective (reduction U) :=
  (reduction_bijective hm U hcard htrivial).2

/-- Every smaller dyadic reduction is surjective as well. -/
theorem smaller_reduction_surjective {c m b : ℕ} (hm : Odd m) (hb : b ≤ c + 1)
    (U : Subgroup (ZMod (2 ^ (c + 1) * m))ˣ)
    (hcard : Nat.card U = 2 ^ c)
    (htrivial : ∀ u : U,
      ZMod.unitsMap (dvd_mul_left m (2 ^ (c + 1)))
        (u : (ZMod (2 ^ (c + 1) * m))ˣ) = 1) :
    Function.Surjective
      ((ZMod.unitsMap ((pow_dvd_pow 2 hb).trans (dvd_mul_right (2 ^ (c + 1)) m))).comp
        U.subtype) := by
  haveI : NeZero (2 ^ (c + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hs := (ZMod.unitsMap_surjective (pow_dvd_pow 2 hb)).comp
    (reduction_surjective hm U hcard htrivial)
  simpa only [reduction, ← MonoidHom.coe_comp, ← MonoidHom.comp_assoc,
    ZMod.unitsMap_comp] using hs

end Feit.CyclicUnitPrimaryImage
