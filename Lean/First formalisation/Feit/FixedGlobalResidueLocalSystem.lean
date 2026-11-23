import Feit.PrimeLocalResidueRootLift
import Mathlib.Algebra.CharP.Quotient

/-! Contract a fixed actual residue homomorphism on the algebraic integers
in complex numbers to a number field, then extend it to the actual prime
localization and factor it through the actual residue field. The global
homomorphism is explicit convention data. No existence of a global convention,
basic-set identification or character-theoretic conclusion is assumed or proved. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.FixedGlobalResidueLocalSystem

open NumberField NumberFieldModularSystem

variable (F : IntermediateField ℚ ℂ)
  {E : Type} [Field E] (red : 𝓞 ℂ →+* E)
  (ℓ : ℕ) [Fact ℓ.Prime] [CharP E ℓ]

/-- Restriction of the fixed global reduction to the actual field integers. -/
def integerReduction : 𝓞 F →+* E :=
  red.comp (RingOfIntegers.mapRingHom F.subtype)

/-- The contraction of the global reduction kernel to the actual integers. -/
def prime : Ideal (𝓞 F) := RingHom.ker (integerReduction F red)

instance prime_isPrime : (prime F red).IsPrime :=
  RingHom.ker_isPrime (integerReduction F red)

include ℓ in
theorem prime_ne_bot : prime F red ≠ ⊥ := by
  intro h
  have hm : (ℓ : 𝓞 F) ∈ prime F red := by
    change integerReduction F red (ℓ : 𝓞 F) = 0
    simp only [map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hm
  exact (Fact.out : ℓ.Prime).ne_zero (Nat.cast_eq_zero.mp hm)

include ℓ in
theorem prime_maximal [NumberField F] : (prime F red).IsMaximal :=
  Ideal.IsPrime.isMaximal inferInstance (prime_ne_bot F red ℓ)

omit [Fact ℓ.Prime] in
theorem prime_liesOver : (prime F red).LiesOver (Ideal.span {(ℓ : ℤ)}) := by
  constructor
  rw [← CharP.ker_intAlgebraMap_eq_span (R := E) ℓ]
  ext z
  change (algebraMap ℤ E) z = 0 ↔ integerReduction F red ((algebraMap ℤ (𝓞 F)) z) = 0
  change (z : E) = 0 ↔ integerReduction F red (z : 𝓞 F) = 0
  rw [map_intCast]

/-- Denominators outside the contracted kernel have nonzero reduction. -/
theorem denominator_unit (s : (prime F red).primeCompl) :
    IsUnit (integerReduction F red s) :=
  isUnit_iff_ne_zero.mpr s.property

/-- The fixed reduction extends uniquely to the actual prime localization. -/
def localReduction : localRing F (prime F red) →+* E :=
  IsLocalization.lift (S := localRing F (prime F red)) (denominator_unit F red)

@[simp] theorem localReduction_integer (x : 𝓞 F) :
    localReduction F red (algebraMap (𝓞 F) (localRing F (prime F red)) x) =
      integerReduction F red x :=
  IsLocalization.lift_eq (denominator_unit F red) x

theorem localReduction_kernel :
    RingHom.ker (localReduction F red) = IsLocalRing.maximalIdeal (localRing F (prime F red)) := by
  apply (Localization.AtPrime.eq_maximalIdeal_iff_under_eq).mp
  ext x
  change localReduction F red (algebraMap (𝓞 F) (localRing F (prime F red)) x) = 0 ↔
    integerReduction F red x = 0
  rw [localReduction_integer]

instance localReduction_isLocalHom : IsLocalHom (localReduction F red) where
  map_nonunit x hx := by
    by_contra h
    have hm : x ∈ IsLocalRing.maximalIdeal (localRing F (prime F red)) := h
    rw [← localReduction_kernel] at hm
    exact (isUnit_iff_ne_zero.mp hx) hm

/-- The actual local residue field embeds in the same target of the fixed
global reduction. This is a factorization, not a new residue convention. -/
def residueEmbedding : residueField F (prime F red) →+* E :=
  IsLocalRing.ResidueField.lift (localReduction F red)

@[simp] theorem residueEmbedding_residue (x : localRing F (prime F red)) :
    residueEmbedding F red (IsLocalRing.residue (localRing F (prime F red)) x) =
      localReduction F red x :=
  IsLocalRing.ResidueField.lift_residue_apply (localReduction F red) x

theorem residueEmbedding_injective : Function.Injective (residueEmbedding F red) :=
  (residueEmbedding F red).injective

/-- The local coefficient map to the fixed E. -/
abbrev localAlgebra : Algebra (localRing F (prime F red)) E :=
  (localReduction F red).toAlgebra

/-- The compatible residue-field embedding into that same fixed E. -/
abbrev residueAlgebra : Algebra (residueField F (prime F red)) E :=
  (residueEmbedding F red).toAlgebra

theorem residueTower :
    letI := localAlgebra F red
    letI := residueAlgebra F red
    IsScalarTower (localRing F (prime F red)) (residueField F (prime F red)) E := by
  let := localAlgebra F red
  let := residueAlgebra F red
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (residueEmbedding_residue F red x).symm

end Feit.FixedGlobalResidueLocalSystem
