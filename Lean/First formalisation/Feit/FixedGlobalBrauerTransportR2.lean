import Feit.ResidueRootTransportR2
import Feit.FixedGlobalResidueLocalSystem

/-! A finite cyclotomic coefficient field inherits the fixed global Brauer
root convention through the actual contracted prime and localization.

The common predecessor is its ring of integers, which contains the required
roots. Its two actual maps go to the local ring and to the global integral
ring in C. The Brauer functions use the same residue representation over E;
only the integral ring in which its unique eigenvalue lifts are computed
changes. No basic-set transport or modular representation equivalence is an
input to the character equality.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FixedGlobalBrauerTransportR2

open NumberField NumberFieldModularSystem FixedGlobalResidueLocalSystem
open IsCyclotomicExtension

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  {E : Type} [Field E] (red : 𝓞 ℂ →+* E)

/-- The actual restriction of global reduction to the finite integral ring. -/
abbrev integerAlgebra : Algebra (𝓞 F) E := (integerReduction F red).toAlgebra

/-- The standard complex embedding of the prime localization. This is
definitionally the same map as NumberFieldModularSystem.localComplexAlgebra. -/
abbrev localComplexAlgebra : Algebra (localRing F (prime F red)) ℂ :=
  (F.subtype.comp (algebraMap (localRing F (prime F red)) F)).toAlgebra

abbrev integerComplexAlgebra : Algebra (𝓞 F) ℂ :=
  (F.subtype.comp (algebraMap (𝓞 F) F)).toAlgebra

variable {ℓ n : ℕ} [CharP E ℓ]

omit [NumberField F] in
/-- Construct the inverse on roots in the actual finite ring of integers,
using the restriction of the fixed global reduction. -/
theorem integerRootLift (hn : ¬ ℓ ∣ n) {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    letI := integerAlgebra F red
    CompatibleResidueRootLift (𝓞 F) E n := by
  let := integerAlgebra F red
  let : NeZero n := ⟨by intro hz; apply hn; simp [hz]⟩
  have hnE : (n : E) ≠ 0 := fun hz => hn ((CharP.cast_eq_zero_iff E ℓ n).mp hz)
  exact CompatibleResidueRootLift.of_primitiveRoot hnE
    (NumberFieldPrimitiveRootUnit.integerUnit hζ)
    (NumberFieldPrimitiveRootUnit.integerUnit_primitive hζ)

/-- Construct the corresponding inverse in the actual prime localization;
the residue map is the unique extension of the same global restriction. -/
theorem localRootLift (hn : ¬ ℓ ∣ n) {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    letI := localAlgebra F red
    CompatibleResidueRootLift (localRing F (prime F red)) E n := by
  let := localAlgebra F red
  let : NeZero n := ⟨by intro hz; apply hn; simp [hz]⟩
  have hnE : (n : E) ≠ 0 := fun hz => hn ((CharP.cast_eq_zero_iff E ℓ n).mp hz)
  exact CompatibleResidueRootLift.of_primitiveRoot hnE
    (NumberFieldPrimitiveRootUnit.localUnit hζ (prime F red))
    (NumberFieldPrimitiveRootUnit.localUnit_primitive hζ (prime F red))

/-- Local prime-regular root inverses exist in the finite cyclotomic field
containing the actual group cardinality, with the fixed residue target E. -/
theorem localPrimeRegularRootLift (hℓ : ℓ.Prime)
    (G : Type) [Group G] [Finite G] {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ F] (hcard : Nat.card G ∣ m) :
    letI := localAlgebra F red
    CompatibleResidueRootLift (localRing F (prime F red)) E (primeRegularExponent ℓ G) := by
  have hdiv : primeRegularExponent ℓ G ∣ m := (Nat.ordCompl_dvd (Nat.card G) ℓ).trans hcard
  have hroot : IsPrimitiveRoot
      (zeta m ℚ F ^ (m / primeRegularExponent ℓ G)) (primeRegularExponent ℓ G) :=
    IsPrimitiveRoot.pow (NeZero.pos m) (zeta_spec m ℚ F) (Nat.div_mul_cancel hdiv).symm
  exact localRootLift F red (Nat.not_dvd_ordCompl hℓ Nat.card_pos.ne') hroot

variable {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- Actual complex root-sum equality for a fixed modular representation.
Both compatible root inverses are inverse to the fixed reduction and its
local extension; the finite integral inverse is constructed in this proof. -/
theorem character_local_eq_global (hℓ : ℓ.Prime)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (primeRegularExponent ℓ G)) :
    letI := localAlgebra F red
    letI := localComplexAlgebra F red
    letI := red.toAlgebra
    ∀ (rlocal : CompatibleResidueRootLift (localRing F (prime F red)) E
        (primeRegularExponent ℓ G))
      (rglobal : CompatibleResidueRootLift (𝓞 ℂ) E (primeRegularExponent ℓ G))
      (ρ : Representation E G V),
      ResidueBrauerCharacter.character (K := ℂ) rlocal ρ =
        ResidueBrauerCharacter.character (K := ℂ) rglobal ρ := by
  let := localAlgebra F red
  let := localComplexAlgebra F red
  let := red.toAlgebra
  intro rlocal rglobal ρ
  let := integerAlgebra F red
  let := integerComplexAlgebra F
  let r₀ := integerRootLift F red (Nat.not_dvd_ordCompl hℓ Nat.card_pos.ne') hζ
  apply ResidueRootTransportR2.character_eq_of_common_integral_ring hℓ r₀ rlocal rglobal
    (algebraMap (𝓞 F) (localRing F (prime F red)))
    (RingOfIntegers.mapRingHom F.subtype)
  · ext x
    exact localReduction_integer F red x
  · rfl
  · ext x
    change F.subtype (algebraMap (localRing F (prime F red)) F
      (algebraMap (𝓞 F) (localRing F (prime F red)) x)) = F.subtype (algebraMap (𝓞 F) F x)
    rw [← IsScalarTower.algebraMap_apply]
  · rfl

/-- The exact common-field index condition used by the source detector
supplies the primitive root needed for global/local function equality. -/
theorem character_local_eq_global_of_cyclotomic (hℓ : ℓ.Prime)
    {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ F]
    (hcard : Nat.card G ∣ m) :
    letI := localAlgebra F red
    letI := localComplexAlgebra F red
    letI := red.toAlgebra
    ∀ (rlocal : CompatibleResidueRootLift (localRing F (prime F red)) E
        (primeRegularExponent ℓ G))
      (rglobal : CompatibleResidueRootLift (𝓞 ℂ) E (primeRegularExponent ℓ G))
      (ρ : Representation E G V),
      ResidueBrauerCharacter.character (K := ℂ) rlocal ρ =
        ResidueBrauerCharacter.character (K := ℂ) rglobal ρ := by
  have hdiv : primeRegularExponent ℓ G ∣ m := (Nat.ordCompl_dvd (Nat.card G) ℓ).trans hcard
  have hroot : IsPrimitiveRoot
      (zeta m ℚ F ^ (m / primeRegularExponent ℓ G)) (primeRegularExponent ℓ G) :=
    IsPrimitiveRoot.pow (NeZero.pos m) (zeta_spec m ℚ F) (Nat.div_mul_cancel hdiv).symm
  exact character_local_eq_global F red hℓ hroot

end Feit.FixedGlobalBrauerTransportR2
