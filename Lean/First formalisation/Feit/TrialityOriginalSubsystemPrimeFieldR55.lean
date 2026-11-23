import Feit.TrialityOriginalSubsystemFiniteMapR55
import Feit.TrialityPositiveOriginalRawR44

/-! Attach the constructed finite subsystem to the original positive cusp.
The finite SL3 embedding, its injectivity and its coefficient Frobenius law
are constructed on the SAME fixed subgroup. Only generator-level algebraic
diagrams and the actual prime-power scalar formula are supplied. The
algebraic subsystem realization and positive cohomology data remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalSubsystemPrimeFieldR55
open scoped MatrixGroups
open TrialityOriginalSubsystemFiniteMapR55
open TrialityPositiveOriginalRawR44
open NumberField IsDedekindDomain CyclicAutomorphismAmbient

variable (F0 k : Type*) [Field F0] [Fintype F0] [Field k] [Fintype k] [Algebra F0 k]
  {p : ℕ} (hcard : Nat.card F0 = p)
  (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
  (hscalarPower : ∀ a, sigma a = a ^ p)

include hcard hscalarPower in
/-- The prime-field coefficient square follows from both power formulas. -/
theorem prime_scalar_naturality (a : k) :
    sigma (algebraMap k (AlgebraicClosure k) a) =
      algebraMap k (AlgebraicClosure k)
        ((FiniteField.frobeniusAlgEquivOfAlgebraic F0 k) a) := by
  rw [hscalarPower, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [← Nat.card_eq_fintype_card, hcard, map_pow]

variable {G : Type*} [Group G]
  (x : Fin 6 → AlgebraicClosure k → G)
  (e : SL(3, AlgebraicClosure k) ≃* subsystem k x)
  {I : Type*} (gen : I → SL(3, AlgebraicClosure k))
  (hgen : Subgroup.closure (Set.range gen) = ⊤)
  (tau : MulAut G) (hthree : tau ^ 3 = 1)
  (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
  (F Fq : G →* G) (hF : ∀ g, F g = tau (Fq g))
  (hqparam : ∀ i, Fq (algebraicHom k x e (gen i)) =
    algebraicHom k x e (E7CoordinateLattice.specialLinearClosureFrobenius k (Fin 3) (gen i)))
  (Fp : G →* G) (hcomm : Function.Commute F Fp) (hbij : Function.Bijective Fp)
  (hpparam : ∀ i, Fp (algebraicHom k x e (gen i)) =
    algebraicHom k x e (Matrix.SpecialLinearGroup.map sigma (gen i)))

include hcard hscalarPower hpparam in
/-- Literal covariance with the SAME restricted prime-field automorphism. -/
theorem original_prime_field_covariance (M : SL(3, k)) :
    CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij
      (original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam M) =
    original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
      (Matrix.SpecialLinearGroup.map
        (FiniteField.frobeniusAlgEquivOfAlgebraic F0 k).toRingEquiv.toRingHom M) := by
  exact original_finite_map_field_covariance k x e gen hgen tau hthree hsign
    F Fq hF hqparam Fp hcomm
    (FiniteField.frobeniusAlgEquivOfAlgebraic F0 k).toRingEquiv.toRingHom sigma
    (prime_scalar_naturality F0 k hcard sigma hscalarPower) hpparam M

variable [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (f : ℕ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))
  (R : PositiveRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
    f K hK hI chi p)

/-- Remove all three finite-embedding fields from the odd positive raw source. -/
def original_positive_odd_raw (hodd : (2 : k) ≠ 0) :
    PositiveOddRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      f K hK hI chi p F0 k where
  toPositiveRaw := R
  prime_field_card := hcard
  odd_characteristic := hodd
  embedding := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  embedding_injective := original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  frobenius := original_prime_field_covariance F0 k hcard sigma hscalarPower
    x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam

/-- The characteristic-two case uses the identical map and field action. -/
def original_positive_even_raw [CharP k 2] (hp : p = 2) :
    PositiveEvenRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      f K hK hI chi p F0 k where
  toPositiveRaw := R
  prime_field_card := hcard
  prime_two := hp
  embedding := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  embedding_injective := original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  frobenius := original_prime_field_covariance F0 k hcard sigma hscalarPower
    x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam

end Feit.TrialityOriginalSubsystemPrimeFieldR55
