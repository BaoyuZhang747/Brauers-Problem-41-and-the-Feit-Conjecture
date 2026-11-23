import Feit.TrialityOriginalSubsystemPrimeFieldR55
import Feit.TrialityNegativeOriginalRawR44

/-! Attach the SAME constructed finite subsystem to the negative cusp.
The old norm/trace-one argument is reused without reconstruction. Both
signs now use the identical original_finite_map; negative cohomology,
field size and actual algebraic root-model interpretation remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalSubsystemNegativeR55
open scoped MatrixGroups
open TrialityOriginalSubsystemFiniteMapR55 TrialityOriginalSubsystemPrimeFieldR55
open TrialityNegativeOriginalRawR44
open NumberField IsDedekindDomain CyclicAutomorphismAmbient

variable (F0 k : Type*) [Field F0] [Fintype F0] [Field k] [Fintype k] [Algebra F0 k]

/-- Reconcile the retained norm API with the same canonical field map. -/
theorem qFrobenius_eq : FiniteFieldFixedMatricesR3.qFrobeniusEquiv F0 k =
    (FiniteField.frobeniusAlgEquivOfAlgebraic F0 k).toRingEquiv := by
  apply RingEquiv.ext
  intro a
  rw [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply]
  change a ^ Nat.card F0 = (FiniteField.frobeniusAlgEquivOfAlgebraic F0 k) a
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

variable {p : ℕ} (hcard : Nat.card F0 = p)
  (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
  (hscalarPower : ∀ a, sigma a = a ^ p)
  {G : Type*} [Group G]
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
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (f : ℕ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))

/-- The negative odd raw source receives the SAME finite embedding. -/
def original_negative_odd_raw
    (R : NegativeRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      f K hK hI chi p)
    (L : Type*) [Field L] [Algebra F0 L] [Algebra.IsAlgebraic F0 L] [IsAlgClosed L]
    (e0 : k →+* L) (hf : 0 < f) (hsize : Nat.card k = p ^ f) (hodd : (2 : k) ≠ 0) :
    NegativeOddRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      f K hK hI chi p F0 k L where
  toNegativeRaw := R
  algebraic_closure_embedding := e0
  positive_exponent := hf
  prime_field_card := hcard
  extension_card := hsize
  odd_characteristic := hodd
  embedding := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  embedding_injective := original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  frobenius := by
    intro M
    rw [qFrobenius_eq F0 k]
    exact original_prime_field_covariance F0 k hcard sigma hscalarPower
      x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam M

/-- The negative even trace-one source uses the identical field automorphism. -/
def original_negative_even_raw [CharP k 2]
    (R : NegativeRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      f K hK hI chi 2)
    (hp : p = 2) (hdegree : Module.finrank F0 k = f) :
    NegativeEvenRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      f K hK hI chi F0 k where
  toNegativeRaw := R
  prime_field_card := hcard.trans hp
  extension_degree := hdegree
  embedding := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  embedding_injective := original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  frobenius := original_prime_field_covariance F0 k hcard sigma hscalarPower
    x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam

end Feit.TrialityOriginalSubsystemNegativeR55
