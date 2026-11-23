import Feit.E6TwistedAntiOriginalActorR54
import Feit.E6TwistedAntiUpperFieldR54

/-! Original corrected ANTI primitive-range application. The SAME constructed
upper character supplies the actual normal trace and field bound; neither an
upper extension, full actor, common return nor a matched pair is assumed.
The actual primitive label identity and geometric source data remain explicit
internal antecedents. This is the A*R^-1 proof variant throughout. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E6TwistedAntiCorrectedApplicationR54
open Representation StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open CoxeterHeckePresentationR2 TypeA3FullTwistProductR52
open E6TwistedAntiOriginalRangeR54 E6TwistedAntiTwoSpaceCircuitR52
open HeckeBlockCorrectionR14 CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46

variable (K : IntermediateField ℚ ℂ) {G : Type} {V W Idx M Tab : Type*}
  [Group G] [Finite G] [Fintype Idx] [DecidableEq Idx]
  (dims : Idx → Type*) [∀ i, Fintype (dims i)] [∀ i, DecidableEq (dims i)]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [AddCommGroup M] [Module K M]
  (rho : Representation K G V) (alpha : (MatrixProduct (K := K) dims) ≃ₐ[K] IntertwiningMap rho rho)
  (q p : K) (E : TypeA K 4 q ⊗[K] TypeA K 2 p →ₐ[K] (MatrixProduct (K := K) dims))
  (hE : Function.Surjective E) (r : K)
  (hgen : E (1 ⊗ₜ[K] generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : (MatrixProduct (K := K) dims)))
  (f : (MatrixProduct (K := K) dims) →ₐ[K] (MatrixProduct (K := K) dims))
  (hq : q ≠ 0)
  (hsimple : ∀ i : Fin 3,
    f (a3Map q p E (simple q i)) = a3Map q p E (simple q i.rev))
  (mu : PartitionJordanStringsR3.PartitionOf 4) (b : Module.Basis Tab K M)
  (labels : Tab → (Fin 4 ≃ TypeA3FullTwistScalarR52.Cells mu))
  (sigma : (MatrixProduct (K := K) dims) →ₐ[K] Module.End K M) (hsigma : Function.Injective sigma)
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a3Map q p E (TypeA3FullTwistScalarR52.additive q k))) (b t) =
      q ^ TypeA3FullTwistScalarR52.cellContent mu (labels t k) • b t)
  (I P : V ≃ₗ[K] W) (Q : W ≃ₗ[K] V)
  (hcomm : I.trans Q = P.trans I.symm)
  (n : ℕ) (hperiod : fieldSquare P Q ^ n = 1)
  (psi : MulAut G) (horder : orderOf psi = 2 * n)
  (hcov : ∀ g, (circuitUnit I P).val * rho g * (circuitUnit I P).inv = rho (psi g))
  (hconj : ∀ a : (MatrixProduct (K := K) dims), (alpha (f a)).toLinearMap =
    (circuitUnit I P).val * (alpha a).toLinearMap * (circuitUnit I P).inv)

  (i : Idx) (j : dims i)

local notation "U" => E6TwistedAntiUpperFieldR54.upperCharacter K dims rho alpha q p E hE r hgen f hq
  hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder
  hcov hconj i j

variable {N : Type} [Group N] [Finite N] [Group.IsPerfect N]

include hE hgen hq hsimple hsigma hseminormal hcomm hperiod horder hcov hconj in
/-- A same-rho raw-source producer for the corrected branch. The actual
Carter primitive-range trace identity is retained, not replaced by an
existential upper model or an assumed extension conclusion. -/
theorem from_original_range
    (S : Subgroup G) (R : E6TwistedAntiOriginalActorR54.CorrectedLowerSource psi S)
    (hK : K = cyclotomicField (orderOf R.beta))
    (chi : OrdinaryIrreducibleCharacter G)
    (hchi : ∀ g, (IntegralReduction.baseChange (k := ℂ)
      (imageIdempotent dims rho alpha i j).range.toRepresentation).character g = chi.character g)
    (chiS : OrdinaryIrreducibleCharacter S)
    (hRestriction : ∀ s : S, chi.character (s : G) = chiS.character s)
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hInflate : ∀ x, chiN.character x = chiS.character (pi x))
    (actor : Ambient psi →* MulAut S) (hactor : Function.Injective actor)
    (hactorSurj : Function.Surjective actor)
    (hActorConj : ∀ a s, SemidirectProduct.inl ((actor a s : S) : G) =
      a * SemidirectProduct.inl (s : G) * a⁻¹)
    (lift : Ambient psi →* MulAut N) (hlift : ∀ a x, pi (lift a x) = actor a (pi x))
    (hA : BrauerRealisationInput (Ambient psi))
    (hSub : ∀ H : Subgroup (Ambient psi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ H : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput H) :
    ∃ Y : CyclicNormCarrier.carrier R.T
        (R.n * SemidirectProduct.inr (generatorAut psi)) →* ℂˣ,
      (∀ t : R.T, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier R.T
        (R.n * SemidirectProduct.inr (generatorAut psi))) t) = R.beta t) ∧
      Y (CyclicNormCarrier.generator R.T
        (R.n * SemidirectProduct.inr (generatorAut psi))) = 1 ∧
      ∃ pair : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        pair.pair.alpha.field = cyclotomicField (orderOf R.beta) ∧ pair.pair.alpha.degree = 1 := by
  have hUpper := E6TwistedAntiUpperFieldR54.prescribed_upper K dims rho alpha q p E
    hE r hgen f hq hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n
    hperiod psi horder hcov hconj i j chi hchi
  have hField : (Irr.ofOrdinary (U)).field ≤ cyclotomicField (orderOf R.beta) := by
    rw [Irr.field_ofOrdinary, ← hK]
    exact hUpper.1
  exact E6TwistedAntiOriginalActorR54.from_constructed_upper psi S R n horder
    (Irr.ofOrdinary chi) chiS hRestriction pi hpi hker chiN hInflate
    actor hactor hactorSurj hActorConj lift hlift hA hSub hBB hBU
    (Irr.ofOrdinary (U)) hUpper.2 hField

end Feit.E6TwistedAntiCorrectedApplicationR54
