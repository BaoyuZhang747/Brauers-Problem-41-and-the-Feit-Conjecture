import Feit.E6TwistedAntiOriginalActorR54
import Feit.E6InvolutionHeckeFixedRangesR43
import Feit.B3ConnectedRationalRangesR50

/-! The fixed-actor ANTI branch on the literal primitive range. Generic R43
support-line fixation and K-general R50 base change produce the SAME upper.
The invariant torus line extends with generator value one. No desired upper,
lower, field, return, normal irreducibility or matched pair is an input.
Actual Carter support/label identities and geometric data remain internal. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E6TwistedAntiFixedApplicationR54
open Representation StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open CyclicAutomorphismAmbient E6TwistedOriginalAmbientR46 CyclicNormCarrier

variable {G : Type} [Group G] [Finite G] (psi : MulAut G) (S : Subgroup G)

structure FixedLowerSource where
  T : Subgroup (Ambient psi)
  commT : IsMulCommutative T
  hD : normal psi = originalS psi S ⊔ T
  noncomm : ¬ IsMulCommutative (originalS psi S)
  normalizes : SemidirectProduct.inr (generatorAut psi) ∈
    Subgroup.normalizer (T : Set (Ambient psi))
  beta : T →* ℂˣ
  invariant : ∀ t : T, ∀ ht :
      SemidirectProduct.inr (generatorAut psi) * (t : Ambient psi) *
        (SemidirectProduct.inr (generatorAut psi))⁻¹ ∈ T,
    beta ⟨SemidirectProduct.inr (generatorAut psi) * (t : Ambient psi) *
      (SemidirectProduct.inr (generatorAut psi))⁻¹, ht⟩ = beta t
  oddIndex : Odd ((originalS psi S).comap T.subtype).index
  betaOrder : orderOf beta = 2 ∨ orderOf beta = 4

theorem exists_fixed_line (R : FixedLowerSource psi S) :
    carrier R.T (SemidirectProduct.inr (generatorAut psi)) ⊓ normal psi = R.T ∧
    ∃ Y : carrier R.T (SemidirectProduct.inr (generatorAut psi)) →* ℂˣ,
      (∀ t : R.T, Y (Subgroup.inclusion
        (le_carrier R.T (SemidirectProduct.inr (generatorAut psi))) t) = R.beta t) ∧
      Y (CyclicNormCarrier.generator R.T (SemidirectProduct.inr (generatorAut psi))) = 1 := by
  let g : Ambient psi := SemidirectProduct.inr (generatorAut psi)
  have hp : g ^ period (normal psi) g = 1 := by
    change (SemidirectProduct.inr (generatorAut psi) : Ambient psi) ^
      orderOf (CyclicAutomorphismAmbient.generator psi) = 1
    rw [generator_order, ← map_pow]
    have ha : generatorAut psi ^ orderOf psi = 1 := by
      apply Subtype.ext
      exact pow_orderOf_eq_one psi
    rw [ha, map_one]
  have hTD : R.T ≤ normal psi := by rw [R.hD]; exact le_sup_right
  have hpT : g ^ period (normal psi) g ∈ R.T := by rw [hp]; exact R.T.one_mem
  have hunit : (⟨g ^ period (normal psi) g, hpT⟩ : R.T) = 1 := Subtype.ext hp
  exact E7DiagonalNormalizedCarrierLineR38.exists_line (normal psi) R.T g hTD
    R.normalizes hpT R.beta 1 R.invariant (by rw [one_pow, hunit, map_one])

variable (K : IntermediateField ℚ ℂ) {V Idx J : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype Idx] [DecidableEq Idx] (dims : Idx → Type*)
  [∀ i, Fintype (dims i)] [∀ i, DecidableEq (dims i)]
  (rho : Representation K G V)
  (alpha : MatrixProduct (K := K) dims ≃ₐ[K] IntertwiningMap rho rho)
  (M : CoxeterMatrix J) (q : J → K)
  (H : CoxeterHeckePresentationR2.Algebra K M q →ₐ[K] MatrixProduct (K := K) dims)
  (hH : Function.Surjective H)
  (f : MatrixProduct (K := K) dims →ₐ[K] MatrixProduct (K := K) dims)
  (hind : ∀ t, LinearIndependent K
    ![H (CoxeterHeckePresentationR2.generator K M q t), (1 : MatrixProduct (K := K) dims)])
  (hq : ∀ t, q t ≠ 0) (hq1 : ∀ t, q t ≠ 1)
  (hline : ∀ t, ∃ c : K, f (H (CoxeterHeckePresentationR2.generator K M q t)) =
    c • H (CoxeterHeckePresentationR2.generator K M q t))
  (C : (Module.End K V)ˣ)
  (hconj : ∀ a : MatrixProduct (K := K) dims, (alpha (f a)).toLinearMap =
    C.val * (alpha a).toLinearMap * C.inv)
  (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hperiod : C ^ orderOf psi = 1) (i : Idx) (j : dims i)

local notation "Full" => E6InvolutionHeckeFixedRangesR43.commutes rho alpha M q H hH
  f hind hq hq1 hline C hconj
local notation "U" => B3ConnectedRationalRangesR50.upperCharacter K dims rho alpha i j
  psi C Full hcov hperiod

variable {N : Type} [Group N] [Finite N] [Group.IsPerfect N]

include hH hind hq hq1 hline hconj hcov hperiod in
theorem from_original_fixed_range
    (R : FixedLowerSource psi S) (hK : K = cyclotomicField (orderOf R.beta))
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
    (hSub : ∀ T : Subgroup (Ambient psi), BrauerRealisationInput T)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ T : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput T) :
    ∃ Y : carrier R.T (SemidirectProduct.inr (generatorAut psi)) →* ℂˣ,
      (∀ t : R.T, Y (Subgroup.inclusion
        (le_carrier R.T (SemidirectProduct.inr (generatorAut psi))) t) = R.beta t) ∧
      Y (CyclicNormCarrier.generator R.T (SemidirectProduct.inr (generatorAut psi))) = 1 ∧
      ∃ pair : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
        pair.pair.alpha.field = cyclotomicField (orderOf R.beta) ∧ pair.pair.alpha.degree = 1 := by
  letI := R.commT
  letI : (originalS psi S).Normal := originalS_normal psi S actor hActorConj
  let X := Irr.ofOrdinary (U)
  let emb : S →* Ambient psi := SemidirectProduct.inl.comp S.subtype
  have hemb : Function.Injective emb := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hXrho (s : S) : X (emb s) = chiS.character s :=
    (B3ConnectedRationalRangesR50.upperCharacter_inl K dims rho alpha i j psi C
      Full hcov hperiod s).trans ((hchi s).trans (hRestriction s))
  have hRange := E6TwistedAntiOriginalActorR54.same_upper_actor_range
    psi S actor hactorSurj hActorConj chiS X hXrho
  have hInner (s : S) : actor (emb s) = MulAut.conj s := by
    apply MulEquiv.ext
    intro t
    apply hemb
    calc
      emb (actor (emb s) t) = emb s * emb t * (emb s)⁻¹ := hActorConj _ _
      _ = emb (MulAut.conj s t) := by simp only [MulAut.conj_apply, map_mul, map_inv]
  have hXIrr : Representation.IsIrreducible
      (X.realization.representation.comp (originalS psi S).subtype) :=
    E6LiteralNormalRestrictionR44.upper_restriction_irreducible
      (Subgroup.zpowers psi).subtype S X chiS hXrho
  have hField : X.field ≤ cyclotomicField (orderOf R.beta) := by
    change (U).field ≤ _
    rw [← hK]
    exact B3ConnectedRationalRangesR50.upperCharacter_field_le K dims rho alpha i j
      psi C Full hcov hperiod
  obtain ⟨hinter, Y, hT, hg⟩ := exists_fixed_line psi S R
  have hSD := originalS_le_normal psi S
  have hfields := E6TwistedAntiTorusFieldR54.same_lower_fields (normal psi)
    (originalS psi S) R.T (SemidirectProduct.inr (generatorAut psi)) hSD
    R.normalizes hinter R.beta R.oddIndex R.betaOrder Y hT hg
  have hSup : originalS psi S ⊔ carrier R.T
      (SemidirectProduct.inr (generatorAut psi)) = ⊤ := by
    simpa only [one_mul] using E6TwistedAntiCorrectedLineR54.corrected_supplement
      (originalS psi S) (normal psi) R.T (1 : Ambient psi)
      (SemidirectProduct.inr (generatorAut psi)) (normal psi).one_mem R.hD
      (by apply top_unique; intro x _; exact generator_spans psi x)
  have hProper := E6TwistedAntiMatchedR54.carrier_proper (normal psi)
    (originalS psi S) R.T (SemidirectProduct.inr (generatorAut psi)) hSD hinter R.noncomm
  obtain ⟨pair, hf, hd⟩ := E6TwistedAntiMatchedR54.from_same_upper_and_line
    (originalS psi S) (carrier R.T (SemidirectProduct.inr (generatorAut psi)))
    pi hpi hker chiN chiS hInflate actor hactor hRange lift hlift emb hInner
    (E6TwistedAntiOriginalActorR54.embedded_range psi S) X hXIrr hXrho
    Y hSup hProper (cyclotomicField (orderOf R.beta)) hField hfields.1.le hfields.2
    hA (hSub _) hBB hBU
  exact ⟨Y, hT, hg, pair, hf, hd⟩

end Feit.E6TwistedAntiFixedApplicationR54
