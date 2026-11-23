import Feit.F4RationalLocalScalarJoinR32
import Feit.F4RationalCuspidalGlobalR31

/-! The actual completion attachment for rational F4 cuspidal characters.
The geometry and each local graded family precede all compatible embeddings
and response automorphisms. The signed total is supplied by the separate
polynomial/filtration deduction, not asserted as a published source fact.
The generic coefficient-field telescope only controls elaboration; the
original endpoint specializes it to K8 with the identity inclusion. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4RationalCompletedLocalReturnsR32
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open G2PlusEvenFixedSubgroupR30

variable {X B : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (i8 : cyclotomicField 8 →ₐ[ℚ] K) (alpha : cyclotomicClosureˣ)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "E" => coefficientField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Base" => baseField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Places" => CoxeterGalleryRegularGlobalR30.Places K hK hI
  (sigma := sigma) (hr := hr) alpha

variable (chi : Irr (fixed sigma (2 * f)))
  (models : F4RationalCuspidalGlobalR31.Internal.Models K hK hI
    (sigma := sigma) (hr := hr) alpha)

local instance completionCharZero (v : Places) : CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

local instance closureCharZero (v : Places) : CharZero (models v).closure :=
  charZero_of_injective_ringHom (models v).coefficientEmbedding.injective

def localEmbedding (v : Places) : cyclotomicField 8 →ₐ[ℚ] v.adicCompletion Base :=
  (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).comp i8

variable (a b : ℕ) (negative : Bool)
  (D : F4RationalGradedPullbackR31.Geometry (B := B)
    (conjugationAction
      (normalInPreimage (automorphism sigma (2 * f) hr) b)
      (outerLift (automorphism sigma (2 * f) hr) b)) (2 ^ (a + 1)))

/-- Raw families and the independently derived signed coefficient yield the
internal local-return premise on the entire prescribed coefficient E. -/
theorem internal_joined_local_returns
    (hf : f = 2 ^ a * b) (hb : Odd b) (hphi : orderOf phi = 2 * f)
    (hfield : chi.field = ⊥) (hinv : ∀ g : S, chi (phi g) = chi g)
    (halpha : if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1
      else alpha = 1)
    (thetaK : ∀ (v : Places), ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      normalInPreimage phi b → v.adicCompletion Base)
    (F : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})),
      F4RationalGradedFamilyR31.Data (normalInPreimage phi b) (outerLift phi b)
        (2 ^ (a + 1)) D
        (F4RationalLocalScalarJoinR32.eigenvalue
          (localEmbedding K hK hI i8 (sigma := sigma) (hr := hr) alpha v) f negative)
        (thetaK v hv))
    (hA : BrauerRealisationInput (Ambient phi))
    (hB2 : BrauerRealisationInput (preimage phi b))
    (hN2 : BrauerRealisationInput (normalInPreimage phi b))
    (hQ2 : BrauerRealisationInput (preimage phi b ⧸ normalInPreimage phi b))
    (hBodd : BrauerRealisationInput (preimage phi (2 ^ (a + 1))))
    (htheta : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      ∀ n : normalInPreimage phi b,
        algebraMap (v.adicCompletion Base) (models v).closure (thetaK v hv n) =
          j ((CharacterExtensions.normalCharacter (normal phi) (normalCharacter phi chi)
            (preimage phi b) (CharacterExtensions.le_quotientPreimage
              (normal phi) (outerSubgroup phi b))).closureValue n))
    (hcompare : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (preimage phi b) (models v).closure j)
    (d : ℤ)
    (hd : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})),
      ∑ i, (-1 : ℤ) ^ (F v hv).degree i * ((F v hv).multiplicity i : ℤ) = d)
    (hd0 : d ≠ 0) (hcoprime : d.natAbs.Coprime (2 ^ (a + 1))) :
    F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns K hK hI
      (sigma := sigma) (hr := hr) alpha chi models hA := by
  intro v hv j hj
  exact F4RationalLocalScalarJoinR32.exists_extension phi f a b chi
    (localEmbedding K hK hI i8 (sigma := sigma) (hr := hr) alpha v) j
    negative alpha D (thetaK v hv) (F v hv) hf hb hphi hfield hinv halpha
    (htheta v hv j hj) hA hB2 hN2 hQ2 hBodd (hcompare v hv j hj) d (hd v hv) hd0 hcoprime

/-- The original K8 completion theorem is the identity-coefficient specialization. -/
abbrev original_joined_local_returns
    {X B : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
    [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))] :=
  internal_joined_local_returns (B := B) (sigma := sigma) (hr := hr)
    (cyclotomicField 8) (cyclotomicField_le_closure (by decide : 0 < 8))
    F4CoxeterCoefficientRowsR30.eighth_I_mem (AlgHom.id ℚ (cyclotomicField 8))

end Feit.F4RationalCompletedLocalReturnsR32
