import Feit.F4RationalCompletedLocalReturnsR32
import Feit.F4RationalCuspidalMatchedR31

/-! Original rational-cuspidal composition. A generic coefficient telescope
keeps the completion carrier fixed while forming the local premises. The
original specialization supplies its finishing proof internally and retains
the same root, families and original matched conclusion. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4RationalCuspidalConclusionR32
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open G2PlusEvenFixedSubgroupR30 F4CoxeterCoefficientRowsR30
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

namespace Internal
variable {X : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (i8 : cyclotomicField 8 →ₐ[ℚ] K) (alpha : cyclotomicClosureˣ)
  (chi : Irr (fixed sigma (2 * f)))
  (models : F4RationalCuspidalGlobalR31.Internal.Models K hK hI
    (sigma := sigma) (hr := hr) alpha)

local notation "phi" => automorphism sigma (2 * f) hr
local notation "E" => coefficientField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Base" => baseField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Places" => CoxeterGalleryRegularGlobalR30.Places K hK hI
  (sigma := sigma) (hr := hr) alpha

local instance completionCharZero (v : Places) : CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

local instance closureCharZero (v : Places) : CharZero (models v).closure :=
  charZero_of_injective_ringHom (models v).coefficientEmbedding.injective

/-- The actual completion result followed by an internally supplied finishing proof. -/
theorem from_local_families {B : Type*}
    (hphi : orderOf phi = 2 * f) (hchi : chi.field = ⊥)
    (hinv : ∀ g : fixed sigma (2 * f), chi (phi g) = chi g)
    {P : Prop}
    (finish : ∀ (negative : Bool),
      (if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1 else alpha = 1) →
      ∀ (hA : BrauerRealisationInput (Ambient phi))
        (hH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H),
      F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns K hK hI
        (sigma := sigma) (hr := hr) alpha chi models hA → P)
    (a b : ℕ) (negative : Bool)
    (D : F4RationalGradedPullbackR31.Geometry (B := B)
      (conjugationAction (normalInPreimage phi b) (outerLift phi b)) (2 ^ (a + 1)))
    (hf : f = 2 ^ a * b) (hb : Odd b)
    (halpha : if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1
      else alpha = 1)
    (thetaK : ∀ (v : Places), ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      normalInPreimage phi b → v.adicCompletion Base)
    (families : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})),
      F4RationalGradedFamilyR31.Data (normalInPreimage phi b) (outerLift phi b)
        (2 ^ (a + 1)) D
        (F4RationalLocalScalarJoinR32.eigenvalue
          (F4RationalCompletedLocalReturnsR32.localEmbedding K hK hI
            i8 (sigma := sigma) (hr := hr) alpha v) f negative)
        (thetaK v hv))
    (hA : BrauerRealisationInput (Ambient phi))
    (hH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hN2 : BrauerRealisationInput (normalInPreimage phi b))
    (hQ2 : BrauerRealisationInput (preimage phi b ⧸ normalInPreimage phi b))
    (htheta : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient K hK hI
          (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      ∀ n : normalInPreimage phi b,
        algebraMap (v.adicCompletion Base) (models v).closure (thetaK v hv n) =
          j ((CharacterExtensions.normalCharacter (normal phi) (normalCharacter phi chi)
            (preimage phi b) (CharacterExtensions.le_quotientPreimage
              (normal phi) (outerSubgroup phi b))).closureValue n))
    (hcompare : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient K hK hI
          (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (preimage phi b) (models v).closure j)
    (d : ℤ)
    (hd : ∀ (v : Places) (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})),
      ∑ i, (-1 : ℤ) ^ (families v hv).degree i * ((families v hv).multiplicity i : ℤ) = d)
    (hd0 : d ≠ 0) (hcoprime : d.natAbs.Coprime (2 ^ (a + 1))) : P := by
  have hjoined : F4RationalCuspidalGlobalR31.Internal.JoinedLocalReturns K hK hI
      (sigma := sigma) (hr := hr) alpha chi models hA :=
    F4RationalCompletedLocalReturnsR32.internal_joined_local_returns
      (B := B) (sigma := sigma) (hr := hr) K hK hI i8 alpha chi models a b negative D
      hf hb hphi hchi hinv halpha thetaK families hA (hH (preimage phi b)) hN2 hQ2
      (hH (preimage phi (2 ^ (a + 1))))
      htheta hcompare d hd hd0 hcoprime
  exact finish negative halpha hA hH hjoined

end Internal

/-- The original K8/id specialization; no finishing, return or extension premise. -/
abbrev from_local_families
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
    (f : ℕ) (hr : 0 < 2 * f)
    [Fintype (fixed (pointEnd L sigma0) (2 * f))]
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
    (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
    (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
    (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
      chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
    (alpha : cyclotomicClosureˣ)
    (models : F4RationalCuspidalGlobalR31.Models
      (sigma := pointEnd L sigma0) (hr := hr) alpha) {B : Type*} :=
  Internal.from_local_families
    (B := B) (sigma := pointEnd L sigma0) (hr := hr)
    (cyclotomicField 8) (cyclotomicField_le_closure (by decide : 0 < 8))
    eighth_I_mem (AlgHom.id ℚ (cyclotomicField 8)) alpha chi models
    A.order hchi hinv
    (P := F4OriginalCoxeterMatchedR30.Conclusion (pointEnd L sigma0) f hr chi)
    (fun negative halpha hA hH hjoined => by
      cases negative with
      | false =>
          have ha : alpha = 1 := halpha
          subst alpha
          exact F4RationalCuspidalMatchedR31.positive_matched
            (pointEnd L sigma0) f hr A z hz chi hchi hinv models hA hH hjoined
      | true =>
          have hp : (alpha : cyclotomicClosure) ^ (2 * f) = -1 := halpha
          have hc : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = -1 := by
            simpa using congrArg (fun x : cyclotomicClosure => (x : ℂ)) hp
          exact F4RationalCuspidalMatchedR31.negative_matched
            F L G sigma0 hLang hDomain f hr A z hz alpha hc chi hchi hinv
            models hA hH hjoined)

end Feit.F4RationalCuspidalConclusionR32
