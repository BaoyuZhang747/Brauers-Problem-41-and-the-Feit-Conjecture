import Feit.F4RationalOriginalLocalJoinR31
import Feit.F4RationalScalarLinesR32

/-! Discharge the scalar interfaces of the actual local joining theorem.
Only the raw graded family, its signed multiplicity, and the existing
character/trace comparison background remain. The original completion
application inserts its actual iK and full-E-compatible j. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4RationalLocalScalarJoinR32
open CharacterExtensions CyclicAutomorphismAmbient
open G2PlusEvenFixedSubgroupR30 F4CyclicPrimaryFactorsR31
open LocalCyclotomicRestrictionR29 (localRestriction)
open F4CoxeterCoefficientRowsR30

variable {G B K Ω : Type*} [Group G] [Finite G]
  [Field K] [Field Ω] [CharZero Ω] [Algebra ℚ K] [Algebra K Ω]
  [IsScalarTower ℚ K Ω]

/-- The literal eigenvalues -q cubed and q to the sixth, over the local field. -/
def eigenvalue (iK : cyclotomicField 8 →ₐ[ℚ] K) (f : ℕ) (negative : Bool) : Kˣ :=
  let two := Units.map iK.toMonoidHom (twoUnit 8)
  if negative then -((two ^ f) ^ 3) else (two ^ f) ^ 6

variable (phi : MulAut G) (f a b : ℕ) (chi : Irr G)
  (iK : cyclotomicField 8 →ₐ[ℚ] K) (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (negative : Bool) (alpha : cyclotomicClosureˣ)

local notation "N" => normal phi
local notation "theta" => CyclicAutomorphismAmbient.normalCharacter phi chi
local notation "m" => 2 ^ (a + 1)
local notation "mu" => eigenvalue iK f negative

variable (D : F4RationalGradedPullbackR31.Geometry (B := B)
    (conjugationAction (normalInPreimage phi b) (outerLift phi b)) (2 ^ (a + 1)))
  (thetaK : normalInPreimage phi b → K)
  (F : F4RationalGradedFamilyR31.Data (normalInPreimage phi b) (outerLift phi b)
    (2 ^ (a + 1)) D (eigenvalue iK f negative) thetaK)

include iK in
/-- One extension before all local automorphisms, with the exact original
alpha ratio; beta, eta and both primary responses are all constructed. -/
theorem exists_extension
    (hf : f = 2 ^ a * b) (hb : Odd b) (hphi : orderOf phi = 2 * f)
    (hfield : chi.field = ⊥) (hinv : ∀ g : G, chi (phi g) = chi g)
    (halpha : if negative then (alpha : cyclotomicClosure) ^ (2 * f) = -1
      else alpha = 1)
    (htheta : ∀ n : normalInPreimage phi b,
      algebraMap K Ω (thetaK n) = j ((CharacterExtensions.normalCharacter N theta
        (preimage phi b) (le_quotientPreimage N (outerSubgroup phi b))).closureValue n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hB2 : BrauerRealisationInput (preimage phi b))
    (hN2 : BrauerRealisationInput (normalInPreimage phi b))
    (hQ2 : BrauerRealisationInput (preimage phi b ⧸ normalInPreimage phi b))
    (hBodd : BrauerRealisationInput (preimage phi m))
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input (preimage phi b) Ω j)
    (d : ℤ) (hd : ∑ i, (-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) = d)
    (hd0 : d ≠ 0) (hcoprime : d.natAbs.Coprime m) :
    ∃ Y : CharacterExtensions N theta,
    ∃ ell : (Ω ≃ₐ[K] Ω) → Ambient phi ⧸ N →* cyclotomicClosureˣ,
      (∀ sigma, ell sigma (generator phi) =
        CyclotomicKummerCocycle.ratio alpha (localRestriction j sigma)) ∧
      ∀ sigma,
        Irr.galoisConjugate hA (localRestriction j sigma) Y.val =
          Y.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine (ell sigma)).comp
            (QuotientGroup.mk' N)) := by
  classical
  have hmb : m * b = 2 * f := (factor_order f a b hf).symm
  cases negative with
  | false =>
    change alpha = 1 at halpha
    subst alpha
    obtain ⟨ell, hbeta, heta, hell, hbetaResponse, hetaResponse⟩ :=
      F4RationalScalarLinesR32.plus_scalar_data iK j (generator phi) f m b hmb
    let two := Units.map iK.toMonoidHom (twoUnit 8)
    let beta := Units.map (algebraMap K Ω).toMonoidHom two ^ (3 * b)
    obtain ⟨Y, hY⟩ := F4RationalOriginalLocalJoinR31.exists_extension
      phi f a b chi D (eigenvalue iK f false) thetaK F j hf hb hphi hfield hinv
      beta hbeta htheta hA hB2 hN2 hQ2 hBodd hcompare d hd hd0 hcoprime
      (fun tau => ell tau.val) (fun tau sigma hsigma => hbetaResponse tau.val sigma hsigma)
      1 heta hetaResponse
    exact ⟨Y, fun sigma => ell (localRestriction j sigma),
      fun sigma => hell (localRestriction j sigma), hY⟩
  | true =>
    change (alpha : cyclotomicClosure) ^ (2 * f) = -1 at halpha
    obtain ⟨ell, hbeta, heta, hell, hbetaResponse, hetaResponse⟩ :=
      F4RationalScalarLinesR32.minus_scalar_data iK j (generator phi) (generator_spans phi)
        f m b ((generator_order phi).trans hphi) hmb hb alpha halpha
    let r := Units.map iK.toMonoidHom eighthRoot
    let beta := Units.map (algebraMap K Ω).toMonoidHom r ^ (3 * b) *
      Units.map j.toMonoidHom alpha ^ b
    obtain ⟨Y, hY⟩ := F4RationalOriginalLocalJoinR31.exists_extension
      phi f a b chi D (eigenvalue iK f true) thetaK F j hf hb hphi hfield hinv
      beta hbeta htheta hA hB2 hN2 hQ2 hBodd hcompare d hd hd0 hcoprime
      (fun tau => ell tau.val) (fun tau sigma hsigma => hbetaResponse tau.val sigma hsigma)
      (-(alpha ^ m)) heta hetaResponse
    exact ⟨Y, fun sigma => ell (localRestriction j sigma),
      fun sigma => hell (localRestriction j sigma), hY⟩

end Feit.F4RationalLocalScalarJoinR32
