import Feit.F4RationalGradedFamilyR31
import Feit.F4RationalOddTwistR31
import Feit.F4CyclicPreimageGeneratorR31
import Feit.CyclicJoiningPrescribedReturnsR31

/-! Join the actual two-part and odd-part preimages of the original ambient.
The graded family and its signed trace coefficient are separate source data.
All scalar identities below are internal arithmetic interfaces, discharged
by the original plus/minus normalization. No local extension or return is
an input. The same full quotient line survives both restrictions and joining. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4RationalOriginalLocalJoinR31
open CharacterExtensions CyclicAutomorphismAmbient
open G2PlusEvenFixedSubgroupR30 F4CyclicPrimaryFactorsR31 F4CyclicPreimageGeneratorR31
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {G B K Ω : Type*} [Group G] [Finite G]
  [Field K] [Field Ω] [CharZero Ω] [Algebra ℚ K] [Algebra K Ω]
  [IsScalarTower ℚ K Ω]
  (phi : MulAut G) (f a b : ℕ) (chi : Irr G)

variable (D : F4RationalGradedPullbackR31.Geometry (B := B)
    (conjugationAction (normalInPreimage phi b) (outerLift phi b)) (2 ^ (a + 1)))
  (mu : Kˣ) (thetaK : normalInPreimage phi b → K)
  (F : F4RationalGradedFamilyR31.Data (normalInPreimage phi b) (outerLift phi b)
    (2 ^ (a + 1)) D mu thetaK)
  (j : cyclotomicClosure →ₐ[ℚ] Ω)

local notation "N" => normal phi
local notation "theta" => CyclicAutomorphismAmbient.normalCharacter phi chi
local notation "m" => 2 ^ (a + 1)
local notation "Gamma" => MonoidHom.range (localRestriction (Kv := K) j)

/-- One original ambient extension is chosen before every local coefficient
automorphism, from the raw graded family and the constructed odd twist. -/
theorem exists_extension
    (hf : f = 2 ^ a * b) (hb : Odd b) (hphi : orderOf phi = 2 * f)
    (hfield : chi.field = ⊥) (hinv : ∀ g : G, chi (phi g) = chi g)
    (beta : Ωˣ) (hbeta : beta ^ m = Units.map (algebraMap K Ω).toMonoidHom mu)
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
    (hd0 : d ≠ 0) (hcoprime : d.natAbs.Coprime m)
    (ell : Gamma → Ambient phi ⧸ N →* cyclotomicClosureˣ)
    (hbetaResponse : ∀ tau : Gamma, ∀ sigma : Ω ≃ₐ[K] Ω,
      localRestriction j sigma = tau.val →
      j ((ell tau (generator phi) ^ b : cyclotomicClosureˣ) : cyclotomicClosure) =
        sigma (beta : Ω) / (beta : Ω))
    (eta : cyclotomicClosureˣ) (heta : eta ^ b = 1)
    (hetaResponse : ∀ sigma : Ω ≃ₐ[K] Ω,
      ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩ (generator phi) ^ m =
        Units.map (localRestriction j sigma).toMonoidHom eta / eta) :
    ∃ Y : CharacterExtensions N theta, ∀ sigma : Ω ≃ₐ[K] Ω,
      Irr.galoisConjugate hA (localRestriction j sigma) Y.val =
        Y.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine
          (ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩)).comp (QuotientGroup.mk' N)) := by
  classical
  let E2 := twoPart (generator phi) b
  let Eodd := oddPart (generator phi) a
  let theta2 := CharacterExtensions.normalCharacter N theta (preimage phi b)
    (le_quotientPreimage N E2)
  let thetaOdd := CharacterExtensions.normalCharacter N theta (preimage phi m)
    (le_quotientPreimage N Eodd)
  have hproject (k : ℕ) : quotientInclusion N (preimage phi k)
      (quotientGenerator phi k) = generator phi ^ k :=
    (preimageQuotientEquiv_coe N (outerSubgroup phi k) (quotientGenerator phi k)).symm.trans
      (quotientGenerator_image phi k)
  obtain ⟨hm, ho2, hg2, ha2⟩ := original_generator_data phi b f a hf hb hphi
  have hc2 : Nat.card (preimage phi b ⧸ normalInPreimage phi b) = m :=
    (orderOf_eq_card_of_zpowers_eq_top hg2).symm.trans ho2
  let ell2 : Gamma → preimage phi b ⧸ normalInPreimage phi b →* cyclotomicClosureˣ :=
    fun tau => (ell tau).comp (quotientInclusion N (preimage phi b))
  have hell2 : ∀ tau : Gamma, ∀ sigma : Ω ≃ₐ[K] Ω,
      localRestriction j sigma = tau.val →
      j (ell2 tau (QuotientGroup.mk' (normalInPreimage phi b) (outerLift phi b)) :
        cyclotomicClosure) = sigma (beta : Ω) / (beta : Ω) := by
    intro tau sigma hsigma
    change j (ell tau (quotientInclusion N (preimage phi b) (quotientGenerator phi b)) :
      cyclotomicClosure) = _
    rw [hproject, map_pow]
    exact hbetaResponse tau sigma hsigma
  obtain ⟨X2, hX2⟩ := F4RationalGradedFamilyR31.exists_extension
    (normalInPreimage phi b) (outerLift phi b) m D mu thetaK F hm ho2 hg2 ha2
    beta hbeta j theta2 htheta hB2 hN2 hQ2 hcompare d hd hd0
    (by simpa only [hc2] using hcoprime) ell2 hell2
  have hfullfield : (theta).field = ⊥ :=
    (CyclicAutomorphismAmbient.normalCharacter_field phi chi).trans hfield
  have hfullinv := CyclicAutomorphismAmbient.normalCharacter_invariant phi chi hinv
  have hoddfield : thetaOdd.field = ⊥ :=
    (CharacterExtensions.normalCharacter_field N theta (preimage phi m)
      (le_quotientPreimage N Eodd)).trans hfullfield
  have hoddinv (x : preimage phi m) (n : normalInPreimage phi m) :
      thetaOdd (conjugationAction (normalInPreimage phi m) x n) = thetaOdd n := by
    calc
      thetaOdd (conjugationAction (normalInPreimage phi m) x n) =
          theta (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage N Eodd)
            (conjugationAction (normalInPreimage phi m) x n)) :=
        CharacterExtensions.normalCharacter_apply N theta (preimage phi m)
          (le_quotientPreimage N Eodd) _
      _ = theta (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage N Eodd) n) :=
        hfullinv (x : Ambient phi)
          (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage N Eodd) n)
      _ = thetaOdd n :=
        (CharacterExtensions.normalCharacter_apply N theta (preimage phi m)
          (le_quotientPreimage N Eodd) n).symm
  have ho : orderOf (generator phi) = m * b :=
    (CyclicAutomorphismAmbient.generator_order phi).trans
      (hphi.trans (factor_order f a b hf))
  have hco : Nat.card (preimage phi m ⧸ normalInPreimage phi m) = b :=
    (Nat.card_congr (preimageQuotientEquiv N Eodd).toEquiv).trans
      (odd_card (generator phi) a b ho)
  let ellOdd : (Ω ≃ₐ[K] Ω) → preimage phi m ⧸ normalInPreimage phi m →*
      cyclotomicClosureˣ := fun sigma =>
    (ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩).comp
      (quotientInclusion N (preimage phi m))
  have hellOdd (sigma : Ω ≃ₐ[K] Ω) :
      ellOdd sigma (quotientGenerator phi m) =
        Units.map (localRestriction j sigma).toMonoidHom eta / eta := by
    change ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩
      (quotientInclusion N (preimage phi m) (quotientGenerator phi m)) = _
    rw [hproject, map_pow]
    exact hetaResponse sigma
  obtain ⟨Xodd, hXodd⟩ := F4RationalOddTwistR31.exists_extension
    (normalInPreimage phi m) thetaOdd (quotientGenerator phi m)
    (fun x => by rw [quotientGenerator_spans]; trivial)
    (by simpa only [hco] using hb) hBodd hoddfield hoddinv eta
    (by simpa only [hco] using heta) (localRestriction j) ellOdd hellOdd
  have hfix (sigma : Ω ≃ₐ[K] Ω) :
      FixesFieldInCyclotomicClosure (theta).field (localRestriction j sigma) := by
    intro x hx
    rw [hfullfield] at hx
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx
    have he : x = (r : cyclotomicClosure) := by
      apply Subtype.ext
      simpa only [SubfieldClass.coe_ratCast, eq_ratCast] using hr.symm
    rw [he]
    exact map_ratCast _ r
  let ellC : (Ω ≃ₐ[K] Ω) → Ambient phi ⧸ N →* ℂˣ := fun sigma =>
    CuspidalSignedVirtualBridgeR29.complexLine (ell ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩)
  have hreturn2 (sigma : Ω ≃ₐ[K] Ω) (x : quotientPreimage N E2) :
      (localRestriction j sigma (X2.val.closureValue x) : ℂ) =
        ((ellC sigma).comp E2.subtype (preimageMap N E2 x) : ℂ) * X2 x := by
    calc
      (localRestriction j sigma (X2.val.closureValue x) : ℂ) =
          Irr.galoisConjugate hB2 (localRestriction j sigma) X2.val x :=
        (Irr.galoisConjugate_apply hB2 (localRestriction j sigma) X2.val x).symm
      _ = X2.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine
          (ell2 ⟨localRestriction j sigma, ⟨sigma, rfl⟩⟩)).comp
            (QuotientGroup.mk' (normalInPreimage phi b))) x :=
        congrArg (fun c : Irr (preimage phi b) => c x) (hX2 sigma)
      _ = ((ellC sigma).comp E2.subtype (preimageMap N E2 x) : ℂ) * X2 x :=
        Irr.twist_apply X2.val _ x
  have hreturnOdd (sigma : Ω ≃ₐ[K] Ω) (x : quotientPreimage N Eodd) :
      (localRestriction j sigma (Xodd.val.closureValue x) : ℂ) =
        ((ellC sigma).comp Eodd.subtype (preimageMap N Eodd x) : ℂ) * Xodd x := by
    exact (hXodd sigma).1 x
  obtain ⟨Y, _, _, hY⟩ := CyclicJoiningPrescribedReturnsR31.exists_extension N theta
    hA hfullinv (localRestriction j) hfix ellC E2 Eodd
    ((original_factors phi f a b hf hb hphi).2.2.2.2) X2 Xodd hreturn2 hreturnOdd
  refine ⟨Y, fun sigma => ?_⟩
  exact congrArg Subtype.val (hY sigma)

end Feit.F4RationalOriginalLocalJoinR31
