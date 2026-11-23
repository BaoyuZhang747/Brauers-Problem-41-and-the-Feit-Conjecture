import Feit.TwistedCuspidalLocalPhaseR36
import Feit.CuspidalSameRootLocalExtensionR29
import Feit.CuspidalIntegralRecenteringR32
import Feit.OriginalAdjointLocalValuesR29
import Feit.OrdinaryFieldOriginalBaseExplicitR33
import Feit.SourceTwistedDPrincipalR36

/-! The nontoral original twisted-D branch. The actual cuspidal Levi quotient
supplies the raw signed family for F^2, with ambient period 2f. Native integral
recentering, the local cuspidal extension and twisted HC transfer discharge
every local/global return premise. The same global upper is matched with the
literal c=1 prime-field A2 lower line. No extension or normalized family is
an original source premise. The principal branch remains the retained caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.SourceTwistedDUnipotentR36
open NumberField IsDedekindDomain Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityUnipotentNormCarrierR32 FieldPrimeCyclicTwelveMatricesR32
open scoped MatrixGroups

private theorem local_extension
    {Kv Ω S0 H0 : Type*} [Field Kv] [Field Ω] [CharZero Ω]
    [Algebra ℚ Kv] [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
    [Group S0] [Fintype S0] [Group H0] [Finite H0]
    (K0 : IntermediateField ℚ ℂ) (i0 : K0 →ₐ[ℚ] Kv)
    (j0 : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K0),
      j0 z = algebraMap Kv Ω (i0 ⟨z, hz⟩))
    (phi0 : MulAut S0) (L0 : Subgroup S0) (hL0 : L0.map phi0.toMonoidHom = L0)
    (pi0 : L0 →* H0) (psi0 : MulAut H0) (lambda0 : Irr L0) (thetaH0 : Irr H0)
    (hquot0 : OriginalAdjointQuotientInputR29.Input phi0 L0 hL0 pi0 psi0 lambda0 thetaH0)
    (hlambdaK : lambda0.field ≤ K0) (r : ℕ) (horder0 : orderOf phi0 = r)
    (b0 q0 : K0ˣ) (a0 : ℤ) (hb0 : b0 = q0 ^ a0) (hq0 : (q0 : K0) = (2 : K0) ^ r)
    (theta0 : Irr (Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1)))
    (htheta : ∀ l : L0, theta0 (lowerEquiv phi0 L0 1 l) = lambda0 l)
    (hA0 : BrauerRealisationInput (carrier phi0 L0 1))
    (hN0 : BrauerRealisationInput (Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1)))
    (hQ0 : letI := lowerNormal phi0 L0 1 hL0 (Subgroup.one_mem _)
      BrauerRealisationInput (carrier phi0 L0 1 ⧸
        Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1)))
    (family0 : CuspidalSignedFrobeniusFamilyR29.Data Kv H0 psi0 r
      (Units.map i0.toMonoidHom b0) (Units.map i0.toMonoidHom q0)
      (OriginalAdjointLocalValuesR29.localValues phi0 L0 hL0 pi0 psi0 lambda0 thetaH0
        hquot0 K0 hlambdaK i0))
    (hcompare0 : CyclotomicVirtualTraceComparisonInputR29.Input (carrier phi0 L0 1) Ω j0) :
    letI := lowerNormal phi0 L0 1 hL0 (Subgroup.one_mem _)
    ∃ X0 : CharacterExtensions
        (Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1)) theta0,
      ∀ tau : Ω ≃ₐ[Kv] Ω,
        ∃ ell : (carrier phi0 L0 1 ⧸
            Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1)) →* cyclotomicClosureˣ,
          (ell (QuotientGroup.mk'
            (Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1))
            (CyclicLiftQuotientR14.generator phi0 L0 1)) : cyclotomicClosure) =
              LocalCyclotomicRestrictionR29.localRestriction j0 tau (1 : cyclotomicClosure) / 1 ∧
          Irr.galoisConjugate hA0 (LocalCyclotomicRestrictionR29.localRestriction j0 tau) X0.val =
            X0.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp
              (QuotientGroup.mk' (Subgroup.subgroupOf (lower phi0 L0) (carrier phi0 L0 1)))) := by
  classical
  letI := lowerNormal phi0 L0 1 hL0 (Subgroup.one_mem _)
  have hthetaK : theta0.field ≤ K0 :=
    OriginalAdjointLocalValuesR29.lower_field_le phi0 L0 lambda0 K0 hlambdaK theta0 htheta
  have hbLocal : Units.map i0.toMonoidHom b0 =
      (1 : Kvˣ) * (Units.map i0.toMonoidHom q0) ^ a0 := by
    simpa only [one_mul, map_zpow] using congrArg (Units.map i0.toMonoidHom) hb0
  have hqLocal : (Units.map i0.toMonoidHom q0 : Kv) = (2 : Kv) ^ r := by
    change i0 (q0 : K0) = _
    rw [hq0, map_pow, map_ofNat]
  let recentered := CuspidalIntegralRecenteringR32.recentered psi0 r
    (Units.map i0.toMonoidHom b0) 1 (Units.map i0.toMonoidHom q0)
    (OriginalAdjointLocalValuesR29.localValues phi0 L0 hL0 pi0 psi0 lambda0 thetaH0
      hquot0 K0 hlambdaK i0) a0 hbLocal family0
  have hvalues (l : L0) : algebraMap Kv Ω
      (OriginalAdjointLocalValuesR29.localValues phi0 L0 hL0 pi0 psi0 lambda0 thetaH0
        hquot0 K0 hlambdaK i0 (pi0 l)) = j0 (theta0.closureValue (lowerEquiv phi0 L0 1 l)) :=
    OriginalAdjointLocalValuesR29.lower_value_dictionary phi0 L0 hL0 pi0 psi0
      lambda0 thetaH0 hquot0 K0 hlambdaK i0 j0 hcompat theta0 htheta l
  exact CuspidalSameRootLocalExtensionR29.exists_extension
    K0 i0 j0 hcompat phi0 L0 hL0 pi0 psi0 hquot0.2.1 r horder0
    1 (Units.map i0.toMonoidHom q0)
    (OriginalAdjointLocalValuesR29.localValues phi0 L0 hL0 pi0 psi0 lambda0 thetaH0
      hquot0 K0 hlambdaK i0) recentered
    (2 : Kv) 1 1 1 (by
      simpa only [map_ofNat, map_zero] using
        i0.toRingHom.injective.ne (by norm_num : (2 : K0) ≠ 0))
    one_ne_zero (by simp) (by simp) hqLocal
    (by simp) theta0 hthetaK hA0 hN0 hQ0 hvalues hcompare0

variable {A W Q Index : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : Index → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : Index → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : Index)

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)
local notation "HL" => carrier (phi) L 1
local notation "NL" => Subgroup.subgroupOf (CyclicLiftGeometryR14.lower (phi) L) (carrier (phi) L 1)
local notation "lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk (dimension k) (rho k) (source.irreducible k))
    (MulEquiv.symm (lowerEquiv (phi) L 1)))

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))
  (hchiK : chi.field ≤ K)
  (hLambdaK : (CyclicLeviCharacterLineR28.sourceCharacter L (rho k)
    (source.irreducible k)).field ≤ K)
  (hinv : ∀ s, chi (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij s) = chi s)
  (horder : orderOf (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) = 2 * f)
  {H : Type*} [Group H] [Finite H] (pi : L →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi
    (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH)
  (b q0 : Kˣ) (a : ℤ) (hb : b = q0 ^ a) (hq : (q0 : K) = (2 : K) ^ (2 * f))
  (models : Models (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hHL : BrauerRealisationInput
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))
  (hNL : BrauerRealisationInput (Subgroup.subgroupOf
    (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L)
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))
  (hQL : letI := (CyclicLiftQuotientR14.lowerNormal
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 hL (Subgroup.one_mem _))
    BrauerRealisationInput
      (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 ⧸
        Subgroup.subgroupOf (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L)
          (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))

local notation "E" => coefficientField (phi) K hK hI 1
local notation "Base" => baseField (phi) K hK hI 1
local notation "iK" => localBaseEmbedding (phi) K hK hI 1
local notation "values" => OriginalAdjointLocalValuesR29.localValues
  (phi) L hL pi psi (lambda) thetaH hquot K hLambdaK

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hP hL hU hinv horder hb hq hchiK hLambdaK hquot hHL hNL hQL in
private theorem local_upper
    {Kv Ω : Type*} [Field Kv] [Field Ω] [CharZero Ω]
    [Algebra ℚ Kv] [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
    (i0 : K →ₐ[ℚ] Kv) (j0 : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j0 z = algebraMap Kv Ω (i0 ⟨z, hz⟩))
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family0 : CuspidalSignedFrobeniusFamilyR29.Data Kv H psi (2 * f)
      (Units.map i0.toMonoidHom b) (Units.map i0.toMonoidHom q0) (values i0))
    (hcompare0 : CyclotomicVirtualTraceComparisonInputR29.Input (HL) Ω j0) :
    ∃ Xlocal : Irr (Ambient (phi)),
      (∀ s, Xlocal (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : Ω ≃ₐ[Kv] Ω,
        ∃ ell : Subgroup.zpowers (phi) →* ℂˣ,
          Irr.galoisConjugate hAmbient (LocalCyclotomicRestrictionR29.localRestriction j0 tau) Xlocal =
            Xlocal.twist (ell.comp (SemidirectProduct.rightHom :
              Ambient (phi) →* Subgroup.zpowers (phi))) ∧
          j0 (LinearCharacterGalois.closure ell (generatorAut (phi)) : cyclotomicClosure) =
            tau (j0 (1 : cyclotomicClosure)) / j0 (1 : cyclotomicClosure) := by
  classical
  letI := lowerNormal (phi) L 1 hL (Subgroup.one_mem _)
  have htheta (l : L) : (theta) (lowerEquiv (phi) L 1 l) = (lambda) l := by
    change (rho k).character ((lowerEquiv (phi) L 1).symm
      ((lowerEquiv (phi) L 1) l)) = (rho k).character l
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨X0, hX0⟩ := local_extension
    K i0 j0 hcompat (phi) L hL pi psi (lambda) thetaH hquot
    hLambdaK (2 * f) horder b q0 a hb hq (theta) htheta
    hHL hNL hQL family0 hcompare0
  obtain ⟨Xlocal, hXlocal, hInvariant, hLocalReturn⟩ :=
    TwistedCuspidalLocalPhaseR36.exists_upper
      D F sigma gamma f hF hcomm hbij lift hprime hgraph
      P L U hLP hUP hdis hfactor hP hL hU
      dimension rho I BIdx relativeCoset hfixed source k hAmbient hHL
      K i0 j0 hcompat 1 chi hocc hLambdaK hchiK X0 hX0
  exact ⟨Xlocal, hXlocal, hLocalReturn⟩

include hP hL hU hinv horder hb hq hchiK hLambdaK hquot hHL hNL hQL in
theorem exists_returns
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family : ∀ v : Places (phi) K hK hI 1,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (Base)) H psi (2 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0) (values (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI 1),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI 1).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j) :
    ∃ Xhat : Irr (Ambient (phi)), (∀ s, Xhat (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient (phi) ⧸ normal (phi) →* ℂˣ,
          Irr.galoisConjugate hAmbient tau.val Xhat =
            Xhat.twist (ell.comp (QuotientGroup.mk' (normal (phi)))) ∧
          (ell (generator (phi)) : ℂ) = 1 := by
  classical
  have hpower : (((1 : cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ^ (2 * f) ∈ K := by
    simp
  obtain ⟨Xhat, hX, hreturn⟩ := OrdinaryFieldLocalGlobalUpperR32.exists_returns
    (phi) K hK hI 1 chi models hAmbient 2 Nat.prime_two (2 * f) horder
    hchiK hinv hpower (by
      intro v hv j hj
      have hcompat := base_compatibility (phi) K hK hI 1 v (models v) j hj
      obtain ⟨Xlocal, hXlocal, hLocalReturn⟩ := local_upper
        D F sigma gamma f hF hcomm hbij lift hprime hgraph
        P L U hLP hUP hdis hfactor hP hL hU
        dimension rho I BIdx relativeCoset hfixed source k K
        chi hchiK hLambdaK hinv horder pi psi thetaH hquot
        b q0 a hb hq hAmbient hHL hNL hQL (iK v) j hcompat hocc
        (family v hv) (hcompare v hv j hj)
      exact ⟨1, rfl, Xlocal, hXlocal, hLocalReturn⟩)
  refine ⟨Xhat, hX, ?_⟩
  intro tau
  obtain ⟨ell, hell, hgen⟩ := hreturn tau
  exact ⟨ell, hell, by simpa using hgen⟩

include hP hL hU hinv horder hb hq hchiK hLambdaK hquot hHL hNL hQL in
theorem exists_original_nontoral
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family : ∀ v : Places (phi) K hK hI 1,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (Base)) H psi (2 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0) (values (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI 1),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI 1).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j)
    (hK4 : K = cyclotomicField 4)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (phi) (2 * f))
    (iota : SL(3, ZMod 2) →* S) (hiota : Function.Injective iota)
    (hprimeField : ∀ M, (phi) (iota M) = iota M)
    (hBH : ∀ H0 : Subgroup (Ambient (phi)), BrauerRealisationInput H0) :
    Nonempty (TrialityUnipotentConclusionR33.Witness (phi) chi hAmbient hBH) := by
  obtain ⟨Xhat, hX, hreturns⟩ := exists_returns
    D F sigma gamma f hF hcomm hbij lift hprime hgraph
    P L U hLP hUP hdis hfactor hP hL hU
    dimension rho I BIdx relativeCoset hfixed source k K hK hI
    chi hchiK hLambdaK hinv horder pi psi thetaH hquot
    b q0 a hb hq models hAmbient hHL hNL hQL hocc family hcompare
  let u : S := iota (charTwoUnipotent (1 : ZMod 2))
  have hu : orderOf u = 4 :=
    (orderOf_injective iota hiota _).trans (charTwo_order (1 : ZMod 2))
  have hfu : (phi) u = u := hprimeField _
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (phi)) := by
    rw [G2OriginalIsolatedOddR29.action_eq (phi) (2 * f) recognition]
    exact recognition.equivalence.injective
  obtain ⟨lowerData⟩ := EvenSymplecticC4LowerR33.positive
    (phi) u hu hfu (2 * f) recognition.order
  obtain ⟨pair, hcard, hcyclic, hdegree, hinjective, hfield⟩ :=
    TrialityC4MatchedPairR33.matched_of_same_upper (phi) u 1 hu hfu
      (Commute.one_left u) hfaith (TrialityC4MatchedPairR33.positive_word_power (phi) u)
      1 lowerData chi Xhat hX hAmbient (hBH _) (by
        intro tau hfix
        have hfixK : FixesFieldInCyclotomicClosure K tau := by rwa [hK4]
        let t : (IntermediateField.restrict hK).fixingSubgroup :=
          ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
            ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
        obtain ⟨ell, heq, hvalue⟩ := hreturns t
        refine ⟨ell, heq, ?_⟩
        apply Units.ext
        rw [hvalue]
        simp [CyclotomicKummerCocycle.complexRatio, CyclotomicKummerCocycle.ratio])
  exact ⟨TrialityUnipotentConclusionR33.ofPair
    (hBA := hAmbient) (hBH := hBH)
    (CyclicNormCarrier.carrier (TrialityUnipotentNormCarrierR32.lower (phi) u) (word (phi) 1))
    pair hcard hcyclic hdegree hinjective hfield
    ((G2OriginalIsolatedOddR29.action_image (phi) (2 * f) recognition).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top (phi) (2 * f) recognition chi hinv).symm)⟩

end Feit.SourceTwistedDUnipotentR36
