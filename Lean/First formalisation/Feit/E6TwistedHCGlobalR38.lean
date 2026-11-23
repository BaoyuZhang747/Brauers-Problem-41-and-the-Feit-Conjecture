import Feit.E6TwistedFullScalarLocalR38
import Feit.TwistedCuspidalLocalPhaseR36
import Feit.OrdinaryFieldOriginalBaseExplicitR33
import Feit.CyclicLeviToralLocalExtensionR29

/-! Actual twisted E6 HC/local-global callers. The raw full F-squared family
constructs the lower extension internally at period 2f. The same alpha is
retained through twisted HC transfer and one global extension selection.
No split FieldAction, desired upper extension, or local return is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedHCGlobalR38
open NumberField IsDedekindDomain Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33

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
local notation "NL" => Subgroup.subgroupOf (lower (phi) L) (carrier (phi) L 1)
local notation "lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk (dimension k) (rho k) (source.irreducible k))
    (MulEquiv.symm (lowerEquiv (phi) L 1)))

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchiK : chi.field ≤ K) (hLambdaK : (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)).field ≤ K)
  (hinv : ∀ s, chi ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) s) = chi s)
  (horder : orderOf (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) = 2 * f)
  (p : ℕ) (hp : p.Prime)
  {H : Type*} [Group H] [Finite H] (pi : L →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH)
  (b q0 : Kˣ) (xi sqrtP : K) (m : ℤ)
  (hsqrt : sqrtP ^ 2 = (p : K))
  (hb : (b : K) = xi * ((p : K) ^ f) ^ m)
  (hq : (q0 : K) = (p : K) ^ (2 * f))
  (alpha : cyclotomicClosureˣ)
  (halpha : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = (xi : ℂ))
  (models : Models (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha)
  (hAmbient : BrauerRealisationInput (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hHL : BrauerRealisationInput (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))
  (hNL : BrauerRealisationInput (Subgroup.subgroupOf (lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L) (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))
  (hQL : letI := lowerNormal (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 hL (Subgroup.one_mem _)
    BrauerRealisationInput ((carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1) ⧸ (Subgroup.subgroupOf (lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L) (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))))

local notation "E" => coefficientField (phi) K hK hI alpha
local notation "Base" => baseField (phi) K hK hI alpha
local notation "iK" => localBaseEmbedding (phi) K hK hI alpha
local notation "values" => OriginalAdjointLocalValuesR29.localValues
  (phi) L hL pi psi (lambda) thetaH hquot K hLambdaK

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hP hL hU horder hp hsqrt hb hq halpha hchiK hLambdaK hquot hHL hNL hQL in
private theorem local_upper_nontoral
    {Kv Omega : Type*} [Field Kv] [Field Omega] [CharZero Omega]
    [Algebra ℚ Kv] [Algebra Kv Omega] [IsScalarTower ℚ Kv Omega]
    (i0 : K →ₐ[ℚ] Kv) (j0 : cyclotomicClosure →ₐ[ℚ] Omega)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j0 z = algebraMap Kv Omega (i0 ⟨z, hz⟩))
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family0 : CuspidalSignedFrobeniusFamilyR29.Data Kv H psi (2 * f)
      (Units.map i0.toMonoidHom b) (Units.map i0.toMonoidHom q0) (values i0))
    (hcompare0 : CyclotomicVirtualTraceComparisonInputR29.Input (HL) Omega j0) :
    ∃ Xlocal : Irr (Ambient (phi)),
      (∀ s, Xlocal (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : Omega ≃ₐ[Kv] Omega, ∃ ell : Subgroup.zpowers (phi) →* ℂˣ,
        Irr.galoisConjugate hAmbient (LocalCyclotomicRestrictionR29.localRestriction j0 tau) Xlocal =
          Xlocal.twist (ell.comp (SemidirectProduct.rightHom :
            Ambient (phi) →* Subgroup.zpowers (phi))) ∧
        j0 (LinearCharacterGalois.closure ell (generatorAut (phi)) : cyclotomicClosure) =
          tau (j0 (alpha : cyclotomicClosure)) / j0 (alpha : cyclotomicClosure) := by
  classical
  letI := lowerNormal (phi) L 1 hL (Subgroup.one_mem _)
  have htheta (l : L) : (theta) (lowerEquiv (phi) L 1 l) = (lambda) l := by
    change (rho k).character ((lowerEquiv (phi) L 1).symm
      ((lowerEquiv (phi) L 1) l)) = (rho k).character l
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨X0, hX0⟩ := E6TwistedFullScalarLocalR38.exists_extension
    K i0 j0 hcompat (phi) L hL pi psi (lambda) thetaH hquot
    hLambdaK p f hp.ne_zero horder b q0 xi sqrtP m hsqrt hb hq alpha halpha
    (theta) htheta hHL hNL hQL family0 hcompare0
  obtain ⟨Xlocal, hXlocal, _, hLocalReturn⟩ := TwistedCuspidalLocalPhaseR36.exists_upper
    D F sigma gamma f hF hcomm hbij lift hprime hgraph
    P L U hLP hUP hdis hfactor hP hL hU
    dimension rho I BIdx relativeCoset hfixed source k hAmbient hHL
    K i0 j0 hcompat alpha chi hocc hLambdaK hchiK X0 hX0
  exact ⟨Xlocal, hXlocal, hLocalReturn⟩

include hP hL hU hinv horder hp hsqrt hb hq halpha hchiK hLambdaK hquot hHL hNL hQL in
/-- The original full signed family yields one global upper and all returns. -/
theorem exists_nontoral_global
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family : ∀ v : Places (phi) K hK hI alpha,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (Base)) H psi (2 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0) (values (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j) :
    ∃ Xhat : Irr (Ambient (phi)), (∀ s, Xhat (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient (phi) ⧸ normal (phi) →* ℂˣ,
          Irr.galoisConjugate hAmbient tau.val Xhat =
            Xhat.twist (ell.comp (QuotientGroup.mk' (normal (phi)))) ∧
          (ell (generator (phi)) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  have hpower : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) ∈ K := by
    rw [halpha]
    exact xi.property
  apply OrdinaryFieldLocalGlobalUpperR32.exists_returns
    (phi) K hK hI alpha chi models hAmbient p hp (2 * f) horder hchiK hinv hpower
  intro v hv j hj
  have hcompat := base_compatibility (phi) K hK hI alpha v (models v) j hj
  obtain ⟨Xlocal, hXlocal, hLocalReturn⟩ := local_upper_nontoral
    (D := D) (F := F) (sigma := sigma) (gamma := gamma) (f := f)
    (hF := hF) (hcomm := hcomm) (hbij := hbij) (lift := lift)
    (hprime := hprime) (hgraph := hgraph) (P := P) (L := L) (U := U)
    (hLP := hLP) (hUP := hUP) (hdis := hdis) (hfactor := hfactor)
    (hP := hP) (hL := hL) (hU := hU) (dimension := dimension) (rho := rho)
    (I := I) (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed)
    (source := source) (k := k) (K := K) (chi := chi)
    (hchiK := hchiK) (hLambdaK := hLambdaK) (horder := horder) (p := p) (hp := hp)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (b := b) (q0 := q0) (xi := xi) (sqrtP := sqrtP) (m := m)
    (hsqrt := hsqrt) (hb := hb) (hq := hq) (alpha := alpha) (halpha := halpha)
    (hAmbient := hAmbient) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (iK v) j hcompat hocc (family v hv) (hcompare v hv j hj)
  exact ⟨alpha, rfl, Xlocal, hXlocal, hLocalReturn⟩

include hP hL hU hinv horder hp hchiK hLambdaK hHL hI models in
/-- The actual twisted toral branch uses its literal trivial lower character. -/
theorem exists_toral_global
    (hlambda : ∀ l : L, (lambda) l = 1)
    (halphaOne : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = 1)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0) :
    ∃ Xhat : Irr (Ambient (phi)), (∀ s, Xhat (SemidirectProduct.inl s) = chi s) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient (phi) ⧸ normal (phi) →* ℂˣ,
          Irr.galoisConjugate hAmbient tau.val Xhat =
            Xhat.twist (ell.comp (QuotientGroup.mk' (normal (phi)))) ∧
          (ell (generator (phi)) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  have hpower : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) ∈ K := by
    rw [halphaOne]
    exact K.one_mem
  have htperiod : (alpha : cyclotomicClosure) ^ (2 * f) = 1 := by
    apply Subtype.ext
    change (((alpha : cyclotomicClosure) ^ (2 * f) : cyclotomicClosure) : ℂ) = 1
    rw [IntermediateField.coe_pow, halphaOne]
  apply OrdinaryFieldLocalGlobalUpperR32.exists_returns
    (phi) K hK hI alpha chi models hAmbient p hp (2 * f) horder hchiK hinv hpower
  intro v hv j hj
  letI := lowerNormal (phi) L 1 hL (Subgroup.one_mem _)
  have htheta (n : NL) : (theta) n = 1 := by
    change (lambda) ((lowerEquiv (phi) L 1).symm n) = 1
    exact hlambda _
  obtain ⟨X0, hX0⟩ := CyclicLeviToralLocalExtensionR29.exists_extension
    (Kv := v.adicCompletion (Base)) j (phi) L hL (2 * f) horder
    alpha htperiod (theta) htheta hHL
  obtain ⟨Xlocal, hXlocal, _, hLocalReturn⟩ := TwistedCuspidalLocalPhaseR36.exists_upper
    D F sigma gamma f hF hcomm hbij lift hprime hgraph
    P L U hLP hUP hdis hfactor hP hL hU
    dimension rho I BIdx relativeCoset hfixed source k hAmbient hHL
    K (iK v) j (base_compatibility (phi) K hK hI alpha v (models v) j hj)
    alpha chi hocc hLambdaK hchiK X0 hX0
  exact ⟨alpha, rfl, Xlocal, hXlocal, hLocalReturn⟩

end Feit.E6TwistedHCGlobalR38
