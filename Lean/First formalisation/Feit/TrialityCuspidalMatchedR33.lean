import Feit.CuspidalWholeCarrierGlobalR33
import Feit.TrialityUnipotentConclusionR33
import Feit.G2OriginalIsolatedOddR29

/-! The original full-period cuspidal upper is matched with the same
constructed C4 line. The lower data and word power are internal outputs of
the characteristic-specific norm constructions, never published inputs.
The genuine raw signed family is not replaced by a return hypothesis. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCuspidalMatchedR33
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityUnipotentNormCarrierR32

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)
  (f : ℕ) (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (hK4 : K = cyclotomicField 4)
  (alpha : cyclotomicClosureˣ) (chi : Irr S)
  (hchi : chi.field = ⊥) (hinv : ∀ s, chi (phi s) = chi s)
  (p : ℕ) (hp : p.Prime) (b xi q0 : Kˣ) (a : ℤ)
  (hb : b = xi * q0 ^ a) (hq : (q0 : K) = (p : K) ^ (3 * f))
  (halpha : (((alpha : cyclotomicClosure) : ℂ) ^ (3 * f)) = ((xi : K) : ℂ))
  (models : Models phi K hK hI alpha)
  (hA : BrauerRealisationInput (Ambient phi))

local notation "E" => coefficientField phi K hK hI alpha
local notation "Base" => baseField phi K hK hI alpha
local notation "iK" => localBaseEmbedding phi K hK hI alpha
local notation "HL" => CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf
  (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S)) (HL)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include A hK4 hchi hinv hp hb hq halpha in
theorem exists_raw_matched
    (hHL : BrauerRealisationInput (HL)) (hNL : BrauerRealisationInput (NL))
    (hQL : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
      BrauerRealisationInput ((HL) ⧸ (NL)))
    (D : ∀ v : Places phi K hK hI alpha,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) S phi (3 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0)
        (CuspidalWholeCarrierLocalR33.localValues K (iK v) chi (by rw [hchi]; exact bot_le)))
    (hcompare : ∀ (v : Places phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j)
    (u x : S) (hu : orderOf u = 4) (hfu : phi u = u) (hx : Commute x u)
    (hpower : word phi x ^ (3 * f) ∈ lower phi u)
    (low : TrialityUnipotentC4LineR32.Data phi u x alpha)
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  have hchiK : chi.field ≤ K := by rw [hchi]; exact bot_le
  obtain ⟨Z, hZn, hreturns⟩ := CuspidalWholeCarrierGlobalR33.exists_returns
    phi K hK hI alpha chi hchiK hinv (3 * f) A.order p hp b xi q0 a hb hq
    halpha models hA hHL hNL hQL D hcompare
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi) := by
    rw [G2OriginalIsolatedOddR29.action_eq phi (3 * f) A]
    exact A.equivalence.injective
  have hpw : word phi x ^ orderOf phi ∈ lower phi u := by
    rwa [A.order]
  obtain ⟨P, hcard, hcyclic, hdegree, hfaithful, hfield⟩ :=
    TrialityC4MatchedPairR33.matched_of_same_upper phi u x hu hfu hx hfaith hpw
      alpha low chi Z hZn hA (hBH (CyclicNormCarrier.carrier (lower phi u) (word phi x))) (by
        intro tau hfix
        have hfixK : FixesFieldInCyclotomicClosure K tau := by rwa [hK4]
        let t : (IntermediateField.restrict hK).fixingSubgroup :=
          ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
            ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
        obtain ⟨ell, heq, hvalue⟩ := hreturns t
        refine ⟨ell, heq, ?_⟩
        apply Units.ext
        rw [hvalue]
        simp only [CyclotomicKummerCocycle.complexRatio, Units.coe_map]
        rw [CyclotomicKummerCocycle.ratio_val]
        rfl)
  exact ⟨TrialityUnipotentConclusionR33.ofPair (hBA := hA) (hBH := hBH)
    (CyclicNormCarrier.carrier (lower phi u) (word phi x)) P
    hcard hcyclic hdegree hfaithful hfield
    ((G2OriginalIsolatedOddR29.action_image phi (3 * f) A).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top phi (3 * f) A chi hinv).symm)⟩

end Feit.TrialityCuspidalMatchedR33
