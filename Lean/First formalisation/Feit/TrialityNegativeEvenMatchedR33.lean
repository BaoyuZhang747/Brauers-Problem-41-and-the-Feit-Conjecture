import Feit.TrialityCuspidalMatchedR33
import Feit.TrialityUnipotentEvenNormR33

/-! The negative triality cusp in characteristic two, on the same original
finite field, positive Frobenius action, prescribed A2 embedding and alpha.
The trace-selected lower pair and all word/carrier hypotheses are deductions.
The upper inputs remain the actual raw signed family and trace comparison. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNegativeEvenMatchedR33
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityUnipotentNormCarrierR32 TrialityUnipotentMatricesR33
open TrialityUnipotentEvenNormR33
open scoped MatrixGroups

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k]
  [Algebra F k] [CharP k 2]
  {S : Type*} [Group S] [Fintype S]
  (hF : Nat.card F = 2) (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
  (phi : MulAut S)
  (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
    (sigma (F := F) (k := k)).toRingHom M))
  (f : ℕ) (hf : Module.finrank F k = f)
  (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (hK4 : K = cyclotomicField 4)
  (alpha : cyclotomicClosureˣ) (chi : Irr S)
  (hchi : chi.field = ⊥) (hinv : ∀ s, chi (phi s) = chi s)
  (b q0 : Kˣ) (a : ℤ)
  (hb : b = (-1 : Kˣ) * q0 ^ a) (hq : (q0 : K) = (2 : K) ^ (3 * f))
  (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1)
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

include hF hiota he hf A hK4 hchi hinv hb hq halpha in
/-- The original even negative cusp has the full C4 pair and character witnesses. -/
theorem exists_original_negative_even
    (hHL : BrauerRealisationInput (HL)) (hNL : BrauerRealisationInput (NL))
    (hQL : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
      BrauerRealisationInput ((HL) ⧸ (NL)))
    (hB : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (D : ∀ v : Places phi K hK hI alpha,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) S phi (3 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0)
        (CuspidalWholeCarrierLocalR33.localValues K (iK v) chi (by rw [hchi]; exact bot_le)))
    (hcompare : ∀ (v : Places phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hB) := by
  obtain ⟨hu, hfu, hcomm, _, _⟩ := original_even (k := k) (S := S)
    iota hiota phi (sigma (F := F) (k := k)) he
  obtain ⟨c, _, hp, _, _, _, ⟨low⟩⟩ := original_even_lower hF iota hiota phi he
    f hf A.order alpha halpha
  have hpower : word phi ((iota.comp additiveHom) c) ^ (3 * f) ∈
      lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))) := by
    rw [hp]
    simpa only [map_pow] using
      (lower phi (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)))).pow_mem
        (Subgroup.mem_zpowers (SemidirectProduct.inl
          (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))) : Ambient phi)) 2
  exact TrialityCuspidalMatchedR33.exists_raw_matched phi f A K hK hI hK4 alpha chi
    hchi hinv 2 Nat.prime_two b (-1) q0 a hb hq (by simpa using halpha)
    models hA hHL hNL hQL D hcompare
    (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)))
    ((iota.comp additiveHom) c) hu hfu (hcomm c) hpower low hB

end Feit.TrialityNegativeEvenMatchedR33
