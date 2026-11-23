import Feit.TrialityCuspidalMatchedR33
import Feit.TrialityUnipotentMatricesR33

/-! The positive triality cusp uses the native fixed order-four matrix and
the word with x=1. Its lower line has alpha=1. No norm solution, trace-one
parameter or chosen lower geometry is an input to either original case.
The upper remains the same original full-period raw signed family. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityPositiveCuspidalOriginalR33
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityUnipotentNormCarrierR32 TrialityUnipotentMatricesR33
open scoped MatrixGroups

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)
  (f : ℕ) (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (hK4 : K = cyclotomicField 4) (chi : Irr S)
  (hchi : chi.field = ⊥) (hinv : ∀ s, chi (phi s) = chi s)
  (p : ℕ) (hp : p.Prime) (b q0 : Kˣ) (a : ℤ)
  (hb : b = q0 ^ a) (hq : (q0 : K) = (p : K) ^ (3 * f))
  (models : Models phi K hK hI 1)
  (hA : BrauerRealisationInput (Ambient phi))

local notation "E" => coefficientField phi K hK hI 1
local notation "Base" => baseField phi K hK hI 1
local notation "iK" => localBaseEmbedding phi K hK hI 1
local notation "HL" => CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf
  (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S)) (HL)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

variable (hHL : BrauerRealisationInput ((CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1))) (hNL : BrauerRealisationInput ((Subgroup.subgroupOf (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S)) (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1))))
  (hQL : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
    BrauerRealisationInput (((CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)) ⧸ ((Subgroup.subgroupOf (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S)) (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)))))
  (D : ∀ v : Places phi K hK hI 1,
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (baseField phi K hK hI 1)) S phi (3 * f)
      (Units.map ((localBaseEmbedding phi K hK hI 1) v).toMonoidHom b) (Units.map ((localBaseEmbedding phi K hK hI 1) v).toMonoidHom q0)
      (CuspidalWholeCarrierLocalR33.localValues K ((localBaseEmbedding phi K hK hI 1) v) chi (by rw [hchi]; exact bot_le)))
  (hcompare : ∀ (v : Places phi K hK hI 1),
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
    (∀ x : (coefficientField phi K hK hI 1), j (IntermediateField.inclusion
      (finiteAmbient phi K hK hI 1).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
    CyclotomicVirtualTraceComparisonInputR29.Input ((CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)) (models v).closure j)

include A hK4 hchi hinv hp hb hq hHL hNL hQL D hcompare in
/-- Internal attachment to the same native fixed matrix; original cases follow. -/
theorem exists_positive_from_fixed (u : S) (hu : orderOf u = 4) (hfu : phi u = u)
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  obtain ⟨low⟩ := TrialityUnipotentC4LineR32.positive_line phi u hu hfu f A.order
  have hpower : word phi 1 ^ (3 * f) ∈ lower phi u := by
    simpa only [A.order] using TrialityC4MatchedPairR33.positive_word_power phi u
  exact TrialityCuspidalMatchedR33.exists_raw_matched phi f A K hK hI hK4 1 chi
    hchi hinv p hp b 1 q0 a (by simpa using hb) hq (by simp)
    models hA hHL hNL hQL D hcompare u 1 hu hfu (Commute.one_left u) hpower low hBH

include A hK4 hchi hinv hp hb hq hHL hNL hQL D hcompare in
/-- The original odd-characteristic positive cusp, with literal diag(R,1). -/
theorem exists_original_positive_odd
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
    (hF : Nat.card F = p) (h2k : (2 : k) ≠ 0)
    (iota : Matrix.SpecialLinearGroup (Fin 3) k →* S)
    (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv.toRingHom M))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  obtain ⟨hu, hfu⟩ := original_odd iota hiota phi
    (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv he h2k
  exact exists_positive_from_fixed phi f A K hK hI hK4 chi hchi hinv p hp
    b q0 a hb hq models hA hHL hNL hQL D hcompare (iota oddMatrix) hu hfu hBH

include A hK4 hchi hinv hp hb hq hHL hNL hQL D hcompare in
/-- The original characteristic-two positive cusp, with literal I+E12+E23. -/
theorem exists_original_positive_even
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k] [CharP k 2]
    (hF : Nat.card F = p) (hp2 : p = 2)
    (iota : Matrix.SpecialLinearGroup (Fin 3) k →* S)
    (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv.toRingHom M))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  obtain ⟨hu, hfu, _, _, _⟩ := original_even (k := k) (S := S) iota hiota phi
    (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv he
  exact exists_positive_from_fixed phi f A K hK hI hK4 chi hchi hinv p hp
    b q0 a hb hq models hA hHL hNL hQL D hcompare
    (iota (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k))) hu hfu hBH

/-- Choose only compatible completion fields and embeddings, at alpha=1. -/
def positiveModels
    (hcompletion : FinitePlaceGalois.CompletionInput (Base) (E)) :
    Models phi K hK hI 1 := by
  letI : IsGalois ℚ (E) := (finiteAmbient phi K hK hI 1).toAmbient.field_isGalois
  exact CyclotomicLocalKummer.LocalModel.chooseModels hcompletion

variable (hcompletion : FinitePlaceGalois.CompletionInput ((baseField phi K hK hI 1)) ((coefficientField phi K hK hI 1)))
  (uniformCompare : ∀ (v : Places phi K hK hI 1),
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    ∀ (j : cyclotomicClosure →ₐ[ℚ] (positiveModels phi K hK hI hcompletion v).closure),
    (∀ x : (coefficientField phi K hK hI 1), j (IntermediateField.inclusion
      (finiteAmbient phi K hK hI 1).toAmbient.field_le_closure x) =
        (positiveModels phi K hK hI hcompletion v).coefficientEmbedding x) →
    CyclotomicVirtualTraceComparisonInputR29.Input ((CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1))
      (positiveModels phi K hK hI hcompletion v).closure j)

include A hK4 hchi hinv hp hb hq hHL hNL hQL D hcompletion uniformCompare in
/-- The odd positive cusp with the completion models constructed from their input. -/
theorem original_positive_odd_from_completion
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
    (hF : Nat.card F = p) (h2k : (2 : k) ≠ 0)
    (iota : Matrix.SpecialLinearGroup (Fin 3) k →* S)
    (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv.toRingHom M))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  exact exists_original_positive_odd phi f A K hK hI hK4 chi hchi hinv p hp
    b q0 a hb hq (positiveModels phi K hK hI hcompletion) hA
    hHL hNL hQL D uniformCompare F k hF h2k iota hiota he hBH

include A hK4 hchi hinv hp hb hq hHL hNL hQL D hcompletion uniformCompare in
/-- The even positive cusp with the completion models constructed from their input. -/
theorem original_positive_even_from_completion
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k] [CharP k 2]
    (hF : Nat.card F = p) (hp2 : p = 2)
    (iota : Matrix.SpecialLinearGroup (Fin 3) k →* S)
    (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv.toRingHom M))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  exact exists_original_positive_even phi f A K hK hI hK4 chi hchi hinv p hp
    b q0 a hb hq (positiveModels phi K hK hI hcompletion) hA
    hHL hNL hQL D uniformCompare F k hF hp2 iota hiota he hBH

end Feit.TrialityPositiveCuspidalOriginalR33
