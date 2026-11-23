import Feit.TrialityCuspidalMatchedR33
import Feit.TrialityUnipotentOddLowerR33

/-! The original odd-characteristic negative triality cusp. Its finite-field
matrix descent and parameter norm construct the lower data, and its genuine
raw signed cohomology constructs the upper. The same prescribed alpha is
used throughout. There is no norm, line, extension or return input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCuspidalOddR33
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


open scoped MatrixGroups
open TrialityUnipotentMatricesR33 FiniteFieldFixedMatricesR3

include A hK4 hchi hinv hp hb hq halpha in
theorem exists_original_odd_matched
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
    {F k L : Type*} [Field F] [Finite F] [Field k] [Finite k]
    [Algebra F k] [Algebra.IsAlgebraic F k] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (e : k →+* L) (hf : 0 < f) (hF : Nat.card F = p)
    (hcard : Nat.card k = p ^ f) (h2k : (2 : k) ≠ 0)
    (iota : Matrix.SpecialLinearGroup (Fin 3) k →* S)
    (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (qFrobeniusEquiv F k).toRingHom M))
    (hxi : xi = -1)
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  have hminus : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1 := by
    rw [halpha, hxi]
    simp
  have hcardF : Nat.card k = Nat.card F ^ f := by rwa [hF]
  obtain ⟨hu, hfu⟩ := TrialityUnipotentMatricesR33.original_odd
    iota hiota phi (qFrobeniusEquiv F k) he h2k
  obtain ⟨x, hx, hpower, _hinter, _hcover, _hcardH, ⟨low⟩⟩ :=
    TrialityUnipotentOddLowerR33.original_odd_lower e f hf hcardF h2k
      iota hiota phi he A.order alpha hminus
  have hpw : word phi x ^ (3 * f) ∈ lower phi (iota oddMatrix) := by
    rw [hpower]
    simpa only [map_pow] using (lower phi (iota oddMatrix)).pow_mem
      (Subgroup.mem_zpowers (SemidirectProduct.inl (iota oddMatrix) : Ambient phi)) 2
  exact TrialityCuspidalMatchedR33.exists_raw_matched phi f A K hK hI hK4 alpha chi
    hchi hinv p hp b xi q0 a hb hq halpha models hA hHL hNL hQL D hcompare
    (iota oddMatrix) x hu hfu hx hpw low
    hBH

end Feit.TrialityCuspidalOddR33
