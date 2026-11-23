import Feit.TrialityNegativeEvenMatchedR33
import Feit.TrialityCuspidalOddR33
import Feit.FinitePlaceLocalModels
import Feit.SameRootCyclotomicLineR29

/-! The original negative triality cusp, with the normalization root and
compatible completion models chosen from native results. The original signed
family is uniform only in its coefficient extensions. No normalized return,
lower norm solution, character extension or matched conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNegativeOriginalR33
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open scoped MatrixGroups

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

def compatibleModels {S : Type*} [Group S] [Finite S] (phi : MulAut S)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (alpha : cyclotomicClosureˣ)
    (hc : FinitePlaceGalois.CompletionInput (baseField phi K hK hI alpha)
      (coefficientField phi K hK hI alpha)) : Models phi K hK hI alpha := by
  letI : IsGalois ℚ (coefficientField phi K hK hI alpha) :=
    (finiteAmbient phi K hK hI alpha).toAmbient.field_isGalois
  exact CyclotomicLocalKummer.LocalModel.chooseModels hc

private theorem negative_root (r : ℕ) (hr : 0 < r) :
    ∃ alpha : cyclotomicClosureˣ, ((alpha : cyclotomicClosure) : ℂ) ^ r = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hr
  obtain ⟨alpha, he⟩ := SameRootCyclotomicLineR29.exists_same_root_unit
    z (-1) r 2 hr (by decide) hz (by norm_num)
  exact ⟨alpha, by rw [he]; exact hz⟩

def UniformRaw {S : Type*} [Group S] [Finite S] (phi : MulAut S) (r : ℕ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (chi : Irr S) (hchi : chi.field = ⊥) (p : ℕ) (b q0 : Kˣ) :=
  ∀ (alpha : cyclotomicClosureˣ) (v : Places phi K hK hI alpha),
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    CuspidalSignedFrobeniusFamilyR29.Data
      (v.adicCompletion (baseField phi K hK hI alpha)) S phi r
      (Units.map (localBaseEmbedding phi K hK hI alpha v).toMonoidHom b)
      (Units.map (localBaseEmbedding phi K hK hI alpha v).toMonoidHom q0)
      (CuspidalWholeCarrierLocalR33.localValues K
        (localBaseEmbedding phi K hK hI alpha v) chi (by rw [hchi]; exact bot_le))

def UniformCompare {S : Type*} [Group S] [Finite S] (phi : MulAut S)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (hc : ∀ alpha : cyclotomicClosureˣ,
      FinitePlaceGalois.CompletionInput (baseField phi K hK hI alpha)
        (coefficientField phi K hK hI alpha)) (p : ℕ) : Prop :=
  ∀ (alpha : cyclotomicClosureˣ) (v : Places phi K hK hI alpha),
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    ∀ (j : cyclotomicClosure →ₐ[ℚ] (compatibleModels phi K hK hI alpha (hc alpha) v).closure),
    (∀ x : coefficientField phi K hK hI alpha,
      j (IntermediateField.inclusion (finiteAmbient phi K hK hI alpha).toAmbient.field_le_closure x) =
        (compatibleModels phi K hK hI alpha (hc alpha) v).coefficientEmbedding x) →
    CyclotomicVirtualTraceComparisonInputR29.Input
      (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)
      (compatibleModels phi K hK hI alpha (hc alpha) v).closure j

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)
  (f : ℕ) (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (hK4 : K = cyclotomicField 4)
  (chi : Irr S) (hchi : chi.field = ⊥) (hinv : ∀ s, chi (phi s) = chi s)
  (b q0 : Kˣ) (a : ℤ) (hb : b = (-1 : Kˣ) * q0 ^ a)
  (hA : BrauerRealisationInput (Ambient phi))
  (hB : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
  (hc : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField phi K hK hI alpha)
      (coefficientField phi K hK hI alpha))

local notation "HL" => CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S)) HL

include A hK4 hchi hinv hb in
/-- The original negative cusp in characteristic two, without a root or model input. -/
theorem even_from_uniform
    (hHL : BrauerRealisationInput HL) (hNL : BrauerRealisationInput NL)
    (hQL : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
      BrauerRealisationInput (HL ⧸ NL))
    {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k] [CharP k 2]
    (hF : Nat.card F = 2) (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (TrialityUnipotentEvenNormR33.sigma (F := F) (k := k)).toRingHom M))
    (hf : Module.finrank F k = f) (hq : (q0 : K) = (2 : K) ^ (3 * f))
    (D : UniformRaw phi (3 * f) K hK hI chi hchi 2 b q0)
    (C : UniformCompare phi K hK hI hc 2) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hB) := by
  have hr : 0 < 3 * f := by rw [← A.order]; exact orderOf_pos phi
  obtain ⟨alpha, halpha⟩ := negative_root (3 * f) hr
  exact TrialityNegativeEvenMatchedR33.exists_original_negative_even
    (F := F) (k := k) (hF := hF) (iota := iota) (hiota := hiota) (phi := phi)
    (he := he) (f := f) (hf := hf) (A := A) (K := K) (hK := hK) (hI := hI)
    (hK4 := hK4) (alpha := alpha) (chi := chi) (hchi := hchi) (hinv := hinv)
    (b := b) (q0 := q0) (a := a) (hb := hb) (hq := hq) (halpha := halpha)
    (models := compatibleModels phi K hK hI alpha (hc alpha)) (hA := hA)
    hHL hNL hQL hB (D alpha) (C alpha)

include A hK4 hchi hinv hb in
/-- The original negative cusp in odd characteristic, with the same native choices. -/
theorem odd_from_uniform
    (hHL : BrauerRealisationInput HL) (hNL : BrauerRealisationInput NL)
    (hQL : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
      BrauerRealisationInput (HL ⧸ NL))
    (p : ℕ) (hp : p.Prime) (hq : (q0 : K) = (p : K) ^ (3 * f))
    {F k L : Type*} [Field F] [Finite F] [Field k] [Finite k]
    [Algebra F k] [Algebra.IsAlgebraic F k] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (e : k →+* L) (hf : 0 < f) (hF : Nat.card F = p)
    (hcard : Nat.card k = p ^ f) (h2k : (2 : k) ≠ 0)
    (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
    (he : ∀ M, phi (iota M) = iota (Matrix.SpecialLinearGroup.map
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F k).toRingHom M))
    (D : UniformRaw phi (3 * f) K hK hI chi hchi p b q0)
    (C : UniformCompare phi K hK hI hc p) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hB) := by
  obtain ⟨alpha, halpha⟩ := negative_root (3 * f) (Nat.mul_pos (by decide) hf)
  exact TrialityCuspidalOddR33.exists_original_odd_matched
    (phi := phi) (f := f) (A := A) (K := K) (hK := hK) (hI := hI) (hK4 := hK4)
    (alpha := alpha) (chi := chi) (hchi := hchi) (hinv := hinv)
    (p := p) (hp := hp) (b := b) (xi := -1) (q0 := q0) (a := a) (hb := hb)
    (hq := hq) (halpha := by simpa using halpha)
    (models := compatibleModels phi K hK hI alpha (hc alpha)) (hA := hA)
    hHL hNL hQL (D alpha) (C alpha) e hf hF hcard h2k iota hiota he rfl hB

end Feit.TrialityNegativeOriginalR33
