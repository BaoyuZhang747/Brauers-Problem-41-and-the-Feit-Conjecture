import Feit.TypeA4PairTorusWeylSubgroupR23
import Feit.TypeA4PairWordRootTransportR22

/-! Every element of the existing matrix torus/simple-unit subgroup has one
literal torus-times-word expression. The same expression reduces all inverse
simple-root conjugations to the existing word-root maps with explicit scalar.
Positive word-root membership and identification with an original Carter
normalizer remain separate; no global Bruhat or word-independence claim occurs. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.TypeA4PairNormalizerWordFactorizationR24
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRootParametersR21 TypeA4PairTorusMatricesR21
open TypeA4PairTorusRootConjugationR21 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairQuarterTurnUnitR21 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairWordRootCentralizerR22 TypeA4PairWordRootTransportR22

attribute [local instance] rootFintype

section CommRing
variable (k : Type*) [CommRing k]

theorem wordUnit_mem_simpleWeylGenerated (w : List (Fin 8)) :
    wordUnit k w ∈ simpleWeylGenerated k := by
  induction w with
  | nil =>
      rw [wordUnit_nil]
      exact (simpleWeylGenerated k).one_mem
  | cons i w ih =>
      rw [wordUnit_cons]
      exact (simpleWeylGenerated k).mul_mem ih
        (simpleUnit_mem_simpleWeylGenerated k i)

theorem exists_wordUnit_of_mem_simpleWeylGenerated
    (x : (Matrix Index Index k)ˣ) (hx : x ∈ simpleWeylGenerated k) :
    ∃ w : List (Fin 8), wordUnit k w = x := by
  change x ∈ Subgroup.closure (Set.range (simpleUnit k)) at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], by rw [wordUnit_cons, wordUnit_nil, one_mul]⟩
  | one => exact ⟨[], wordUnit_nil k⟩
  | mul x y hx hy ihx ihy =>
      obtain ⟨w, rfl⟩ := ihx
      obtain ⟨v, rfl⟩ := ihy
      exact ⟨v ++ w, wordUnit_append k v w⟩
  | inv x hx ih =>
      obtain ⟨w, rfl⟩ := ih
      exact ⟨inverseWord w, wordUnit_inverseWord k w⟩

theorem mem_matrixN_iff_exists_torus_word (x : (Matrix Index Index k)ˣ) :
    x ∈ matrixN k ↔ ∃ (t : glued →+ Additive kˣ) (w : List (Fin 8)),
      torusUnit k t * wordUnit k w = x := by
  change x ∈ (↑(matrixTorus k ⊔ simpleWeylGenerated k) : Set (Matrix Index Index k)ˣ) ↔ _
  rw [show (↑(matrixTorus k ⊔ simpleWeylGenerated k) : Set (Matrix Index Index k)ˣ) =
      (matrixTorus k : Set (Matrix Index Index k)ˣ) *
        (simpleWeylGenerated k : Set (Matrix Index Index k)ˣ) from
    Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (simpleWeylGenerated_le_normalizer_matrixTorus k)]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨t, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := exists_wordUnit_of_mem_simpleWeylGenerated k b hb
    exact ⟨t.toAdd, w, hab⟩
  · rintro ⟨t, w, rfl⟩
    exact ⟨torusUnit k t, ⟨Multiplicative.ofAdd t, rfl⟩,
      wordUnit k w, wordUnit_mem_simpleWeylGenerated k w, rfl⟩

end CommRing

variable (k : Type*) [Field k]

theorem inverse_torus_word_rootHom (t : glued →+ Additive kˣ)
    (w : List (Fin 8)) (i : Fin 8) (a : k) :
    (torusUnit k t * wordUnit k w)⁻¹ * rootHom k i (Multiplicative.ofAdd a) *
        (torusUnit k t * wordUnit k w) =
      wordRootHom k (inverseWord w) i
        (Multiplicative.ofAdd (((t (basisRoot i).val).toMul⁻¹).val * a)) := by
  have ht : (torusUnit k t)⁻¹ * rootHom k i (Multiplicative.ofAdd a) *
      torusUnit k t = rootHom k i
        (Multiplicative.ofAdd (((t (basisRoot i).val).toMul⁻¹).val * a)) := by
    simpa only [torusUnit_neg, inv_inv, AddMonoidHom.neg_apply, _root_.toMul_neg]
      using torus_rootHom_conjugation k (-t) i a
  calc
    _ = (wordUnit k w)⁻¹ *
        ((torusUnit k t)⁻¹ * rootHom k i (Multiplicative.ofAdd a) * torusUnit k t) *
        wordUnit k w := by simp only [mul_inv_rev, mul_assoc]
    _ = (wordUnit k w)⁻¹ * rootHom k i
        (Multiplicative.ofAdd (((t (basisRoot i).val).toMul⁻¹).val * a)) *
        wordUnit k w := by rw [ht]
    _ = _ := by rw [wordRootHom_apply, wordUnit_inverseWord, inv_inv]

theorem exists_torus_word_inverse_rootHom (x : (Matrix Index Index k)ˣ)
    (hx : x ∈ matrixN k) :
    ∃ (t : glued →+ Additive kˣ) (w : List (Fin 8)),
      torusUnit k t * wordUnit k w = x ∧
      ∀ (i : Fin 8) (a : k),
        x⁻¹ * rootHom k i (Multiplicative.ofAdd a) * x =
          wordRootHom k (inverseWord w) i
            (Multiplicative.ofAdd (((t (basisRoot i).val).toMul⁻¹).val * a)) := by
  obtain ⟨t, w, rfl⟩ := (mem_matrixN_iff_exists_torus_word k x).mp hx
  exact ⟨t, w, rfl, inverse_torus_word_rootHom k t w⟩

end Feit.TypeA4PairNormalizerWordFactorizationR24
