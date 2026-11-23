import Feit.FiniteFrobeniusFixedFieldR6

/-! The embeddings of the actual q^r-fixed subfield are precisely the
literal q-power embeddings in the SAME ambient field. The enumeration is
constructed from finite-field Frobenius and the proved original dimension;
no embedding list or spectral equality is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.FiniteFrobeniusEmbeddingEnumerationR7
open FiniteFrobeniusFixedFieldR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (r : ℕ)

local instance baseFintype : Fintype F := Fintype.ofFinite F

def embedding (j : Fin r) : field F L r →ₐ[F] L :=
  (field F L r).val.comp
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F (field F L r)) ^ j.val).toAlgHom

theorem embedding_apply (j : Fin r) (x : field F L r) :
    embedding F L r j x = (x : L) ^ (Nat.card F ^ j.val) := by
  have hh : ((FiniteField.frobeniusAlgEquivOfAlgebraic F (field F L r)) ^ j.val) x =
      x ^ (Nat.card F ^ j.val) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  change (((FiniteField.frobeniusAlgEquivOfAlgebraic F (field F L r)) ^ j.val) x : L) = _
  rw [hh]
  exact map_pow (field F L r).subtype x _

theorem embedding_injective (hr : 0 < r) : Function.Injective (embedding F L r) := by
  letI : Finite (field F L r) := finite F L r hr
  intro i j hij
  have hh : (FiniteField.frobeniusAlgEquivOfAlgebraic F (field F L r)) ^ i.val =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F (field F L r)) ^ j.val := by
    ext x
    exact DFunLike.congr_fun hij x
  have hi : i.val < Module.finrank F (field F L r) := by
    rw [finrank F L r hr]
    exact i.isLt
  have hj : j.val < Module.finrank F (field F L r) := by
    rw [finrank F L r hr]
    exact j.isLt
  have he := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F
    (field F L r)).1 (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hh
  exact Fin.ext (congrArg (fun z : Fin (Module.finrank F (field F L r)) => z.val) he)

def embeddingsEquiv (hr : 0 < r) : Fin r ≃ (field F L r →ₐ[F] L) := by
  letI : Finite (field F L r) := finite F L r hr
  exact Equiv.ofBijective (embedding F L r)
    ((embedding_injective F L r hr).bijective_of_nat_card_le (by
      rw [Nat.card_fin]
      exact (card_algHom_le_finrank F (field F L r) L).trans_eq (finrank F L r hr)))

theorem embeddingsEquiv_apply (hr : 0 < r) (j : Fin r) (x : field F L r) :
    embeddingsEquiv F L r hr j x = (x : L) ^ (Nat.card F ^ j.val) :=
  embedding_apply F L r j x

end Feit.FiniteFrobeniusEmbeddingEnumerationR7
