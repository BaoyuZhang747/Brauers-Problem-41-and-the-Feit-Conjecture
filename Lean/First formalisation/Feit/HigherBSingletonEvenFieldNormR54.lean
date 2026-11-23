import Feit.HigherBSingletonFiniteSpecialTorusR54
import Feit.SwappedFiniteFieldNorm

/-! The original even-field singleton torus is now populated from the
actual cardinality of k. The quadratic fixed field inside the SAME L maps
into k by literal coefficient descent, and the retained finite-field norm
lands at the SAME prime-field SL3 point. No inclusion, norm-surjectivity,
conjugator or character-source conclusion is supplied as a hypothesis. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonEvenFieldNormR54
open Matrix FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open scoped MatrixGroups

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  [Field k] [Finite k] [Algebra k L]

/-- Every literal quadratic-fixed coefficient lies in the actual finite k. -/
theorem quadratic_mem_range (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
    (x : field F L 2) : (x : L) ∈ Set.range (algebraMap k L) := by
  apply (pow_card_eq_iff_range (algebraMap k L) (x : L)).mp
  rw [hcard]
  have hx : (x : L) ^ (Nat.card F ^ 2) = (x : L) :=
    (mem_field_iff F L 2 (x : L)).mp x.property
  have hp : ∀ n : ℕ, (x : L) ^ (Nat.card F ^ (2 * n)) = (x : L) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  exact hp m

/-- The coefficient-compatible inclusion is constructed, not assumed. -/
def quadraticEmbedding (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m)) :
    field F L 2 →+* k := by
  let f : field F L 2 → k := fun x => (quadratic_mem_range F L k m hcard x).choose
  have hf : ∀ x, algebraMap k L (f x) = (x : L) :=
    fun x => (quadratic_mem_range F L k m hcard x).choose_spec
  exact
    { toFun := f
      map_one' := (algebraMap k L).injective (by rw [hf, map_one]; rfl)
      map_zero' := (algebraMap k L).injective (by rw [hf, map_zero]; rfl)
      map_add' := fun x y => (algebraMap k L).injective (by rw [hf, map_add, hf, hf]; rfl)
      map_mul' := fun x y => (algebraMap k L).injective (by rw [hf, map_mul, hf, hf]; rfl) }

theorem quadraticEmbedding_apply (m : ℕ)
    (hcard : Nat.card k = Nat.card F ^ (2 * m)) (x : field F L 2) :
    algebraMap k L (quadraticEmbedding F L k m hcard x) = (x : L) :=
  (quadratic_mem_range F L k m hcard x).choose_spec

variable [IsAlgClosed L] [Algebra.IsAlgebraic k L]

/-- This is the SAME descended determinant-corrected torus, now with its
quadratic inclusion produced from the even-degree cardinality. -/
def torusSL (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m)) :
    kˣ × kˣ →* SL(3, k) :=
  HigherBSingletonFiniteSpecialTorusR54.torusSL F L k
    (quadraticEmbedding F L k m hcard) (quadraticEmbedding_apply F L k m hcard)

theorem torusSL_injective (m : ℕ)
    (hcard : Nat.card k = Nat.card F ^ (2 * m)) :
    Function.Injective (torusSL F L k m hcard) :=
  HigherBSingletonFiniteSpecialTorusR54.torusSL_injective F L k
    (quadraticEmbedding F L k m hcard) (quadraticEmbedding_apply F L k m hcard)

/-- Actual norm surjectivity, with the period derived from card(k), on
the literal pair and the original quadratic element d. -/
theorem exists_norm (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
    (d : (field F L 2)ˣ) :
    ∃ x : kˣ,
      LangNormCarrier.twistedProduct (SwappedFiniteFieldNorm.action (Nat.card F))
        (x, 1) (2 * m) =
      HigherBSingletonFiniteSpecialTorusR54.basePair F L k
        (quadraticEmbedding F L k m hcard) d := by
  letI : Finite (field F L 2) := finite F L 2 (by decide)
  letI : Algebra (field F L 2) k := (quadraticEmbedding F L k m hcard).toAlgebra
  have hdegree : Module.finrank (field F L 2) k = m := by
    apply Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card (field F L 2))
    have hc : Nat.card k = Nat.card (field F L 2) ^ m := by
      rw [card F L 2 (by decide), ← pow_mul]
      exact hcard
    exact (Module.natCard_eq_pow_finrank (K := field F L 2) (V := k)).symm.trans hc
  obtain ⟨x, hx⟩ := SwappedFiniteFieldNorm.exists_norm (field F L 2) k
    (Nat.card F) (card F L 2 (by decide)) d
  refine ⟨x, ?_⟩
  change LangNormCarrier.twistedProduct (SwappedFiniteFieldNorm.action (Nat.card F))
    (x, 1) (2 * m) =
    (Units.map (quadraticEmbedding F L k m hcard).toMonoidHom d,
      (Units.map (quadraticEmbedding F L k m hcard).toMonoidHom d) ^ Nat.card F)
  have hmap : algebraMap (field F L 2) k = quadraticEmbedding F L k m hcard :=
    RingHom.algebraMap_toAlgebra _
  have hu : Units.map (algebraMap (field F L 2) k) d =
      Units.map (quadraticEmbedding F L k m hcard).toMonoidHom d := by
    apply Units.ext
    change algebraMap (field F L 2) k (d : field F L 2) =
      quadraticEmbedding F L k m hcard (d : field F L 2)
    rw [hmap]
  rw [hdegree, hu] at hx
  exact hx

/-- Transport of the derived norm to the SAME original SL3 matrix. -/
theorem exists_original_torus_norm (m : ℕ)
    (hcard : Nat.card k = Nat.card F ^ (2 * m)) (d : (field F L 2)ˣ) :
    ∃ x : kˣ,
      torusSL F L k m hcard
        (LangNormCarrier.twistedProduct (SwappedFiniteFieldNorm.action (Nat.card F))
          (x, 1) (2 * m)) =
      SpecialLinearGroup.map
        (HigherBSingletonFiniteSpecialTorusR54.primeMap F L k
          (quadraticEmbedding F L k m hcard))
        (E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)) d) := by
  obtain ⟨x, hx⟩ := exists_norm F L k m hcard d
  refine ⟨x, ?_⟩
  rw [hx]
  exact HigherBSingletonFiniteSpecialTorusR54.basePair_original F L k
    (quadraticEmbedding F L k m hcard) (quadraticEmbedding_apply F L k m hcard) d

end Feit.HigherBSingletonEvenFieldNormR54
