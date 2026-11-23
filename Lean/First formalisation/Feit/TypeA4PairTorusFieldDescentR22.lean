import Feit.TypeA4PairRootFieldEmbeddingR22
import Feit.TypeA4PairTorusGenerationR21

/-! Field descent of the SAME original lattice torus. The eight basis-root
entries recover nonzero smaller-field units, and the original fundamental
characters construct their lift. No global matrix decomposition is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeA4PairTorusFieldDescentR22
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairTorusMatricesR21
open TypeA4PairFundamentalTorusR21 TypeA4PairTorusGenerationR21
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

def mapCharacter (t : glued →+ Additive Eˣ) : glued →+ Additive Lˣ :=
  (Units.map e.toMonoidHom).toAdditive.comp t

theorem mapCharacter_apply (t : glued →+ Additive Eˣ) (x : glued) :
    (mapCharacter e t x).toMul = Units.map e.toMonoidHom (t x).toMul := rfl

theorem unitEmbedding_torusUnit (t : glued →+ Additive Eˣ) :
    unitEmbedding e (torusUnit E t) = torusUnit L (mapCharacter e t) := by
  apply Units.ext
  rw [unitEmbedding_val, torusUnit_val, torusUnit_val, Matrix.diagonal_map (map_zero e)]
  congr 1
  funext a
  cases a with
  | inl i => exact map_one e
  | inr r => rfl

theorem mapCharacter_fundamentalPoint (i : Fin 8) (a : Eˣ) :
    mapCharacter e (fundamentalPoint E i a) =
      fundamentalPoint L i (Units.map e.toMonoidHom a) := by
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  change Units.map e.toMonoidHom (a ^ rootBasis.repr x i) =
    (Units.map e.toMonoidHom a) ^ rootBasis.repr x i
  exact map_zpow (Units.map e.toMonoidHom) a _

theorem mapCharacter_sum (f : Fin 8 → glued →+ Additive Eˣ) :
    mapCharacter e (∑ i, f i) = ∑ i, mapCharacter e (f i) := by
  apply AddMonoidHom.ext
  intro x
  simp only [mapCharacter, AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, map_sum]

theorem exists_character_of_basis_values (t : glued →+ Additive Lˣ)
    (h : ∀ i : Fin 8, (t (rootBasis i)).toMul.val ∈ Set.range e) :
    ∃ tE : glued →+ Additive Eˣ, mapCharacter e tE = t := by
  have hu : ∀ i : Fin 8, ∃ a : Eˣ,
      Units.map e.toMonoidHom a = (t (rootBasis i)).toMul := by
    intro i
    obtain ⟨a, ha⟩ := h i
    have hn : a ≠ 0 := by
      intro hz
      apply (t (rootBasis i)).toMul.ne_zero
      exact ha.symm.trans (by rw [hz, map_zero])
    refine ⟨Units.mk0 a hn, ?_⟩
    apply Units.ext
    exact ha
  choose a ha using hu
  refine ⟨∑ i, fundamentalPoint E i (a i), ?_⟩
  rw [mapCharacter_sum, torusCharacter_eq_sum_fundamental L t]
  apply Finset.sum_congr rfl
  intro i _
  rw [mapCharacter_fundamentalPoint, ha]

theorem torusUnit_mem_unitEmbedding_range_iff (t : glued →+ Additive Lˣ) :
    torusUnit L t ∈ Set.range (unitEmbedding e) ↔
      ∀ i : Fin 8, (t (rootBasis i)).toMul.val ∈ Set.range e := by
  constructor
  · rintro ⟨v, hv⟩ i
    refine ⟨v.val (.inr (basisRoot i)) (.inr (basisRoot i)), ?_⟩
    have h := congrArg (fun u : (Matrix Index Index L)ˣ =>
      u.val (.inr (basisRoot i)) (.inr (basisRoot i))) hv
    change e (v.val (.inr (basisRoot i)) (.inr (basisRoot i))) =
      (torusUnit L t).val (.inr (basisRoot i)) (.inr (basisRoot i)) at h
    rw [torusUnit_root_entry] at h
    exact h
  · intro h
    obtain ⟨tE, htE⟩ := exists_character_of_basis_values e t h
    exact ⟨torusUnit E tE, (unitEmbedding_torusUnit e tE).trans (congrArg (torusUnit L) htE)⟩

theorem torus_range_comap :
    (MonoidHom.range (G := Multiplicative (glued →+ Additive Lˣ)) (torusHom L)).comap
        (unitEmbedding e) =
      MonoidHom.range (G := Multiplicative (glued →+ Additive Eˣ)) (torusHom E) := by
  ext v
  change (∃ t : Multiplicative (glued →+ Additive Lˣ),
      torusUnit L t.toAdd = unitEmbedding e v) ↔
    ∃ tE : Multiplicative (glued →+ Additive Eˣ), torusUnit E tE.toAdd = v
  constructor
  · rintro ⟨t, ht⟩
    have h := (torusUnit_mem_unitEmbedding_range_iff e t.toAdd).mp ⟨v, ht.symm⟩
    obtain ⟨tE, htE⟩ := exists_character_of_basis_values e t.toAdd h
    refine ⟨Multiplicative.ofAdd tE, unitEmbedding_injective e ?_⟩
    change unitEmbedding e (torusUnit E tE) = unitEmbedding e v
    rw [unitEmbedding_torusUnit, htE]
    exact ht
  · rintro ⟨tE, rfl⟩
    exact ⟨Multiplicative.ofAdd (mapCharacter e tE.toAdd),
      (unitEmbedding_torusUnit e tE.toAdd).symm⟩

end Feit.TypeA4PairTorusFieldDescentR22
