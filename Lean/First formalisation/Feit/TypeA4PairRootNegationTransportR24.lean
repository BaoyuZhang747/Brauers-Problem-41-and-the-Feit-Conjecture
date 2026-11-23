import Feit.TypeA4PairPositiveKernelTorusR24
import Feit.TypeA4PairNegativeGeneratedHeightR23
import Feit.TypeA4PairRankOneUnitCalculusR22

/-! The literal index-negation map transports the local positive-root
arguments without changing the word or choosing another root parameter.
Its simple-unit value and the inverse rank-one action are consequences of
the already-proved original parameter identities. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootNegationTransportR24
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusOppositeConjugationR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRankOneConjugationR21
open TypeA4PairRankOneUnitCalculusR22 TypeA4PairNegativeGeneratedHeightR23
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairRootFieldEmbeddingR22
open TypeA4PairPositiveWordSimpleLabelR24 TypeA4PairPositiveKernelTorusR24
open FiniteFieldFixedMatricesR3 RationalFunctionSeparatingUnitR23

attribute [local instance] rootFintype

section Ring
variable (k : Type*) [CommRing k]

theorem unitNegation_involutive : Function.Involutive (unitNegation k) := by
  have hi : Function.Involutive indexNegation.symm := by
    intro a
    cases a with
    | inl i => rfl
    | inr r => exact congrArg Sum.inr (negative_involutive r)
  intro u
  apply Units.ext
  ext a b
  change u.val (indexNegation.symm (indexNegation.symm a))
    (indexNegation.symm (indexNegation.symm b)) = u.val a b
  rw [hi a, hi b]

theorem unitNegation_oppositeRootHom (i : Fin 8) (a : k) :
    unitNegation k (oppositeRootHom k i (Multiplicative.ofAdd a)) =
      rootHom k i (Multiplicative.ofAdd a) :=
  unitNegation_involutive k _

theorem unitNegation_simpleUnit (i : Fin 8) :
    unitNegation k (simpleUnit k i) = (simpleUnit k i)⁻¹ := by
  have he : rootHom k i (Multiplicative.ofAdd (-1)) =
      oppositeRootHom k i (Multiplicative.ofAdd (-1)) * (simpleUnit k i)⁻¹ *
        oppositeRootHom k i (Multiplicative.ofAdd (-1)) := by
    simpa only [inv_neg, inv_one, Units.val_neg, Units.val_one, rankOneUnit_negOne] using
      rootHom_unit_decomposition k i (-1)
  change unitNegation k (rootHom k i (Multiplicative.ofAdd 1) *
    oppositeRootHom k i (Multiplicative.ofAdd (-1)) *
      rootHom k i (Multiplicative.ofAdd 1)) = (simpleUnit k i)⁻¹
  rw [map_mul, map_mul, unitNegation_rootHom, unitNegation_oppositeRootHom, he]
  simp only [ofAdd_neg, map_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_right, inv_mul_cancel, mul_one]

theorem simpleUnit_inv_rootHom_conjugation (i : Fin 8) (a : k) :
    (simpleUnit k i)⁻¹ * rootHom k i (Multiplicative.ofAdd a) * simpleUnit k i =
      oppositeRootHom k i (Multiplicative.ofAdd (-a)) := by
  simpa [rankOneUnit_negOne] using rankOneUnit_rootHom_conjugation k i (-1) a

theorem mem_negativeGenerated_iff_negation (g : (Matrix Index Index k)ˣ) :
    g ∈ negativeGenerated k ↔ unitNegation k g ∈ positiveGenerated k := by
  rw [negativeGenerated_eq_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    change unitNegation k (unitNegation k u) ∈ positiveGenerated k
    rw [unitNegation_involutive k u]
    exact hu
  · intro hg
    exact ⟨unitNegation k g, hg, unitNegation_involutive k g⟩

end Ring

variable (k : Type*) [Field k]

theorem kernelTorusFixed_unitNegation (beta : glued) (g : (Matrix Index Index k)ˣ)
    (hg : KernelTorusFixed k beta g) : KernelTorusFixed k beta (unitNegation k g) := by
  intro ell hell
  let e : k →+* RatFunc k := RatFunc.C
  let t : glued →+ Additive (RatFunc k)ˣ := heightCharacter (variableUnit k) ell
  let T : (Matrix Index Index (RatFunc k))ˣ := torusUnit (RatFunc k) t
  have hc : T * unitEmbedding e g = unitEmbedding e g * T := hg ell hell
  have hh := congrArg (unitNegation (RatFunc k)) hc
  dsimp only [T] at hh
  have hinv : Commute T⁻¹ (unitEmbedding e (unitNegation k g)) := by
    change (torusUnit (RatFunc k) t)⁻¹ * unitEmbedding e (unitNegation k g) =
      unitEmbedding e (unitNegation k g) * (torusUnit (RatFunc k) t)⁻¹
    simpa only [map_mul, unitNegation_torus, torusUnit_neg,
      ← unitEmbedding_unitNegation] using hh
  exact Commute.inv_left_iff.mp hinv

end Feit.TypeA4PairRootNegationTransportR24
