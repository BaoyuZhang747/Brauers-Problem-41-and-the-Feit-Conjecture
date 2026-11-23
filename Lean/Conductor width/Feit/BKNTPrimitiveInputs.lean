import Feit.CharacterTypes
import Feit.Induction
import Feit.OuterActions
import Feit.SolvableResidual
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.Subgroup.Simple

/-!+# Explicit published BKNT inputs for the primitive reduction

These propositions record two external inputs from arXiv:2507.19618v1,
SHA256 9b7e68ffefa978fa36c36fafbb3c3992866d56797726745d1aff4d7f6164c4b7.
They are not axioms, instances, or proved literature theorems.

`SolvableQuotientStepInput` is the consequence proved in Theorem 4.7,
Step 1 (pp. 23--24), before any composition-factor hypothesis is used.
`Theorem43Input S` is the pointwise consequence of Theorem 4.3 (pp. 16--17)
needed by `red:primitive`. It must be supplied for the actual simple group S.
Deriving this certificate from BKNT Definition 3.1 and the published theorem
remains an explicit external obligation. This file does not define or prove
the inductive Feit condition, nor the full Galois-triple correspondence.

The only proved reductions below specialize the first input to the genuine
solvable residual, and derive properness of the normalizer in the second.
-/

noncomputable section
namespace Feit.BKNT

universe u

/-- The concrete output of the nonnilpotent-solvable-quotient proof branch. -/
structure ProperFieldReduction {G : Type u} [Group G]
    (χ : OrdinaryIrreducibleCharacter G) where
  subgroup : Subgroup G
  proper : subgroup ≠ ⊤
  self_normalizing : Subgroup.normalizer (subgroup : Set G) = subgroup
  character : OrdinaryIrreducibleCharacter subgroup
  field_eq : χ.field = character.field

/-- A precise proof-extracted input from BKNT Theorem 4.7, Step 1.
There is no composition-factor or inductive-Feit hypothesis. The subgroup L
is required to be the smallest normal subgroup with solvable quotient. -/
def SolvableQuotientStepInput : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (L : Subgroup G) [L.Normal],
    Group.IsSolvable (G ⧸ L) →
    (∀ (M : Subgroup G) [M.Normal], Group.IsSolvable (G ⧸ M) → L ≤ M) →
    ¬ Group.IsNilpotent (G ⧸ L) →
    ∀ χ : OrdinaryIrreducibleCharacter G,
      χ.IsPrimitive → 1 < χ.degree → Nonempty (ProperFieldReduction χ)

/-- The residual hypotheses are discharged by the actual finite derived series. -/
theorem reduction_of_residual_quotient
    (input : SolvableQuotientStepInput.{u})
    (G : Type u) [Group G] [Finite G]
    (hnil : ¬ Group.IsNilpotent (G ⧸ solvableResidual G))
    (χ : OrdinaryIrreducibleCharacter G) (hprim : χ.IsPrimitive) (hdeg : 1 < χ.degree) :
    Nonempty (ProperFieldReduction χ) := by
  apply input G (solvableResidual G) inferInstance ?_ hnil χ hprim hdeg
  intro M hM hsol
  exact solvableResidual_le_of_solvable_quotient G M

/-- The actual center of K, embedded in its ambient group. -/
def ambientCenter {G : Type u} [Group G] (K : Subgroup G) : Subgroup G :=
  (Subgroup.center K).map K.subtype

/-- The preimage in K of a literal coordinate factor of its given center quotient.
These are the central preimages of the minimal normal direct factors of S^d. -/
def factorPreimage {G S : Type u} [Group G] [Group S]
    (K : Subgroup G) (d : ℕ)
    (e : K ⧸ Subgroup.center K ≃* (Fin d → S)) (i : Fin d) : Subgroup K :=
  (MonoidHom.mulSingle (fun _ : Fin d => S) i).range.comap
    (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center K)))

/-- Literal transitivity of the center centralizer on the quotient factors,
expressed through their actual preimages in K. -/
def CentralizerTransitive {G S : Type u} [Group G] [Group S]
    (K : Subgroup G) [K.Normal] (d : ℕ)
    (e : K ⧸ Subgroup.center K ≃* (Fin d → S)) : Prop :=
  ∀ i j : Fin d, ∃ g : Subgroup.centralizer (ambientCenter K : Set G),
    (factorPreimage K d e i).map (conjugationAction K g.val).toMonoidHom =
      factorPreimage K d e j

/-- Literal invariance of the prescribed irreducible character under that centralizer. -/
def CentralizerInvariant {G : Type u} [Group G]
    (K : Subgroup G) [K.Normal] (τ : Irr K) : Prop :=
  ∀ (g : Subgroup.centralizer (ambientCenter K : Set G)) (k : K),
    τ (conjugationAction K g.val k) = τ k

/-- Precisely the pointwise part of BKNT Theorem 4.3 used in the manuscript.
The common center constituent is an actual irreducible trace character, with
both occurrence conditions expressed by the actual character pairing.
The omitted Galois-equivariant bijection and degree-ratio assertions are not
claimed to have been formalized by this weakened output. -/
structure Theorem43Reduction {G : Type u} [Group G] [Finite G]
    (K : Subgroup G) (χ : Irr G) where
  subgroup : Subgroup G
  center_le : ambientCenter K ≤ subgroup
  subgroup_lt : subgroup < K
  normalizer_inter : K ⊓ Subgroup.normalizer (subgroup : Set G) = subgroup
  generates : K ⊔ Subgroup.normalizer (subgroup : Set G) = ⊤
  normalizer_self : Subgroup.normalizer (Subgroup.normalizer (subgroup : Set G) : Set G) =
    Subgroup.normalizer (subgroup : Set G)
  character : Irr (Subgroup.normalizer (subgroup : Set G))
  field_eq : χ.field = character.field
  common : ∃ ν : Irr (ambientCenter K),
    Irr.LiesAbove (ambientCenter K).subtype ν χ ∧
    Irr.LiesAbove (Subgroup.inclusion (center_le.trans Subgroup.le_normalizer)) ν character

/-- Properness of the resulting ambient normalizer follows from the published
geometry; it is not inserted as an additional literature conclusion. -/
theorem Theorem43Reduction.normalizer_proper
    {G : Type u} [Group G] [Finite G] {K : Subgroup G} {χ : Irr G}
    (R : Theorem43Reduction K χ) : Subgroup.normalizer (R.subgroup : Set G) ≠ ⊤ := by
  intro h
  have he : K = R.subgroup := by simpa [h] using R.normalizer_inter
  exact (ne_of_lt R.subgroup_lt) he.symm

/-- The precise theorem certificate required for a particular simple group S.
The literature supplies it when S satisfies its inductive Feit condition.
No generic primitive-reduction conclusion or family hypothesis is hidden here.
Only χ lying above τ itself is required, a special case of the published
Galois-orbit domain (using the identity automorphism). -/
def Theorem43Input (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] : Prop :=
  (∃ x y : S, x * y ≠ y * x) →
  ∀ (G : Type u) [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (d : ℕ), 0 < d →
    ∀ (e : K ⧸ Subgroup.center K ≃* (Fin d → S)),
      CentralizerTransitive K d e →
      ∀ τ : Irr K, CentralizerInvariant K τ →
        ∀ χ : Irr G, Irr.LiesAbove K.subtype τ χ →
          Nonempty (Theorem43Reduction K χ)

end Feit.BKNT
