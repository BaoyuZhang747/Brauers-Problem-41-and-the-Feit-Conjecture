import Feit.HeckeOriginalProjectorCoefficientFixedR28
import Mathlib.Analysis.Real.Sqrt

/-! Precise algebra-only prescribed splitting fields for Weyl Hecke algebras.
Geck (2003), proof of Proposition 5.5, pp.42--44, gives the square-root field
and the rational field outside E7/E8 when every G2 exponent sum is even.
The square-q alternative needs no G2 parity or exceptional-type exclusion.
The finite Coxeter edge-order scope is the standard classification consequence
of Humphreys, Theorem 6.4 and Section 2.9, not a verbatim Geck hypothesis.
Central-idempotent descent is the standard split-algebra consequence.

These are conditional predicates, with no asserted inhabitants or axioms.
Applications must identify the SAME original relative Coxeter system, actual
normalized parameters and field cardinality. Connected-centre Harish-Chandra
theory supplies the Weyl and G2 parity interpretation. No group character,
source realization field, coefficient return or manuscript conclusion occurs
in the independent algebra input. -/
noncomputable section
namespace Feit.HeckePrescribedSplittingInputR28
open HeckeOriginalProjectorCoefficientFixedR28

variable {S W : Type*} [Group W] {M : CoxeterMatrix S}

def ComponentEmbedding {n : ℕ} (N : CoxeterMatrix (Fin n)) (e : Fin n ↪ S) : Prop :=
  (∀ i j, M (e i) (e j) = N i j) ∧
  ∀ i j, j ∉ Set.range e → M (e i) j = 2

def NoExceptionalComponents (M : CoxeterMatrix S) : Prop :=
  (¬ ∃ e : Fin 7 ↪ S, ComponentEmbedding (M := M) CoxeterMatrix.E₇ e) ∧
  (¬ ∃ e : Fin 8 ↪ S, ComponentEmbedding (M := M) CoxeterMatrix.E₈ e)

def G2ParameterParity (M : CoxeterMatrix S) (a : S → ℕ) : Prop :=
  ∀ e : Fin 2 ↪ S, ComponentEmbedding (M := M) CoxeterMatrix.G₂ e →
    Even (a (e 0) + a (e 1))

def WeylParameterScope (cs : CoxeterSystem M W) (q : ℕ)
    (a : S → ℕ) (param : S → ℚ) : Prop :=
  Finite S ∧ Finite W ∧ 1 < q ∧
  (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) ∧
  (∀ i, 0 < a i) ∧
  (∀ i j, (∃ w : W, w * cs.simple i * w⁻¹ = cs.simple j) → a i = a j) ∧
  ∀ i, param i = (q : ℚ) ^ a i

def quadraticField (q : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {((Real.sqrt (q : ℝ)) : ℂ)}

def SplitModel (L : IntermediateField ℚ ℂ) (M : CoxeterMatrix S)
    (param : S → ℚ) : Prop :=
  ∃ m : ℕ, ∃ d : Fin m → ℕ, (∀ j, 0 < d j) ∧
    Nonempty (CoxeterHeckePresentationR2.Algebra L M (fun i => (param i : L)) ≃ₐ[L]
      Π j, Matrix (Fin (d j)) (Fin (d j)) L)

def PrescribedSplittingInput (cs : CoxeterSystem M W) (q : ℕ)
    (a : S → ℕ) (param : S → ℚ) : Prop :=
  WeylParameterScope cs q a param →
    (SplitModel (quadraticField q) M param ∧
      SplitCentralIdempotentDescent (quadraticField q) ℂ M
        (fun i => (param i : quadraticField q))) ∧
    ((IsSquare q ∨ (NoExceptionalComponents M ∧ G2ParameterParity M a)) →
      SplitModel ⊥ M param ∧
        SplitCentralIdempotentDescent (⊥ : IntermediateField ℚ ℂ) ℂ M
          (fun i => (param i : (⊥ : IntermediateField ℚ ℂ))))

end Feit.HeckePrescribedSplittingInputR28
