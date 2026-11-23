import Feit.HeckeSourceParametersR2

/-! Exact standard Coxeter-basis inputs for the actual presented algebras.

Geck--Lambropoulou, `Markov traces and knot invariants related to Iwahori--
Hecke algebras of type B`, Sections 1, 2.1 and 3.1, supplies the finite
type-B Coxeter group and the basis indexed by its elements, independent of
every reduced expression, over a commutative coefficient ring with invertible
parameters. Type A is the standard long-generator parabolic (Section 3,
with the usual parabolic reduced-word theorem).

The reference uses a braid-group quotient. The scalar parameters being units
identify it with the displayed free-associative-algebra presentation: the
quadratic relation gives inverse q_s^-1 T_s + (q_s^-1 - 1) to each generator.
These definitions state the resulting normalization corollary on our exact
quotient. They assert no inhabitant. In particular no positivity, scalar
weight, faithful image, semisimplicity, cellularity or splitting occurs in
the input. The derived action/weight formulas are in the preceding module.
-/

noncomputable section
universe u
namespace Feit.HeckeCoxeterBasisInputR2
open CoxeterHeckePresentationR2

structure ReducedWordBasis (R : Type*) [CommRing R] {ι : Type*}
    (M : CoxeterMatrix ι) (q : ι → R) where
  basis : Module.Basis M.Group R (CoxeterHeckePresentationR2.Algebra R M q)
  reduced_word : ∀ ω, M.toCoxeterSystem.IsReduced ω →
    basis (M.toCoxeterSystem.wordProd ω) = word (generator R M q) ω

def TypeABasisInput : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ), 1 ≤ n → ∀ q : R, IsUnit q →
    Finite (CoxeterMatrix.A (n - 1)).Group ∧
      Nonempty (ReducedWordBasis R (CoxeterMatrix.A (n - 1)) (fun _ => q))

def TypeBBasisInput : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ), 1 ≤ n → ∀ q Q : R, IsUnit q → IsUnit Q →
    Finite (sourceBMatrix n).Group ∧
      Nonempty (ReducedWordBasis R (sourceBMatrix n) (typeBParameters R n q Q))

def typeABasis (h : TypeABasisInput.{u}) (R : Type u) [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (q : R) (hq : IsUnit q) :
    ReducedWordBasis R (CoxeterMatrix.A (n - 1)) (fun _ => q) :=
  Classical.choice (h R n hn q hq).2

def typeBBasis (h : TypeBBasisInput.{u}) (R : Type u) [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (q Q : R) (hq : IsUnit q) (hQ : IsUnit Q) :
    ReducedWordBasis R (sourceBMatrix n) (typeBParameters R n q Q) :=
  Classical.choice (h R n hn q Q hq hQ).2

theorem typeA_finite (h : TypeABasisInput.{u}) (R : Type u) [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (q : R) (hq : IsUnit q) :
    Finite (CoxeterMatrix.A (n - 1)).Group := (h R n hn q hq).1

theorem typeB_finite (h : TypeBBasisInput.{u}) (R : Type u) [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (q Q : R) (hq : IsUnit q) (hQ : IsUnit Q) :
    Finite (sourceBMatrix n).Group := (h R n hn q Q hq hQ).1

end Feit.HeckeCoxeterBasisInputR2

