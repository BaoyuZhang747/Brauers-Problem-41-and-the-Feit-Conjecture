import Feit.LinearCharacters
import Feit.TwistedFixedPairR28

/-! Literal singleton toral source on the original fixed-point carrier.
Only irreducibility of the one-dimensional trivial representation is derived.
The exact full support presentation remains the cited same-carrier input;
no character labels, occurrence, multiplicity or matched conclusion is assumed
or produced here. The actual algebraic torus interpretation remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityLiteralToralSourceR55
open Representation TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)

/-- The actual toral cuspidal family has one literal coordinate. -/
def dimension (_ : PUnit) : ℕ := 1

/-- Its representative is literally trivial on the fixed one-coordinate space. -/
def rho (L : Type*) [Group L] (k : PUnit) :
    Representation ℂ L (Fin (dimension k) → ℂ) :=
  Representation.trivial ℂ L (Fin 1 → ℂ)

theorem dimension_eq_one (k : PUnit) : dimension k = 1 := rfl

theorem rho_eq_trivial (L : Type*) [Group L] (k : PUnit) :
    rho L k = Representation.trivial ℂ L (Fin (dimension k) → ℂ) := rfl

/-- Irreducibility is the retained linear-character theorem, on this same space. -/
theorem rho_irreducible (L : Type*) [Group L] (k : PUnit) :
    IsIrreducible (rho L k) := by
  have h : Feit.linearCharacterRepresentation (1 : L →* ℂˣ) = rho L k := by
    ext g v i
    simp [Feit.linearCharacterRepresentation, rho, Representation.trivial]
  rw [← h]
  exact Feit.linearCharacterRepresentation_irreducible (1 : L →* ℂˣ)

variable {A W Q I BIdx : Type*} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (relativeCoset : I → Q)
  (hfixed : ∀ i, D.graphQ (relativeCoset i) = relativeCoset i)

/-- Preserve the entire original support presentation on the literal inflated
trivial source. Only the redundant irreducibility/family fields are constructed. -/
def singletonSupport
    (H : SupportPresentation (BIdx := BIdx) P
      (inflate P L U hLP hUP hdis hfactor (rho L PUnit.unit))
      (fun i : I => representative D F sigma gamma f hF lift hprime hgraph
        (relativeCoset i) (hfixed i))) :
    UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
      P L U hLP hUP hdis hfactor dimension (rho L)
      (fun _ : PUnit => I) (fun _ : PUnit => BIdx)
      (fun _ : PUnit => relativeCoset) (fun _ : PUnit => hfixed) where
  irreducible := fun k => rho_irreducible L k
  support := fun _ => H

end Feit.TrialityLiteralToralSourceR55
