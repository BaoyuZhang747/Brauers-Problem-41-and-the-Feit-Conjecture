import Feit.StandardUnitaryRegularExtensionR8
import Feit.StandardUnitaryGraphPresentArithmeticR7

/-! Literal GU corrected words in the genuine regular extension. The
quadratic graph coordinate is the actual prime-Frobenius f-th power. -/
noncomputable section
namespace Feit.StandardUnitaryRegularWordR8
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryRegularExtensionR8
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def preferred (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (f d k : ℕ) : K≃ₐ[ZMod p]K := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f)^d*
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^k

def word (g : standardGU F K hquad n) (f d k : ℕ) : Extension F K hquad n p :=
  ⟨g,preferred F K hquad p f d k⟩

theorem preferred_action (f : ℕ) (hq : Nat.card F=p^f) (d k : ℕ) :
    StandardUnitaryRegularActionR8.specialAction F K hquad n p (preferred F K hquad p f d k)=
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)^d*
        (StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^k := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  rw [preferred,map_mul,map_pow,map_pow,map_pow]
  change (((StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^f)^d)*
    (StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^k=_
  rw [←StandardUnitaryGraphPresentArithmeticR7.graph_eq_primeWord_power F K hquad n p f hq]

theorem action_word (g : standardGU F K hquad n) (f : ℕ) (hq : Nat.card F=p^f) (d k : ℕ) :
    action F K hquad n p (word F K hquad n p g f d k)=
      StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      ((StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)^d*
        (StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^k) := by
  rw [word,action_element,preferred_action F K hquad n p f hq]
  rfl

theorem projection_word (g : standardGU F K hquad n) (f : ℕ) (hq : Nat.card F=p^f) (d k : ℕ) :
    SourceUnitaryActionOuterR7.projection F K hquad n (action F K hquad n p (word F K hquad n p g f d k))=
      (SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n))^d*
      (SourceUnitaryActionOuterR7.projection F K hquad n (StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p))^k := by
  rw [action_word F K hquad n p g f hq,map_mul,SourceUnitaryActionOuterR7.conjugation_projection,
    one_mul,map_mul,map_pow,map_pow]

end Feit.StandardUnitaryRegularWordR8
