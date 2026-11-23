import Feit.SourceGraphFieldConstituentWeightsR6
import Feit.ScalarLabelOptionalFieldR7
import Feit.UnitaryPrimeWordEmbeddingR7
import Feit.StandardLinearNoGraphArithmeticR7
import Feit.StandardUnitaryNoGraphArithmeticR7

/-! Literal optional graph-field words and their determinant-restriction
squares. Fixedness is required only for the whole conjugated word. -/
noncomputable section
namespace Feit.SourceOptionalWordActionR8
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

theorem twist_of_conjugate_fixed
    {G H A : Type} [Group G] [Group H] [Group A] [Finite G] [Finite H] [IsCyclic A]
    (delta : G →* A) (j : H →* G) (hj : Function.Injective j)
    (hker : delta.ker=j.range) (hsurj : Function.Surjective delta)
    (rho : Irr G) (chi : Irr H) (hchi : Irr.LiesAbove j chi rho)
    (g : G) (b0 : MulAut H) (hb0 : ∀x,j (b0 x)=g*j x*g⁻¹)
    (b : MulAut H) (E : MulAut G) (hE : ∀x,E (j x)=j (b x))
    (hfix : Irr.automorphism (b0*b) chi=chi) :
    ∃ ell : A →* ℂˣ, Irr.automorphism E rho=rho.twist (ell.comp delta) := by
  have hs : ∀x,(MulAut.conj g*E) (j x)=j ((b0*b) x) := by
    intro x
    change g*E (j x)*g⁻¹=j (b0 (b x))
    rw [hE,hb0]
  obtain ⟨ell,he,_⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    delta j hj hker hsurj rho chi hchi (b0*b) (MulAut.conj g*E) hs hfix
  have hi (theta : Irr G) : Irr.automorphism (MulAut.conj g) theta=theta := by
    apply Irr.ext
    intro x
    rw [Irr.automorphism_apply]
    change theta (g⁻¹*x*g)=theta x
    simpa only [inv_inv] using theta.apply_conj x g⁻¹
  rw [Irr.automorphism_mul,hi] at he
  exact ⟨ell,he⟩

def linear (F : Type) [Field F] (n : ℕ) (b : Bool) (tau : F≃+*F) :
    MulAut (SpecialLinearGroup (Fin n) F) :=
  if b then StandardLinearAutomorphismsR3.graph F (Fin n)*
    LinearCoefficientAutomorphismsR3.specialLinear tau
  else LinearCoefficientAutomorphismsR3.specialLinear tau

theorem linear_toGL (F : Type) [Field F] (n : ℕ) (b : Bool) (tau : F≃+*F)
    (x : SpecialLinearGroup (Fin n) F) :
    StandardUnitaryMatrixActionsR7.matrixAction F tau b (SpecialLinearGroup.toGL x)=
      SpecialLinearGroup.toGL (linear F n b tau x) := by
  cases b
  · exact Units.ext rfl
  · change MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients tau
      (SpecialLinearGroup.toGL x))=SpecialLinearGroup.toGL
        (StandardLinearAutomorphismsR3.graph F (Fin n) (LinearCoefficientAutomorphismsR3.specialLinear tau x))
    rw [StandardLinearAutomorphismsR3.toGL_graph]
    apply congrArg MatrixGraphFrobeniusR3.inverseTranspose
    exact Units.ext rfl

def unitary (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) (b : Bool) (tau : K≃+*K) :
    MulAut (standardSU F K hquad n) :=
  if b then StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
    StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau
  else StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau

theorem unitary_toGU (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) (b : Bool) (tau : K≃+*K)
    (x : standardSU F K hquad n) :
    StandardUnitaryMatrixActionsR7.groupAction F n K hquad tau b
      (CenteredStandardSpecialUnitaryR3.toGU F K hquad n x)=
    CenteredStandardSpecialUnitaryR3.toGU F K hquad n (unitary F K hquad n b tau x) := by
  cases b <;> exact Subtype.ext rfl

def linearPrimeRing (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (k : ℕ) : F≃+*F :=
  ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k).toRingEquiv

theorem linearPrimeRing_apply (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (k : ℕ) (x : F) : linearPrimeRing F p k x=x^(p^k) := by
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k) x=_
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card]

theorem linearPrimeRing_extension (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]
    [Algebra (ZMod p) F] (k : ℕ) (x : F) :
    iterateFrobeniusEquiv L p k (algebraMap F L x)=algebraMap F L (linearPrimeRing F p k x) := by
  rw [linearPrimeRing_apply,iterateFrobeniusEquiv_def,map_pow]

theorem linear_primeWord (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (n : ℕ) (b : Bool) (k : ℕ) :
    linear F n b (linearPrimeRing F p k)=
      (if b then StandardLinearAutomorphismsR3.graph F (Fin n) else 1)*
        (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k := by
  rw [StandardLinearNoGraphArithmeticR7.primeWord_pow]
  cases b <;> simp only [linear,Bool.false_eq_true,if_false,if_true,one_mul,linearPrimeRing]

theorem unitary_primeWord (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (n : ℕ) (b : Bool) (k : ℕ) :
    unitary F K hquad n b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)=
      (if b then StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n else 1)*
        (StandardUnitaryNoGraphArithmeticR7.primeWord F K hquad n p)^k := by
  rw [StandardUnitaryNoGraphArithmeticR7.primeWord_pow]
  cases b <;> simp only [unitary,Bool.false_eq_true,if_false,if_true,one_mul,
    UnitaryPrimeWordEmbeddingR7.primeRing]

end Feit.SourceOptionalWordActionR8
