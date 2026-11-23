import Feit.SpecialLinearPrimeWordRelationsR8

/-! The actual residual algebraic automorphism in a corrected polynomial
word power. The ordered norm is retained. The equation is between scheme
endomorphisms, with no power premise and no inverse Frobenius morphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearPrimePowerDefectR8
open SpecialLinearInnerGraphSchemeR8 SpecialLinearPolynomialSchemeR8
open SpecialLinearPrimeWordRelationsR8 CorrectedAutomorphismNormR6
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

def graphPart (b : Bool) : CategoryTheory.Aut G := if b then graphAut L I else 1

theorem graphPart_toEnd (b : Bool) :
    Aut.toEnd G (graphPart L I b)=(if b then End.of (graph L I) else 1) := by
  cases b <;> rfl

def sigma (k r : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L) : CategoryTheory.Aut G :=
  innerHom L I (orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
    (iterateFrobeniusEquiv L p k) b) Y r)*
    graphPart L I b^r*(graphPart L I epsilon)⁻¹

theorem sigma_graph (k r : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L) :
    sigma L I p k r b epsilon Y*graphPart L I epsilon=
      innerHom L I (orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
        (iterateFrobeniusEquiv L p k) b) Y r)*graphPart L I b^r := by
  simp only [sigma,mul_assoc,inv_mul_cancel,mul_one]

theorem power_eq_F_sigma (k r f : ℕ) (hkr : k*r=f) (b epsilon : Bool)
    (Y : GeneralLinearGroup I L) :
    (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y))^r=
      SpecialLinearPolynomialSchemeR8.word L I p f epsilon 1 ≫
        (sigma L I p k r b epsilon Y).hom := by
  have hw : (End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1))^r=
      Aut.toEnd G (graphPart L I b^r)*End.of (power L I p f) := by
    rw [word_power,hkr,map_pow,graphPart_toEnd]
  rw [corrected_power]
  change Aut.toEnd G (innerHom L I (orderedNorm
      (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b) Y r))*
        (End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1))^r=
    Aut.toEnd G (sigma L I p k r b epsilon Y)*
      End.of (SpecialLinearPolynomialSchemeR8.word L I p f epsilon 1)
  rw [hw,word_product,←graphPart_toEnd]
  simpa only [map_mul,mul_assoc] using congrArg
    (fun z : CategoryTheory.Aut G=>Aut.toEnd G z*End.of (power L I p f))
    (sigma_graph L I p k r b epsilon Y).symm
end Feit.SpecialLinearPrimePowerDefectR8
