import Feit.E7OrderSixOriginalScalarAll45R50
import Feit.E7OrderSixOriginalOddFieldFormsR50

/-! The original faithful all45 conclusion with its form census derived
from the SAME odd field exponent, finite-field cardinality, primitive scalar
and injective scalar inclusion. No hforms, two-part equality or scalar-order
outcome is supplied. The passed scalar all45 caller is reused unchanged. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFormsAll45R50
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7OrderSixOriginalLabelsR48 E7OrderSixOriginalCensusR48
open E7OrderSixOriginalFamilyInputsR48 E7A7OriginalFamilyR44
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48

variable {N : Type} [Group N] [Fintype N]
  (zN : Subgroup.center N)
  (Z : E7OrderSixOriginalAllPairedR48.SignedSource N zN FactorFixedLabel component)
  (hEpsF : Z.family.jdSigma Z.family.jdEps=Z.family.jdEps)
  (uniformSource : E7OrderSixOriginalUniformSourceR50.Source Z.family)

variable {Kroot : Type} [Field Kroot]
  (torus : (Fin 7 → Krootˣ) →* Z.family.jdD) (eta : Krootˣ)
  (heta : IsPrimitiveRoot (eta : Kroot) 12)
  (hyCoordinate : Z.family.jdY=torus
    (E7OrderSixOriginalCentralSixthR50.coordinates eta
      E7OrderSixOriginalCentralSixthR50.originalVector))
  (hzCoordinate : Z.family.jdIota Z.family.jdEps=torus
    (E7OrderSixOriginalCentralSixthR50.coordinates (-1 : Krootˣ)
      E7OrderSixLattice.centralVector))

variable
  (r : ℕ)

variable {Kscalar : Type} [Field Kscalar]
  (scalar : Kscalarˣ →* Z.family.jdKˣ) (tScalar : Kscalarˣ)
  (htScalar : IsPrimitiveRoot (tScalar : Kscalar) (2^(r+1)))
  (hScalarT : Z.family.jdT=scalar tScalar)
  (hScalarEpsilon : Z.family.jdEps=scalar (-1))

variable
  (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi (Nat.lcm 12 (2^(r+1))))
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*Z.family.jdJ.oddExponent gamma+1))



variable
  (hoddField : Odd (orderOf (MulAut.congr Z.family.jdEmbedding Z.family.phi)))
  (horderField : orderOf Z.family.jdFieldH=orderOf (MulAut.congr Z.family.jdEmbedding Z.family.phi))
  (hOddBrauer : BrauerRealisationInput (Ambient (MulAut.congr Z.family.jdEmbedding Z.family.phi)))


variable
  (hABrauer : BrauerRealisationInput (Ambient Z.family.jdFieldH))
  (hDBrauer : BrauerRealisationInput (normal Z.family.jdFieldH)) (hBBrauer : BrauerRealisationInput (E7FaithfulOriginalAmbientCopiesR50.fieldCopy Z.family horderField))

variable {C D F E R X : Type} [CommGroup C] [Finite C]
  [Group D] [Fintype D] [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
  [Group R] [Group X]
  (iota : Matrix.SpecialLinearGroup (Fin 3) F →* Z.family.jdH)
  (hiota : Function.Injective iota)
  (embed : Z.family.jdH →* X) (hembed : Function.Injective embed)
  (A : Subgroup X) (hA : (embed.comp iota).range ≤ A)
  (tau : C × C →* Z.family.jdH) (htau : Function.Injective tau)
  (hcentral : ∀ a : A, ∀ t : (embed.comp tau).range, Commute (a : X) (t : X))
  (T : Subgroup A) (z : T) (sixth : T →* R)
  (horder : orderOf (sixth z)=3)
  (hcenter : ∀ x : A, x∈Subgroup.center A → ∃ n : Fin 3, x=z.val^n.val)
  (hsmall : ∀ x : T, x.val∈(embed.comp iota).range.subgroupOf A → sixth x=1)
  (phiC : MulAut C) (f : ℕ) (hCorder : orderOf phiC=f)
  (hpositive : ∀ c, phiC c=c^Z.family.p)
  (hH : orderOf Z.family.jdFieldH=f)
  (hprime : ∀ a, Z.family.jdFieldH (iota a)=iota a)
  (htauField : ∀ x y, Z.family.jdFieldH (tau (x,y))=tau (x^Z.family.p,y^Z.family.p))
  (piN : Z.family.jdH →* C) (hPiN : piN.ker=Z.family.jdM)
  (hSL3Kernel : iota.range ≤ piN.ker)
  (htauQ : ∀ x y, piN (tau (x,y))=y^2/x)
  (piD : Z.family.jdH →* D) (phiD : MulAut D) (hD : orderOf phiD=f)
  (hProjectiveField : ∀ x, piD (Z.family.jdFieldH x)=phiD (piD x))
  (coverD : Z.family.jdM →* commutator D) (hCoverD : Function.Surjective coverD)
  (hCoverSquare : ∀ n : Z.family.jdM, piD (n : Z.family.jdH)=(coverD n : D))
  (eC : C ≃* Z.Fscalarˣ) (k : C →* Subgroup.center Z.family.jdH)
  (hk : Function.Injective k) (hkCoord : ∀ c, k c=Z.scalar (eC c))
  (htauScalar : ∀ c, tau (1,c)=(k c : Z.family.jdH))
  (hKerD : piD.ker=(E7FaithfulOriginalCentralGeometryR50.scalarH k).range)
  (hAction : Function.Injective (E7FixedOriginalCoordinatesR50.naturalAction phiD))
  (hr : r=(Z.family.p-1).factorization 2)
  (hp : Z.family.p.Prime) (hF : Nat.card F=Z.family.p) (hE : Nat.card E=Z.family.p^2)
  (hres : Z.family.p%12=5 ∨ Z.family.p%12=7)
  (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) (Nat.lcm 12 (2^(r+1))))
  (diagonalLift : Z.family.jdH)
  (hDiagonal : ∀ n : N, (Z.family.jdEmbedding (Z.family.delta n) : Z.family.jdH)=
    diagonalLift*(Z.family.jdEmbedding n : Z.family.jdH)*diagonalLift⁻¹)

variable (swapped : E7OrderSixOriginalAllPairedR48.SignedSource N zN FactorSwappedLabel id)
  (hScalarInjective : Function.Injective scalar)
  (hScalarCard : Nat.card Z.Fscalarˣ=Z.family.p^f-1)
  (hSwappedScalar : swapped.family.jdT=1)

include hEpsF uniformSource heta hyCoordinate hzCoordinate htScalar hScalarT hScalarEpsilon hxi hExponent
  hoddField horderField hOddBrauer hABrauer hDBrauer hBBrauer
  hiota hembed hA htau hcentral horder hcenter hsmall hCorder hpositive hH hprime htauField
  hPiN hSL3Kernel htauQ hD hProjectiveField hCoverD hCoverSquare hk hkCoord htauScalar
  hKerD hAction hr hp hF hE hres hzeta hDiagonal hScalarInjective hScalarCard hSwappedScalar in
theorem original_faithful_all45_from_original_forms :
    Nat.card (Z.series ∪ swapped.series : Set (Irr N))=45 ∧
    ∀ rho ∈ Z.series ∪ swapped.series,
      Nonempty (CyclotomicMatchedPairRealization N rho.realization
        rho.realization.automorphismStabilizer) := by
  have hpOdd : Odd Z.family.p := by
    apply Nat.odd_iff.mpr
    rcases hres with h | h <;> omega
  have hfOdd : Odd f := by
    rw [← hH, horderField]
    exact hoddField
  have hforms :
      (Z.family.jdT=1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card swapped.Fscalarˣ=2^(v+1)*m ∧ orderOf swapped.family.jdT=2^(v+2)) ∨
      (swapped.family.jdT=1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card Z.Fscalarˣ=2^(v+1)*m ∧ orderOf Z.family.jdT=2^(v+2)) :=
    Or.inr ⟨hSwappedScalar,
    E7OrderSixOriginalOddFieldFormsR50.original_form_parameters
      Z.family.p f r (Nat.card Z.Fscalarˣ) hp.one_lt hpOdd hfOdd hr hScalarCard
      scalar hScalarInjective tScalar htScalar Z.family.jdT hScalarT⟩
  exact E7OrderSixOriginalScalarAll45R50.original_faithful_all45_from_raw_scalar_source
    (F:=F) (E:=E)
    (zN:=zN) (Z:=Z) (hEpsF:=hEpsF) (uniformSource:=uniformSource)
    (torus:=torus) (eta:=eta) (heta:=heta) (hyCoordinate:=hyCoordinate) (hzCoordinate:=hzCoordinate)
    (r:=r) (scalar:=scalar) (tScalar:=tScalar) (htScalar:=htScalar)
    (hScalarT:=hScalarT) (hScalarEpsilon:=hScalarEpsilon) (xi:=xi) (hxi:=hxi) (hExponent:=hExponent) (hoddField:=hoddField)
    (horderField:=horderField) (hOddBrauer:=hOddBrauer) (hABrauer:=hABrauer) (hDBrauer:=hDBrauer) (hBBrauer:=hBBrauer)
    (iota:=iota) (hiota:=hiota) (embed:=embed) (hembed:=hembed) (A:=A)
    (hA:=hA) (tau:=tau) (htau:=htau) (hcentral:=hcentral) (T:=T)
    (z:=z) (sixth:=sixth) (horder:=horder) (hcenter:=hcenter) (hsmall:=hsmall)
    (phiC:=phiC) (f:=f) (hCorder:=hCorder) (hpositive:=hpositive) (hH:=hH)
    (hprime:=hprime) (htauField:=htauField) (piN:=piN) (hPiN:=hPiN) (hSL3Kernel:=hSL3Kernel)
    (htauQ:=htauQ) (piD:=piD) (phiD:=phiD) (hD:=hD) (hProjectiveField:=hProjectiveField)
    (coverD:=coverD) (hCoverD:=hCoverD) (hCoverSquare:=hCoverSquare) (eC:=eC) (k:=k)
    (hk:=hk) (hkCoord:=hkCoord) (htauScalar:=htauScalar) (hKerD:=hKerD) (hAction:=hAction)
    (hr:=hr) (hp:=hp) (hF:=hF) (hE:=hE) (hres:=hres)
    (zeta:=zeta) (hzeta:=hzeta) (diagonalLift:=diagonalLift) (hDiagonal:=hDiagonal)
    (swapped:=swapped) (hforms:=hforms)
set_option pp.maxSteps 20000 in
#check _root_.Feit.E7OrderSixOriginalFormsAll45R50.original_faithful_all45_from_original_forms
end Feit.E7OrderSixOriginalFormsAll45R50
