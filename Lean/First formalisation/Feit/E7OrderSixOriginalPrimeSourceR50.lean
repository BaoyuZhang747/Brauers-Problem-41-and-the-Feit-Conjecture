import Feit.E7OrderSixOriginalFaithfulGeometryR50
import Feit.E7OrderSixOriginalPrimeCyclicR50
import Feit.E7OrderSixOriginalProductFieldR50
import Feit.E7OrderSixOriginalFaithfulFieldR50

/-! Faithful E7 original source factory. The SAME prime-field SL3 in the
geometric E6, scalar torus and positive scalar Frobenius construct the cyclic
lower group and its field product internally. The geometric centre is over
the algebraic closure and is reflected through the finite fixed-point inclusion.
No selected cyclic group, cyclic order, separation, product action or fixed-parameter
character covariance is input. Positive parameter power and the actual raw Jordan
field law derive that covariance on the same moving singleton labels. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalPrimeSourceR50
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7OrderSixOriginalLabelsR48 E7OrderSixOriginalCensusR48
open E7OrderSixOriginalFamilyInputsR48 E7A7OriginalFamilyR44
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48

variable {N : Type} [Group N] [Fintype N]
  (zN : Subgroup.center N)
  (Z : E7OrderSixOriginalAllPairedR48.SignedSource N zN FactorFixedLabel component)
  (hEpsF : Z.family.jdSigma Z.family.jdEps=Z.family.jdEps)
  (hy6 : Z.family.jdY^6=Z.family.jdIota Z.family.jdEps)
  (oppositionWeyl : SingleIndex → ℕ → Z.family.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    Z.family.jdJ.projection
      (Z.family.jdJ.conjugationLabel ((Z.family.jdIota Z.family.jdT * Z.family.jdY)^(2*m+1))
        (selectedOpposition Z.family.jdU0 (2*m+1)) (singleLabel i)) v =
      Z.family.jdJ.projection (singleLabel i) (oppositionWeyl i m * v * (oppositionWeyl i m)⁻¹))
  (r : ℕ) (ht : Z.family.jdT^(2^(r+1))=1)
  (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi (Nat.lcm 12 (2^(r+1))))
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*Z.family.jdJ.oddExponent gamma+1))
  (fieldWeyl : SingleIndex → Z.family.jdW)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    Z.family.jdJ.projection (Z.family.jdFieldLabel (singleLabel i)) v=
      Z.family.jdJ.projection (singleLabel i) (fieldWeyl i * v * (fieldWeyl i)⁻¹))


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
  (hTpositive : Z.family.jdT^Z.family.p=Z.family.jdEps*Z.family.jdT)
  (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) (Nat.lcm 12 (2^(r+1))))
  (diagonalLift : Z.family.jdH)
  (hDiagonal : ∀ n : N, (Z.family.jdEmbedding (Z.family.delta n) : Z.family.jdH)=
    diagonalLift*(Z.family.jdEmbedding n : Z.family.jdH)*diagonalLift⁻¹)

include hEpsF hy6 hOpposition ht hxi hExponent hFieldProjection
  hoddField horderField hOddBrauer hABrauer hDBrauer hBBrauer
  hiota hembed hA htau hcentral horder hcenter hsmall hCorder hpositive hH hprime htauField
  hPiN hSL3Kernel htauQ hD hProjectiveField hCoverD hCoverSquare hk hkCoord htauScalar
  hKerD hAction hr hp hF hE hres hTpositive hzeta hDiagonal in
/-- The original prime and scalar-Frobenius source constructs every lower
cyclic/product datum before the existing faithful-nine conclusion is applied. -/
theorem original_faithful_nine_from_prime_and_scalar_source :
    Nat.card (originalSeries Z.family.jdEmbedding (singleSeries Z.family.componentSource))=9 ∧
    ∀ rho ∈ originalSeries Z.family.jdEmbedding (singleSeries Z.family.componentSource),
      ∃ Q : CyclotomicMatchedPairRealization N rho.realization (characterStabilizer rho),
        Q.pair.alpha.field=cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧ Q.pair.lowerDimension=1 := by
  have hFieldCharacter :=
    E7OrderSixOriginalFaithfulFieldR50.original_fixed_parameter_character
      Z.family hEpsF hy6 oppositionWeyl hOpposition fieldWeyl hFieldProjection
      hres hTpositive
  let basis : Module.Basis (Fin 2) F E :=
    FiniteFieldMatrixCarrier.quadraticBasis Z.family.p hp hF hE
  obtain ⟨d,hd,hj,hGorder,hg,hjFixed,hjN,hcomm,hdisjoint⟩ :=
    E7OrderSixOriginalPrimeCyclicR50.exists_original_prime_cyclic
      iota embed hembed A hA tau hcentral T z sixth horder hcenter hsmall
      hiota Z.family.p r hp hF hE hr hres Z.family.jdFieldH hprime piN hSL3Kernel
  let j : Subgroup.zpowers d →* Z.family.jdH :=
    E7OrderSixOriginalPrimeCyclicR50.primeMap iota basis d
  let g : Subgroup.zpowers d := FiniteFieldNormLine.generator E d
  let psi : MulAut (Subgroup.zpowers d × (C × C)) :=
    E7OrderSixOriginalProductFieldR50.psi (Subgroup.zpowers d) C phiC
  have hpsi : orderOf psi=f :=
    (E7OrderSixOriginalProductFieldR50.original_product_order
      (Subgroup.zpowers d) C phiC).trans hCorder
  have hPsi : ∀ x : Subgroup.zpowers d × (C × C),
      psi x=(x.1,x.2.1^Z.family.p,x.2.2^Z.family.p) :=
    E7OrderSixOriginalProductFieldR50.original_positive_power
      (Subgroup.zpowers d) C phiC Z.family.p hpositive
  exact E7OrderSixOriginalFaithfulGeometryR50.original_faithful_nine_from_original_geometry
    zN Z hEpsF hy6 oppositionWeyl hOpposition r ht xi hxi hExponent
    fieldWeyl hFieldCharacter hFieldProjection hoddField horderField hOddBrauer
    hABrauer hDBrauer hBBrauer j tau hcomm hj htau hdisjoint psi f hpsi hH hPsi
    hjFixed htauField piN hPiN hjN htauQ piD phiD hD hProjectiveField
    coverD hCoverD hCoverSquare eC k hk hkCoord htauScalar hKerD hAction hr
    g hg zeta hzeta hGorder diagonalLift hDiagonal

set_option pp.maxSteps 20000 in
#check _root_.Feit.E7OrderSixOriginalPrimeSourceR50.original_faithful_nine_from_prime_and_scalar_source
end Feit.E7OrderSixOriginalPrimeSourceR50
