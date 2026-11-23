import Feit.E7OrderSixOriginalPrimeSourceR50
import Feit.E7OrderSixOriginalAll45R50

/-! The SAME original faithful singleton-nine source constructs its matched
realizations internally, then the retained paired36 census and union give
all45 on the SAME fixed/swapped signed Jordan families. No singleton matched
result or census is a background input. Exact original source applicability
and residue-to-rational-form identification remain separately registered. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFaithfulAll45R50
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

variable (swapped : E7OrderSixOriginalAllPairedR48.SignedSource N zN FactorSwappedLabel id)
  (hforms :
    (Z.family.jdT=1 ∧ ∃ v m : ℕ, Odd m ∧
      Nat.card swapped.Fscalarˣ=2^(v+1)*m ∧ orderOf swapped.family.jdT=2^(v+2)) ∨
    (swapped.family.jdT=1 ∧ ∃ v m : ℕ, Odd m ∧
      Nat.card Z.Fscalarˣ=2^(v+1)*m ∧ orderOf Z.family.jdT=2^(v+2)))

include hEpsF hy6 hOpposition ht hxi hExponent hFieldProjection
  hoddField horderField hOddBrauer hABrauer hDBrauer hBBrauer
  hiota hembed hA htau hcentral horder hcenter hsmall hCorder hpositive hH hprime htauField
  hPiN hSL3Kernel htauQ hD hProjectiveField hCoverD hCoverSquare hk hkCoord htauScalar
  hKerD hAction hr hp hF hE hres hTpositive hzeta hDiagonal hforms in
theorem original_faithful_all45_from_prime_and_scalar_source :
    Nat.card (Z.series ∪ swapped.series : Set (Irr N))=45 ∧
    ∀ rho ∈ Z.series ∪ swapped.series,
      Nonempty (CyclotomicMatchedPairRealization N rho.realization
        rho.realization.automorphismStabilizer) := by
  obtain ⟨_,hSingle⟩ := E7OrderSixOriginalPrimeSourceR50.original_faithful_nine_from_prime_and_scalar_source
    (F:=F) (E:=E)
    (zN:=zN) (Z:=Z) (hEpsF:=hEpsF) (hy6:=hy6) (oppositionWeyl:=oppositionWeyl)
    (hOpposition:=hOpposition) (r:=r) (ht:=ht) (xi:=xi) (hxi:=hxi)
    (hExponent:=hExponent) (fieldWeyl:=fieldWeyl) (hFieldProjection:=hFieldProjection) (hoddField:=hoddField)
    (horderField:=horderField) (hOddBrauer:=hOddBrauer) (hABrauer:=hABrauer) (hDBrauer:=hDBrauer) (hBBrauer:=hBBrauer)
    (iota:=iota) (hiota:=hiota) (embed:=embed) (hembed:=hembed) (A:=A)
    (hA:=hA) (tau:=tau) (htau:=htau) (hcentral:=hcentral) (T:=T)
    (z:=z) (sixth:=sixth) (horder:=horder) (hcenter:=hcenter) (hsmall:=hsmall)
    (phiC:=phiC) (f:=f) (hCorder:=hCorder) (hpositive:=hpositive) (hH:=hH)
    (hprime:=hprime) (htauField:=htauField) (piN:=piN) (hPiN:=hPiN) (hSL3Kernel:=hSL3Kernel)
    (htauQ:=htauQ) (piD:=piD) (phiD:=phiD) (hD:=hD) (hProjectiveField:=hProjectiveField)
    (coverD:=coverD) (hCoverD:=hCoverD) (hCoverSquare:=hCoverSquare) (eC:=eC) (k:=k)
    (hk:=hk) (hkCoord:=hkCoord) (htauScalar:=htauScalar) (hKerD:=hKerD) (hAction:=hAction)
    (hr:=hr) (hp:=hp) (hF:=hF) (hE:=hE) (hres:=hres) (hTpositive:=hTpositive)
    (zeta:=zeta) (hzeta:=hzeta) (diagonalLift:=diagonalLift) (hDiagonal:=hDiagonal)
  apply E7OrderSixOriginalAll45R50.original_all45_of_single zN Z swapped hforms
  intro rho hrho
  obtain ⟨Q,hfield,hdim⟩ := hSingle rho hrho
  have hQ : Nonempty (CyclotomicMatchedPairRealization N rho.realization
      (characterStabilizer rho)) := ⟨Q⟩
  have hs : characterStabilizer rho=rho.realization.automorphismStabilizer := by
    ext a
    change (∀ n, rho (a n)=rho n) ↔
      (∀ n, rho.realization.character (a n)=rho.realization.character n)
    rw [rho.realization_character]
  rw [hs] at hQ
  exact hQ

set_option pp.maxSteps 20000 in
#check _root_.Feit.E7OrderSixOriginalFaithfulAll45R50.original_faithful_all45_from_prime_and_scalar_source
end Feit.E7OrderSixOriginalFaithfulAll45R50
