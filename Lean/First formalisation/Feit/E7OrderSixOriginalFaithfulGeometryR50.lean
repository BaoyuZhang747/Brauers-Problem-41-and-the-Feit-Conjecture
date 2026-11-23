import Feit.E7OrderSixOriginalNineFullR48
import Feit.E7OrderSixOriginalLowerAmbientR50
import Feit.E7FaithfulOriginalCentralGeometryR50
import Feit.E7OrderSixOriginalScalarLineR50
import Feit.E7FaithfulOriginalAmbientCopiesR50

/-! Original faithful nine with the lower ambient, normal intersection,
supplement, canonical normal/field copies, full scalar centralizer and same parent scalar constructed from
the literal regular-cover geometry. The same SignedSource supplies the
central character; no matched result or derived geometry outcome is an input.
Precise original root, regular embedding and Jordan applicability is separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalFaithfulGeometryR50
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
  (hFieldCharacter : ∀ i : SingleIndex, ∀ h,
    Z.family.jdJ.character (Z.family.jdIota Z.family.jdT * Z.family.jdY) (singleLabel i) (Z.family.jdFieldH h)=
      Z.family.jdJ.character (Z.family.jdIota Z.family.jdT * Z.family.jdY) (Z.family.jdFieldLabel (singleLabel i)) h)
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

variable {G C D : Type} [CommGroup G] [CommGroup C] [Finite G] [Finite C]
  [Group D] [Fintype D]
  (j : G →* Z.family.jdH) (tau : C × C →* Z.family.jdH)
  (hcomm : ∀ g c, Commute (j g) (tau c))
  (hj : Function.Injective j) (htau : Function.Injective tau)
  (hdisjoint : Disjoint j.range tau.range)
  (psi : MulAut (G × (C × C))) (f : ℕ)
  (hpsi : orderOf psi=f) (hH : orderOf Z.family.jdFieldH=f)
  (hPsi : ∀ x : G × (C × C), psi x=(x.1,x.2.1^Z.family.p,x.2.2^Z.family.p))
  (hjFixed : ∀ g, Z.family.jdFieldH (j g)=j g)
  (htauField : ∀ x y, Z.family.jdFieldH (tau (x,y))=tau (x^Z.family.p,y^Z.family.p))
  (piN : Z.family.jdH →* C) (hPiN : piN.ker=Z.family.jdM)
  (hjN : ∀ g, piN (j g)=1) (htauQ : ∀ x y, piN (tau (x,y))=y^2/x)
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
  (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) (Nat.lcm 12 (2^(r+1))))
  (hGorder : orderOf g=Nat.lcm 12 (2^(r+1)))
  (diagonalLift : Z.family.jdH)
  (hDiagonal : ∀ n : N, (Z.family.jdEmbedding (Z.family.delta n) : Z.family.jdH)=
    diagonalLift*(Z.family.jdEmbedding n : Z.family.jdH)*diagonalLift⁻¹)

include hEpsF hy6 hOpposition ht hxi hExponent hFieldCharacter hFieldProjection
  hoddField horderField hOddBrauer hABrauer hDBrauer hBBrauer
  hcomm hj htau hdisjoint hpsi hH hPsi hjFixed htauField hPiN hjN htauQ
  hD hProjectiveField hCoverD hCoverSquare hk hkCoord htauScalar hKerD hAction hr
  hg hzeta hGorder hDiagonal in
theorem original_faithful_nine_from_original_geometry :
    Nat.card (originalSeries Z.family.jdEmbedding (singleSeries Z.family.componentSource))=9 ∧
    ∀ rho ∈ originalSeries Z.family.jdEmbedding (singleSeries Z.family.componentSource),
      ∃ Q : CyclotomicMatchedPairRealization N rho.realization (characterStabilizer rho),
        Q.pair.alpha.field=cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧ Q.pair.lowerDimension=1 := by
  letI : Fintype Z.family.jdH := Fintype.ofFinite _
  let eN := E7FaithfulOriginalAmbientCopiesR50.normalEquiv Z.family
  let eB := E7FaithfulOriginalAmbientCopiesR50.fieldEquiv Z.family horderField
  have hCopy := E7FaithfulOriginalAmbientCopiesR50.original_normal_copy Z.family
  have hBN := E7FaithfulOriginalAmbientCopiesR50.original_field_normal Z.family horderField
  have hBg := E7FaithfulOriginalAmbientCopiesR50.original_field_generator Z.family horderField
  have hgen : generatorElement Z.family.jdFieldH∈(E7FaithfulOriginalAmbientCopiesR50.fieldCopy Z.family horderField) := by
    rw [←hBg]
    exact (eB (generatorElement (MulAut.congr Z.family.jdEmbedding Z.family.phi))).property
  have hcover : normal Z.family.jdFieldH ⊔ (E7FaithfulOriginalAmbientCopiesR50.fieldCopy Z.family horderField)=⊤ := by
    apply top_unique
    rw [←(B3FaithfulSemidirectR44.complement Z.family.jdFieldH).sup_eq_top]
    exact sup_le le_sup_left (le_trans (Subgroup.zpowers_le.mpr hgen) le_sup_right)
  have hf := E7OrderSixOriginalLowerAmbientR50.original_base_field
    j tau hcomm psi Z.family.jdFieldH Z.family.p hPsi hjFixed htauField
  let lower := E7OrderSixOriginalLowerAmbientR50.lowerMap
    j tau hcomm psi Z.family.jdFieldH f hpsi hH hf
  have hLower := E7OrderSixOriginalLowerAmbientR50.lowerMap_injective
    j tau hcomm psi Z.family.jdFieldH f hpsi hH hf hj htau hdisjoint
  have hM := E7OrderSixOriginalLowerAmbientR50.original_normal_copy
    Z.family.jdFieldH piN Z.family.jdM hPiN (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) eN hCopy
  have hLowerN := E7OrderSixOriginalLowerAmbientR50.original_lower_normal
    j tau hcomm psi Z.family.jdFieldH f hpsi hH hf piN hjN htauQ (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) hM
  have hSupplement := E7OrderSixOriginalLowerAmbientR50.original_lower_supplement
    j tau hcomm psi Z.family.jdFieldH f hpsi hH hf piN hjN htauQ (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) hM
  let sc := E7FaithfulOriginalCentralGeometryR50.scalar
    piD Z.family.jdFieldH phiD f hH hD hProjectiveField (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) eN Z.family.jdM.subtype hCopy
    coverD hCoverD hCoverSquare k hk hKerD hAction
  let cr := E7FaithfulOriginalCentralGeometryR50.centralRegular
    piD Z.family.jdFieldH phiD f hH hD hProjectiveField (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) eN Z.family.jdM.subtype hCopy
    coverD hCoverD hCoverSquare k hk hKerD hAction
  have hScalar (z : Subgroup.centralizer ((E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) : Set (Ambient Z.family.jdFieldH))) :
      lower (SemidirectProduct.inl (1,1,sc z))=(z : Ambient Z.family.jdFieldH) := by
    rw [E7OrderSixOriginalLowerAmbientR50.original_lower_scalar,htauScalar]
    exact E7FaithfulOriginalCentralGeometryR50.original_scalar
      piD Z.family.jdFieldH phiD f hH hD hProjectiveField (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) eN Z.family.jdM.subtype hCopy
      coverD hCoverD hCoverSquare k hk hKerD hAction z
  have hCentralIn (z : Subgroup.centralizer ((E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) : Set (Ambient Z.family.jdFieldH))) :
      (z : Ambient Z.family.jdFieldH)=SemidirectProduct.inl (cr z) :=
    (E7FaithfulOriginalCentralGeometryR50.original_central_in
      piD Z.family.jdFieldH phiD f hH hD hProjectiveField (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) eN Z.family.jdM.subtype hCopy
      coverD hCoverD hCoverSquare k hk hKerD hAction z).symm
  have hcoordinate (z : Subgroup.centralizer ((E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) : Set (Ambient Z.family.jdFieldH))) :
      cr z=(Z.scalar (eC (sc z)) : Z.family.jdH) := by
    change (k (sc z) : Z.family.jdH)=_
    rw [hkCoord]
  exact E7OrderSixOriginalNineFullR48.original_faithful_nine_full_stabilizer
    Z.family hEpsF hy6 oppositionWeyl hOpposition r ht xi hxi hExponent
    fieldWeyl hFieldCharacter hFieldProjection hoddField horderField hOddBrauer
    (E7FaithfulOriginalAmbientCopiesR50.normalCopy Z.family) (E7FaithfulOriginalAmbientCopiesR50.fieldCopy Z.family horderField) eN eB hCopy hBN hBg hcover hABrauer hDBrauer hBBrauer
    psi lower hLower hLowerN sc hScalar g hg zeta hzeta hGorder
    (E7OrderSixOriginalScalarLineR50.lambda Z eC)
    (E7OrderSixOriginalScalarLineR50.original_lambda_period Z eC r ht)
    hPsi (E7OrderSixOriginalScalarLineR50.original_lambda_fixed Z eC r ht hr)
    hSupplement cr hCentralIn
    (E7OrderSixOriginalScalarLineR50.original_parent_scalar Z eC sc cr hcoordinate)
    diagonalLift hDiagonal

set_option pp.maxSteps 20000 in
#check _root_.Feit.E7OrderSixOriginalFaithfulGeometryR50.original_faithful_nine_from_original_geometry
end Feit.E7OrderSixOriginalFaithfulGeometryR50
