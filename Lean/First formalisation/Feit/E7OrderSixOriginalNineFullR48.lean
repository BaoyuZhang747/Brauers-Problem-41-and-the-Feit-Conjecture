import Feit.E7OrderSixOriginalNineMatchedR48
import Feit.E7OrderSixOriginalFullActorR48
import Feit.CyclotomicMatchedRealization

/-! The same original faithful nine, now with full Aut(N)_rho and original
normal character. The field lift square is derived from the actual regular
embedding; a literal regular diagonal lift and the existing structural
normal form give every automorphism. Invariance follows from the already
constructed matched upper, not a stabilizer or action-image outcome input.
The exact lower field and one-dimensional lower are preserved. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNineFullR48
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7OrderSixOriginalLabelsR48 E7OrderSixOriginalCensusR48
open E7OrderSixOriginalFamilyInputsR48 E7A7OriginalFamilyR44
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48

variable {N : Type} [Group N] [Fintype N]
  (P : FamilySource N FactorFixedLabel component)
  (hEpsF : P.jdSigma P.jdEps=P.jdEps)
  (hy6 : P.jdY^6=P.jdIota P.jdEps)
  (oppositionWeyl : SingleIndex → ℕ → P.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    P.jdJ.projection
      (P.jdJ.conjugationLabel ((P.jdIota P.jdT * P.jdY)^(2*m+1))
        (selectedOpposition P.jdU0 (2*m+1)) (singleLabel i)) v =
      P.jdJ.projection (singleLabel i) (oppositionWeyl i m * v * (oppositionWeyl i m)⁻¹))
  (r : ℕ) (ht : P.jdT^(2^(r+1))=1)
  (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi (Nat.lcm 12 (2^(r+1))))
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*P.jdJ.oddExponent gamma+1))
  (fieldWeyl : SingleIndex → P.jdW)
  (hFieldCharacter : ∀ i : SingleIndex, ∀ h,
    P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i) (P.jdFieldH h)=
      P.jdJ.character (P.jdIota P.jdT * P.jdY) (P.jdFieldLabel (singleLabel i)) h)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.jdJ.projection (P.jdFieldLabel (singleLabel i)) v=
      P.jdJ.projection (singleLabel i) (fieldWeyl i * v * (fieldWeyl i)⁻¹))


variable
  (hoddField : Odd (orderOf (MulAut.congr P.jdEmbedding P.phi)))
  (horderField : orderOf P.jdFieldH=orderOf (MulAut.congr P.jdEmbedding P.phi))
  (hOddBrauer : BrauerRealisationInput (Ambient (MulAut.congr P.jdEmbedding P.phi)))

variable
  (M B : Subgroup (Ambient P.jdFieldH)) [M.Normal]
  (eN : P.jdM ≃* M) (eB : Ambient (MulAut.congr P.jdEmbedding P.phi) ≃* B)
  (hCopy : ∀ n : P.jdM, (eN n : Ambient P.jdFieldH)=SemidirectProduct.inl (n : P.jdH))
  (hBN : ∀ n : P.jdM, (eB (SemidirectProduct.inl n) : Ambient P.jdFieldH)=
    SemidirectProduct.inl (n : P.jdH))
  (hBg : (eB (generatorElement (MulAut.congr P.jdEmbedding P.phi)) : Ambient P.jdFieldH)=
    generatorElement P.jdFieldH)
  (hcover : normal P.jdFieldH ⊔ B=⊤)
  (hABrauer : BrauerRealisationInput (Ambient P.jdFieldH))
  (hDBrauer : BrauerRealisationInput (normal P.jdFieldH)) (hBBrauer : BrauerRealisationInput B)

variable {G C : Type} [CommGroup G] [CommGroup C] [Finite G] [Finite C]
  (psi : MulAut (G × (C × C)))
  (lowerMap : Ambient psi →* Ambient P.jdFieldH) (hLowerMap : Function.Injective lowerMap)
  (hLowerNormal : ∀ w : Ambient psi, lowerMap w ∈ M ↔
    w.right=1 ∧ w.left.2.1=w.left.2.2^2)
  (scalar : Subgroup.centralizer (M : Set (Ambient P.jdFieldH)) →* C)
  (hScalar : ∀ z : Subgroup.centralizer (M : Set (Ambient P.jdFieldH)),
    lowerMap (SemidirectProduct.inl (1,1,scalar z))=(z : Ambient P.jdFieldH))
  (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) (Nat.lcm 12 (2^(r+1))))
  (hGorder : orderOf g=Nat.lcm 12 (2^(r+1)))
  (lambda : SingleIndex → C →* ℂˣ)
  (hLambda : ∀ i c, (lambda i c : ℂ)^(Nat.lcm 12 (2^(r+1)))=1)
  (hPsi : ∀ x : G × (C × C), psi x=(x.1,x.2.1^P.p,x.2.2^P.p))
  (hLambdaFixed : ∀ i c, lambda i (c^P.p)=lambda i c)
  (hSupplement : M ⊔ lowerMap.range=⊤)
  (centralRegular : Subgroup.centralizer (M : Set (Ambient P.jdFieldH)) →* P.jdH)
  (hCentralIn : ∀ z : Subgroup.centralizer (M : Set (Ambient P.jdFieldH)),
    (z : Ambient P.jdFieldH)=SemidirectProduct.inl (centralRegular z))
  (hParentScalar : ∀ i z,
    (P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)).realization.character (centralRegular z)=
      ((P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)).realization.degree : ℂ)*
        (lambda i (scalar z) : ℂ))

variable (diagonalLift : P.jdH)
  (hDiagonal : ∀ n : N, (P.jdEmbedding (P.delta n) : P.jdH)=
    diagonalLift*(P.jdEmbedding n : P.jdH)*diagonalLift⁻¹)

include hEpsF hy6 hOpposition ht hxi hExponent hFieldCharacter hFieldProjection
  hoddField horderField hOddBrauer hCopy hBN hBg hcover hABrauer hDBrauer hBBrauer
  hLowerMap hLowerNormal hScalar hg hzeta hGorder hLambda hPsi hLambdaFixed hSupplement
  hCentralIn hParentScalar hDiagonal in
theorem original_faithful_nine_full_stabilizer :
    Nat.card (originalSeries P.jdEmbedding (singleSeries P.componentSource))=9 ∧
    ∀ rho ∈ originalSeries P.jdEmbedding (singleSeries P.componentSource),
      ∃ Q : CyclotomicMatchedPairRealization N rho.realization (characterStabilizer rho),
        Q.pair.alpha.field=cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧ Q.pair.lowerDimension=1 := by
  obtain ⟨hcount,hmatched⟩ := E7OrderSixOriginalNineMatchedR48.original_faithful_nine_matched_on_regular_ambient
    P hEpsF hy6 oppositionWeyl hOpposition r ht xi hxi hExponent
    fieldWeyl hFieldCharacter hFieldProjection hoddField horderField hOddBrauer
    M B eN eB hCopy hBN hBg hcover hABrauer hDBrauer hBBrauer
    psi lowerMap hLowerMap hLowerNormal scalar hScalar g hg zeta hzeta hGorder
    lambda hLambda hPsi hLambdaFixed hSupplement centralRegular hCentralIn hParentScalar
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨Q,hfield,hdim⟩ := hmatched rho hrho
  let spin : N ≃* M := P.jdEmbedding.trans eN
  have hfieldSquare (n : N) :
      (spin (P.phi n) : Ambient P.jdFieldH)=
        generatorElement P.jdFieldH*(spin n : Ambient P.jdFieldH)*(generatorElement P.jdFieldH)⁻¹ := by
    change (eN (P.jdEmbedding (P.phi n)) : Ambient P.jdFieldH)=
      generatorElement P.jdFieldH*(eN (P.jdEmbedding n) : Ambient P.jdFieldH)*(generatorElement P.jdFieldH)⁻¹
    rw [hCopy,hCopy,← P.jdHfieldEmbedding]
    exact (congrArg Subtype.val (conjugation_generator P.jdFieldH (P.jdEmbedding n : P.jdH))).symm
  have hdiagonalSquare (n : N) :
      (spin (P.delta n) : Ambient P.jdFieldH)=
        SemidirectProduct.inl diagonalLift*(spin n : Ambient P.jdFieldH)*(SemidirectProduct.inl diagonalLift)⁻¹ := by
    change (eN (P.jdEmbedding (P.delta n)) : Ambient P.jdFieldH)=
      SemidirectProduct.inl diagonalLift*(eN (P.jdEmbedding n) : Ambient P.jdFieldH)*(SemidirectProduct.inl diagonalLift)⁻¹
    rw [hCopy,hCopy,hDiagonal]
    simp only [map_mul,map_inv]
  have htop := E7OrderSixOriginalFullActorR48.original_action_top M spin P.phi P.delta P.hform
    (generatorElement P.jdFieldH) (SemidirectProduct.inl diagonalLift) hfieldSquare hdiagonalSquare
  have hsub : (conjugationImage M).map (MulAut.congr spin.symm).toMonoidHom ≤ characterStabilizer rho := by
    rintro alpha ⟨a,ha,rfl⟩ n
    have hi := Q.theta_invariant ⟨a,ha⟩ (spin n)
    simp only [Irr.realization_character,VirtualFiberProduct.pullbackIrr_apply] at hi
    change rho (spin.symm (a (spin n)))=rho (spin.symm (spin n)) at hi
    change rho (spin.symm (a (spin n)))=rho n
    simpa only [spin.symm_apply_apply] using hi
  have hfull : (conjugationImage M).map (MulAut.congr spin.symm).toMonoidHom=characterStabilizer rho := by
    apply le_antisymm hsub
    rw [htop]
    exact le_top
  have ht (m : M) : (Q.upper.character (m : Ambient P.jdFieldH) : ℂ)=rho.realization.character (spin.symm m) := by
    simpa only [Irr.realization_character,VirtualFiberProduct.pullbackIrr_apply] using Q.upper_affords m
  let Q0 := Q.realizationOfUpperTrace rho.realization (characterStabilizer rho) spin.symm ht hfull
  exact ⟨Q0,hfield,hdim⟩

end Feit.E7OrderSixOriginalNineFullR48
