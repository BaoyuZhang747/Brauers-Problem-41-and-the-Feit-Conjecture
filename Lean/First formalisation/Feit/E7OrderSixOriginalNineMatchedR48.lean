import Feit.E7OrderSixOriginalNineUpperFieldR48
import Feit.E7OrderSixOriginalLowerTransportR48
import Feit.E7OrderSixOriginalMatchedJoinR48

/-! Same original faithful nine: construct their upper and lower characters
internally, then match them on the actual regular/field ambient. The same
selected Jordan parent supplies the central trace; the exact original
subgroup coordinates supply the line and its normal intersection. No
extension, field, line, common return or matched output is assumed.
The original full automorphism-image identification is a separate final
transport, not claimed merely by using the regular/field ambient. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNineMatchedR48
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

include hEpsF hy6 hOpposition ht hxi hExponent hFieldCharacter hFieldProjection
  hoddField horderField hOddBrauer hCopy hBN hBg hcover hABrauer hDBrauer hBBrauer
  hLowerMap hLowerNormal hScalar hg hzeta hGorder hLambda hPsi hLambdaFixed hSupplement
  hCentralIn hParentScalar in
theorem original_faithful_nine_matched_on_regular_ambient :
    Nat.card (originalSeries P.jdEmbedding (singleSeries P.componentSource))=9 ∧
    ∀ rho ∈ originalSeries P.jdEmbedding (singleSeries P.componentSource),
      let rhoM := VirtualFiberProduct.pullbackIrr (P.jdEmbedding.trans eN).symm rho
      ∃ Q : CyclotomicMatchedPairData M lowerMap.range rhoM.realization (conjugationImage M),
        Q.alpha.field=cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧ Q.lowerDimension=1 := by
  obtain ⟨hcount,huppers⟩ := E7OrderSixOriginalNineUpperFieldR48.original_faithful_nine_regular_field
    P hEpsF hy6 oppositionWeyl hOpposition r ht xi hxi hExponent
    fieldWeyl hFieldCharacter hFieldProjection hoddField horderField hOddBrauer
    M B eN eB hCopy hBN hBg hcover hABrauer hDBrauer hBBrauer
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨hQ,i,htrace,E,hE,hEK,hEirr⟩ := huppers rho hrho
  let chi := P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
  let spin : N ≃* M := P.jdEmbedding.trans eN
  let rhoM := VirtualFiberProduct.pullbackIrr spin.symm rho
  letI : IsIrreducible E := hEirr
  let O : OrdinaryIrreducibleCharacter (Ambient P.jdFieldH) :=
    ⟨chi.realization.dimension,E,inferInstance⟩
  have hOM (m : M) : O.character (m : Ambient P.jdFieldH)=rhoM.realization.character m := by
    obtain ⟨n,rfl⟩ := spin.surjective m
    rw [Irr.realization_character]
    simp only [rhoM,VirtualFiberProduct.pullbackIrr_apply,MulEquiv.symm_apply_apply]
    change E.character (eN (P.jdEmbedding n) : Ambient P.jdFieldH)=rho n
    rw [hCopy]
    change LinearMap.trace ℂ _ (E (SemidirectProduct.inl (P.jdEmbedding n : P.jdH)))=rho n
    rw [hE]
    change chi.realization.character (P.jdEmbedding n : P.jdH)=rho n
    rw [Irr.realization_character]
    exact htrace n
  have hnoncomm : ¬ IsMulCommutative M := by
    intro hcomm
    letI : IsMulCommutative M := hcomm
    apply P.hnoncomm
    refine ⟨⟨fun x y => ?_⟩⟩
    apply spin.injective
    simpa only [map_mul] using mul_comm' (spin x) (spin y)
  have hb : 0<Nat.lcm 12 (2^(r+1)) := Nat.lcm_pos (by decide) (pow_pos (by decide) _)
  obtain ⟨hC,Y,hproper,hLower,hYK,hYs,hcoords⟩ :=
    E7OrderSixOriginalLowerTransportR48.original_lower_on_image psi lowerMap hLowerMap M
      hLowerNormal hnoncomm scalar hScalar g hg (Nat.lcm 12 (2^(r+1))) hb zeta hzeta hGorder
      (lambda i) (hLambda i) P.p hPsi (hLambdaFixed i)
  have hcentral (z : Subgroup.centralizer (M : Set (Ambient P.jdFieldH))) :
      O.character (z : Ambient P.jdFieldH)=(O.degree : ℂ)*(Y ⟨z,hC z.property⟩ : ℂ) := by
    rw [hYs,hCentralIn]
    change LinearMap.trace ℂ _ (E (SemidirectProduct.inl (centralRegular z)))=
      (chi.realization.degree : ℂ)*(lambda i (scalar z) : ℂ)
    rw [hE]
    exact hParentScalar i z
  obtain ⟨Q,hfield,hdim,_,_⟩ := E7OrderSixOriginalMatchedJoinR48.same_constructed_pair_matched
    M lowerMap.range rhoM.realization O hOM Y hSupplement hproper hC
    (cyclotomicField (Nat.lcm 12 (2^(r+1)))) hEK hYK hLower hcentral hABrauer
  exact ⟨Q,hfield,hdim⟩

end Feit.E7OrderSixOriginalNineMatchedR48
