import Feit.E7OrderSixOriginalNineUpperR48
import Feit.E7OrderSixOriginalRegularFieldBindingR48

/-! The same original faithful nine now have regular/field extensions with
values in the manuscript K. The regular and odd matrices are constructed
internally; exact original subgroup-copy dictionaries feed the retained
field binding. No final extension, extension field or common return input.
The lower torus and full matched conclusion remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNineUpperFieldR48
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

include hEpsF hy6 hOpposition ht hxi hExponent hFieldCharacter hFieldProjection
  hoddField horderField hOddBrauer hCopy hBN hBg hcover hABrauer hDBrauer hBBrauer in
theorem original_faithful_nine_regular_field :
    Nat.card (originalSeries P.jdEmbedding (singleSeries P.componentSource))=9 ∧
    ∀ rho ∈ originalSeries P.jdEmbedding (singleSeries P.componentSource),
      rho.field=⊥ ∧ ∃ i : SingleIndex,
      let chi := P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
      (∀ n : N, chi (P.jdEmbedding n : P.jdH)=rho n) ∧
      ∃ E : Representation ℂ (Ambient P.jdFieldH) (Fin chi.realization.dimension → ℂ),
        (∀ g : P.jdH, E (SemidirectProduct.inl g)=chi.realization.representation g) ∧
        characterField E.character ≤ cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧
        IsIrreducible E := by
  obtain ⟨hcount,huppers⟩ := E7OrderSixOriginalNineUpperR48.original_faithful_nine_upper
    P hEpsF hy6 oppositionWeyl hOpposition r ht xi hxi hExponent
    fieldWeyl hFieldCharacter hFieldProjection hoddField horderField hOddBrauer
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨hQ,i,htrace,hK,U,E,hU,hUQ,_,hE,hgen,hEirr⟩ := huppers rho hrho
  let chi := P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
  let rhoM := VirtualFiberProduct.pullbackIrr P.jdEmbedding.symm rho
  have hQM : rhoM.field=⊥ := (VirtualCentralizer.pullbackIrr_field P.jdEmbedding.symm rho).trans hQ
  have hR (n : P.jdM) : chi.realization.representation.character (n : P.jdH)=rhoM n := by
    change chi.realization.character (n : P.jdH)=rhoM n
    rw [Irr.realization_character]
    simpa only [chi,rhoM,MulEquiv.apply_symm_apply,VirtualFiberProduct.pullbackIrr_apply]
      using htrace (P.jdEmbedding.symm n)
  let b := Nat.lcm 12 (2^(r+1))
  have hb : 0 < b := Nat.lcm_pos (by decide) (pow_pos (by decide) _)
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NumberField (cyclotomicField b) := ⟨⟩
  letI : IsIrreducible E := hEirr
  have hRK : characterField chi.realization.representation.character ≤ cyclotomicField b := by
    change characterField chi.realization.character ≤ cyclotomicField b
    rw [Irr.realization_character]
    exact hK
  have hEK := E7OrderSixOriginalRegularFieldBindingR48.original_constructed_regular_field
    P.jdM P.jdFieldH (MulAut.congr P.jdEmbedding P.phi) M B eN eB hCopy hBN hBg hcover
    rhoM hQM chi.realization.dimension chi.realization.representation hR U hU hUQ E hE hgen
    (cyclotomicField b) (cyclotomicField_le_closure hb) hRK hABrauer hDBrauer hBBrauer
  exact ⟨hQ,i,htrace,E,hE,hEK,hEirr⟩

end Feit.E7OrderSixOriginalNineUpperFieldR48
