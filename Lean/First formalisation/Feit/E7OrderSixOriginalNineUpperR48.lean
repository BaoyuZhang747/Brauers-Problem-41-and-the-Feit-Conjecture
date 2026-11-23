import Feit.E7OrderSixOriginalNineFieldsR48
import Feit.E7OrderSixOriginalOddSameSpaceR48
import Feit.E7OrderSixOriginalRegularGlueR48
import Feit.VirtualCentralizerTheorem

/-! The original faithful nine: use their already derived rational normal
characters and fixed regular parents to construct the odd extension on the
same regular carrier, then the regular/field representation with exactly its
generator. No extension or generator operator is an input. The actual lower
torus, field-gluing restrictions and common-return conclusion remain next. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNineUpperR48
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

include hEpsF hy6 hOpposition ht hxi hExponent hFieldCharacter hFieldProjection
  hoddField horderField hOddBrauer in
theorem original_faithful_nine_upper :
    Nat.card (originalSeries P.jdEmbedding (singleSeries P.componentSource))=9 ∧
    ∀ rho ∈ originalSeries P.jdEmbedding (singleSeries P.componentSource),
      rho.field=⊥ ∧ ∃ i : SingleIndex,
      let chi := P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
      (∀ n : N, chi (P.jdEmbedding n : P.jdH)=rho n) ∧
      chi.field ≤ cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧
      ∃ U : Representation ℂ (Ambient (MulAut.congr P.jdEmbedding P.phi))
          (Fin chi.realization.dimension → ℂ),
      ∃ E : Representation ℂ (Ambient P.jdFieldH) (Fin chi.realization.dimension → ℂ),
        (∀ n : P.jdM, U (SemidirectProduct.inl n)=chi.realization.representation (n : P.jdH)) ∧
        characterField U.character=⊥ ∧ IsIrreducible U ∧
        (∀ g : P.jdH, E (SemidirectProduct.inl g)=chi.realization.representation g) ∧
        E (generatorElement P.jdFieldH)=U (generatorElement (MulAut.congr P.jdEmbedding P.phi)) ∧
        IsIrreducible E := by
  obtain ⟨hcount,hfields⟩ := E7OrderSixOriginalNineFieldsR48.original_faithful_nine_fields
    P hEpsF hy6 oppositionWeyl hOpposition r ht xi hxi hExponent
    fieldWeyl hFieldCharacter hFieldProjection
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨hQ,hinv,i,htrace,hK,hfixed⟩ := hfields rho hrho
  let chi := P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
  let rhoM := VirtualFiberProduct.pullbackIrr P.jdEmbedding.symm rho
  let R := chi.realization.representation
  let R0 := R.comp P.jdM.subtype
  let phiM := MulAut.congr P.jdEmbedding P.phi
  have hR0 : Representation.character R0=(rhoM : P.jdM → ℂ) := by
    funext n
    change chi.realization.character (n : P.jdH)=rhoM n
    rw [Irr.realization_character]
    have hh := htrace (P.jdEmbedding.symm n)
    simpa only [chi,rhoM,MulEquiv.apply_symm_apply,VirtualFiberProduct.pullbackIrr_apply] using hh
  letI : IsIrreducible rhoM.realization.representation := rhoM.realization.irreducible
  letI : IsIrreducible R0 := MatchedTensorNormal.isIrreducible_of_character_eq
    rhoM.realization.representation R0 (rhoM.realization_character.trans hR0.symm)
  have hQM : rhoM.field=⊥ :=
    (VirtualCentralizer.pullbackIrr_field P.jdEmbedding.symm rho).trans hQ
  have hfixM : ∀ n : P.jdM, rhoM (phiM n)=rhoM n := by
    intro n
    simp only [rhoM,VirtualFiberProduct.pullbackIrr_apply]
    change rho (P.jdEmbedding.symm (P.jdEmbedding (P.phi (P.jdEmbedding.symm n))))=
      rho (P.jdEmbedding.symm n)
    rw [MulEquiv.symm_apply_apply]
    exact hinv _
  obtain ⟨U,hU,hUQ,hUirr⟩ := E7OrderSixOriginalOddSameSpaceR48.original_odd_on_same_space
    phiM rhoM R0 hR0 hQM hfixM hoddField hOddBrauer
  have hphi : ∀ n : P.jdM, P.jdFieldH (n : P.jdH)=(phiM n : P.jdH) := by
    intro n
    obtain ⟨x,rfl⟩ := P.jdEmbedding.surjective n
    change P.jdFieldH (P.jdEmbedding x : P.jdH)=
      (P.jdEmbedding (P.phi (P.jdEmbedding.symm (P.jdEmbedding x))) : P.jdH)
    rw [MulEquiv.symm_apply_apply]
    exact P.jdHfieldEmbedding x
  letI : Nontrivial (Fin chi.realization.dimension → ℂ) :=
    CentralizerScalar.space_nontrivial P.jdM R
  obtain ⟨E,hE,hgen,hEirr⟩ := E7OrderSixOriginalRegularGlueR48.original_regular_extension
    P.jdM R P.jdFieldH phiM hphi horderField U hU
    (fun g => by
      change chi.realization.character (P.jdFieldH g)=chi.realization.character g
      rw [Irr.realization_character]
      exact hfixed g)
  exact ⟨hQ,i,htrace,hK,U,E,hU,hUQ,hUirr,hE,hgen,hEirr⟩

end Feit.E7OrderSixOriginalNineUpperR48
