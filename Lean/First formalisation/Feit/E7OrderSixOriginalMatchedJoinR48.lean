import Feit.FiniteCyclicFixedFields
import Feit.OrdinaryFixedRealizationR2
import Feit.MatchedTensorNormal

/-! Final faithful order-six join for the SAME constructed ordinary upper
and lower line. The original normalized central trace identifies their
central scalars; fixed fields give the actual common return with trivial
quotient line. Callers must construct the two characters and their fields,
as done by the original nine-upper and coordinate lower producers. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalMatchedJoinR48

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (rho : OrdinaryIrreducibleCharacter N)
  (R : OrdinaryIrreducibleCharacter A)
  (hR : ∀ n : N, R.character (n : A)=rho.character n)
  (Y : H →* ℂˣ) (hcover : N ⊔ H=⊤)
  (hproper : N ⊓ H<N) (hcentral : Subgroup.centralizer (N : Set A) ≤ H)
  (K : IntermediateField ℚ ℂ)
  (hRK : R.field ≤ K) (hYK : characterField (fun h : H => (Y h : ℂ)) ≤ K)
  (hLower : characterField (fun m : (N ⊓ H : Subgroup A) =>
    (Y ⟨m,m.property.2⟩ : ℂ))=K)
  (hTrace : ∀ c : Subgroup.centralizer (N : Set A),
    R.character (c : A)=(R.degree : ℂ)*(Y ⟨c,hcentral c.property⟩ : ℂ))
  (hA : BrauerRealisationInput A)

include hR hcover hproper hcentral hRK hYK hLower hTrace hA in
theorem same_constructed_pair_matched :
    ∃ P : CyclotomicMatchedPairData N H rho (conjugationImage N),
      P.alpha.field=K ∧ P.lowerDimension=1 ∧
      (∀ a : A, (P.upper.character a : ℂ)=R.character a) ∧
      (∀ h : H, (P.lower.character h : ℂ)=(Y h : ℂ)) := by
  letI : Representation.IsIrreducible rho.representation := rho.irreducible
  letI : Representation.IsIrreducible (R.representation.comp N.subtype) :=
    MatchedTensorNormal.isIrreducible_of_character_eq rho.representation
      (R.representation.comp N.subtype) (funext (fun n => (hR n).symm))
  let X : CharacterExtensions N (Irr.ofOrdinary rho) := ⟨Irr.ofOrdinary R,hR⟩
  let R0 := (hA.realise R).representation
  let nu := CentralizerScalar.character N R.representation
  let mu := LinearCharacterGalois.closure nu
  have hnu (c : Subgroup.centralizer (N : Set A)) : nu c=Y ⟨c,hcentral c.property⟩ := by
    apply Units.ext
    have hn := CentralizerScalar.normalized_trace N R.representation c
    change R.character (c : A) / (Module.finrank ℂ (Fin R.dimension → ℂ) : ℂ)=(nu c : ℂ) at hn
    simp only [Module.finrank_pi,Fintype.card_fin] at hn
    rw [hTrace] at hn
    have hdeg : (R.degree : ℂ)≠0 := Nat.cast_ne_zero.mpr R.degree_pos.ne'
    simpa only [mul_div_cancel_left₀ _ hdeg] using hn.symm
  let alpha : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A) := OrdinaryIrreducibleCharacter.ofLinearCharacter
    (Y.comp (Subgroup.inclusion inf_le_right))
  have halpha : alpha.field=K := by
    change characterField alpha.character=K
    have hv : alpha.character=fun m : (N ⊓ H : Subgroup A) => (Y ⟨m,m.property.2⟩ : ℂ) :=
      funext (fun m => OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m)
    rw [hv]
    exact hLower
  let geo : MatchedPairGeometry N H := {
    normal := inferInstance
    centralizer_le := hcentral
    factor := by
      intro a
      have ha : a ∈ N ⊔ H := by rw [hcover]; trivial
      obtain ⟨n,hn,h,hh,he⟩ := Subgroup.mem_sup_of_normal_left.mp ha
      exact ⟨⟨n,hn⟩,⟨h,hh⟩,he.symm⟩
    lower_proper := hproper }
  have hR0 (n : N) : (R0.character (n : A) : ℂ)=rho.character n :=
    ((hA.realise R).affords n.val).trans (hR n)
  have hY0 (m : (N ⊓ H : Subgroup A)) :
      ((CyclotomicLinearCharacter.representation Y).character ⟨m,m.property.2⟩ : ℂ)=alpha.character m := by
    rw [CyclotomicLinearCharacter.character_coe]
    exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character
      (Y.comp (Subgroup.inclusion (inf_le_right : N ⊓ H ≤ H))) m).symm
  have hRs (c : Subgroup.centralizer (N : Set A)) (v : Fin R.degree → cyclotomicClosure) :
      R0 (c : A) v=(mu c : cyclotomicClosure) • v := by
    have hs := OrdinaryFixedRealizationR2.scalar R hA (c : A) (mu c) (by
      simpa only [mu,LinearCharacterGalois.closure_coe] using
        CentralizerScalar.representation_eq_scalar N R.representation c)
    exact LinearMap.congr_fun hs v
  have hYs (c : Subgroup.centralizer (N : Set A)) (v : Fin 1 → cyclotomicClosure) :
      CyclotomicLinearCharacter.representation Y ⟨c,hcentral c.property⟩ v=(mu c : cyclotomicClosure) • v := by
    rw [CyclotomicLinearCharacter.representation_apply]
    congr 1
    apply Subtype.ext
    rw [LinearCharacterGalois.closure_coe,LinearCharacterGalois.closure_coe]
    exact (congrArg Units.val (hnu c)).symm
  let P := cyclotomicMatchedPairOfRepresentations N H rho alpha geo R0
    (CyclotomicLinearCharacter.representation Y) hR0 hY0 mu hRs hYs (by
      intro sigma hfix
      have hk : FixesFieldInCyclotomicClosure K sigma := by rwa [halpha] at hfix
      obtain ⟨ret,_⟩ := CyclotomicFixedReturns.commonReturn N (Irr.ofOrdinary rho)
        X R0 (hA.realise R).affords H Y K hRK hYK sigma hk
      exact ⟨ret⟩)
  exact ⟨P,halpha,rfl,(hA.realise R).affords,CyclotomicLinearCharacter.character_coe Y⟩

end Feit.E7OrderSixOriginalMatchedJoinR48
