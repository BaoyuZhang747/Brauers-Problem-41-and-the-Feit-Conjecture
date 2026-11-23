import Feit.E6ZeroCommonReturnR55
import Feit.E6ZeroLowerFieldR55
import Feit.E6OriginalCoverActorR38
import Feit.OddClassicalSpinMatchingR34

/-! Original ZERO downstream assembly with the SAME constructed lower Y.
The one-generator comparison is extended using the canonical return of the
SAME X. The original cover/actor assembler receives those exact characters;
no second existential line construction or new published premise is used.
All geometric population, normal traces and full actor data stay internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroSameLineMatchedR55
open G2OriginalOddMatchedPairR28 CentralInflationTransportR34

universe u

/-- The canonical torsor return is the ordinary twist of the identical X. -/
theorem canonical_upper_return
    {A : Type u} [Group A] [Finite A]
    (D : Subgroup A) [D.Normal] (theta : Irr D) (X : CharacterExtensions D theta)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    Irr.galoisConjugate hA sigma.val X.val = X.val.twist
      ((CyclicNormExtensionReturns.returnLine D theta X K hK htheta hA sigma).comp
        (QuotientGroup.mk' D)) := by
  exact (congrArg Subtype.val
    (CyclicNormExtensionReturns.returnLine_smul D theta X K hK htheta hA sigma)).symm

/-- Feed the SAME constructed Y, its literal carrier intersection and one
generator return into the retained original central-cover assembler.
Upper/line fields and the one comparison are intermediate outputs of the
ZERO chain; actual geometry and prescribed normal traces are not sources. -/
theorem from_same_line
    {A N Q : Type u} [Group A] [Finite A] [Group N] [Finite N]
    [Group.IsPerfect N] [Group Q]
    (S D H L Delta : Subgroup A) [S.Normal] [D.Normal]
    [IsMulCommutative L] [IsMulCommutative Delta]
    (hSD : S ≤ D) (hLS : L ≤ S)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : A) (d : A))
    (hCH : L ⊔ Delta ≤ H) (hHD : H ⊓ D = L ⊔ Delta)
    (hSDDelta : S ⊔ Delta = D) (hDH : D ⊔ H = ⊤)
    (hnoncomm : ¬ IsMulCommutative S)
    (lam : L →* ℂˣ) (beta : (L ⊔ Delta : Subgroup A) →* ℂˣ)
    (Y : H →* ℂˣ)
    (hY : ∀ c : (L ⊔ Delta : Subgroup A), Y (Subgroup.inclusion hCH c) = beta c)
    (hbeta : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l)
    (hbetaField : characterField (fun c => (beta c : ℂ)) =
      characterField (fun l => (lam l : ℂ)))
    (theta : Irr D) (X : CharacterExtensions D theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hLambda : characterField (fun l => (lam l : ℂ)) = K)
    (hXE : X.val.field ≤ E) (hYE : characterField (fun h => (Y h : ℂ)) ≤ E)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (tau : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen : Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tau) = ⊤)
    (hphase : LinearCharacterGalois.coefficient tau.val Y =
      ((CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA tau).comp
        ((QuotientGroup.mk' D).comp H.subtype)) * Y)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = chiQ.character (pi n))
    (j : A →* MulAut Q) (hj : Function.Injective j)
    (hrange : j.range = chiQ.automorphismStabilizer)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (i : Q →* A) (hi : ∀ q, j (i q) = MulAut.conj q) (hSi : i.range = S)
    (hX : Representation.IsIrreducible (X.val.realization.representation.comp S.subtype))
    (hXQ : ∀ q, X (i q) = chiQ.character q)
    (hBB : BrauerRealisationInput chiN.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field = K ∧ P.pair.alpha.degree = 1 := by
  have hall := E6ZeroCommonReturnR55.all_coefficient_returns D theta X K E
    hKE hE htheta hA H Y hXE hYE tau hgen hphase
  obtain ⟨_, hproper, hfield⟩ := E6ZeroLowerFieldR55.same_line_lower_conclusions
    H S D L Delta hSD hLS hc hCH hHD hnoncomm lam beta Y hY hbeta hbetaField
  have hsup : S ⊔ H = ⊤ := E6OriginalLowerConclusionR38.original_cover
    S Delta D H hSDDelta (le_sup_right.trans hCH) hDH
  have hYirr := OddClassicalSpinMatchingR34.linear_restriction_irreducible S H Y
  have hf : (originalLower S H (linearIrr Y) hYirr).field = K := by
    let e : (S ⊓ H : Subgroup A) ≃* (H ⊓ S : Subgroup A) :=
      MulEquiv.subgroupCongr (inf_comm S H)
    have hv : (originalLower S H (linearIrr Y) hYirr).character =
        (fun x : (H ⊓ S : Subgroup A) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) ∘ e := by
      funext x
      change (linearIrr Y).realization.character ⟨x, x.property.2⟩ = _
      rw [Irr.realization_character, linearIrr_value]
      rfl
    change characterField _ = _
    rw [hv, characterField_comp_eq_of_surjective _ _ e.surjective]
    exact hfield.trans hLambda
  let q : A ⧸ S →* A ⧸ D := QuotientGroup.map S D (MonoidHom.id A) hSD
  have hr : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K sigma → ∃ ell : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma X.val = X.val.twist (ell.comp (QuotientGroup.mk' S)) ∧
        Irr.galoisConjugate hH sigma (linearIrr Y) =
          (linearIrr Y).twist (ell.comp ((QuotientGroup.mk' S).comp H.subtype)) := by
    intro sigma hfix
    let sig : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup :=
      ⟨sigma, (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
        ((fixesFieldInCyclotomicClosure_iff (hKE.trans hE) sigma).mp hfix)⟩
    let ell := CyclicNormExtensionReturns.returnLine D theta X K (hKE.trans hE) htheta hA sig
    have hq : (ell.comp q).comp (QuotientGroup.mk' S) =
        ell.comp (QuotientGroup.mk' D) := by ext a; rfl
    have hqH : (ell.comp q).comp ((QuotientGroup.mk' S).comp H.subtype) =
        ell.comp ((QuotientGroup.mk' D).comp H.subtype) := by ext a; rfl
    refine ⟨ell.comp q, ?_, ?_⟩
    · rw [hq]
      exact canonical_upper_return D theta X K (hKE.trans hE) htheta hA sig
    · rw [hqH]
      exact linear_galois_twist Y _ hH sigma (hall sig)
  obtain ⟨P, hPf, hPd⟩ := E6OriginalCoverActorR38.exists_original_realization
    pi hpi hker chiN chiQ hinflate j hj hrange lift hlift i hi S H hSi
    X.val (linearIrr Y) hX hYirr hXQ hsup (by simpa only [inf_comm] using hproper)
    K hf hA hH hBB hBU hr
  refine ⟨P, hPf, hPd.trans ?_⟩
  exact Irr.degree_ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)

end Feit.E6ZeroSameLineMatchedR55
