import Feit.SplitDCyclicCarrierGraphJoinR37
import Feit.SplitDProductReturnsR37
import Feit.CyclicNormCommonReturn

/-! Compose the split-D lower construction with the SAME joined upper extension.
The field and graph restriction returns are native dependencies. The actual
carrier, its line, and the common matrix returns are conclusions. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDSameOriginalCarrierR38
open CharacterExtensions CyclicNormCarrier

theorem exists_same_carrier_common_return
    {A : Type*} [Group A] [Finite A]
    (N L : Subgroup A) [N.Normal] (hLN : L ≤ N) (h : A)
    (hc : h ∈ Subgroup.centralizer (L : Set A))
    (hp : h ^ period N h ∈ L)
    (E1 E2 : Subgroup (A ⧸ N)) (e : A ⧸ N ≃* E1 × E2)
    (he1 : ∀ x : E1, e (x : A ⧸ N) = (x, 1))
    (he2 : ∀ g : E2, e (g : A ⧸ N) = (1, g))
    (t : E1) (ht : Subgroup.zpowers t = ⊤)
    (heh : e (QuotientGroup.mk' N h) = (t, 1))
    (j : E2 →* A)
    (hej : ∀ g, e (QuotientGroup.mk' N (j g)) = (1, g))
    (hjL : ∀ g, j g ∈ Subgroup.centralizer (L : Set A))
    (hjh : ∀ g, Commute h (j g))
    (theta : Irr N) (X : CharacterExtensions N theta)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (htheta : theta.field ≤ K)
    (beta : L →* ℂˣ) (hbetaK : ∀ x : L, (beta x : ℂ) ∈ K)
    (alpha : cyclotomicClosureˣ)
    (hpower : Units.map cyclotomicClosure.subtype.toMonoidHom alpha ^ period N h =
      beta ⟨h ^ period N h, hp⟩)
    (hA : BrauerRealisationInput A)
    (hB1 : BrauerRealisationInput (quotientPreimage N E1))
    (hB2 : BrauerRealisationInput (quotientPreimage N E2))
    (ell1 : (IntermediateField.restrict hK).fixingSubgroup → E1 →* ℂˣ)
    (hfield : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      galois (N.subgroupOf (quotientPreimage N E1))
        (normalCharacter N theta _ (le_quotientPreimage N E1)) hB1 sigma.val
        (by rw [normalCharacter_field];
            exact ExtensionGaloisCocycleAction.fixes_theta N theta K hK htheta sigma)
        (restrictionToPreimage N theta E1 X) =
      (ell1 sigma).comp (preimageQuotientEquiv N E1).toMonoidHom •
        restrictionToPreimage N theta E1 X)
    (hgraph : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      galois (N.subgroupOf (quotientPreimage N E2))
        (normalCharacter N theta _ (le_quotientPreimage N E2)) hB2 sigma.val
        (by rw [normalCharacter_field];
            exact ExtensionGaloisCocycleAction.fixes_theta N theta K hK htheta sigma)
        (restrictionToPreimage N theta E2 X) = restrictionToPreimage N theta E2 X)
    (hgenerator : ∀ sigma, ell1 sigma t =
      CyclotomicKummerCocycle.complexRatio alpha sigma.val)
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a) :
    let H : Subgroup A := carrier L h ⊔ j.range
    ∃ d : carrier L h × E2 ≃* H, ∃ Y : H →* ℂˣ,
      (∀ x g, (d (x, g) : A) = (x : A) * j g) ∧
      H ⊓ N = L ∧ N ⊔ H = ⊤ ∧
      (∀ x g, Y (d (x, g)) =
        line N L h hLN hc hp beta
          (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) hpower x) ∧
      (∀ g, Y (d (1, g)) = 1) ∧
      ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        Nonempty (CyclotomicCommonReturn N H R
          (CyclotomicLinearCharacter.representation Y) sigma.val) := by
  dsimp only
  obtain ⟨d, hd, hHN, hcover⟩ :=
    SplitDCyclicCarrierGraphJoinR37.actual_carrier_product N L hLN h hc hp
      e t ht heh j hej hjL hjh
  let Y0 := line N L h hLN hc hp beta
    (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) hpower
  obtain ⟨Y, hY, hYgraph, hYreturn⟩ :=
    SplitDCyclicCarrierGraphJoinR37.exists_same_line_and_return
      (carrier L h) (carrier L h ⊔ j.range) j d hd Y0
  refine ⟨d, Y, hd, hHN, hcover, hY, hYgraph, ?_⟩
  intro sigma
  obtain ⟨ell, hreturn, hleft, hright, _⟩ :=
    SplitDProductReturnsR37.same_extension_return N theta E1 E2 e he1 he2 X
      hA hB1 hB2 sigma.val
      (ExtensionGaloisCocycleAction.fixes_theta N theta K hK htheta sigma)
      (ell1 sigma) (hfield sigma) (hgraph sigma)
  have hcanonical :
      CyclicNormExtensionReturns.returnLine N theta X K hK htheta hA sigma = ell := by
    change difference N theta _ X = ell
    rw [hreturn]
    exact smul_difference N theta ell X
  have hbetafix : LinearCharacterGalois.coefficient sigma.val beta = beta := by
    apply MonoidHom.ext
    intro x
    apply Units.ext
    change (sigma.val (LinearCharacterGalois.closure beta x : cyclotomicClosure) : ℂ) =
      (beta x : ℂ)
    have hv := (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property
      (LinearCharacterGalois.closure beta x)
      ((IntermediateField.mem_restrict hK _).mpr (by
        rw [LinearCharacterGalois.closure_coe]
        exact hbetaK x))
    rw [hv, LinearCharacterGalois.closure_coe]
  have hgen : ell (QuotientGroup.mk' N h) =
      CyclotomicKummerCocycle.complexRatio alpha sigma.val := by
    have hq : QuotientGroup.mk' N h = (t : A ⧸ N) :=
      e.injective (heh.trans (he1 t).symm)
    rw [hq, hleft]
    exact hgenerator sigma
  have hzero : ∀ g, (ell.comp (QuotientGroup.mk' N)) (j g) = 1 := by
    intro g
    have hq : QuotientGroup.mk' N (j g) = (g : A ⧸ N) :=
      e.injective ((hej g).trans (he2 g).symm)
    change ell (QuotientGroup.mk' N (j g)) = 1
    rw [hq]
    exact hright g
  have hY0 := coefficient_line_return N L h hLN hc hp beta alpha hpower
    sigma.val ell hbetafix hgen
  have hfull := hYreturn sigma.val (ell.comp (QuotientGroup.mk' N)) hY0 hzero
  apply CyclicNormCommonReturn.commonReturn N theta X K hK htheta hA R hR
    (carrier L h ⊔ j.range) Y sigma
  rw [hcanonical]
  exact hfull

end Feit.SplitDSameOriginalCarrierR38
