import Feit.SplitDSameOriginalCarrierR38
import Feit.TrialityC4MatchedPairR33

/-! Finish the original split-D matched geometry with the SAME upper R and lower line.
All carrier/return conclusions are derived by the preceding native composition;
cyclicity is used only for the order-four lower subgroup, never for full inertia. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDSameOriginalMatchedR38
open CharacterExtensions CyclicNormCarrier

theorem exists_same_original_matched_pair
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
    (u : A) (hu : orderOf u = 4) (hL : L = Subgroup.zpowers u)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    (hbetaFaithful : Function.Injective beta)
    (hbetaField : characterField (fun x : L => (beta x : ℂ)) = K)
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a) :
    let H : Subgroup A := carrier L h ⊔ j.range
    ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData N H theta.realization
      (conjugationImage N),
      Nat.card (N ⊓ H : Subgroup A) = 4 ∧ IsCyclic (N ⊓ H : Subgroup A) ∧
      P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
      P.alpha.field = K ∧ P.upperDimension = r ∧ HEq P.upper R ∧
      P.lowerDimension = 1 ∧ HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  dsimp only
  let H : Subgroup A := carrier L h ⊔ j.range
  obtain ⟨d, Y, hd, hHN, hcover, hY, _, hreturns⟩ :=
    SplitDSameOriginalCarrierR38.exists_same_carrier_common_return
      N L hLN h hc hp E1 E2 e he1 he2 t ht heh j hej hjL hjh theta X
      K hK htheta beta hbetaK alpha hpower hA hB1 hB2 ell1 hfield hgraph
      hgenerator R hR
  have hi : N ⊓ H = L := (inf_comm N H).trans hHN
  let eL := MulEquiv.subgroupCongr hi
  have hproper : L < N := by
    refine lt_iff_le_and_ne.mpr ⟨hLN, ?_⟩
    intro heq
    have hz : u ∈ Subgroup.centralizer (N : Set A) := by
      intro a ha
      rw [← heq, hL] at ha
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      exact ((Commute.refl u).zpow_left k).eq
    rw [hcentral] at hz
    have hu1 : u = 1 := Subgroup.mem_bot.mp hz
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  let geo : MatchedPairGeometry N H := {
    normal := inferInstance
    centralizer_le := by rw [hcentral]; exact bot_le
    factor := CentralInflationSourceR11.factor_of_sup_top N H hcover
    lower_proper := by rw [hi]; exact hproper }
  let low := OrdinaryIrreducibleCharacter.ofLinearCharacter (beta.comp eL.toMonoidHom)
  have hlowValue (m : (N ⊓ H : Subgroup A)) :
      low.character m = (beta (eL m) : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _
  have hlowField : low.field = K := by
    change characterField low.character = K
    have hv : low.character = (fun m => (beta m : ℂ)) ∘ eL := funext hlowValue
    rw [hv, characterField_comp_eq_of_surjective _ _ eL.surjective]
    exact hbetaField
  have hYrestriction (m : (N ⊓ H : Subgroup A)) :
      (Y ⟨(m : A), m.property.2⟩ : ℂ) = low.character m := by
    let x : carrier L h := Subgroup.inclusion (le_carrier L h) (eL m)
    have hm : d (x, 1) = (⟨(m : A), m.property.2⟩ : H) := by
      apply Subtype.ext
      have hx : (x : A) = (m : A) := rfl
      simpa only [map_one, mul_one, hx] using hd x 1
    have hy := hY x 1
    rw [hm] at hy
    change Y ⟨(m : A), m.property.2⟩ =
      line N L h hLN hc hp beta
        (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) hpower
        (Subgroup.inclusion (le_carrier L h) (eL m)) at hy
    rw [line_subgroup] at hy
    rw [hlowValue]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hy
  have hRn (n : N) : (R.character (n : A) : ℂ) = theta.realization.character n := by
    rw [hR, Irr.realization_character]
    exact X.property n
  have hT (m : (N ⊓ H : Subgroup A)) :
      ((CyclotomicLinearCharacter.representation Y).character
        ⟨(m : A), m.property.2⟩ : ℂ) = low.character m :=
    (CyclotomicLinearCharacter.character_coe Y _).trans (hYrestriction m)
  have hc1 (z : Subgroup.centralizer (N : Set A)) : (z : A) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hcentral]
    exact z.property
  let P : CyclotomicMatchedPairData N H theta.realization (conjugationImage N) :=
    cyclotomicMatchedPairOfRepresentations N H theta.realization low geo R
      (CyclotomicLinearCharacter.representation Y) hRn hT
      (1 : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ)
      (by intro z v; rw [hc1 z, map_one]; simp)
      (by
        intro z v
        have hz : (⟨(z : A), geo.centralizer_le z.property⟩ : H) = 1 :=
          Subtype.ext (hc1 z)
        rw [hz, map_one]
        simp)
      (by
        intro sigma hfix
        have hfixK : FixesFieldInCyclotomicClosure K sigma := by
          change FixesFieldInCyclotomicClosure low.field sigma at hfix
          rwa [hlowField] at hfix
        have hs : sigma ∈ (IntermediateField.restrict hK).fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
            ((fixesFieldInCyclotomicClosure_iff hK sigma).mp hfixK)
        exact hreturns ⟨sigma, hs⟩)
  have hcard : Nat.card L = 4 := by rw [hL, Nat.card_zpowers, hu]
  letI : IsCyclic L := by rw [hL]; infer_instance
  refine ⟨Y, P, (Nat.card_congr eL.toEquiv).trans hcard,
    eL.isCyclic.mpr inferInstance, ?_, ?_, hlowField, rfl, HEq.rfl, rfl, HEq.rfl⟩
  · rfl
  · change Function.Injective low.character
    intro a b hab
    apply eL.injective
    apply hbetaFaithful
    apply Units.ext
    simpa only [hlowValue] using hab

end Feit.SplitDSameOriginalMatchedR38
