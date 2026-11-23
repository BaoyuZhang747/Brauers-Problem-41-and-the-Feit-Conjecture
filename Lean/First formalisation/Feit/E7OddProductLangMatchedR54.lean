import Feit.E7OddProductLangLowerR54
import Feit.E7OddSameCharactersMatchedR54

/-! Original odd-E7 product/Lang lower joined to the SAME internally constructed
upper Xi. Xi and its return are internal R33/R37 outputs, NOT published family
inputs. The lower Y is constructed exactly once and reused in the literal
matched pair, retaining both fixed Brauer representations. Full actor and
actual original root/HC population remain separate. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7OddProductLangMatchedR54
open EndomorphismFixedPeriodR11 LangCarrierGeometryR11
open E7OddSameLangSourceGeometryR54 E7DiagonalOriginalTorusActionR44
open CyclicNormCarrier CyclicComplexPairingR3

theorem matched_of_original_product_upper
    {X N U V W : Type} [Group X] [Group N] [Group U] [Group V] [Group W]
    (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
    (pi : N →* fixed sigma r) [hNormal : (sourceImage sigma r hr pi).Normal]
    (C LP T0 : Subgroup X) [IsMulCommutative LP] [IsMulCommutative T0]
    (hT : T0 ≤ fixed sigma r) (hLP : ∀ l : LP, sigma l.val = l.val)
    (hstable : ∀ c : C, sigma (c : X) ∈ C)
    (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
    (theta : MulAut T0) (htheta : ∀ t : T0, (theta t : X) = sigma (t : X))
    (liftC : (C ⊓ fixed sigma r : Subgroup X) →* N)
    (hprojection : ∀ z : (C ⊓ fixed sigma r : Subgroup X),
      pi (liftC z) = Subgroup.inclusion inf_le_right z)
    (hLC : LP ≤ C) (hbase : Disjoint LP T0)
    (hgate : pi.range ⊔ (Subgroup.inclusion hT).range = ⊤)
    (hnoncomm : ¬ IsMulCommutative (sourceImage sigma r hr pi))
    (horder : orderOf (automorphism sigma r hr) = r)
    (coord : U × (V × W) ≃* LP)
    (u : U) (v : V) (w : W)
    (hu : ∀ x : U, x ∈ Subgroup.zpowers u)
    (hv : ∀ x : V, x ∈ Subgroup.zpowers v)
    (hw : ∀ x : W, x ∈ Subgroup.zpowers w)
    (p : ℕ) (hp : 0 < p)
    (hu4 : orderOf u = 4) (hv3 : orderOf v = 3) (hwp : orderOf w = p)
    (alpha : cyclotomicClosureˣ)
    (hxi : ((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) = 1 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = -1 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = (complexRoot 3 : ℂ) ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = (complexRoot 3 : ℂ) ^ 2 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = Complex.I ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = -Complex.I)
    (lang : ∀ n : LP, ∃ b : X, ∃ hb : b ∈ C, b⁻¹ * sigma^[r] b = (n.val)⁻¹)
    (Xi : Irr (Ambient sigma r hr))
    (thetaS : OrdinaryIrreducibleCharacter (sourceImage sigma r hr pi))
    (hXi : ∀ s : sourceImage sigma r hr pi, Xi (s : Ambient sigma r hr) = thetaS.character s)
    (hA : BrauerRealisationInput (Ambient sigma r hr))
    (hH : ∀ (n0 : U × (V × W)) (b : X)
      (hLang : b⁻¹ * sigma^[r] b = ((coord n0).val)⁻¹),
      BrauerRealisationInput (carrier
        (lower sigma r hr LP hLP (coord n0) b hLang ⊔ torus sigma r hr T0 hT)
        (element sigma r hr LP hLP (coord n0) b hLang)))
    (hCentral : Subgroup.centralizer (sourceImage sigma r hr pi : Set (Ambient sigma r hr)) = ⊥)
    (hUpper : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField (Nat.lcm 12 p)) gamma →
      ∃ ellD : (Ambient sigma r hr) ⧸ normal sigma r hr →* ℂˣ,
        Irr.galoisConjugate hA gamma Xi = Xi.twist (ellD.comp (QuotientGroup.mk' (normal sigma r hr))) ∧
        ellD (QuotientGroup.mk' (normal sigma r hr)
          (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr)))) =
            CyclotomicKummerCocycle.complexRatio alpha gamma) :
    ∃ kappa : U × (V × W) →* ℂˣ,
      (kappa (u, 1, 1) : ℂ) = Complex.I ∧
      kappa (1, v, 1) = complexRoot 3 ∧ kappa (1, 1, w) = complexRoot p ∧
      characterField (fun x => (kappa x : ℂ)) = cyclotomicField (Nat.lcm 12 p) ∧
    ∃ n0 : U × (V × W),
      (n0 = 1 ∨ n0 = (u ^ 2, 1, 1) ∨ n0 = (1, v, 1) ∨
        n0 = (1, v ^ 2, 1) ∨ n0 = (u, 1, 1) ∨ n0 = (u⁻¹, 1, 1)) ∧
      kappa n0 = (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r ∧
    ∃ b : X, ∃ hb : b ∈ C, ∃ hLang : b⁻¹ * sigma^[r] b = ((coord n0).val)⁻¹,
      let I := Ambient sigma r hr
      let D := normal sigma r hr
      let S := sourceImage sigma r hr pi
      let L := lower sigma r hr LP hLP (coord n0) b hLang
      let e := lowerEquiv sigma r hr LP hLP (coord n0) b hLang
      let Delta := torus sigma r hr T0 hT
      let h := element sigma r hr LP hLP (coord n0) b hLang
      let phi : I := SemidirectProduct.inr
        (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))
      let H := carrier (L ⊔ Delta) h
      ∃ Y : H →* ℂˣ,
        ∃ P : CyclotomicMatchedPairData S H thetaS (conjugationImage S),
          (∀ z : U × (V × W),
            Y (Subgroup.inclusion (le_sup_left.trans (le_carrier _ h)) (e (coord z))) = kappa z) ∧
          (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (le_carrier _ h)) d) = 1) ∧
          Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
          P.alpha = E7OddSameCharactersMatchedR54.lowerCharacter S (L ⊔ Delta) h Y ∧
          P.alpha.field = cyclotomicField (Nat.lcm 12 p) ∧
          P.upperDimension = Xi.realization.degree ∧ P.lowerDimension = 1 ∧
          HEq P.upper (hA.realise Xi.realization).representation ∧
          HEq P.lower ((hH n0 b hLang).realise
            (G2OriginalOddMatchedPairR28.linearIrr Y).realization).representation := by
  obtain ⟨kappa, hku, hkv, hkw, hkfield, n0, htable, hn, b, hb, hLang,
      hproper, hcover, hHD, hHS, Y, hYL, hYD, hYh, hField, hReturn⟩ :=
    E7OddProductLangLowerR54.exists_original_lower_from_product sigma r hr pi C LP T0 hT hLP
      hstable hcentral theta htheta liftC hprojection hLC hbase hgate hnoncomm horder
      coord u v w hu hv hw p hp hu4 hv3 hwp alpha hxi lang
  let I := Ambient sigma r hr
  let D := normal sigma r hr
  let S := sourceImage sigma r hr pi
  let L := lower sigma r hr LP hLP (coord n0) b hLang
  let Delta := torus sigma r hr T0 hT
  let h := element sigma r hr LP hLP (coord n0) b hLang
  let B := L ⊔ Delta
  let H := carrier B h
  let phi : I := SemidirectProduct.inr
    (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))
  have hLowerField : (E7OddSameCharactersMatchedR54.lowerCharacter S B h Y).field =
      cyclotomicField (Nat.lcm 12 p) := by
    let swap : (S ⊓ H : Subgroup I) ≃* (H ⊓ S : Subgroup I) :=
      MulEquiv.subgroupCongr (inf_comm S H)
    have hv : (E7OddSameCharactersMatchedR54.lowerCharacter S B h Y).character =
        (fun x : (H ⊓ S : Subgroup I) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) ∘ swap := by
      funext x
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
    change characterField _ = _
    rw [hv, characterField_comp_eq_of_surjective _ _ swap.surjective]
    exact hField
  have hSD : S ≤ D := sourceImage_le_normal sigma r hr pi
  have hBD : B ≤ D := sup_le (LangCarrierGeometryR11.lower_le_normal sigma r hr LP hLP
      (coord n0) b hLang) (torus_le_normal sigma r hr T0 hT)
  have hcoset : QuotientGroup.mk' S h = QuotientGroup.mk' S phi :=
    corrected_source_coset sigma r hr C LP hLP (coord n0) b hb hLang pi liftC hprojection hstable
  obtain ⟨P, hPalpha, hPdim, hPdim1, hPR, hPT⟩ :=
    E7OddSameCharactersMatchedR54.matched_of_same_characters D S B hSD hBD h phi hcoset
      alpha Y hYh Xi thetaS hXi hA (hH n0 b hLang) hcover hproper hCentral
      (by
        intro gamma hfix
        rw [hLowerField] at hfix
        exact hUpper gamma hfix)
      (by
        intro gamma hfix
        rw [hLowerField] at hfix
        exact (hReturn gamma hfix).1)
  exact ⟨kappa, hku, hkv, hkw, hkfield, n0, htable, hn, b, hb, hLang, Y, P,
    hYL, hYD, hYh, hPalpha, (by rw [hPalpha]; exact hLowerField), hPdim, hPdim1, hPR, hPT⟩

end Feit.E7OddProductLangMatchedR54
