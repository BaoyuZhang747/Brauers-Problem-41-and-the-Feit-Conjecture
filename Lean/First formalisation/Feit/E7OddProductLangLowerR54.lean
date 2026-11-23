import Feit.E7OddSameLangLowerCarrierR54
import Feit.E7OddTwelveProductLineR38

/-! Original odd-E7 product line, table element and Lang witness are chosen
before constructing the SAME lower Y. The two C3 factors at p=3 stay distinct.
The actual root embedding/fixed-point projection, positive-Frobenius torus
action and Lang surjectivity are disclosed geometric inputs, not an assumed
carrier or family-source conclusion. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7OddProductLangLowerR54
open EndomorphismFixedPeriodR11 LangCarrierGeometryR11
open E7OddSameLangSourceGeometryR54 E7DiagonalOriginalTorusActionR44
open CyclicNormCarrier CyclicComplexPairingR3

theorem exists_original_lower_from_product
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
    (lang : ∀ n : LP, ∃ b : X, ∃ hb : b ∈ C, b⁻¹ * sigma^[r] b = (n.val)⁻¹) :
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
      H < ⊤ ∧ S ⊔ H = ⊤ ∧ H ⊓ D = L ⊔ Delta ∧ H ⊓ S = L ⊔ (Delta ⊓ S) ∧
      ∃ Y : H →* ℂˣ,
        (∀ z : U × (V × W),
          Y (Subgroup.inclusion (le_sup_left.trans (le_carrier _ h)) (e (coord z))) = kappa z) ∧
        (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (le_carrier _ h)) d) = 1) ∧
        Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
        characterField (fun x : (H ⊓ S : Subgroup I) =>
          (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = cyclotomicField (Nat.lcm 12 p) ∧
        ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
          (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField (Nat.lcm 12 p) → gamma z = z) →
          (∀ x : H, (x : I) ∈ D → (LinearCharacterGalois.coefficient gamma Y * Y⁻¹) x = 1) ∧
          ∀ x : H, QuotientGroup.mk' S (x : I) = QuotientGroup.mk' S phi →
            (LinearCharacterGalois.coefficient gamma Y * Y⁻¹) x =
              CyclotomicKummerCocycle.complexRatio alpha gamma := by
  obtain ⟨kappa, hku, hkv, hkw, hkfield⟩ :=
    E7OddTwelveProductLineR38.exists_line u v w hu hv hw p hp hu4 hv3 hwp
  have hxi' : (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = 1 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = -1 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = (complexRoot 3 : ℂ) ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = (complexRoot 3 : ℂ) ^ 2 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = Complex.I ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) = -Complex.I := by
    rcases hxi with h1 | hrest
    · exact Or.inl (congrArg Units.val h1)
    · exact Or.inr hrest
  obtain ⟨n0, htable, hn⟩ := E7OddTwelveProductLineR38.exists_six_target u v kappa hku hkv
    (((Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r : ℂˣ) : ℂ) hxi'
  have hnunit : kappa n0 = (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r :=
    Units.ext hn
  let kappa0 : LP →* ℂˣ := kappa.comp coord.symm.toMonoidHom
  have hkappa0 : characterField (fun l => (kappa0 l : ℂ)) = cyclotomicField (Nat.lcm 12 p) :=
    (characterField_comp_eq_of_surjective (fun x => (kappa x : ℂ))
      coord.symm coord.symm.surjective).trans hkfield
  have ha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r = kappa0 (coord n0) := by
    simpa only [kappa0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hnunit.symm
  obtain ⟨b, hb, hLang⟩ := lang (coord n0)
  obtain ⟨hproper, hcover, hinterD, hinterS, Y, hYL, hYDelta, hYh, hfield, hreturn⟩ :=
    E7OddSameLangLowerCarrierR54.exists_original_lower sigma r hr pi T0 hT C LP hLP
      (coord n0) b hb hLang hstable hcentral theta htheta liftC hprojection hLC hbase
      hgate hnoncomm horder kappa0 (cyclotomicField (Nat.lcm 12 p)) hkappa0 alpha ha
  refine ⟨kappa, hku, hkv, hkw, hkfield, n0, htable, hnunit, b, hb, hLang,
    hproper, hcover, hinterD, hinterS, Y, ?_, hYDelta, hYh, hfield, hreturn⟩
  intro z
  simpa only [kappa0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] using hYL (coord z)

end Feit.E7OddProductLangLowerR54
