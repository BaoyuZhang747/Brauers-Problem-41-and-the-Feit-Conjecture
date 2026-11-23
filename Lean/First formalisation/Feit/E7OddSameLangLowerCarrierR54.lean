import Feit.E7OddSameLangSourceGeometryR54
import Feit.E7DiagonalConjugateTorusR44
import Feit.E7OddTwelveCarrierR38

/-! Original odd-E7 lower carrier from the SAME Lang witness and fixed-point
cover lift. Only the prime lower and diagonal torus are abelian; C may be
nonabelian. The original fixed-point gate, line, phase, and geometric lift
remain raw internal data. No constructed lower/carrier/return is an input. -/

noncomputable section
set_option Elab.async false
open scoped IsMulCommutative
namespace Feit.E7OddSameLangLowerCarrierR54
open EndomorphismFixedPeriodR11 LangCarrierGeometryR11
open E7OddSameLangSourceGeometryR54 E7DiagonalOriginalTorusActionR44
open CyclicNormCarrier

variable {X N : Type} [Group X] [Group N]
  (sigma : X →* X) (r : ℕ) (hr : 0 < r)
  (pi : N →* fixed sigma r)
  (T0 : Subgroup X) (hT : T0 ≤ fixed sigma r)

theorem source_torus_gate
    (hgate : pi.range ⊔ (Subgroup.inclusion hT).range = ⊤) :
    sourceImage sigma r hr pi ⊔ torus sigma r hr T0 hT = normal sigma r hr := by
  change (SemidirectProduct.inl.comp pi).range ⊔
    (SemidirectProduct.inl.comp (Subgroup.inclusion hT)).range = _
  simp only [MonoidHom.range_comp, ← Subgroup.map_sup, hgate, ← MonoidHom.range_eq_map]
  exact SemidirectProduct.range_inl_eq_ker_rightHom

variable [Finite (fixed sigma r)]
  (C LP : Subgroup X) [IsMulCommutative LP] [IsMulCommutative T0]
  (hLP : ∀ l : LP, sigma l.val = l.val)
  (n : LP) (b : X) (hb : b ∈ C)
  (hLang : b⁻¹ * sigma^[r] b = (n.val)⁻¹)
  (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (theta : MulAut T0) (htheta : ∀ t : T0, (theta t : X) = sigma (t : X))

local notation "I" => Ambient sigma r hr
local notation "D" => normal sigma r hr
local notation "S" => sourceImage sigma r hr pi
local notation "L" => lower sigma r hr LP hLP n b hLang
local notation "e" => lowerEquiv sigma r hr LP hLP n b hLang
local notation "h" => element sigma r hr LP hLP n b hLang
local notation "Delta" => torus sigma r hr T0 hT
local notation "phi" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

include hb hstable hcentral htheta in
theorem corrected_normalizes_torus : h ∈ Subgroup.normalizer (Delta : Set I) := by
  let f := fieldAction sigma r hr T0 hT theta
  have hf : ∀ t : Delta, (f t : I) = h * (t : I) * h⁻¹ :=
    corrected_field_action sigma r hr T0 hT C hstable hcentral LP hLP n b hb hLang
      theta htheta
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    change h * t * h⁻¹ ∈ Delta
    rw [← hf ⟨t, ht⟩]
    exact (f ⟨t, ht⟩).property
  · intro t ht
    refine ⟨(f.symm ⟨t, ht⟩ : I), (f.symm ⟨t, ht⟩).property, ?_⟩
    change h * (f.symm ⟨t, ht⟩ : I) * h⁻¹ = t
    rw [← hf]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨t, ht⟩)

/- The character and all return fibers are constructed on the literal carrier.
The final fiber uses the original field generator, after the derived source
coset identity; it does not substitute a different Lang witness. -/
include hb hstable hcentral htheta in
theorem exists_original_lower
    [hNormal : (sourceImage sigma r hr pi).Normal]
    (liftC : (C ⊓ fixed sigma r : Subgroup X) →* N)
    (hprojection : ∀ z : (C ⊓ fixed sigma r : Subgroup X),
      pi (liftC z) = Subgroup.inclusion inf_le_right z)
    (hLC : LP ≤ C) (hbase : Disjoint LP T0)
    (hgate : pi.range ⊔ (Subgroup.inclusion hT).range = ⊤)
    (hnoncomm : ¬ IsMulCommutative (sourceImage sigma r hr pi))
    (horder : orderOf (automorphism sigma r hr) = r)
    (kappa0 : LP →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hkappa0 : characterField (fun l => (kappa0 l : ℂ)) = K)
    (alpha : cyclotomicClosureˣ)
    (halpha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ r = kappa0 n) :
    let H := carrier (L ⊔ Delta) h
    H < ⊤ ∧ S ⊔ H = ⊤ ∧ H ⊓ D = L ⊔ Delta ∧
      H ⊓ S = L ⊔ (Delta ⊓ S) ∧
    ∃ Y : H →* ℂˣ,
      (∀ l : LP,
        Y (Subgroup.inclusion (le_sup_left.trans (le_carrier _ h)) (e l)) = kappa0 l) ∧
      (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (le_carrier _ h)) d) = 1) ∧
      Y (generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alpha ∧
      characterField (fun x : (H ⊓ S : Subgroup I) =>
        (Y (Subgroup.inclusion inf_le_left x) : ℂ)) = K ∧
      ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        (∀ z : cyclotomicClosure, (z : ℂ) ∈ K → gamma z = z) →
        (∀ x : H, (x : I) ∈ D → (LinearCharacterGalois.coefficient gamma Y * Y⁻¹) x = 1) ∧
        ∀ x : H, QuotientGroup.mk' S (x : I) = QuotientGroup.mk' S phi →
          (LinearCharacterGalois.coefficient gamma Y * Y⁻¹) x =
            CyclotomicKummerCocycle.complexRatio alpha gamma := by
  letI : IsMulCommutative L := by
    change IsMulCommutative (embedding sigma r hr LP hLP n b hLang).range
    infer_instance
  letI : IsMulCommutative Delta := by
    change IsMulCommutative (torusMap sigma r hr T0 hT).range
    infer_instance
  let kappa : L →* ℂˣ := kappa0.comp (e).symm.toMonoidHom
  have hkappa : characterField (fun l => (kappa l : ℂ)) = K :=
    (characterField_comp_eq_of_surjective (fun l => (kappa0 l : ℂ))
      (e).symm (e).symm.surjective).trans hkappa0
  have hperiod : period D h = r := element_period sigma r hr LP hLP n b hLang horder
  have hp : h ^ period D h = (e n : I) := by
    rw [hperiod]
    exact element_power sigma r hr LP hLP n b hLang
  have ha : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^ period D h =
      kappa (e n) := by
    simpa only [hperiod, kappa, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using halpha
  have hgen : Subgroup.zpowers (QuotientGroup.mk' D h) = ⊤ := by
    have hq : QuotientGroup.mk' D h = CyclicAutomorphismAmbient.generator
        (automorphism sigma r hr) :=
      (CyclicAutomorphismAmbient.quotientEquiv (automorphism sigma r hr)).injective rfl
    rw [hq]
    exact top_unique (fun x _ => CyclicAutomorphismAmbient.generator_spans
      (automorphism sigma r hr) x)
  have hLS := E7OddSameLangSourceGeometryR54.lower_le_sourceImage sigma r hr C LP hLP
    n b hb hLang pi liftC hprojection hLC
  have hc := conjugate_lower_commutes sigma r hr T0 hT C hcentral LP hLP n b hb hLang hLC
  have hd := E7DiagonalConjugateTorusR44.conjugate_disjoint sigma r hr C LP T0 hT
    hcentral hLP hbase n b hb hLang
  obtain ⟨hproper, hcover, hinterD, hinterS, Y, hYL, hYDelta, hYh, hfield, hreturn⟩ :=
    E7OddTwelveCarrierR38.exists_carrier D S L Delta hLS
      (sourceImage_le_normal sigma r hr pi) (torus_le_normal sigma r hr T0 hT)
      (source_torus_gate sigma r hr pi T0 hT hgate) hnoncomm hc hd.eq_bot h
      (element_centralizes sigma r hr LP hLP n b hLang)
      (corrected_normalizes_torus sigma r hr T0 hT C LP hLP n b hb hLang
        hstable hcentral theta htheta)
      hgen (e n) hp kappa K hkappa alpha ha
  refine ⟨hproper, hcover, hinterD, hinterS, Y, ?_, hYDelta, hYh, hfield, ?_⟩
  · intro l
    simpa only [kappa, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hYL (e l)
  · intro gamma hfix
    obtain ⟨hD, hS⟩ := hreturn gamma hfix
    refine ⟨hD, ?_⟩
    intro x hx
    apply hS x
    exact hx.trans (corrected_source_coset sigma r hr C LP hLP n b hb hLang
      pi liftC hprojection hstable).symm

end Feit.E7OddSameLangLowerCarrierR54
