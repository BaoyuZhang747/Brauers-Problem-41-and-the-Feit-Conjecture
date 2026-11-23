import Feit.LangCarrierCharacterR11
import Feit.CyclicCarrierValueField
import Feit.G2OriginalOddLangReturnR28

/-! The original E8 product lower group uses two separate cyclic factors.
The same Lang carrier and prescribed phase give its actual line, exact
least-common-multiple field, and common quotient return. The factors need
not have coprime orders, and the product line need not be faithful. -/
noncomputable section
namespace Feit.E8ProductCarrierLineR37
open CyclicNormCarrier CyclicCarrierValueField

/-- Apply the existing Lang line construction to the original product
coordinates, retaining both generator values and the same carrier line. -/
theorem exists_same_product_line
    {A G H : Type*} [Group A] [Finite A] [Group G] [Group H]
    (N L : Subgroup A) [N.Normal] (h : A)
    (hLN : L ≤ N) (hc : h ∈ Subgroup.centralizer (L : Set A))
    (f : ℕ) (hperiod : period N h = f)
    (e : G × H ≃* L) (g : G) (y : H)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hy : ∀ x, x ∈ Subgroup.zpowers y)
    (t n : ℕ) (ht : 0 < t) (hn : 0 < n)
    (hgo : orderOf g = t) (hyo : orderOf y = n)
    (hpower : h ^ f = (e (g, 1) : A))
    (xi zeta alpha : ℂˣ) (hxi : IsPrimitiveRoot (xi : ℂ) t)
    (hzeta : IsPrimitiveRoot (zeta : ℂ) n) (halpha : alpha ^ f = xi) :
    ∃ mu : carrier L h →* ℂˣ,
      mu (generator L h) = alpha ∧
      mu (Subgroup.inclusion (le_carrier L h) (e (g, 1))) = xi ∧
      mu (Subgroup.inclusion (le_carrier L h) (e (1, y))) = zeta ∧
      characterField (fun l : L =>
        (mu (Subgroup.inclusion (le_carrier L h) l) : ℂ)) =
          cyclotomicField (Nat.lcm t n) ∧
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (cyclotomicField (Nat.lcm t n)) sigma →
        ∀ ell : A ⧸ N →* ℂˣ,
          ell (QuotientGroup.mk' N h) = CyclotomicKummerCocycle.complexRatio
            (LinearCharacterGalois.closure mu (generator L h)) sigma →
          LinearCharacterGalois.coefficient sigma mu =
            (ell.comp ((QuotientGroup.mk' N).comp (carrier L h).subtype)) * mu := by
  let left : G →* ℂˣ := cyclicLine g hg xi hxi hgo
  let right : H →* ℂˣ := cyclicLine y hy zeta hzeta hyo
  let beta0 : G × H →* ℂˣ := left.coprod right
  let beta : L →* ℂˣ := beta0.comp e.symm.toMonoidHom
  have hb0g : beta0 (g, 1) = xi := by
    simp only [beta0, MonoidHom.coprod_apply, map_one, mul_one]
    exact cyclicLine_generator g hg xi hxi hgo
  have hb0y : beta0 (1, y) = zeta := by
    simp only [beta0, MonoidHom.coprod_apply, map_one, one_mul]
    exact cyclicLine_generator y hy zeta hzeta hyo
  have hfield0 : characterField (fun x => (beta0 x : ℂ)) =
      cyclotomicField (Nat.lcm t n) := by
    change characterField (fun x => (left.coprod right x : ℂ)) = _
    rw [coprod_field, cyclicLine_field g hg ht xi hxi hgo,
      cyclicLine_field y hy hn zeta hzeta hyo, cyclotomicField_sup ht hn]
  have hfield : characterField (fun l => (beta l : ℂ)) =
      cyclotomicField (Nat.lcm t n) :=
    (characterField_comp_eq_of_surjective (fun x => (beta0 x : ℂ))
      e.symm e.symm.surjective).trans hfield0
  have hap : alpha ^ f = beta0 (g, 1) := halpha.trans hb0g.symm
  obtain ⟨mu, hmu, _⟩ := LangCarrierCharacterR11.existsUnique_line_units
    N L h hLN hc f hperiod e (g, 1) hpower beta0 alpha hap
  have hrestriction (l : L) :
      mu (Subgroup.inclusion (le_carrier L h) l) = beta l := by
    simpa only [beta, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using hmu.1 (e.symm l)
  have hp : h ^ period N h ∈ L := by
    rw [hperiod, hpower]
    exact (e (g, 1)).property
  refine ⟨mu, hmu.2, (hmu.1 (g, 1)).trans hb0g,
    (hmu.1 (1, y)).trans hb0y, ?_, ?_⟩
  · have he : (fun l : L =>
        (mu (Subgroup.inclusion (le_carrier L h) l) : ℂ)) =
        (fun l : L => (beta l : ℂ)) := by
      funext l
      rw [hrestriction l]
    rw [he]
    exact hfield
  · intro sigma hsigma ell hell
    have hfixed : LinearCharacterGalois.coefficient sigma beta = beta := by
      apply MonoidHom.ext
      intro l
      apply Units.ext
      rw [LinearCharacterGalois.coefficient_coe]
      have hf := hsigma (LinearCharacterGalois.closure beta l) (by
        rw [LinearCharacterGalois.closure_coe, ← hfield]
        exact mem_characterField (fun l => (beta l : ℂ)) l)
      rw [hf, LinearCharacterGalois.closure_coe]
    exact G2OriginalOddLangReturnR28.prescribed_line_return
      N L h hLN hc hp beta mu hrestriction sigma ell hfixed hell

end Feit.E8ProductCarrierLineR37
