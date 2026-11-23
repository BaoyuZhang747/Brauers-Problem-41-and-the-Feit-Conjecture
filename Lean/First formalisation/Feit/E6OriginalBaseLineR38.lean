import Feit.CyclicCarrierValueField
import Feit.CyclicNormCarrier

/-! The E6 base L*Delta and its prescribed line.  The diagonal factor is
annihilated by the line; its outer action need only normalize that factor. -/

noncomputable section
open scoped Pointwise
namespace Feit.E6OriginalBaseLineR38

variable {G : Type*} [Group G]

/-- Literal commuting-factor coordinates in the original base. -/
theorem product_form (L Delta : Subgroup G)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (x : (L ⊔ Delta : Subgroup G)) : ∃ l : L, ∃ d : Delta, (l : G) * (d : G) = x := by
  have hn : Delta ≤ Subgroup.normalizer (L : Set G) := by
    intro d hd
    apply Subgroup.centralizer_le_normalizer (L : Set G)
    exact Subgroup.mem_centralizer_iff.mpr fun l hl => (hc ⟨l, hl⟩ ⟨d, hd⟩).eq
  have hx := x.property
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left L Delta hn] at hx
  obtain ⟨l, hl, d, hd, he⟩ := hx
  exact ⟨⟨l, hl⟩, ⟨d, hd⟩, he⟩

/-- The same line on L extends trivially on Delta, with unchanged value field. -/
theorem exists_base_line (L Delta : Subgroup G)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (hdisjoint : L ⊓ Delta = ⊥) (lambda : L →* ℂˣ) :
    ∃ beta : (L ⊔ Delta : Subgroup G) →* ℂˣ,
      (∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lambda l) ∧
      (∀ d : Delta, beta (Subgroup.inclusion le_sup_right d) = 1) ∧
      characterField (fun x => (beta x : ℂ)) =
        characterField (fun l => (lambda l : ℂ)) := by
  let m : L × Delta →* (L ⊔ Delta : Subgroup G) := {
    toFun := fun x => ⟨(x.1 : G) * (x.2 : G),
      (L ⊔ Delta : Subgroup G).mul_mem
        ((show L ≤ L ⊔ Delta from le_sup_left) x.1.property)
        ((show Delta ≤ L ⊔ Delta from le_sup_right) x.2.property)⟩
    map_one' := Subtype.ext (one_mul (1 : G))
    map_mul' := fun x y => Subtype.ext (by
      change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
        ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
      exact (hc y.1 x.2).mul_mul_mul_comm _ _) }
  have hm : Function.Injective m := by
    apply (injective_iff_map_eq_one m).mpr
    intro x hx
    have he : (x.1 : G) * (x.2 : G) = 1 := congrArg Subtype.val hx
    have hl : (x.1 : G) = (x.2 : G)⁻¹ := (eq_inv_iff_mul_eq_one).mpr he
    have hi : (x.1 : G) ∈ L ⊓ Delta := by
      refine ⟨x.1.property, ?_⟩
      rw [hl]
      exact Delta.inv_mem x.2.property
    have hl1 : x.1 = 1 := Subtype.ext (Subgroup.mem_bot.mp (hdisjoint ▸ hi))
    have hd1 : x.2 = 1 := by
      apply Subtype.ext
      simpa only [hl1, Subgroup.coe_one, one_mul] using he
    exact Prod.ext hl1 hd1
  have hs : Function.Surjective m := by
    intro x
    obtain ⟨l, d, he⟩ := product_form L Delta hc x
    exact ⟨(l, d), Subtype.ext he⟩
  let e : L × Delta ≃* (L ⊔ Delta : Subgroup G) := MulEquiv.ofBijective m ⟨hm, hs⟩
  let beta : (L ⊔ Delta : Subgroup G) →* ℂˣ :=
    (lambda.comp (MonoidHom.fst L Delta)).comp e.symm.toMonoidHom
  have heval (l : L) (d : Delta) : beta (e (l, d)) = lambda l := by
    change lambda (e.symm (e (l, d))).1 = lambda l
    rw [e.symm_apply_apply]
  have hL (l : L) : beta (Subgroup.inclusion le_sup_left l) = lambda l := by
    have he : e (l, 1) = Subgroup.inclusion le_sup_left l :=
      Subtype.ext (mul_one (l : G))
    rw [← he]
    exact heval l 1
  have hDelta (d : Delta) : beta (Subgroup.inclusion le_sup_right d) = 1 := by
    have he : e (1, d) = Subgroup.inclusion le_sup_right d :=
      Subtype.ext (one_mul (d : G))
    rw [← he, heval, map_one]
  refine ⟨beta, hL, hDelta, le_antisymm ?_ ?_⟩
  · apply characterField_le_iff.mpr
    intro x
    obtain ⟨⟨l, d⟩, rfl⟩ := e.surjective x
    rw [heval]
    exact mem_characterField (fun l => (lambda l : ℂ)) l
  · apply characterField_le_iff.mpr
    intro l
    rw [← hL l]
    exact mem_characterField (fun x => (beta x : ℂ)) _

/-- Outer elements fix the line while only normalizing its diagonal kernel. -/
theorem invariant (L Delta : Subgroup G)
    (hc : ∀ l : L, ∀ d : Delta, Commute (l : G) (d : G))
    (h : G) (hhL : h ∈ Subgroup.centralizer (L : Set G))
    (hhDelta : h ∈ Subgroup.normalizer (Delta : Set G))
    (lambda : L →* ℂˣ) (beta : (L ⊔ Delta : Subgroup G) →* ℂˣ)
    (hL : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lambda l)
    (hDelta : ∀ d : Delta, beta (Subgroup.inclusion le_sup_right d) = 1) :
    h ∈ Subgroup.normalizer ((L ⊔ Delta : Subgroup G) : Set G) ∧
      ∀ x : (L ⊔ Delta : Subgroup G), ∀ hx : h * (x : G) * h⁻¹ ∈ L ⊔ Delta,
        beta ⟨h * (x : G) * h⁻¹, hx⟩ = beta x := by
  have hn := Subgroup.normalizer_inf_normalizer_le_normalizer_sup L Delta
    ⟨Subgroup.centralizer_le_normalizer (L : Set G) hhL, hhDelta⟩
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨l, d, he⟩ := product_form L Delta hc x
  let d' : Delta := ⟨h * (d : G) * h⁻¹,
    (Subgroup.mem_normalizer_iff.mp hhDelta (d : G)).mp d.property⟩
  have hl : h * (l : G) = (l : G) * h :=
    (Subgroup.mem_centralizer_iff.mp hhL (l : G) l.property).symm
  have hconj : (⟨h * (x : G) * h⁻¹, hx⟩ : (L ⊔ Delta : Subgroup G)) =
      Subgroup.inclusion le_sup_left l * Subgroup.inclusion le_sup_right d' := by
    apply Subtype.ext
    change h * (x : G) * h⁻¹ = (l : G) * (h * (d : G) * h⁻¹)
    rw [← he, ← mul_assoc h, hl]
    simp only [mul_assoc]
  have hprod : x = Subgroup.inclusion le_sup_left l *
      Subgroup.inclusion le_sup_right d := Subtype.ext he.symm
  rw [hconj]
  rw [hprod]
  simp only [map_mul, hL, hDelta]

end Feit.E6OriginalBaseLineR38
