import Feit.FaithfulOrderTwoCentralCharacterR2
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The final scalar clause of exc:fixed-cover-carrier. The complementary
factor is the original group A, not its automorphism image. Outer gamma is
used only here. The supplied line is the SAME native carrier line, specified
at the original central generator; no matching or scalar premise is cited.
-/
noncomputable section
namespace Feit.FixedCoverCarrierScalarR36

variable {N A : Type*} [Group N] [Group A]

/-- An outer involutory generator leaves exactly the original centre in the
centralizer of the original normal factor. -/
theorem centralizer_normal
    (phi : A →* MulAut N) (gamma : A)
    (hgen : ∀ a : A, a ∈ Subgroup.zpowers gamma) (hgamma2 : gamma ^ 2 = 1)
    (houter : phi gamma ∉ (MulAut.conj : N →* MulAut N).range) :
    Subgroup.centralizer ((SemidirectProduct.inl : N →* N ⋊[phi] A).range : Set (N ⋊[phi] A)) =
      (Subgroup.center N).map (SemidirectProduct.inl : N →* N ⋊[phi] A) := by
  classical
  have hgamma1 : gamma ≠ 1 := by
    intro h
    apply houter
    exact ⟨1, by rw [h, map_one, map_one]⟩
  have horder : orderOf gamma = 2 := orderOf_eq_prime hgamma2 hgamma1
  have hf : IsOfFinOrder gamma := orderOf_pos_iff.mp (by rw [horder]; decide)
  apply le_antisymm
  · intro c hc
    have hcomm (x : N) : x * c.left = c.left * phi c.right x := by
      have h := congrArg SemidirectProduct.left
        ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl x) ⟨x, rfl⟩)
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] using h
    have hinner : phi c.right = MulAut.conj c.left⁻¹ := by
      apply MulEquiv.ext
      intro x
      rw [MulAut.conj_apply, inv_inv]
      calc
        phi c.right x = c.left⁻¹ * (c.left * phi c.right x) :=
          (inv_mul_cancel_left c.left (phi c.right x)).symm
        _ = c.left⁻¹ * (x * c.left) := congrArg (fun y => c.left⁻¹ * y) (hcomm x).symm
        _ = c.left⁻¹ * x * c.left := (mul_assoc _ _ _).symm
    have hr : c.right = 1 := by
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp
        (hf.mem_zpowers_iff_mem_range_orderOf.mp (hgen c.right))
      have hj2 : j < 2 := by simpa only [Finset.mem_range, horder] using hj
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa only [pow_zero] using he.symm
      · have hr : c.right = gamma := by simpa only [pow_one] using he.symm
        exact (houter ⟨c.left⁻¹, by simpa only [hr] using hinner.symm⟩).elim
    have hl : c.left ∈ Subgroup.center N := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      simpa only [hr, map_one, MulAut.one_apply] using hcomm x
    exact ⟨c.left, hl, SemidirectProduct.ext rfl hr.symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg (SemidirectProduct.inl : N →* N ⋊[phi] A)
      (Subgroup.mem_center_iff.mp hz x)

/-- The actual faithful central character is the line fixed at the generator. -/
theorem central_line
    (rho : OrdinaryIrreducibleCharacter N) (hfaithful : Function.Injective rho.representation)
    (z : Subgroup.center N) (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (hzorder : orderOf z = 2) (eta : Subgroup.center N →* ℂˣ) (heta : eta z = -1) :
    rho.centralCharacter = eta := by
  have hcard : Nat.card (Subgroup.center N) = 2 :=
    (orderOf_eq_card_of_forall_mem_zpowers hz).symm.trans hzorder
  have hz1 : z ≠ 1 := by
    intro h
    have : (1 : ℕ) = 2 := by simpa only [h, orderOf_one] using hzorder
    omega
  exact (MonoidHom.eq_iff_eq_on_generator hz rho.centralCharacter eta).mpr
    ((FaithfulOrderTwoCentralCharacterR2.line_value_of_ne_one rho hfaithful hcard z hz1).trans heta.symm)

/-- The same constructed carrier line, converted to an actual irreducible
character, has the normalized scalar of every extension of the original rho. -/
theorem normalized_scalar
    (phi : A →* MulAut N) (gamma : A)
    (hgen : ∀ a : A, a ∈ Subgroup.zpowers gamma) (hgamma2 : gamma ^ 2 = 1)
    (houter : phi gamma ∉ (MulAut.conj : N →* MulAut N).range)
    (z : Subgroup.center N) (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (hzorder : orderOf z = 2) (L : Subgroup N) (hZL : Subgroup.center N ≤ L)
    (Y : ↥(L.map (SemidirectProduct.inl : N →* N ⋊[phi] A) ⊔
      (SemidirectProduct.inr : A →* N ⋊[phi] A).range) →* ℂˣ)
    (hYz : Y ⟨SemidirectProduct.inl (z : N),
      Subgroup.mem_sup_left ⟨z, hZL z.property, rfl⟩⟩ = -1)
    (rho : OrdinaryIrreducibleCharacter N) (hfaithful : Function.Injective rho.representation)
    (X : OrdinaryIrreducibleCharacter (N ⋊[phi] A))
    (hext : ∀ n : N, X.character (SemidirectProduct.inl n) = rho.character n) :
    let H := L.map (SemidirectProduct.inl : N →* N ⋊[phi] A) ⊔
      (SemidirectProduct.inr : A →* N ⋊[phi] A).range
    let chiY := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)
    Subgroup.centralizer ((SemidirectProduct.inl : N →* N ⋊[phi] A).range : Set (N ⋊[phi] A)) ≤ H ∧
      ∀ c : H, (c : N ⋊[phi] A) ∈
        Subgroup.centralizer ((SemidirectProduct.inl : N →* N ⋊[phi] A).range : Set (N ⋊[phi] A)) →
        X.character c / X.character 1 = chiY c / chiY 1 := by
  let H := L.map (SemidirectProduct.inl : N →* N ⋊[phi] A) ⊔
    (SemidirectProduct.inr : A →* N ⋊[phi] A).range
  have hcentral := centralizer_normal phi gamma hgen hgamma2 houter
  have hZH : (Subgroup.center N).map (SemidirectProduct.inl : N →* N ⋊[phi] A) ≤ H :=
    le_trans (Subgroup.map_mono hZL) le_sup_left
  let jZ : Subgroup.center N →* H :=
    ((SemidirectProduct.inl : N →* N ⋊[phi] A).comp (Subgroup.center N).subtype).codRestrict H
      (fun c => hZH ⟨c, c.property, rfl⟩)
  have hline : rho.centralCharacter = Y.comp jZ :=
    central_line rho hfaithful z hz hzorder (Y.comp jZ) hYz
  refine ⟨by rw [hcentral]; exact hZH, ?_⟩
  intro c hc
  rw [hcentral] at hc
  obtain ⟨w, hw, he⟩ := hc
  have hcY : Y c = rho.centralCharacter ⟨w, hw⟩ := by
    have hcj : c = jZ ⟨w, hw⟩ := Subtype.ext he.symm
    rw [hcj, hline]
    rfl
  have hXc : X.character c = rho.character w := by
    rw [← he]
    exact hext w
  have hX1 : X.character 1 = (rho.degree : ℂ) := by
    simpa only [map_one, rho.character_one] using hext 1
  change X.character c / X.character 1 =
    (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).character c /
      (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).character 1
  rw [hXc, hX1, ← rho.centralCharacter_coe_eq_character_div_degree ⟨w, hw⟩,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
    map_one, Units.val_one, div_one, hcY]

end Feit.FixedCoverCarrierScalarR36
