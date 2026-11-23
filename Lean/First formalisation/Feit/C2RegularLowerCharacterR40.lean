import Feit.C2RegularGeometryR40
import Feit.LinearCharacters

/-! The SAME lower character on the normal intersection has exactly the
field of the constructed line on H. Every value is already attained at
field-factor coordinate one; no field equality or return is assumed. -/
noncomputable section
namespace Feit.C2RegularLowerCharacterR40

/-- The constructed line restricts to a degree-one lower character with the same field. -/
theorem exists_lower_character {N Q : Type*} [Group N] [Group Q]
    (U : Subgroup N) (rho : OrdinaryIrreducibleCharacter N)
    (hZ : Nat.card (Subgroup.center N) = 2) (hU : Odd (Nat.card U))
    (lambda : U →* ℂˣ) (phi : Q →* MulAut N)
    (hUstable : ∀ q : Q, ∀ u : U, phi q (u : N) ∈ U)
    (hZfixed : ∀ q : Q, ∀ z : Subgroup.center N, phi q (z : N) = (z : N))
    (hline : ∀ q : Q, ∀ u : U,
      lambda ⟨phi q (u : N), hUstable q u⟩ = lambda u)
    (houter : ∀ q, phi q ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hcard : 2 * Nat.card U < Nat.card N) :
    ∃ H : Subgroup (N ⋊[phi] Q), ∃ Y : H →* ℂˣ,
      ∃ alpha : OrdinaryIrreducibleCharacter
        ((SemidirectProduct.inl : N →* N ⋊[phi] Q).range ⊓ H : Subgroup (N ⋊[phi] Q)),
      MatchedPairGeometry (SemidirectProduct.inl : N →* N ⋊[phi] Q).range H ∧
      H.comap SemidirectProduct.inl = Subgroup.center N ⊔ U ∧
      alpha.degree = 1 ∧
      alpha.field = characterField (fun u => (lambda u : ℂ)) ∧
      characterField (fun h => (Y h : ℂ)) = alpha.field ∧
      (∀ m : ((SemidirectProduct.inl : N →* N ⋊[phi] Q).range ⊓ H :
          Subgroup (N ⋊[phi] Q)),
        alpha.character m = (Y ⟨m.val, m.property.2⟩ : ℂ)) ∧
      (∀ z : Subgroup.center N, ∀ u : U, ∀ q : Q,
        ∃ h : H, (h : N ⋊[phi] Q) =
          SemidirectProduct.inl ((z : N) * (u : N)) * SemidirectProduct.inr q ∧
          Y h = rho.centralCharacter z * lambda u) := by
  classical
  let T : Subgroup (N ⋊[phi] Q) := SemidirectProduct.inl.range
  obtain ⟨H, Y, geo, hcomap, hmem, hfield, hvalue⟩ :=
    C2RegularGeometryR40.exists_lower_geometry U rho hZ hU lambda phi
      hUstable hZfixed hline houter hcard
  let L : Subgroup (N ⋊[phi] Q) := T ⊓ H
  let ell : L →* ℂˣ := Y.comp (Subgroup.inclusion inf_le_right)
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter ell
  have ha (m : L) : alpha.character m = (Y ⟨m.val, m.property.2⟩ : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell m
  have hfields : alpha.field = characterField (fun h => (Y h : ℂ)) := by
    apply le_antisymm
    · apply characterField_le_iff.mpr
      intro m
      rw [ha]
      exact mem_characterField (fun h => (Y h : ℂ)) ⟨m.val, m.property.2⟩
    · apply characterField_le_iff.mpr
      intro h
      have hleft : (h : N ⋊[phi] Q).left ∈ Subgroup.center N ⊔ U :=
        (hmem (h : N ⋊[phi] Q)).mp h.property
      obtain ⟨z, hz, u, hu, hzu⟩ := Subgroup.mem_sup_of_normal_left.mp hleft
      obtain ⟨k, hk, hYk⟩ := hvalue ⟨z, hz⟩ ⟨u, hu⟩ (h : N ⋊[phi] Q).right
      have hkh : k = h := by
        apply Subtype.ext
        rw [hk, hzu]
        exact SemidirectProduct.inl_left_mul_inr_right (h : N ⋊[phi] Q)
      obtain ⟨m, hm, hYm⟩ := hvalue ⟨z, hz⟩ ⟨u, hu⟩ 1
      have hmT : (m : N ⋊[phi] Q) ∈ T := by
        rw [hm, map_one, mul_one]
        exact ⟨z * u, rfl⟩
      let v : L := ⟨(m : N ⋊[phi] Q), hmT, m.property⟩
      have hYhm : Y h = Y m := by
        rw [← hkh]
        exact hYk.trans hYm.symm
      have hv : (Y h : ℂ) = alpha.character v :=
        (congrArg (fun x : ℂˣ => (x : ℂ)) hYhm).trans (ha v).symm
      rw [hv]
      exact mem_characterField alpha.character v
  exact ⟨H, Y, alpha, geo, hcomap,
    OrdinaryIrreducibleCharacter.ofLinearCharacter_degree ell,
    hfields.trans hfield, hfields.symm, ha, hvalue⟩

end Feit.C2RegularLowerCharacterR40
