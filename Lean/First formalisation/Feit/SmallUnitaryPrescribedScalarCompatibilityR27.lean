import Feit.SmallUnitaryNativeCyclicFieldsR27

/-! Power compatibility for the same prescribed primitive scalar.
The full centralizer, faithful normal character and element order are retained.
Original covering-group and character-table identifications are separate. -/

noncomputable section
namespace Feit.SmallUnitaryPrescribedScalarCompatibilityR27

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)

theorem power_compatibility_of_faithful_two_centralizer
    (hfaithful : Function.Injective ρ.representation)
    (hZ : Nat.card (Subgroup.centralizer (T : Set E)) = 2)
    (h : E) (c : ℂˣ) (n : ℕ) (hn : orderOf h = n)
    (hc : IsPrimitiveRoot (c : ℂ) n) :
    ∀ j : ℕ, ∀ hj : h ^ j ∈ Subgroup.centralizer (T : Set E),
      c ^ j = FiniteCyclicCentralCharacter.line T hZT ρ ⟨h ^ j, hj⟩ := by
  have hcentral : Function.Injective ρ.centralCharacter :=
    ρ.centralCharacter_injective_iff.mpr (hfaithful.comp Subtype.val_injective)
  have hcenterMap : Function.Injective (FiniteCyclicCentralCharacter.centerMap T hZT) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : Subgroup.center T => ((z : T) : E)) hxy
  let ν := FiniteCyclicCentralCharacter.line T hZT ρ
  have hν : Function.Injective ν := hcentral.comp hcenterMap
  have hcU : IsPrimitiveRoot c n := IsPrimitiveRoot.coe_units_iff.mp hc
  have hsame (l : ℕ) : c ^ l = 1 ↔ h ^ l = 1 :=
    (hcU.pow_eq_one_iff_dvd l).trans
      (by simpa only [hn] using (orderOf_dvd_iff_pow_eq_one (x := h) (n := l)))
  intro j hj
  let z : Subgroup.centralizer (T : Set E) := ⟨h ^ j, hj⟩
  have hz : z ^ 2 = 1 := by
    simpa only [hZ] using (pow_card_eq_one' (x := z))
  have hh : (h ^ j) ^ 2 = 1 :=
    congrArg (fun w : Subgroup.centralizer (T : Set E) => (w : E)) hz
  have hcj : (c ^ j) ^ 2 = 1 := by
    apply (pow_mul c j 2).symm.trans
    exact (hsame (j * 2)).mpr ((pow_mul h j 2).trans hh)
  have hνz : ν z ^ 2 = 1 := by
    rw [← map_pow, hz, map_one]
  apply TwoElementLinearCharacters.units_eq_of_trivial_iff (c ^ j) (ν z) hcj hνz
  exact (hsame j).trans ((show h ^ j = 1 ↔ z = 1 from
    ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩).trans
      (map_eq_one_iff ν hν).symm)

end Feit.SmallUnitaryPrescribedScalarCompatibilityR27
