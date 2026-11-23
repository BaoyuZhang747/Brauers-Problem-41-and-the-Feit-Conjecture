import Feit.E6CyclicSubgroupR38
import Feit.E6OriginalBaseLineR38
import Feit.E7DiagonalNormalizedCarrierLineR38
import Feit.E6OriginalCarrierFieldsR38

/-! The prescribed line for rows74/75 of the original universal B3(3) cover.
The same x, h, Z3 and central involution are retained. The outer element
normalizes the base and inverts Z3; centralization of that base is not used. -/

noncomputable section
namespace Feit.B3ExceptionalLineR40
open CyclicNormCarrier

-- ROOT-authored inline proof draft; not installed or compiled independently.
-- Include in the original exceptional-line module and its normal full/API review.
theorem square_central_two {E : Type*} [Group E]
    (Z3 : Subgroup E) (h z2 : E)
    (hfix : h * z2 * h⁻¹ = z2)
    (hinv : ∀ a ∈ Z3, h * a * h⁻¹ = a⁻¹)
    (hcube : ∀ a ∈ Z3, a ^ 3 = 1)
    (hdecomp : ∃ a ∈ Z3, ∃ e : ℕ, e < 2 ∧ h ^ 2 = a * z2 ^ e) :
    ∃ e : ℕ, e < 2 ∧ h ^ 2 = z2 ^ e := by
  obtain ⟨a, ha, e, he, hs⟩ := hdecomp
  have hself : MulAut.conj h (h ^ 2) = h ^ 2 := by
    rw [map_pow]
    simp only [MulAut.conj_apply, mul_assoc, mul_inv_cancel, mul_one]
  have heq : a * z2 ^ e = a⁻¹ * z2 ^ e := by
    calc
      a * z2 ^ e = h ^ 2 := hs.symm
      _ = MulAut.conj h (h ^ 2) := hself.symm
      _ = MulAut.conj h (a * z2 ^ e) := congrArg (MulAut.conj h) hs
      _ = a⁻¹ * z2 ^ e := by
        rw [map_mul, map_pow]
        change (h * a * h⁻¹) * (h * z2 * h⁻¹) ^ e = _
        rw [hinv a ha, hfix]
  have hi : a = a⁻¹ := mul_right_cancel heq
  have htwo : a ^ 2 = 1 := by
    calc
      a ^ 2 = a * a := pow_two a
      _ = a⁻¹ * a := congrArg (fun t : E => t * a) hi
      _ = 1 := inv_mul_cancel a
  have haone : a = 1 := by
    calc
      a = a ^ 2 * a := by rw [htwo, one_mul]
      _ = a ^ 3 := (pow_succ a 2).symm
      _ = 1 := hcube a ha
  exact ⟨e, he, hs.trans (by rw [haone, one_mul])⟩

-- ROOT-authored inline draft, uncompiled; uses the existing literal exp root convention.
-- Same proof pattern as retained E7CyclicTwentyFourLineR36.root_eight_square.
private theorem root_forty_tenth :
    (Feit.CyclicComplexPairingR3.complexRoot 40 : ℂ) ^ 10 = Complex.I := by
  change Complex.exp (2 * Real.pi * Complex.I / 40) ^ 10 = Complex.I
  rw [← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (10 : ℂ) * (2 * Real.pi * Complex.I / 40) =
    Real.pi / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

private theorem root_forty_twentieth :
    (Feit.CyclicComplexPairingR3.complexRoot 40 : ℂ) ^ 20 = -1 := by
  calc
    _ = ((Feit.CyclicComplexPairingR3.complexRoot 40 : ℂ) ^ 10) ^ 2 :=
      pow_mul _ 10 2
    _ = Complex.I ^ 2 := by rw [root_forty_tenth]
    _ = -1 := Complex.I_sq


/-- The SAME original two-generator carrier has the prescribed line and exact
K40 field. Properness follows from the actual central3 and ambient orders. -/
theorem exists_exceptional_line
    {E : Type*} [Group E] [Finite E]
    (T Z3 : Subgroup E) [T.Normal] [Z3.Normal]
    (hZT : Z3 ≤ T)
    (hcentral : ∀ t : T, ∀ z : Z3, Commute (t : E) (z : E))
    (hcube : ∀ a ∈ Z3, a ^ 3 = 1)
    (hcardZ : Nat.card Z3 = 3) (hcardT : 120 < Nat.card T)
    (x h z2 : E) (hxT : x ∈ T) (hx : orderOf x = 40)
    (hcomm : Commute h x) (hx20 : x ^ 20 = z2)
    (hinv : ∀ a ∈ Z3, h * a * h⁻¹ = a⁻¹)
    (hdecomp : ∃ a ∈ Z3, ∃ e : ℕ, e < 2 ∧ h ^ 2 = a * z2 ^ e)
    (hperiod : period T h = 2)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤) :
    let M : Subgroup E := Subgroup.zpowers x ⊔ Z3
    M < T ∧ carrier M h ⊓ T = M ∧ T ⊔ carrier M h = ⊤ ∧
    ∃ e : ℕ, e < 2 ∧ h ^ 2 = z2 ^ e ∧
    ∃ beta : M →* ℂˣ, ∃ Y : carrier M h →* ℂˣ,
      (∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) = beta m) ∧
      (∀ z : Z3, beta (Subgroup.inclusion le_sup_right z) = 1) ∧
      beta ⟨x, Subgroup.mem_sup_left (Subgroup.mem_zpowers x)⟩ =
        CyclicComplexPairingR3.complexRoot 40 ∧
      (beta ⟨x, Subgroup.mem_sup_left (Subgroup.mem_zpowers x)⟩ : ℂ) ^ 20 = -1 ∧
      Y (generator M h) = CyclicComplexPairingR3.complexRoot 40 ^ (10 * e) ∧
      (Y (generator M h) : ℂ) = Complex.I ^ e ∧
      characterField (fun m => (beta m : ℂ)) = cyclotomicField 40 ∧
      characterField (fun y => (Y y : ℂ)) = cyclotomicField 40 := by
  classical
  let L : Subgroup E := Subgroup.zpowers x
  let M : Subgroup E := L ⊔ Z3
  have hLT : L ≤ T := Subgroup.zpowers_le.mpr hxT
  have hMT : M ≤ T := sup_le hLT hZT
  have hc : ∀ l : L, ∀ z : Z3, Commute (l : E) (z : E) :=
    fun l z => hcentral ⟨l, hLT l.property⟩ z
  have hdisjoint : L ⊓ Z3 = ⊥ := by
    apply le_antisymm
    · intro a ha
      have h40 : orderOf a ∣ 40 := by
        rw [← hx]
        exact orderOf_dvd_of_mem_zpowers ha.1
      have h3 : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one (hcube a ha.2)
      have h1 : orderOf a ∣ 1 := by
        have hd := Nat.dvd_gcd h40 h3
        have he : Nat.gcd 40 3 = 1 := by decide
        rw [he] at hd
        exact hd
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1))
    · exact bot_le
  have hcardM : Nat.card M ≤ 120 := by
    let m : L × Z3 → M := fun v => ⟨(v.1 : E) * (v.2 : E),
      M.mul_mem ((show L ≤ M from le_sup_left) v.1.property)
        ((show Z3 ≤ M from le_sup_right) v.2.property)⟩
    have hs : Function.Surjective m := by
      intro y
      obtain ⟨l, z, he⟩ := E6OriginalBaseLineR38.product_form L Z3 hc y
      exact ⟨(l, z), Subtype.ext he⟩
    have hLcard : Nat.card L = 40 := by
      letI := Fintype.ofFinite E
      change Nat.card (Subgroup.zpowers x) = 40
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hx]
    have he := Nat.card_le_card_of_surjective m hs
    rw [Nat.card_prod, hLcard, hcardZ] at he
    exact he
  have hproper : M < T := lt_of_le_of_ne hMT (by
    intro he
    rw [he] at hcardM
    exact (Nat.not_le_of_lt hcardT) hcardM)
  have hfix : h * z2 * h⁻¹ = z2 := by
    rw [← hx20, (hcomm.pow_right 20).eq, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨e, he, hsquare⟩ := square_central_two Z3 h z2 hfix hinv hcube hdecomp
  obtain ⟨lambda, hlam, hfieldlam⟩ :=
    E6CyclicSubgroupR38.prescribed_line x 40 (by decide) hx
  obtain ⟨beta, hL, hZ, hfieldbeta⟩ :=
    E6OriginalBaseLineR38.exists_base_line L Z3 hc hdisjoint lambda
  have hhL : h ∈ Subgroup.centralizer (L : Set E) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro l hl
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hl
    exact (hcomm.zpow_right k).eq.symm
  have hhZ : h ∈ Subgroup.normalizer (Z3 : Set E) := by
    rw [Z3.normalizer_eq_top]
    exact Subgroup.mem_top h
  obtain ⟨hn, hinvariant⟩ :=
    E6OriginalBaseLineR38.invariant L Z3 hc h hhL hhZ lambda beta hL hZ
  let xL : L := ⟨x, Subgroup.mem_zpowers x⟩
  let xM : M := Subgroup.inclusion le_sup_left xL
  have hbetaX : beta xM = CyclicComplexPairingR3.complexRoot 40 :=
    (hL xL).trans hlam
  have hp : h ^ period T h ∈ M := by
    rw [hperiod, hsquare, ← hx20, ← pow_mul]
    exact (show L ≤ M from le_sup_left) (L.pow_mem (Subgroup.mem_zpowers x) _)
  have hpowerValue : beta ⟨h ^ period T h, hp⟩ =
      CyclicComplexPairingR3.complexRoot 40 ^ (20 * e) := by
    have heq : (⟨h ^ period T h, hp⟩ : M) = xM ^ (20 * e) := by
      apply Subtype.ext
      change h ^ period T h = x ^ (20 * e)
      rw [hperiod, hsquare, ← hx20, pow_mul]
    rw [heq, map_pow, hbetaX]
  let alpha : ℂˣ := CyclicComplexPairingR3.complexRoot 40 ^ (10 * e)
  have hpower : alpha ^ period T h = beta ⟨h ^ period T h, hp⟩ := by
    rw [hpowerValue, hperiod]
    change (CyclicComplexPairingR3.complexRoot 40 ^ (10 * e)) ^ 2 = _
    rw [← pow_mul, show 10 * e * 2 = 20 * e by omega]
  obtain ⟨hinter, Y, hYB, hYh⟩ :=
    E7DiagonalNormalizedCarrierLineR38.exists_line T M h hMT hn hp beta alpha
      hinvariant hpower
  have hfieldB : characterField (fun m => (beta m : ℂ)) = cyclotomicField 40 :=
    hfieldbeta.trans hfieldlam
  have hrootK : (CyclicComplexPairingR3.complexRoot 40 : ℂ) ∈ cyclotomicField 40 := by
    rw [← hbetaX, ← hfieldB]
    exact mem_characterField (fun m => (beta m : ℂ)) xM
  have halphaK : (alpha : ℂ) ∈ cyclotomicField 40 := by
    change ((CyclicComplexPairingR3.complexRoot 40 ^ (10 * e) : ℂˣ) : ℂ) ∈ _
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem hrootK (10 * e)
  have hfieldY : characterField (fun y => (Y y : ℂ)) = cyclotomicField 40 := by
    rw [E6OriginalCarrierFieldsR38.carrier_field M h beta Y alpha hYB hYh, hfieldB]
    apply sup_eq_left.mpr
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact halphaK
  refine ⟨hproper, hinter, ambient_cover T M h hgen, e, he, hsquare,
    beta, Y, hYB, hZ, hbetaX, ?_, hYh, ?_, hfieldB, hfieldY⟩
  · change (beta xM : ℂ) ^ 20 = -1
    rw [hbetaX]
    exact root_forty_twentieth
  · rw [hYh]
    change ((CyclicComplexPairingR3.complexRoot 40 ^ (10 * e) : ℂˣ) : ℂ) = _
    rw [Units.val_pow_eq_pow_val, pow_mul, root_forty_tenth]

end Feit.B3ExceptionalLineR40
