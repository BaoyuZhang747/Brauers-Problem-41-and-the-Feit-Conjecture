import Feit.OddDOriginalDiagonalQuotientR57
import Feit.OddDOriginalFixedVolumeCentreR59

/-! Original Case C central coinvariants from the SAME full-space volume.
R59 primitive Clifford equations derive both actual centre Frobenius equations.
The four whole-Spin centre words then give exactly two coinvariants, without
assuming either the difference image, its cardinality or any F action outcome.
The supplied omega is tied literally to volumeH(allones); centre-word exhaustion
must be the original full-Spin root/Clifford model, not the centre of EH.
No rational boundary, packet, full actor or general GM input is consumed here.
-/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalCaseCCoinvariantsR67
open OddDOriginalDiagonalQuotientR57
open OddDOriginalVolumeRelationsR59 OddDOriginalRationalSwapR54

def centreDifference {H : Type} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) :
    Subgroup.center H →* Subgroup.center H where
  toFun z := FZ z * z⁻¹
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

def CentreCoinvariants {H : Type} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) :=
  Subgroup.center H ⧸ (centreDifference FZ).range

section OriginalCentre
variable {H A : Type} [Group H] [Group A] {s : ℕ}
  (zH omega : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
  (hzH : zH*zH=1)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hOmega : (omega : H) = volumeH (fun _ => 1))
  (hCase : (∑ i, delta i) = 1)

include hVolume hzH hFZ hOmega hCase in
/-- SAME primitive Clifford Frobenius derives the actual two centre equations. -/
theorem original_centre_frobenius : FZ zH = zH ∧ FZ omega = zH*omega := by
  have hone : (∑ _i : Fin (2*s), (1 : ZMod 2)) = 0 := by
    simp [Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  have hd : dot delta (fun _ => 1) = 1 := by simpa [dot] using hCase
  constructor
  · apply Subtype.ext
    exact (hFZ zH).symm.trans
      (scalar_frobenius zH minusOne volumeH cliff generator FH FA delta hVolume)
  · apply Subtype.ext
    change (FZ omega : H) = (zH : H) * omega
    rw [← hFZ, hOmega,
      volume_frobenius zH minusOne volumeH cliff generator FH FA delta hVolume hzH _ hone,
      hd]
    simp only [show (1 : ZMod 2).val = 1 by decide, pow_one]

end OriginalCentre

section CoinvariantCount
variable {H : Type} [Group H]
  (FZ : Subgroup.center H →* Subgroup.center H) (z omega : Subgroup.center H)
  (hz : z ≠ 1) (hzz : z*z=1) (hw : omega ≠ 1) (hwz : omega ≠ z)
  (hwords : Function.Surjective (centreWord z omega))
  (hFz : FZ z = z) (hFw : FZ omega = z*omega)

include hwords hFz hFw in
private theorem difference_range_iff (a : Subgroup.center H) :
    a ∈ (centreDifference FZ).range ↔ a = 1 ∨ a = z := by
  have hz0 : centreDifference FZ z = 1 := by
    change FZ z * z⁻¹ = 1
    rw [hFz, mul_inv_cancel]
  have hw0 : centreDifference FZ omega = z := by
    change FZ omega * omega⁻¹ = z
    rw [hFw, mul_assoc, mul_inv_cancel, mul_one]
  have hzw : centreDifference FZ (z*omega) = z := by
    rw [map_mul, hz0, hw0, one_mul]
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := hwords b
    cases u <;> cases v <;> simp [centreWord, hz0, hw0, hzw]
  · rintro (rfl | rfl)
    · exact ⟨1,map_one _⟩
    · exact ⟨omega,hw0⟩

include hz hwords hFz hFw in
private theorem difference_range_card : Nat.card (centreDifference FZ).range = 2 := by
  let f : Bool → (centreDifference FZ).range := fun b =>
    if b then ⟨z,(difference_range_iff FZ z omega hwords hFz hFw z).mpr (Or.inr rfl)⟩
    else 1
  have hi : Function.Injective f := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    cases a <;> cases b
    · rfl
    · exfalso
      change (1 : Subgroup.center H) = z at hval
      exact hz hval.symm
    · exfalso
      change z = (1 : Subgroup.center H) at hval
      exact hz hval
    · rfl
  have hs : Function.Surjective f := by
    intro a
    rcases (difference_range_iff FZ z omega hwords hFz hFw a.val).mp a.property with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩
  calc
    Nat.card (centreDifference FZ).range = Nat.card Bool :=
      (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm
    _ = 2 := by simp [Nat.card_eq_fintype_card]

include hz hzz hw hwz hwords hFz hFw in
/-- The literal tau1 Frobenius kills z and leaves precisely two coinvariants. -/
private theorem centre_coinvariants_two :
    Nat.card (CentreCoinvariants FZ) = 2 ∧
      QuotientGroup.mk' (centreDifference FZ).range z = 1 := by
  have hfour := centre_card_four z omega hz hzz hw hwz hwords
  have htwo := difference_range_card FZ z omega hz hwords hFz hFw
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (centreDifference FZ).range
  rw [hfour, htwo] at hc
  constructor
  · change Nat.card (Subgroup.center H ⧸ (centreDifference FZ).range) = 2
    omega
  · apply (QuotientGroup.eq_one_iff _).mpr
    exact (difference_range_iff FZ z omega hwords hFz hFw z).mpr (Or.inr rfl)

end CoinvariantCount

/-- Original Case C on the SAME full-space volume, with both centre Frobenius
equations and the two-element coinvariant quotient derived. Whole-Spin centre
word exhaustion is an explicit original-model binding, not a fixed-EH claim. -/
theorem original_case_C_coinvariant_data
    {H A : Type} [Group H] [Group A] {s : ℕ}
    (zH omega : Subgroup.center H) (minusOne : Subgroup.center A)
    (volumeH : (Fin (2*s) → ZMod 2) → H)
    (cliff : H →* A) (generator : Fin (2*s) → A)
    (FH : H →* H) (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
    (hVolume : OriginalVolumeInput zH minusOne volumeH cliff generator FH FA delta)
    (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hOmega : (omega : H) = volumeH (fun _ => 1))
    (hCase : (∑ i, delta i) = 1)
    (hwords : Function.Surjective (centreWord zH omega)) :
    FZ zH = zH ∧ FZ omega = zH*omega ∧
      Nat.card (CentreCoinvariants FZ) = 2 ∧
      QuotientGroup.mk' (centreDifference FZ).range zH = 1 := by
  have hf := original_centre_frobenius zH omega minusOne volumeH cliff generator
    FH FA delta hVolume hzH FZ hFZ hOmega hCase
  have hz0 : zH ≠ 1 := by
    intro he
    exact hz (congrArg Subtype.val he)
  have hw : omega ≠ 1 := by
    intro he
    have h := hf.2
    rw [he, map_one, mul_one] at h
    exact hz0 h.symm
  have hwz : omega ≠ zH := by
    intro he
    have h := hf.2
    rw [he, hf.1, hzH] at h
    exact hz0 h
  have hc := centre_coinvariants_two FZ zH omega hz0 hzH hw hwz hwords hf.1 hf.2
  exact ⟨hf.1,hf.2,hc.1,hc.2⟩

end Feit.OddDOriginalCaseCCoinvariantsR67
