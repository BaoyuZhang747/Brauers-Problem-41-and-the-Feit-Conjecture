import Feit.OddDOriginalRationalSwapR54
import Feit.KernelOrbitStabilizerQuotientR3
import Mathlib.GroupTheory.OrderOfElement

/-! The original A/B centralizer-image calculation in
odd_d_equal_cusps.tex281-311. Rational volume lifts are constructed with
Lang on the SAME central torus before the actual stabilizer image is
computed. The retained theorem gives literal ker(q)-orbit counts. Their
identification with N-orbit counts requires the separate trivial central
action attachment because ker(q)=N Z_T^F in the original application.
No stabilizer-image, index or orbit-count conclusion is an input.

The volume/Frobenius dictionary, actual finite-model and stabilizer
coordinates, central obstruction identity, and diagonal quotient order
are INTERNAL original geometry obligations. The obstruction is on the
finite central kernel K; Lang is on the connected torus Z containing K. This is not a population
theorem for an algebraic group and does not cover case C or enriched pairs. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalSignOrbitR54
open OddDOriginalRationalSwapR54 KernelOrbitStabilizerQuotientR3

variable {C G D X : Type*} [Group C] [Group G] [Group D] [MulAction G X]
  {s : ℕ}
  (F : C →* C) (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (K : Subgroup C) (hK : K ≤ Z) (z0 : C) (hz0 : z0 ∈ K)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (dot delta v).val * volume v)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (i : G →* C)
  (hfixed : ∀ c, F c = c → ∃ g, i g = c)
  (q : G →* D) (x : X)
  (hcoord : ∀ g ∈ MulAction.stabilizer G x,
    ∃ v : Fin (2 * s) → ZMod 2, (∑ j, v j) = 0 ∧
      ∃ z ∈ Z, i g = volume v * z)
  (hstabilize : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → g ∈ MulAction.stabilizer G x)
  (obstruction : K →* D)
  (hboundary : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → ∀ a : K,
      (a : C) = F (volume v) * (volume v)⁻¹ → q g = obstruction a)

include hZ hK hz0 hF hLang hfixed in
private theorem fixed_volume_lift (v : Fin (2 * s) → ZMod 2)
    (hv : (∑ j, v j) = 0) :
    ∃ g : G, ∃ z ∈ Z, i g = volume v * z := by
  let a : K := (⟨z0, hz0⟩ : K) ^ (dot delta v).val
  obtain ⟨z, hz, hzLang⟩ := hLang (a : C)⁻¹ (Z.inv_mem (hK a.property))
  have hzF : F z = z * (a : C)⁻¹ := (inv_mul_eq_iff_eq_mul).mp hzLang
  have hvF : F (volume v) = (a : C) * volume v := hF v hv
  have ha : Commute (a : C) (volume v * z) :=
    (Subgroup.mem_center_iff.mp (hZ (hK a.property)) _).symm
  have hfixed' : F (volume v * z) = volume v * z := by
    rw [map_mul, hvF, hzF]
    calc
      ((a : C) * volume v) * (z * (a : C)⁻¹) =
          (a : C) * (volume v * z) * (a : C)⁻¹ := by simp only [mul_assoc]
      _ = volume v * z := by rw [ha.eq]; simp only [mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨g, hg⟩ := hfixed (volume v * z) hfixed'
  exact ⟨g, z, hz, hg⟩

include hF hboundary in
private theorem boundary_volume (g : G) (v : Fin (2 * s) → ZMod 2)
    (hv : (∑ j, v j) = 0) (z : C) (hz : z ∈ Z)
    (hg : i g = volume v * z) :
    q g = (obstruction ⟨z0, hz0⟩) ^ (dot delta v).val := by
  have ha : (((⟨z0, hz0⟩ : K) ^ (dot delta v).val : K) : C) =
      F (volume v) * (volume v)⁻¹ := by
    change z0 ^ (dot delta v).val = _
    rw [hF v hv]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have h := hboundary g v hv z hz hg ((⟨z0, hz0⟩ : K) ^ (dot delta v).val) ha
  simpa only [map_pow] using h

include hZ hK hz0 hF hLang hfixed hcoord hstabilize hboundary in
/-- Actual stabilizer elements give exactly the sign values. The reverse
direction constructs a rational element from the same volume and Lang lift. -/
theorem original_image_mem_iff (a : D) :
    a ∈ stabilizerImage q x ↔
      ∃ v : Fin (2 * s) → ZMod 2, (∑ j, v j) = 0 ∧
        a = (obstruction ⟨z0, hz0⟩) ^ (dot delta v).val := by
  constructor
  · rintro ⟨⟨g, hg⟩, ha⟩
    change q g = a at ha
    obtain ⟨v, hv, z, hz, hig⟩ := hcoord g hg
    exact ⟨v, hv, ha.symm.trans
      (boundary_volume F Z K z0 hz0 volume delta hF i q obstruction hboundary g v hv z hz hig)⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨g, z, hz, hig⟩ :=
      fixed_volume_lift F Z hZ K hK z0 hz0 volume delta hF hLang i hfixed v hv
    refine ⟨⟨g, hstabilize g v hv z hz hig⟩, ?_⟩
    exact boundary_volume F Z K z0 hz0 volume delta hF i q obstruction hboundary g v hv z hz hig

include hZ hK hz0 hF hLang hfixed hcoord hstabilize hboundary in
/-- Case A: a constant determinant vector kills every even sign vector.
The count comes from the actual diagonal quotient order, not an orbit input. -/
theorem original_case_A (hq : Function.Surjective q) (hD : Nat.card D = 4)
    (c : ZMod 2) (hdelta : ∀ j, delta j = c) :
    stabilizerImage q x = ⊥ ∧
      Nat.card (MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x)) = 4 := by
  have himage : stabilizerImage q x = ⊥ := by
    apply bot_unique
    intro a ha
    obtain ⟨v, hv, rfl⟩ :=
      (original_image_mem_iff F Z hZ K hK z0 hz0 volume delta hF hLang i hfixed q x
        hcoord hstabilize obstruction hboundary a).mp ha
    have hd : dot delta v = 0 := by
      simp only [dot, hdelta, ← Finset.mul_sum, hv, mul_zero]
    simp [hd]
  refine ⟨himage, ?_⟩
  rw [card_kernelOrbits_eq_index q x hq, himage]
  simpa using hD

include hZ hK hF hLang hfixed hcoord hstabilize hboundary in
/-- Case B: the actual two-coordinate vector maps to the nontrivial class
of z0. The generated subgroup has order two and hence index two in D. -/
theorem original_case_B (hq : Function.Surjective q) (hD : Nat.card D = 4)
    (hz02 : z0 * z0 = 1) (hzeta : obstruction ⟨z0, hz0⟩ ≠ 1)
    (hdelta : ¬ ∀ j k, delta j = delta k) :
    stabilizerImage q x = Subgroup.zpowers (obstruction ⟨z0, hz0⟩) ∧
      Nat.card (MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x)) = 2 := by
  let zeta : D := obstruction ⟨z0, hz0⟩
  have himage : stabilizerImage q x = Subgroup.zpowers zeta := by
    apply le_antisymm
    · intro a ha
      obtain ⟨v, hv, rfl⟩ :=
        (original_image_mem_iff F Z hZ K hK z0 hz0 volume delta hF hLang i hfixed q x
          hcoord hstabilize obstruction hboundary a).mp ha
      exact (Subgroup.zpowers zeta).pow_mem (Subgroup.mem_zpowers zeta) _
    · apply Subgroup.zpowers_le.mpr
      obtain ⟨v, hv, hd⟩ := exists_even_pairing_one delta hdelta
      apply (original_image_mem_iff F Z hZ K hK z0 hz0 volume delta hF hLang i hfixed q x
        hcoord hstabilize obstruction hboundary zeta).mpr
      exact ⟨v, hv, by simp [zeta, hd, ZMod.val_one_eq_one_mod]⟩
  have hz2 : zeta ^ 2 = 1 := by
    have h : (⟨z0, hz0⟩ : K) ^ 2 = 1 := by
      apply Subtype.ext
      change z0 ^ 2 = (1 : C)
      simpa only [pow_two] using hz02
    simpa only [map_pow, map_one] using congrArg obstruction h
  have horder : orderOf zeta = 2 := orderOf_eq_prime hz2 hzeta
  have hcard : Nat.card (Subgroup.zpowers zeta) = 2 := (Nat.card_zpowers zeta).trans horder
  have hindex := (Subgroup.zpowers zeta).index_mul_card
  rw [hcard, hD] at hindex
  refine ⟨himage, ?_⟩
  rw [card_kernelOrbits_eq_index q x hq, himage]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hindex

end Feit.OddDOriginalSignOrbitR54
