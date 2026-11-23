import Feit.FiniteHeisenbergCharacterR2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The original case-B rational swap in odd_d_equal_cusps.tex325-332.
The two-coordinate vector is constructed from the actual determinant signs.
Lang on the same connected centre corrects its actual Clifford volume to an
F-fixed element. No rational conjugator, central-character swap, packet
orbit or Heisenberg classification is an input. The volume/Frobenius and
commutator dictionary is INTERNAL original geometry, not new background. -/

noncomputable section
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalRationalSwapR54

def dot {s : ℕ} (v w : Fin (2 * s) → ZMod 2) : ZMod 2 :=
  ∑ i, v i * w i

private theorem binary_ne_sum (a b : ZMod 2) (hab : a ≠ b) : a + b = 1 := by
  exact (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) a b hab

/-- The required vector is an actual sum of two coordinate vectors. -/
theorem exists_even_pairing_one {s : ℕ} (delta : Fin (2 * s) → ZMod 2)
    (hdelta : ¬ ∀ i j, delta i = delta j) :
    ∃ w : Fin (2 * s) → ZMod 2, (∑ i, w i) = 0 ∧ dot delta w = 1 := by
  classical
  push_neg at hdelta
  obtain ⟨i, j, hij⟩ := hdelta
  let w : Fin (2 * s) → ZMod 2 :=
    fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  refine ⟨w, ?_, ?_⟩
  · simp [w, Finset.sum_add_distrib]
    decide
  · simpa [dot, w, mul_add, mul_ite, Finset.sum_add_distrib] using
      binary_ne_sum (delta i) (delta j) hij

private theorem dot_self {s : ℕ} (v : Fin (2 * s) → ZMod 2) :
    dot v v = ∑ i, v i := by
  have h : ∀ x : ZMod 2, x * x = x := by decide
  simp only [dot, h]

private theorem sum_one {s : ℕ} :
    (∑ _i : Fin (2 * s), (1 : ZMod 2)) = 0 := by
  simp [Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]

variable {C : Type*} [Group C]

/-- Construct the SAME rational conjugator from the original volume products
and Lang source. It fixes the two base-centre generators and sends e_delta
to z0*e_delta. All displayed elements live in the original group C. -/
theorem exists_original_rational_swap {s : ℕ}
    (F : C →* C) (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
    (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
    (volume : (Fin (2 * s) → ZMod 2) → C)
    (delta : Fin (2 * s) → ZMod 2)
    (hdeltaEven : (∑ i, delta i) = 0)
    (hdelta : ¬ ∀ i j, delta i = delta j)
    (hF : ∀ v, (∑ i, v i) = 0 →
      F (volume v) = z0 ^ (dot delta v).val * volume v)
    (hcomm : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
      ⁅volume v, volume w⁆ = z0 ^ (dot v w).val)
    (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a) :
    ∃ w : Fin (2 * s) → ZMod 2, (∑ i, w i) = 0 ∧ dot delta w = 1 ∧
      ∃ z ∈ Z, F (volume w * z) = volume w * z ∧
        F (volume delta) = volume delta ∧
        Commute (volume w * z) z0 ∧
        Commute (volume w * z) (volume (fun _ => 1)) ∧
        (volume w * z) * volume delta * (volume w * z)⁻¹ = z0 * volume delta := by
  classical
  obtain ⟨w, hw, hdw⟩ := exists_even_pairing_one delta hdelta
  obtain ⟨z, hz, hzLang⟩ := hLang z0 hz0
  have hzF : F z = z * z0 := (inv_mul_eq_iff_eq_mul).mp hzLang
  have hzcentral (x : C) : Commute z x :=
    (Subgroup.mem_center_iff.mp (hZ hz) x).symm
  have hz0central (x : C) : Commute x z0 :=
    Subgroup.mem_center_iff.mp (hZ hz0) x
  have heF : F (volume w) = z0 * volume w := by
    simpa [hdw, ZMod.val_one_eq_one_mod] using hF w hw
  have hwd : dot w delta = 1 := by
    simpa only [dot, mul_comm] using hdw
  have hconj : volume w * volume delta * (volume w)⁻¹ = z0 * volume delta := by
    have h := hcomm w delta hw hdeltaEven
    have h' := congrArg (fun x : C => x * volume delta) h
    simpa [commutatorElement_def, hwd, ZMod.val_one_eq_one_mod, mul_assoc] using h'
  have homega : Commute (volume w) (volume (fun _ => 1)) := by
    apply commutatorElement_eq_one_iff_commute.mp
    simpa [dot, hw] using hcomm w (fun _ => 1) hw sum_one
  refine ⟨w, hw, hdw, z, hz, ?_, ?_, hz0central _,
    homega.mul_left (hzcentral _), ?_⟩
  · rw [map_mul, heF, hzF]
    calc
      (z0 * volume w) * (z * z0) = z0 * (volume w * z) * z0 := by
        simp only [mul_assoc]
      _ = (volume w * z) * (z0 * z0) := by
        rw [← (hz0central (volume w * z)).eq]
        simp only [mul_assoc]
      _ = volume w * z := by rw [hz02, mul_one]
  · simpa [dot_self, hdeltaEven] using hF delta hdeltaEven
  · calc
      (volume w * z) * volume delta * (volume w * z)⁻¹ =
          volume w * (z * volume delta * z⁻¹) * (volume w)⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
      _ = volume w * volume delta * (volume w)⁻¹ := by
        rw [(hzcentral (volume delta)).eq]
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = z0 * volume delta := hconj

end Feit.OddDOriginalRationalSwapR54
