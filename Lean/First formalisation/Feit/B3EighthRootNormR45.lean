import Feit.B3UnitaryEightMinusPlaneR43

/-! U4 at the actual q-element field, not only the prime field. The norm of
an actual primitive eighth root is -1 when q=3 modulo8; that scalar is a
nontrivial squareclass. The hyperbolic block spinor identification is a
separate original calculation in B3HyperbolicSpinorR45. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3EighthRootNormR45
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Finite F] [Finite K] [Algebra F K]

theorem norm_minus_one (q : ℕ) (hF : Nat.card F = q)
    (hdim : Module.finrank F K = 2) (hq : q % 8 = 3)
    (d : Kˣ) (hd : orderOf d = 8) : Algebra.norm F (d : K) = -1 := by
  have hpower : d ^ (q + 1) = d ^ 4 := by
    rw [← pow_mod_orderOf d (q + 1), hd]
    congr 1
    omega
  have hpowerK : (d : K) ^ (q + 1) = (d : K) ^ 4 := by
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun a : Kˣ => (a : K)) hpower
  apply (algebraMap F K).injective
  rw [FiniteField.algebraMap_norm_eq_pow_sum, hdim, hF, map_neg, map_one]
  have hsum : (∑ i ∈ Finset.range 2, q ^ i) = q + 1 := by
    simp [Finset.sum_range_succ, Nat.add_comm]
  rw [hsum, hpowerK, B3UnitaryEightMinusPlaneR43.fourth_power d hd]

theorem negative_class_ne_one (q : ℕ) (hF : Nat.card F = q)
    (hq : q % 8 = 3) (hodd : (-1 : F) ≠ 1) :
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range (-1) ≠ 1 := by
  intro he
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (-1 : Fˣ)).mp he
  change a ^ 2 = -1 at ha
  have hcard : a ^ (q - 1) = 1 := by
    have h := pow_card_eq_one' (x := a)
    simpa only [Nat.card_units, hF] using h
  have hn : q - 1 = 2 * (4 * (q / 8) + 1) := by omega
  have hneg : (-1 : Fˣ) ^ (4 * (q / 8) + 1) = -1 := by
    rw [pow_add, pow_one]
    have hm : 4 * (q / 8) = 2 * (2 * (q / 8)) := by omega
    rw [hm, pow_mul]
    simp
  rw [hn, pow_mul, ha, hneg] at hcard
  exact hodd (congrArg (fun b : Fˣ => (b : F)) hcard)

theorem norm_class_ne_one (q : ℕ) (hF : Nat.card F = q)
    (hdim : Module.finrank F K = 2) (hq : q % 8 = 3)
    (hodd : (-1 : F) ≠ 1) (d : Kˣ) (hd : orderOf d = 8)
    (n : Fˣ) (hn : (n : F) = Algebra.norm F (d : K)) :
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range n ≠ 1 := by
  have he : n = -1 := Units.ext (hn.trans (norm_minus_one q hF hdim hq d hd))
  rw [he]
  exact negative_class_ne_one q hF hq hodd

end Feit.B3EighthRootNormR45
