import Feit.ConductorWidthQuadraticSign
import Feit.ConductorWidthUnitaryAnisotropic

/-! The explicit quadratic character of the actual norm-one cyclic group.
Its value is the sign of the literal half-order power in the quadratic field. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidthUnitaryHeisenberg
variable (q : ℕ) [Fact q.Prime]

theorem normOne_half_mul_two (hq : Admissible q) : (q + 1) / 2 * 2 = q + 1 := by
  have ho := admissible_odd hq
  obtain ⟨k, hk⟩ := ho
  omega

theorem normOne_half_square (hq : Admissible q) (z : normOne q) :
    ((z.val : QuadraticField q) ^ ((q + 1) / 2)) ^ 2 = 1 := by
  rw [← pow_mul, normOne_half_mul_two q hq]
  have hz : z ^ Nat.card (normOne q) = 1 := pow_card_eq_one'
  rw [normOne_card q] at hz
  exact congrArg (fun x : normOne q => (x.val : QuadraticField q)) hz

def normOneHalfPower (hq : Admissible q) : normOne q →* rootsOfUnity 2 (QuadraticField q) where
  toFun z := rootsOfUnity.mkOfPowEq _ (normOne_half_square q hq z)
  map_one' := by
    apply rootsOfUnity.coe_injective
    simp
  map_mul' z w := by
    apply rootsOfUnity.coe_injective
    change ((z.val : QuadraticField q) * (w.val : QuadraticField q)) ^ ((q + 1) / 2) =
      (z.val : QuadraticField q) ^ ((q + 1) / 2) * (w.val : QuadraticField q) ^ ((q + 1) / 2)
    exact mul_pow _ _ _

def centralQuadratic (hq : Admissible q) : normOne q →* ℂˣ :=
  (quadraticSign (two_ne_zero q hq)).comp (normOneHalfPower q hq)

theorem centralQuadratic_apply (hq : Admissible q) (z : normOne q) :
    (centralQuadratic q hq z : ℂ) =
      if (z.val : QuadraticField q) ^ ((q + 1) / 2) = 1 then 1 else -1 :=
  quadraticSign_apply (two_ne_zero q hq) (normOneHalfPower q hq z)

theorem centralQuadratic_eq_one_iff (hq : Admissible q) (z : normOne q) :
    centralQuadratic q hq z = 1 ↔ (z.val : QuadraticField q) ^ ((q + 1) / 2) = 1 :=
  quadraticSign_eq_one_iff (two_ne_zero q hq) (normOneHalfPower q hq z)

theorem centralQuadratic_sq (hq : Admissible q) (z : normOne q) :
    centralQuadratic q hq z ^ 2 = 1 :=
  quadraticSign_sq (two_ne_zero q hq) (normOneHalfPower q hq z)

theorem centralQuadratic_inverse (hq : Admissible q) :
    (centralQuadratic q hq)⁻¹ = centralQuadratic q hq := by
  apply MonoidHom.ext
  intro z
  exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using centralQuadratic_sq q hq z)

theorem centralQuadratic_negation (hq : Admissible q) :
    centralQuadratic q hq (normOneNegation q) = 1 := by
  apply (centralQuadratic_eq_one_iff q hq _).mpr
  change (-1 : QuadraticField q) ^ ((q + 1) / 2) = 1
  have he : Even ((q + 1) / 2) := by
    rw [Nat.even_iff]
    rcases hq with hq | hq <;> omega
  exact he.neg_one_pow

theorem centralQuadratic_ne_one (hq : Admissible q) : centralQuadratic q hq ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := normOne q)
  intro he
  have hg1 : centralQuadratic q hq g = 1 := congrArg (fun f : normOne q →* ℂˣ => f g) he
  have hp : g ^ ((q + 1) / 2) = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact (centralQuadratic_eq_one_iff q hq g).mp hg1
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, normOne_card q] at hd
  have hq3 := admissible_ge_three hq
  have hm : 0 < (q + 1) / 2 := by omega
  have hle := Nat.le_of_dvd hm hd
  omega

end Feit.ConductorWidthUnitary
