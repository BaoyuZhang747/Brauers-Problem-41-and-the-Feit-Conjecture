import Feit.CyclotomicNormUnit

/-! The actual unit defining the relative cyclotomic automorphism: exponent
1+B on the B·2^a roots, and exponent one on the fixed odd factor. -/

noncomputable section
namespace Feit.CyclotomicNormUnit

def crtEquiv {m n : ℕ} (hc : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits

theorem crtEquiv_fst {m n : ℕ} (hc : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (crtEquiv hc u).1 = ZMod.unitsMap (dvd_mul_right m n) u := by
  apply Units.ext
  change ((RingHom.fst (ZMod m) (ZMod n)).comp
    (ZMod.chineseRemainder hc).toRingHom) (u : ZMod (m * n)) =
      (ZMod.castHom (dvd_mul_right m n) (ZMod m)) (u : ZMod (m * n))
  exact RingHom.congr_fun (Subsingleton.elim _ _) _

theorem crtEquiv_snd {m n : ℕ} (hc : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (crtEquiv hc u).2 = ZMod.unitsMap (dvd_mul_left n m) u := by
  apply Units.ext
  change ((RingHom.snd (ZMod m) (ZMod n)).comp
    (ZMod.chineseRemainder hc).toRingHom) (u : ZMod (m * n)) =
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)) (u : ZMod (m * n))
  exact RingHom.congr_fun (Subsingleton.elim _ _) _

theorem carrier_coprime {B p : ℕ} (hp : Odd p) (hBp : B.Coprime p) (a : ℕ) :
    (B * 2 ^ a).Coprime p :=
  hBp.mul_left ((Nat.coprime_two_left.mpr hp).pow_left a)

def carrierUnit {B p : ℕ} (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (a : ℕ) : (ZMod (B * 2 ^ a * p))ˣ :=
  (crtEquiv (carrier_coprime hp hBp a)).symm (principalUnit hfour a, 1)

theorem carrierUnit_left {B p : ℕ} (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (a : ℕ) : ZMod.unitsMap (dvd_mul_right (B * 2 ^ a) p) (carrierUnit hfour hp hBp a) =
      principalUnit hfour a := by
  rw [← crtEquiv_fst (carrier_coprime hp hBp a)]
  exact congrArg Prod.fst ((crtEquiv (carrier_coprime hp hBp a)).apply_symm_apply _)

theorem carrierUnit_right {B p : ℕ} (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (a : ℕ) : ZMod.unitsMap (dvd_mul_left p (B * 2 ^ a)) (carrierUnit hfour hp hBp a) = 1 := by
  rw [← crtEquiv_snd (carrier_coprime hp hBp a)]
  exact congrArg Prod.snd ((crtEquiv (carrier_coprime hp hBp a)).apply_symm_apply _)

theorem carrierUnit_order {B p : ℕ} (hB : 0 < B) (hfour : 4 ∣ B)
    (hp : Odd p) (hBp : B.Coprime p) (a : ℕ) :
    orderOf (carrierUnit hfour hp hBp a) = 2 ^ a := by
  have ho := orderOf_injective (crtEquiv (carrier_coprime hp hBp a)).symm.toMonoidHom
    (crtEquiv (carrier_coprime hp hBp a)).symm.injective (principalUnit hfour a, 1)
  change orderOf ((crtEquiv (carrier_coprime hp hBp a)).symm.toMonoidHom (principalUnit hfour a, 1)) = 2 ^ a
  simpa only [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right,
    principalUnit_order hB hfour] using ho

theorem principalUnit_base {B : ℕ} (hfour : 4 ∣ B) (a : ℕ) :
    ZMod.unitsMap (dvd_mul_right B (2 ^ a)) (principalUnit hfour a) = 1 := by
  apply Units.ext
  change ZMod.cast (principalUnit hfour a : ZMod (B * 2 ^ a)) = (1 : ZMod B)
  rw [principalUnit_val, ZMod.cast_add (dvd_mul_right B (2 ^ a)),
    ZMod.cast_one (dvd_mul_right B (2 ^ a)),
    ZMod.cast_natCast (dvd_mul_right B (2 ^ a)), ZMod.natCast_self, add_zero]

theorem carrierUnit_base {B p : ℕ} (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (a : ℕ) : ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_right B (2 ^ a)) p)
      (carrierUnit hfour hp hBp a) = 1 := by
  have h := congrArg (ZMod.unitsMap (dvd_mul_right B (2 ^ a)))
    (carrierUnit_left hfour hp hBp a)
  rw [principalUnit_base, ← MonoidHom.comp_apply, ZMod.unitsMap_comp] at h
  exact h

theorem carrier_base_dvd (B p a : ℕ) : B * p ∣ B * 2 ^ a * p := by
  exact ⟨2 ^ a, by ring⟩

theorem carrierUnit_fixes_base {B p : ℕ} (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) (a : ℕ) :
    ZMod.unitsMap (carrier_base_dvd B p a) (carrierUnit hfour hp hBp a) = 1 := by
  apply (crtEquiv hBp).injective
  apply Prod.ext
  · rw [crtEquiv_fst, map_one]
    simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, Prod.fst_one, Prod.snd_one] using
      carrierUnit_base hfour hp hBp a
  · rw [crtEquiv_snd, map_one]
    simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, Prod.fst_one, Prod.snd_one] using
      carrierUnit_right hfour hp hBp a

theorem totient_carrier {B p : ℕ} (htwo : 2 ∣ B) (a : ℕ) :
    Nat.totient (B * 2 ^ a * p) = Nat.totient (B * p) * 2 ^ a := by
  rw [show B * 2 ^ a * p = (B * p) * 2 ^ a by ring]
  exact totient_mul_two_pow (dvd_mul_of_dvd_left htwo p) a

end Feit.CyclotomicNormUnit
