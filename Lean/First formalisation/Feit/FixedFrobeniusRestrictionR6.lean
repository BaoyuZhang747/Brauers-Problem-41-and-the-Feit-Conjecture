import Feit.LangFixedTransporterR3
import Feit.NoPureGraphWordRealizationR6

/-! Literal restrictions of commuting automorphisms to a fixed group,
and the cyclic word action induced by an actual finite power relation. -/
noncomputable section
namespace Feit.FixedFrobeniusRestrictionR6
open LangFixedTransporterR3

variable {G : Type*} [Group G]

theorem commute_apply (F a : MulAut G) (hc : Commute F a) (g : G) :
    F (a g)=a (F g) := congrArg (fun b : MulAut G => b g) hc.eq

def restriction (F a : MulAut G) (hc : Commute F a) : MulAut (fixedSubgroup F) where
  toFun g := ⟨a g.val,by
    change F (a g.val)=a g.val
    rw [commute_apply F a hc]
    exact congrArg a g.property⟩
  invFun g := ⟨a.symm g.val,by
    change F (a.symm g.val)=a.symm g.val
    apply a.injective
    simp only [←commute_apply F a hc,a.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext (a.symm_apply_apply g.val)
  right_inv g := Subtype.ext (a.apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (a.map_mul g.val h.val)

theorem restriction_val (F a : MulAut G) (hc : Commute F a) (g : fixedSubgroup F) :
    (restriction F a hc g).val=a g.val := rfl

theorem restriction_power_val (F a : MulAut G) (hc : Commute F a)
    (r : ℕ) (g : fixedSubgroup F) : (((restriction F a hc)^r) g).val=(a^r) g.val := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    change (((restriction F a hc)^r) (restriction F a hc g)).val=(a^r) (a g.val)
    rw [ih,restriction_val]

theorem restriction_power_one (F a : MulAut G) (hc : Commute F a)
    (r : ℕ) (hpow : a^r=F) : (restriction F a hc)^r=1 := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [restriction_power_val,hpow]
  exact g.property

def cyclicHom (n : ℕ) (a : G) (ha : a^n=1) : Multiplicative (ZMod n)→*G :=
  (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul a),by
    change Additive.ofMul (a^(n:ℤ))=0
    simpa only [zpow_natCast,ofMul_one] using congrArg Additive.ofMul ha⟩).toMultiplicativeLeft

theorem cyclicHom_nat (n : ℕ) (a : G) (ha : a^n=1) (k : ℕ) :
    cyclicHom n a ha (Multiplicative.ofAdd (k:ZMod n))=a^k := by
  unfold cyclicHom
  change Additive.toMul (ZMod.lift n _ (k:ZMod n) : Additive G)=a^k
  rw [←Int.cast_natCast k,ZMod.lift_coe]
  change a^(k:ℤ)=a^k
  exact zpow_natCast a k

end Feit.FixedFrobeniusRestrictionR6