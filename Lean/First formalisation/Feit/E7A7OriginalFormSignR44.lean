import Feit.E7A7OriginalCentralSignR44

/-! The actual t² coordinate in the regular embedding determines the sign
of the same constituent. The two original choices t=1 or a primitive root
of order 2^(v+2) are used directly. No central sign/line-value premise is
introduced. The published central-character dictionary and literal scalar
inclusion remain explicit, as do the current A7 rational-form dictionaries. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7A7OriginalFormSignR44
open E7A7OriginalCentralSignR44

variable {F K : Type*} [Field F] [Finite F] [Field K]
variable {N H : Type} [Group N] [Finite N] [Group H]

/-- The original scalar t, rather than a replacement character of equal
order, is retained in the dual-coordinate equality. -/
theorem original_form_sign (q : N →* H) (chi : Irr N) (Theta : Irr H)
    (hocc : Irr.LiesAbove q chi Theta)
    (z : Subgroup.center N) (w : Subgroup.center H) (hzw : q z.val = w.val)
    (scalar : Fˣ →* Subgroup.center H) (hscalar : scalar (-1) = w)
    (v m : ℕ) (hm : Odd m) (hcard : Nat.card Fˣ = 2 ^ (v + 1) * m)
    (duality : Fˣ ≃* (Fˣ →* ℂˣ))
    (inc : Fˣ →* Kˣ) (hinc : Function.Injective inc) (t : Kˣ) (u : Fˣ)
    (hcoordinate : inc u = t ^ 2) (e : ℕ)
    (hzero : Even e → t = 1) (hone : Odd e → orderOf t = 2 ^ (v + 2))
    (hcentral : Theta.realization.centralCharacter.comp scalar = duality u) :
    chi.realization.centralCharacter z = (-1) ^ e ∧
      chi z.val / chi 1 = (-1 : ℂ) ^ e := by
  rcases Nat.even_or_odd e with he | he
  · have hu : u = 1 := by
      apply hinc
      rw [hcoordinate, hzero he, one_pow, map_one]
    rw [hu] at hcentral
    have hpos := original_constituent_positive q chi Theta hocc z w hzw
      scalar hscalar duality hcentral
    simpa only [he.neg_one_pow] using hpos
  · have hu : orderOf u = 2 ^ (v + 1) := by
      rw [← orderOf_injective inc hinc u, hcoordinate]
      exact square_label_order t v (hone he)
    have hneg := original_constituent_negative q chi Theta hocc z w hzw
      scalar hscalar v m hm hcard duality u hu hcentral
    simpa only [he.neg_one_pow] using hneg

end Feit.E7A7OriginalFormSignR44
