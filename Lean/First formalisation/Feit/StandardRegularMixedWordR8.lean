import Feit.StandardLinearRegularPreferredR8
import Feit.UnitaryRegularRightArithmeticR8

/-! Literal normal forms of mixed regular words. The whole left matrix of
l*t^s*a^m is retained. This statement concerns the actual semidirect group,
not merely its outer or field quotient. -/
noncomputable section
open scoped Classical
namespace Feit.StandardRegularMixedWordR8
open Matrix

namespace Linear
open StandardLinearRegularExtensionR8 StandardLinearRegularWordR8
open StandardLinearRegularPreferredR8
variable (F : Type) [Field F] [Finite F] (n p : ℕ)
  [Fact p.Prime] [Algebra (ZMod p) F]

theorem mixed_right (l Yt Ya : GeneralLinearGroup (Fin n) F) (s k m : ℕ) :
    (regular F n p l*(word F n p Yt 1 0)^s*(word F n p Ya 0 k)^m).right=
      preferred F p s (k*m) := by
  change right F n p (_ * _ * _)=_
  rw [map_mul,map_mul,map_pow,map_pow,right_regular,right_word,right_word,one_mul]
  apply Prod.ext <;> simp [preferred,←pow_mul]

theorem mixed_word (l Yt Ya : GeneralLinearGroup (Fin n) F) (s k m : ℕ) :
    regular F n p l*(word F n p Yt 1 0)^s*(word F n p Ya 0 k)^m=
      word F n p (regular F n p l*(word F n p Yt 1 0)^s*
        (word F n p Ya 0 k)^m).left s (k*m) := by
  apply SemidirectProduct.ext
  · rfl
  · exact mixed_right F n p l Yt Ya s k m

end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 StandardUnitaryRegularExtensionR8
open StandardUnitaryRegularWordR8 UnitaryRegularRightArithmeticR8
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ)
  [Fact p.Prime] [Algebra (ZMod p) K]

theorem mixed_right (f : ℕ) (l Yt Ya : standardGU F K hquad n) (s k m : ℕ) :
    (regular F K hquad n p l*(word F K hquad n p Yt f 1 0)^s*
      (word F K hquad n p Ya f 0 k)^m).right=
      preferred F K hquad p f s (k*m) := by
  change rightHom F K hquad n p (_ * _ * _)=_
  rw [map_mul,map_mul,map_pow,map_pow]
  change 1*(preferred F K hquad p f 1 0)^s*
    (preferred F K hquad p f 0 k)^m=_
  simp only [preferred,pow_zero,pow_one,one_mul,mul_one,←pow_mul]

theorem mixed_word (f : ℕ) (l Yt Ya : standardGU F K hquad n) (s k m : ℕ) :
    regular F K hquad n p l*(word F K hquad n p Yt f 1 0)^s*
      (word F K hquad n p Ya f 0 k)^m=
    word F K hquad n p
      (regular F K hquad n p l*(word F K hquad n p Yt f 1 0)^s*
        (word F K hquad n p Ya f 0 k)^m).left f s (k*m) := by
  apply SemidirectProduct.ext
  · rfl
  · exact mixed_right F K hquad n p f l Yt Ya s k m

end Unitary

/-- Exact step arithmetic for the smaller field image; no coprimality is added. -/
theorem smaller_step (f r0 r k : ℕ) (h0 : r0∣f) (hr : r∣r0) (hk : k=f/r0) :
    k*(r0/r)=f/r ∧ (k*(r0/r))*r=f := by
  have hkr0 : k*r0=f := by rw [hk];exact Nat.div_mul_cancel h0
  have hrr0 : (r0/r)*r=r0 := Nat.div_mul_cancel hr
  have he : (k*(r0/r))*r=f := by rw [Nat.mul_assoc,hrr0,hkr0]
  refine ⟨?_,he⟩
  by_cases hz : r=0
  · subst r
    have hz0 : r0=0 := by simpa using hr
    have hf : f=0 := by simpa [hz0] using h0
    simp [hf,hz0]
  · apply (Nat.mul_right_cancel_iff (Nat.zero_lt_of_ne_zero hz)).mp
    rw [he,Nat.div_mul_cancel (dvd_trans hr h0)]

end Feit.StandardRegularMixedWordR8
