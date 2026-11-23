import Feit.WeightCentralizerActionPowersR7
import Feit.SpecialWeightCentralizerLangR7

/-! Literal positive powers on the SAME equality-weight GL/SL centralizers.
The new coefficient field is the actual q^m-fixed subfield inside L. The
index permutation power and graph parity are retained, with no Lang input. -/

noncomputable section
namespace Feit.WeightCentralizerFixedFieldPowerR7
open Matrix GeneralLinearCentralizerDeterminantR6
open GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
open SpecialWeightCentralizerLangR7

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (L : Type*) [Field L] (e : Equiv.Perm I)
  (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j) (b : Bool) (f : L ≃+* L)

theorem inclusion_power (m : ℕ) (g : specialCentralizer I w L) :
    specialInclusion I w L (((specialAction I w L e he b f)^m) g)=
      ((action I L w e he b f)^m) (specialInclusion I w L g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',MulAut.mul_apply,inclusion_action,ih,pow_succ',MulAut.mul_apply]

theorem specialAction_power (m : ℕ) :
    (specialAction I w L e he b f)^m=
      specialAction I w L (e^m) (WeightFiberCycleR6.power_preserves I w e he m)
        (powerGraph b m) (f^m) := by
  apply MulEquiv.ext
  intro g
  apply specialInclusion_injective I w L
  rw [inclusion_power,WeightCentralizerActionPowersR7.action_power,inclusion_action]

end Feit.WeightCentralizerFixedFieldPowerR7

namespace Feit.WeightCentralizerFixedFieldPowerR7
open Matrix FiniteFieldFixedMatricesR3 FiniteFrobeniusFixedFieldR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
open SpecialWeightCentralizerLangR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem coefficient_power_apply (m : ℕ) (x : L) :
    ((qFrobeniusEquiv F L)^m) x=x^(Nat.card F^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change qFrobeniusEquiv F L (((qFrobeniusEquiv F L)^m) x)=_
    rw [qFrobeniusEquiv_apply,ih,← pow_mul,pow_succ]

theorem coefficient_fixedField_power (m : ℕ) (hm : 0<m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (qFrobeniusEquiv F L)^m=qFrobeniusEquiv (field F L m) L := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  apply RingEquiv.ext
  intro x
  rw [coefficient_power_apply,qFrobeniusEquiv_apply,card F L m hm]

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)

theorem action_fixedField_power (b : Bool) (m : ℕ) (hm : 0<m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (action I L w e he b (qFrobeniusEquiv F L))^m=
      action I L w (e^m) (WeightFiberCycleR6.power_preserves I w e he m)
        (powerGraph b m) (qFrobeniusEquiv (field F L m) L) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  rw [action_power,coefficient_fixedField_power F L m hm]

theorem specialAction_fixedField_power (b : Bool) (m : ℕ) (hm : 0<m) :
    letI : Finite (field F L m) := finite F L m hm
    letI : Algebra.IsAlgebraic (field F L m) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
    (specialAction I w L e he b (qFrobeniusEquiv F L))^m=
      specialAction I w L (e^m) (WeightFiberCycleR6.power_preserves I w e he m)
        (powerGraph b m) (qFrobeniusEquiv (field F L m) L) := by
  letI : Finite (field F L m) := finite F L m hm
  letI : Algebra.IsAlgebraic (field F L m) L :=
    Algebra.IsAlgebraic.tower_top (K:=F) (field F L m)
  rw [specialAction_power,coefficient_fixedField_power F L m hm]

end Feit.WeightCentralizerFixedFieldPowerR7
