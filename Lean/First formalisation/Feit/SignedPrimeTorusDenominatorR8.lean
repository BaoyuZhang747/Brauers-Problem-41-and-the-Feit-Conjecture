import Feit.SourceRankOneLatticePairingR5
import Feit.ActualSourceScalarLabelsR5
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! Literal signed prime-power specializations of the existing scalar-torus
arithmetic. The nonzero and prime-to-p denominator results are reused, not
postulated. No toral duality or geometric Frobenius premise is consumed. -/
noncomputable section
namespace Feit.SignedPrimeTorusDenominatorR8

/-- The signed exponent for a positive prime-power coefficient step. -/
def signedPrimePower (p k : ℕ) (graph : Bool) : ℤ :=
  if graph then -(p : ℤ)^k else (p : ℤ)^k

theorem cast_zero (L : Type*) [Field L] (p : ℕ) [CharP L p]
    (k : ℕ) (hk : 0<k) (graph : Bool) :
    ((signedPrimePower p k graph : ℤ) : L)=0 := by
  have hp : (p : L)=0 := (CharP.cast_eq_zero_iff L p p).mpr (dvd_refl p)
  cases graph <;>
    simp only [signedPrimePower, Bool.false_eq_true, if_false, if_true,
      Int.cast_neg,Int.cast_pow,Int.cast_natCast,hp,zero_pow hk.ne',neg_zero]

theorem denominator_ne_zero (p : ℕ) [Fact p.Prime]
    (k m : ℕ) (hk : 0<k) (hm : 0<m) (graph : Bool) :
    signedPrimePower p k graph ^ m-1≠0 :=
  SourceScalarTorusConventionR4.denominator_ne_zero (ZMod p)
    (signedPrimePower p k graph) (cast_zero (ZMod p) p k hk graph) m hm

theorem denominator_coprime (p : ℕ) [Fact p.Prime]
    (k m : ℕ) (hk : 0<k) (hm : 0<m) (graph : Bool) :
    (signedPrimePower p k graph ^ m-1).natAbs.Coprime p :=
  SourceScalarTorusConventionR4.order_coprime (ZMod p) p
    (signedPrimePower p k graph) (cast_zero (ZMod p) p k hk graph) m hm

theorem divisor_coprime (p : ℕ) [Fact p.Prime]
    (k m : ℕ) (hk : 0<k) (hm : 0<m) (graph : Bool) (h : ℕ)
    (hdiv : (h : ℤ) ∣ signedPrimePower p k graph ^ m-1) : h.Coprime p :=
  SourceRankOneLatticePairingR5.lattice_denominator_coprime (ZMod p) p
    (signedPrimePower p k graph) (cast_zero (ZMod p) p k hk graph) m hm h hdiv

theorem rational_power_ne_one (p : ℕ) [Fact p.Prime]
    (k m : ℕ) (hk : 0<k) (hm : 0<m) (graph : Bool) :
    (signedPrimePower p k graph : ℚ)^m≠1 := by
  intro h
  have hz : signedPrimePower p k graph ^ m=1 := by exact_mod_cast h
  exact denominator_ne_zero p k m hk hm graph (sub_eq_zero.mpr hz)

theorem signedCard_eq (F : Type) [Field F] [Finite F]
    (p k : ℕ) (hq : Nat.card F=p^k) (graph : Bool) :
    ClassicalToralDualityEvaluationInterfaceR7.signedCard F graph=
      signedPrimePower p k graph := by
  cases graph <;>
    simp only [ClassicalToralDualityEvaluationInterfaceR7.signedCard,
      signedPrimePower,Bool.false_eq_true,if_false,if_true,hq,Nat.cast_pow]

theorem signedCard_cast_zero (F : Type) (L : Type*) [Field F] [Finite F] [Field L]
    [Algebra F L] (graph : Bool) :
    ((ClassicalToralDualityEvaluationInterfaceR7.signedCard F graph : ℤ) : L)=0 := by
  cases graph
  · exact ActualSourceScalarLabelsR5.linear_cast_zero F L
  · exact ActualSourceScalarLabelsR5.unitary_cast_zero F L

end Feit.SignedPrimeTorusDenominatorR8
