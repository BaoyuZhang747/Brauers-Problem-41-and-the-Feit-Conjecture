import Feit.MatrixSpecialRootConjugatorR7

/-! Actual SL rational conjugators for the normalized GL/GU Frobenius roots.
The root-power identities are derived, while the subgroup action and its
power-Lang premise remain explicit pending the concrete block calculation. -/
noncomputable section
namespace Feit.MatrixSpecialLeftAdjustmentR7
open Matrix MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
variable (P L : Type) [Field P] [Finite P] [Field L] [IsAlgClosed L]
  [Algebra P L] [Algebra.IsAlgebraic P L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)

include hP in
theorem linear_adjustment (n : ℕ) (hn : 0<n) (d k r f : ℕ) (hd : d≤1)
    (hk : 0<k) (he : Even (d*r)) (hkr : k*r=f)
    (y : SpecialLinearGroup (Fin n) L)
    (M : Subgroup (GeneralLinearGroup (Fin n) L)) (hM : M≤GeneralLinearGroup.det.ker)
    (tau : MulAut M)
    (hsquare : ∀ l : M,(tau l).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*linearRoot (Fin n) L p d k) l.val)
    (hdefect : orderedNorm (linearRoot (Fin n) L p d k) (SpecialLinearGroup.toGL y) r∈M)
    (hLangPower : Function.Surjective (fun v : M => v⁻¹*(tau^r) v)) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    (if d=0 then LinearStatement (field P L k) L else UnitaryStatement (field P L k) L) →
    ∃ (l : M) (u : SpecialLinearGroup (Fin n) L),
      orderedNorm (linearRoot (Fin n) L p d k) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
      coefficientFrobenius (Fin n) L p f (l.val*SpecialLinearGroup.toGL y)=
        l.val*SpecialLinearGroup.toGL y ∧
      coefficientFrobenius (Fin n) L p f (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p d k))^r=
        element _ 1 (coefficientFrobenius (Fin n) L p f) ∧
      element _ (SpecialLinearGroup.toGL u) 1*element _ 1 (linearRoot (Fin n) L p d k)*
        (element _ (SpecialLinearGroup.toGL u) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p d k) := by
  exact MatrixSpecialRootConjugatorR7.special_left_adjustment L p P hP n hn d k r hd hk
    (coefficientFrobenius (Fin n) L p f) (linearRoot_power (Fin n) L p d k r f he hkr)
    y M hM tau hsquare hdefect hLangPower

include hP in
theorem unitary_adjustment (n : ℕ) (hn : 0<n) (k r f : ℕ)
    (hk : 0<k) (hr : Odd r) (hkr : k*r=f)
    (y : SpecialLinearGroup (Fin n) L)
    (M : Subgroup (GeneralLinearGroup (Fin n) L)) (hM : M≤GeneralLinearGroup.det.ker)
    (tau : MulAut M)
    (hsquare : ∀ l : M,(tau l).val=
      (MulAut.conj (SpecialLinearGroup.toGL y)*unitaryRoot (Fin n) L p k) l.val)
    (hdefect : orderedNorm (unitaryRoot (Fin n) L p k) (SpecialLinearGroup.toGL y) r∈M)
    (hLangPower : Function.Surjective (fun v : M => v⁻¹*(tau^r) v)) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    UnitaryStatement (field P L k) L →
    ∃ (l : M) (u : SpecialLinearGroup (Fin n) L),
      orderedNorm (unitaryRoot (Fin n) L p k) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
      unitaryRoot (Fin n) L p f (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      unitaryRoot (Fin n) L p f (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k))^r=
        element _ 1 (unitaryRoot (Fin n) L p f) ∧
      element _ (SpecialLinearGroup.toGL u) 1*element _ 1 (unitaryRoot (Fin n) L p k)*
        (element _ (SpecialLinearGroup.toGL u) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k) := by
  have hroot : (linearRoot (Fin n) L p 1 k)^r=unitaryRoot (Fin n) L p f := by
    simpa only [linearRoot,pow_one,unitaryRoot] using
      unitaryRoot_power (Fin n) L p k r f hr hkr
  simpa only [linearRoot,pow_one,unitaryRoot,Nat.one_ne_zero,ite_false] using
    MatrixSpecialRootConjugatorR7.special_left_adjustment L p P hP n hn 1 k r (by omega) hk
      (unitaryRoot (Fin n) L p f) hroot y M hM tau hsquare hdefect hLangPower

end Feit.MatrixSpecialLeftAdjustmentR7
