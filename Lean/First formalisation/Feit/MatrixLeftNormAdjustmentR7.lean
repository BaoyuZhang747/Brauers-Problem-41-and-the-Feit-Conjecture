import Feit.SubgroupNormAdjustmentR7
import Feit.MatrixPrimeRootLangR7

/-! Actual GL matrix roots and SAME-closure finite-field Lang inputs yield
rational conjugacy after a left adjustment in the actual subgroup. The local
power Lang map, action square and defect membership remain explicit until the
concrete Levi/block calculation supplies them. -/
noncomputable section
namespace Feit.MatrixLeftNormAdjustmentR7
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7 SubgroupNormAdjustmentR7
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6 MatrixPrimeRootLangR7
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
variable (P L : Type) [Field P] [Finite P] [Field L] [IsAlgClosed L]
  [Algebra P L] [Algebra.IsAlgebraic P L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)

include hP in
theorem linear_adjustment (n : ℕ) (hn : 0<n) (d k r f : ℕ) (hd : d≤1)
    (hk : 0<k) (he : Even (d*r)) (hkr : k*r=f)
    (y : (Matrix (Fin n) (Fin n) L)ˣ)
    (M : Subgroup (Matrix (Fin n) (Fin n) L)ˣ) (tau : MulAut M)
    (hsquare : ∀ l : M, (tau l).val=(MulAut.conj y*linearRoot (Fin n) L p d k) l.val)
    (hdefect : orderedNorm (linearRoot (Fin n) L p d k) y r∈M)
    (hLangPower : Function.Surjective (fun u : M => u⁻¹*(tau^r) u)) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    (if d=0 then LinearStatement (field P L k) L else UnitaryStatement (field P L k) L) →
    ∃ (l : M) (u : (Matrix (Fin n) (Fin n) L)ˣ),
      orderedNorm (linearRoot (Fin n) L p d k) (l.val*y) r=1 ∧
      coefficientFrobenius (Fin n) L p f (l.val*y)=l.val*y ∧
      (element _ (l.val*y) (linearRoot (Fin n) L p d k))^r=
        element _ 1 (coefficientFrobenius (Fin n) L p f) ∧
      coefficientFrobenius (Fin n) L p f u=u ∧
      u*(linearRoot (Fin n) L p d k u)⁻¹=l.val*y ∧
      element _ u 1*element _ 1 (linearRoot (Fin n) L p d k)*(element _ u 1)⁻¹=
        element _ (l.val*y) (linearRoot (Fin n) L p d k) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  obtain ⟨l,u,_,hnorm,hx,hpow,hu,hul,hconj,_⟩ :=
    rational_left_adjustment (linearRoot (Fin n) L p d k) (coefficientFrobenius (Fin n) L p f)
      r (linearRoot_power (Fin n) L p d k r f he hkr) y M tau hsquare hdefect hLangPower
      (linearRoot_lang P L p hP d hd k hk n hn hLang)
  exact ⟨l,u,hnorm,hx,hpow,hu,hul,hconj⟩

include hP in
theorem unitary_adjustment (n : ℕ) (hn : 0<n) (k r f : ℕ)
    (hk : 0<k) (hr : Odd r) (hkr : k*r=f)
    (y : (Matrix (Fin n) (Fin n) L)ˣ)
    (M : Subgroup (Matrix (Fin n) (Fin n) L)ˣ) (tau : MulAut M)
    (hsquare : ∀ l : M, (tau l).val=(MulAut.conj y*unitaryRoot (Fin n) L p k) l.val)
    (hdefect : orderedNorm (unitaryRoot (Fin n) L p k) y r∈M)
    (hLangPower : Function.Surjective (fun u : M => u⁻¹*(tau^r) u)) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    UnitaryStatement (field P L k) L →
    ∃ (l : M) (u : (Matrix (Fin n) (Fin n) L)ˣ),
      orderedNorm (unitaryRoot (Fin n) L p k) (l.val*y) r=1 ∧
      unitaryRoot (Fin n) L p f (l.val*y)=l.val*y ∧
      (element _ (l.val*y) (unitaryRoot (Fin n) L p k))^r=
        element _ 1 (unitaryRoot (Fin n) L p f) ∧
      unitaryRoot (Fin n) L p f u=u ∧
      u*(unitaryRoot (Fin n) L p k u)⁻¹=l.val*y ∧
      element _ u 1*element _ 1 (unitaryRoot (Fin n) L p k)*(element _ u 1)⁻¹=
        element _ (l.val*y) (unitaryRoot (Fin n) L p k) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  obtain ⟨l,u,_,hnorm,hx,hpow,hu,hul,hconj,_⟩ :=
    rational_left_adjustment (unitaryRoot (Fin n) L p k) (unitaryRoot (Fin n) L p f)
      r (unitaryRoot_power (Fin n) L p k r f hr hkr) y M tau hsquare hdefect hLangPower
      (unitaryRoot_lang P L p hP k hk n hn hLang)
  exact ⟨l,u,hnorm,hx,hpow,hu,hul,hconj⟩

end Feit.MatrixLeftNormAdjustmentR7
