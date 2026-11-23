import Feit.MatrixSpecialLeftAdjustmentR7
import Feit.FiniteSpecialConjugatorRecognitionR7

/-! Left norm adjustment followed by conjugation inside the ORIGINAL finite
SL or SU. The full matrix semidirect equation uses the same original root,
the same closure, and in the unitary case the same quadratic embedding. -/
noncomputable section
namespace Feit.FiniteSpecialLeftAdjustmentR7
open Matrix MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusFiniteFieldR6 FiniteFieldFixedMatricesR3
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open CenteredStandardSpecialUnitaryR3
variable (P F L : Type) [Field P] [Finite P] [Field F] [Finite F]
  [Field L] [IsAlgClosed L] [Algebra P L] [Algebra.IsAlgebraic P L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (hP : Nat.card P=p)

include hP in
theorem linear_adjustment (n : ℕ) (hn : 0<n) (d k r f : ℕ) (hd : d≤1)
    (hk : 0<k) (he : Even (d*r)) (hkr : k*r=f) (hq : Nat.card F=p^f)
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
    ∃ (l : M) (v : SpecialLinearGroup (Fin n) F),
      orderedNorm (linearRoot (Fin n) L p d k) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
      linearFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p d k))^r=
        element _ 1 (linearFrobenius F L n) ∧
      element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1*
        element _ 1 (linearRoot (Fin n) L p d k)*
        (element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p d k) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  obtain ⟨l,u,hnorm,hx,hu,hpow,hconj⟩ := MatrixSpecialLeftAdjustmentR7.linear_adjustment
    P L p hP n hn d k r f hd hk he hkr y M hM tau hsquare hdefect hLangPower hLang
  rw [coefficient_eq_linear F L p f hq n] at hx hu hpow
  obtain ⟨v,_,hv⟩ := FiniteSpecialConjugatorRecognitionR7.linear_conjugacy F L n
    (linearRoot (Fin n) L p d k) (l.val*SpecialLinearGroup.toGL y) u hu hconj
  exact ⟨l,v,hnorm,hx,hpow,hv⟩

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

include hP in
theorem unitary_adjustment (n : ℕ) (hn : 0<n) (k r f : ℕ)
    (hk : 0<k) (hr : Odd r) (hkr : k*r=f) (hq : Nat.card F=p^f)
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
    ∃ (l : M) (v : standardSU F K hquad n),
      orderedNorm (unitaryRoot (Fin n) L p k) (l.val*SpecialLinearGroup.toGL y) r=1 ∧
      unitaryFrobenius F L n (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k))^r=
        element _ 1 (unitaryFrobenius F L n) ∧
      element _ (unitEmbedding e.toRingHom v.val) 1*element _ 1 (unitaryRoot (Fin n) L p k)*
        (element _ (unitEmbedding e.toRingHom v.val) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (unitaryRoot (Fin n) L p k) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  obtain ⟨l,u,hnorm,hx,hu,hpow,hconj⟩ := MatrixSpecialLeftAdjustmentR7.unitary_adjustment
    P L p hP n hn k r f hk hr hkr y M hM tau hsquare hdefect hLangPower hLang
  rw [unitaryRoot_eq_unitary F L p f hq n] at hx hu hpow
  obtain ⟨v,_,hv⟩ := FiniteSpecialConjugatorRecognitionR7.unitary_conjugacy F L n K hquad e
    (unitaryRoot (Fin n) L p k) (l.val*SpecialLinearGroup.toGL y) u hu hconj
  exact ⟨l,v,hnorm,hx,hpow,hv⟩

end Feit.FiniteSpecialLeftAdjustmentR7
