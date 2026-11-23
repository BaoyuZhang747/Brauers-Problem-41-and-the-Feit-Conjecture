import Feit.KernelRationalConjugatorR7
import Feit.MatrixPrimeRootLangR7
import Feit.StandardMatrixFixedDeterminantR6

/-! The final conjugator belongs to actual SL: fixed diagonal determinant
lifts remove its determinant, and the full norm equation forces F-fixity.
The action and power-Lang of the actual subgroup remain explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSpecialRootConjugatorR7
open Matrix MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open StandardMatrixFixedDeterminantR6 CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6 KernelRationalConjugatorR7
variable (I : Type*) (L : Type) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

def scalarRoot (d k : ℕ) : MulAut Lˣ :=
  if d=0 then scalarCoefficients L (iterateFrobeniusEquiv L p k)
    else scalarInverseCoefficients L (iterateFrobeniusEquiv L p k)

theorem root_det (d k : ℕ) (hd : d≤1) (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det (linearRoot I L p d k g)=
      scalarRoot L p d k (GeneralLinearGroup.det g) := by
  have hc : d=0 ∨ d=1 := by omega
  rcases hc with rfl | rfl
  · simpa only [linearRoot,pow_zero,one_mul,coefficientFrobenius,scalarRoot,ite_true]
      using coefficients_det L I (iterateFrobeniusEquiv L p k) g
  · simp only [linearRoot,pow_one,coefficientFrobenius,scalarRoot,Nat.one_ne_zero,ite_false]
    change GeneralLinearGroup.det (inverseTranspose (coefficients (iterateFrobeniusEquiv L p k) g))=_
    exact inverseCoefficients_det L I (iterateFrobeniusEquiv L p k) g

theorem fixed_root_determinant (d k : ℕ) (hd : d≤1) (i₀ : I) (a : Lˣ)
    (ha : scalarRoot L p d k a=a) :
    ∃ g : GeneralLinearGroup I L,linearRoot I L p d k g=g ∧ GeneralLinearGroup.det g=a := by
  have hc : d=0 ∨ d=1 := by omega
  rcases hc with rfl | rfl
  · simp only [scalarRoot,ite_true] at ha
    simpa only [linearRoot,pow_zero,one_mul,coefficientFrobenius] using
      fixed_linear_determinant L I (iterateFrobeniusEquiv L p k) i₀ a ha
  · simp only [scalarRoot,Nat.one_ne_zero,ite_false] at ha
    obtain ⟨g,hg,hd⟩ := fixed_unitary_determinant L I (iterateFrobeniusEquiv L p k) i₀ a ha
    refine ⟨g,?_,hd⟩
    simp only [linearRoot,pow_one,coefficientFrobenius]
    change inverseTranspose (coefficients (iterateFrobeniusEquiv L p k) g)=g
    exact hg

section ActualLang
variable (P : Type) [Field P] [Finite P] [Algebra P L] [Algebra.IsAlgebraic P L]
  (hP : Nat.card P=p)

include hP in
theorem special_conjugator (n : ℕ) (hn : 0<n) (d k r : ℕ) (hd : d≤1) (hk : 0<k)
    (F : MulAut (GeneralLinearGroup (Fin n) L))
    (hroot : (linearRoot (Fin n) L p d k)^r=F)
    (x : GeneralLinearGroup (Fin n) L)
    (hx : orderedNorm (linearRoot (Fin n) L p d k) x r=1)
    (hdet : GeneralLinearGroup.det x=1) :
    letI : Finite (field P L k) := finite P L k hk
    letI : Algebra.IsAlgebraic (field P L k) L :=
      Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
    (if d=0 then LinearStatement (field P L k) L else UnitaryStatement (field P L k) L) →
    ∃ u : SpecialLinearGroup (Fin n) L,
      F (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u ∧
      SpecialLinearGroup.toGL u*(linearRoot (Fin n) L p d k (SpecialLinearGroup.toGL u))⁻¹=x ∧
      element _ (SpecialLinearGroup.toGL u) 1*element _ 1 (linearRoot (Fin n) L p d k)*
        (element _ (SpecialLinearGroup.toGL u) 1)⁻¹=element _ x (linearRoot (Fin n) L p d k) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  obtain ⟨u,hdu,hu,hux,hc⟩ := rational_kernel_conjugator
    (linearRoot (Fin n) L p d k) F r hroot GeneralLinearGroup.det (scalarRoot L p d k)
    (root_det (Fin n) L p d k hd) (fixed_root_determinant (Fin n) L p d k hd ⟨0,hn⟩)
    (MatrixPrimeRootLangR7.linearRoot_lang P L p hP d hd k hk n hn hLang) x hx hdet
  let uS : SpecialLinearGroup (Fin n) L := ⟨u.val,congrArg Units.val hdu⟩
  have huS : SpecialLinearGroup.toGL uS=u := Units.ext rfl
  exact ⟨uS,by rw [huS];exact hu,by rw [huS];exact hux,by rw [huS];exact hc⟩

include hP in
theorem special_left_adjustment (n : ℕ) (hn : 0<n) (d k r : ℕ) (hd : d≤1) (hk : 0<k)
    (F : MulAut (GeneralLinearGroup (Fin n) L))
    (hroot : (linearRoot (Fin n) L p d k)^r=F)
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
      F (l.val*SpecialLinearGroup.toGL y)=l.val*SpecialLinearGroup.toGL y ∧
      F (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u ∧
      (element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p d k))^r=element _ 1 F ∧
      element _ (SpecialLinearGroup.toGL u) 1*element _ 1 (linearRoot (Fin n) L p d k)*
        (element _ (SpecialLinearGroup.toGL u) 1)⁻¹=
          element _ (l.val*SpecialLinearGroup.toGL y) (linearRoot (Fin n) L p d k) := by
  letI : Finite (field P L k) := finite P L k hk
  letI : Algebra.IsAlgebraic (field P L k) L :=
    Algebra.IsAlgebraic.tower_top (K:=P) (field P L k)
  intro hLang
  obtain ⟨l,_,hnorm⟩ := SubgroupNormAdjustmentR7.exists_subgroup_adjustment
    (linearRoot (Fin n) L p d k) r (SpecialLinearGroup.toGL y) M tau hsquare hdefect hLangPower
  have hl : GeneralLinearGroup.det l.val=1 := hM l.property
  have hdet : GeneralLinearGroup.det (l.val*SpecialLinearGroup.toGL y)=1 := by
    rw [map_mul,hl,one_mul]
    exact Units.ext y.property
  obtain ⟨u,hu,_,hconj⟩ := special_conjugator L p P hP n hn d k r hd hk F hroot
    (l.val*SpecialLinearGroup.toGL y) hnorm hdet hLang
  exact ⟨l,u,hnorm,OrderedNormLeftAdjustmentR7.norm_one_fixed _ F r hroot _ hnorm,hu,
    (power_eq_iff_norm_one _ _ F r hroot _).mpr hnorm,hconj⟩
end ActualLang
end Feit.MatrixSpecialRootConjugatorR7
