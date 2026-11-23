import Feit.SpecialCentralizerImageLangR7
import Feit.SubgroupPowerLangAdjustmentR7

/-! Power Lang for an actual corrected action on the determinant-one weight
centralizer in GL. Its full ordered defect is retained. The only Lang
inputs are the old matrix statements on the literal cycle fixed subfields. -/
noncomputable section
namespace Feit.WeightCentralizerNormPowerLangR7
open Matrix SpecialCentralizerImageLangR7 SpecialWeightCentralizerLangR7
open WeightCentralizerFrobeniusPowerR6 CorrectedAutomorphismNormR6
open WeightCycleProductCoordinatesR7 FiniteClassicalLangStatementR6
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] (w : I→ℤ)
  (e : Equiv.Perm I) (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j) (i₀ : I)
include i₀

theorem linear_power_lang (f₀ : MulAut (GeneralLinearGroup I L)) (r : ℕ)
    (hroot : f₀^r=ambient I L e false (qFrobeniusEquiv F L))
    (y : GeneralLinearGroup I L) (tau : MulAut (image I w L))
    (hsquare : ∀ x : image I w L,(tau x).val=(MulAut.conj y*f₀) x.val)
    (hdefect : orderedNorm f₀ y r∈image I w L)
    (hLang : ∀ o : Orbits I w e he,
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      LinearStatement (field F L (length I w e he o)) L) :
    Function.Surjective (fun x : image I w L => x⁻¹*(tau^r) x) := by
  exact SubgroupPowerLangAdjustmentR7.power_lang f₀
    (ambient I L e false (qFrobeniusEquiv F L)) r hroot y (image I w L) tau
    (imageAction I w L (specialAction I w L e he false (qFrobeniusEquiv F L)))
    hsquare (action_square I w L e he false (qFrobeniusEquiv F L)) hdefect
    (imageAction_lang I w L _
      (SpecialWeightCentralizerLangR7.linear_lang F L I w e he i₀ hLang))

theorem graph_power_lang (f₀ : MulAut (GeneralLinearGroup I L)) (r : ℕ)
    (hroot : f₀^r=ambient I L e true (qFrobeniusEquiv F L))
    (y : GeneralLinearGroup I L) (tau : MulAut (image I w L))
    (hsquare : ∀ x : image I w L,(tau x).val=(MulAut.conj y*f₀) x.val)
    (hdefect : orderedNorm f₀ y r∈image I w L)
    (hEven : ∀ o : Orbits I w e he,Even (length I w e he o) →
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      LinearStatement (field F L (length I w e he o)) L)
    (hOdd : ∀ o : Orbits I w e he,Odd (length I w e he o) →
      letI : Finite (field F L (length I w e he o)) :=
        finite F L _ (length_pos I w e he o)
      letI : Algebra.IsAlgebraic (field F L (length I w e he o)) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L (length I w e he o))
      UnitaryStatement (field F L (length I w e he o)) L) :
    Function.Surjective (fun x : image I w L => x⁻¹*(tau^r) x) := by
  exact SubgroupPowerLangAdjustmentR7.power_lang f₀
    (ambient I L e true (qFrobeniusEquiv F L)) r hroot y (image I w L) tau
    (imageAction I w L (specialAction I w L e he true (qFrobeniusEquiv F L)))
    hsquare (action_square I w L e he true (qFrobeniusEquiv F L)) hdefect
    (imageAction_lang I w L _
      (SpecialWeightCentralizerLangR7.graph_lang F L I w e he i₀ hEven hOdd))

end Feit.WeightCentralizerNormPowerLangR7
