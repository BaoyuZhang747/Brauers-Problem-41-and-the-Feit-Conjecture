import Feit.SpectralCentralizerWeightsR8
import Feit.RationalConjugatorCorrectionR8
import Feit.ScalarLabelSemilinearMatchingR7
import Feit.SourceOptionalWordMatrixR8

/-! Lang on the genuine eigenvalue centralizer, with exact registered
matrix Lang instances on each actual finite Frobenius field in the SAME L.
The resulting transporter preserves its original matrix target and obeys
the full Frobenius intertwining equation. No semisimple classification or
projective-centralizer Lang statement is an input. -/
noncomputable section
open scoped Classical
namespace Feit.SpectralCentralizerFrobeniusLangR8
open Matrix SpectralCentralizerWeightsR8 ProjectiveDiagonalCentralizerR6
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerFixedDeterminantR7
open FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6
open FiniteFrobeniusFixedFieldR6 SourceOptionalWordMatrixR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] (lam : I→Lˣ)

theorem linear_solution (p : Equiv.Perm I)
    (hp : ∀i,lam (p i)=scalarAction L false (qFrobeniusEquiv F L) (lam i))
    (hLinear : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (a : GeneralLinearGroup I L) (ha : a∈Subgroup.centralizer {diagonalUnit L I lam}) :
    ∃x : GeneralLinearGroup I L,x∈Subgroup.centralizer {diagonalUnit L I lam} ∧
      x⁻¹*(permutationUnit L p*matrixAction L (qFrobeniusEquiv F L) false x*
        (permutationUnit L p)⁻¹)=a := by
  let w := weights L I lam
  have he := matching_preserves L I lam (scalarAction L false (qFrobeniusEquiv F L)) p hp
  have ha' : a∈GeneralLinearWeightCentralizerR6.centralizer I w L := by
    rw [centralizer_eq]
    exact ha
  have hLang := WeightCentralizerLangR7.linear_lang F L I w p he
    (fun o => hLinear _ (WeightCycleProductCoordinatesR7.length_pos I w p he o))
  obtain ⟨x,hx⟩ := hLang ⟨a,ha'⟩
  refine ⟨x.val,(le_of_eq (centralizer_eq L I lam)) x.property,?_⟩
  have hh := congrArg Subtype.val hx
  change x.val⁻¹*ambient I L p false (qFrobeniusEquiv F L) x.val=a at hh
  rwa [ambient_eq] at hh

theorem linear_transporter (p : Equiv.Perm I)
    (hp : ∀i,lam (p i)=scalarAction L false (qFrobeniusEquiv F L) (lam i))
    (hLinear : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (e : Equiv.Perm I) (k : GeneralLinearGroup I L)
    (hk : ambient I L e false (qFrobeniusEquiv F L) (k*diagonalUnit L I lam*k⁻¹)=
      k*diagonalUnit L I lam*k⁻¹) :
    ∃k' : GeneralLinearGroup I L,
      k'*diagonalUnit L I lam*k'⁻¹=k*diagonalUnit L I lam*k⁻¹ ∧
      permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) false k'=k'*permutationUnit L p := by
  have hs := ScalarLabelSemilinearMatchingR7.permutation_intertwines L I lam
    (qFrobeniusEquiv F L) false 1 p (by simpa using hp)
  simp only [map_one,one_mul] at hs
  apply RationalConjugatorCorrectionR8.exists_corrected
    (matrixAction L (qFrobeniusEquiv F L) false) (permutationUnit L p)
    (permutationUnit L e) k (diagonalUnit L I lam) hs
    (by simpa only [ambient_eq] using hk)
  exact linear_solution F L I lam p hp hLinear

theorem graph_solution (p : Equiv.Perm I)
    (hp : ∀i,lam (p i)=scalarAction L true (qFrobeniusEquiv F L) (lam i))
    (hLinear : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hUnitary : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (a : GeneralLinearGroup I L) (ha : a∈Subgroup.centralizer {diagonalUnit L I lam}) :
    ∃x : GeneralLinearGroup I L,x∈Subgroup.centralizer {diagonalUnit L I lam} ∧
      x⁻¹*(permutationUnit L p*matrixAction L (qFrobeniusEquiv F L) true x*
        (permutationUnit L p)⁻¹)=a := by
  let w := weights L I lam
  have he := matching_preserves L I lam (scalarAction L true (qFrobeniusEquiv F L)) p hp
  have ha' : a∈GeneralLinearWeightCentralizerR6.centralizer I w L := by
    rw [centralizer_eq]
    exact ha
  have hLang := WeightCentralizerLangR7.graph_lang F L I w p he
    (fun o _ => hLinear _ (WeightCycleProductCoordinatesR7.length_pos I w p he o))
    (fun o _ => hUnitary _ (WeightCycleProductCoordinatesR7.length_pos I w p he o))
  obtain ⟨x,hx⟩ := hLang ⟨a,ha'⟩
  refine ⟨x.val,(le_of_eq (centralizer_eq L I lam)) x.property,?_⟩
  have hh := congrArg Subtype.val hx
  change x.val⁻¹*ambient I L p true (qFrobeniusEquiv F L) x.val=a at hh
  rwa [ambient_eq] at hh

theorem graph_transporter (p : Equiv.Perm I)
    (hp : ∀i,lam (p i)=scalarAction L true (qFrobeniusEquiv F L) (lam i))
    (hLinear : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hUnitary : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (e : Equiv.Perm I) (k : GeneralLinearGroup I L)
    (hk : ambient I L e true (qFrobeniusEquiv F L) (k*diagonalUnit L I lam*k⁻¹)=
      k*diagonalUnit L I lam*k⁻¹) :
    ∃k' : GeneralLinearGroup I L,
      k'*diagonalUnit L I lam*k'⁻¹=k*diagonalUnit L I lam*k⁻¹ ∧
      permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) true k'=k'*permutationUnit L p := by
  have hs := ScalarLabelSemilinearMatchingR7.permutation_intertwines L I lam
    (qFrobeniusEquiv F L) true 1 p (by simpa using hp)
  simp only [map_one,one_mul] at hs
  apply RationalConjugatorCorrectionR8.exists_corrected
    (matrixAction L (qFrobeniusEquiv F L) true) (permutationUnit L p)
    (permutationUnit L e) k (diagonalUnit L I lam) hs
    (by simpa only [ambient_eq] using hk)
  exact graph_solution F L I lam p hp hLinear hUnitary

end Feit.SpectralCentralizerFrobeniusLangR8
