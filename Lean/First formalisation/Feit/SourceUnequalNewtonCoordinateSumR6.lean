import Feit.SourceUnequalAllocationCoordinatesR6

/-! The complete original-support unequal Newton budget sum. Corner subsets
range independently over each actual label's staircase size. The only term
with nonzero remaining Hall--Littlewood coordinate deletes the LAST Newton
corner in the larger colour and no corner in the smaller colour. Its actual
coefficient is one. This is separate from the character-functional bridge. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalNewtonCoordinateSumR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open SourceUnequalDualSupportR6 SourceUnequalWeightedAllocationR6
open SourceUnequalAllocationCoordinatesR6 StaircaseNewtonAllocationCoordinatesR6
open StaircaseSubsetDiagramsR6 StaircaseAdamsProductR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "O" => Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "c" => fun o : O => Subtype.val ξ (Subtype.val o)=staircase a
local notation "S" => survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb

def width (o : O) : ℕ := if c o then a else b

local notation "W" => width F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb

theorem width_pos (o : O) : 0<W o := by
  unfold width
  split_ifs <;> assumption

def Choices := ∀o : O,Finset (Fin (W o))

def residuals (s : Choices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)
    (o : O) : YoungDiagram := (stripDiagram (W o) (s o)).transpose

theorem residuals_le (s : Choices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)
    (o : O) : residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb s o≤(ξ).val o.val := by
  rw [label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb]
  exact transpose_le_staircase (stripDiagram_le (W o) (s o))

theorem residuals_removed (s : Choices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)
    (o : O) :
    removed ((ξ).val o.val) (residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb s o)=
      (s o).card := by
  rw [label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb]
  exact (removed_transpose (stripDiagram_le (W o) (s o))).trans (removed_stripDiagram _ _)

def BudgetChoices :=
  {s : Choices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb // (∑o,w o*(s o).card)=k}

instance budgetChoicesFintype : Fintype
    (BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb) :=
  inferInstanceAs (Fintype
    {s : ∀o : O,Finset (Fin (W o)) // (∑o,w o*(s o).card)=k})

def lastChoice : Choices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb := fun o =>
  if ho : c o then {⟨a-1,by simpa only [width,if_pos ho] using Nat.sub_lt ha (by decide : 0<1)⟩}
    else ∅

theorem strip_empty (j : ℕ) : stripDiagram j ∅=staircase j := by
  apply SetLike.ext
  rintro ⟨i,l⟩
  simp [mem_stripDiagram,mem_staircase]

theorem residuals_last :
    residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
      (lastChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)=S := by
  funext o
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [residuals,YoungDiagram.mem_transpose,Prod.swap_prod_mk,mem_stripDiagram]
  by_cases ho : c o
  · change (ξ).val o.val=staircase a at ho
    simp only [lastChoice,dif_pos ho,Finset.mem_singleton,forall_eq,survivor,
      if_pos ho,mem_residual,ne_eq,Prod.mk.injEq]
    simp only [width,if_pos ho]
    omega
  · change ¬(ξ).val o.val=staircase a at ho
    simp [lastChoice,survivor,ho,width,mem_staircase,Nat.add_comm]
    intro _ t ht
    exact False.elim (Finset.notMem_empty t ht)

variable (hab : b<a)

def lastBudgetChoice (hab : b<a) : BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb :=
  ⟨lastChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb,by
    have he (o : O) :
        (lastChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o).card=
          if c o then 1 else 0 := by
      by_cases ho : c o <;> simp [lastChoice,ho]
    simp only [he,mul_ite,Nat.mul_one,Nat.mul_zero]
    exact support_first_colour_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
      (Nat.ne_of_gt hab)⟩

theorem residuals_injective : Function.Injective
    (residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb) := by
  intro s t he
  funext o
  apply stripDiagram_injective (W o)
  have hh := congrArg YoungDiagram.transpose (congrFun he o)
  simpa only [residuals,YoungDiagram.transpose_transpose] using hh

theorem budget (s : BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb) :
    (∑o,w o*removed ((ξ).val o.val)
      (residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb s.val o))=k := by
  simp only [residuals_removed]
  exact s.property

variable (n : ℕ) (hn : a≤n) (R : Type*) [CommRing R]
  (h : NormalizationDivisibilityInput) (hB : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
  (f : Coeff →+* R)

def newtonCoefficient (hab : b<a) (n : ℕ) (hn : a≤n) (R : Type*) [CommRing R]
    (h : NormalizationDivisibilityInput) (hB : IntegralBasisInput h) (f : Coeff →+* R)
    (s : BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb) : R :=
  coefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn
    (residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb s.val)
    (residuals_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb s.val)
    (budget F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb s) R h hB f

include ht hm in
theorem newtonCoefficient_last :
    newtonCoefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn R h hB f
      (lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab)=1 := by
  apply coefficient_eq_one F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn
    _ _ _ R h hB ht hm f
  exact residuals_last F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb

include ht hm in
theorem newtonCoefficient_eq_zero
    (s : BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)
    (hne : s≠lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab) :
    newtonCoefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn R h hB f s=0 := by
  apply coefficient_eq_zero F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn
    _ _ _ R h hB ht hm f
  intro he
  apply hne
  apply Subtype.ext
  apply residuals_injective F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
  exact he.trans (residuals_last F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb).symm

include ht hm in
theorem weighted_coordinate_sum
    (v : BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb → R) :
    (∑s,v s*newtonCoefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn R h hB f s)=
      v (lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab) := by
  rw [Finset.sum_eq_single (lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab)]
  · rw [newtonCoefficient_last F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn R h hB ht hm f,
      mul_one]
  · intro s _ hs
    rw [newtonCoefficient_eq_zero F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hn R h hB ht hm f
      s hs,mul_zero]
  · simp

end Feit.SourceUnequalNewtonCoordinateSumR6
