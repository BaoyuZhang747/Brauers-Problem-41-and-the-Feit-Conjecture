import Feit.PositiveStringPartitionR3
import Feit.PartitionShapeEquivalenceR3

/-! A positive-power monomial determines an actual Young diagram by sorting
its repeated positive indices. Its literal row product is the original
monomial, and its cardinal is the weighted monomial degree. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FinitePowerMonomialPartitionR8
open PartitionJordanStringsR3

variable (D : ℕ) (m : Fin D → ℕ)

abbrev Index := (i : Fin D) × Fin (m i)

def indexEquiv : Index D m ≃ Fin (Fintype.card (Index D m)) :=
  Fintype.equivFin _

def strings (i : Fin (Fintype.card (Index D m))) : ℕ :=
  ((indexEquiv D m).symm i).1.val + 1

theorem strings_pos (i : Fin (Fintype.card (Index D m))) :
    0 < strings D m i := Nat.succ_pos _

def diagram : YoungDiagram := PositiveStringPartitionR3.diagram (strings D m)

def rowEquiv : Row (diagram D m) ≃ Index D m :=
  (PositiveStringPartitionR3.rowEquiv (strings D m) (strings_pos D m)).trans
    (indexEquiv D m).symm

theorem row_length (i : Row (diagram D m)) :
    lengths (diagram D m) i = (rowEquiv D m i).1.val + 1 :=
  PositiveStringPartitionR3.row_length (strings D m) (strings_pos D m) i

theorem diagram_card : (diagram D m).card = ∑ i : Fin D, m i * (i.val+1) := by
  rw [← sum_lengths]
  simp_rw [row_length]
  rw [Equiv.sum_comp (rowEquiv D m) (fun i : Index D m => i.1.val+1)]
  simp only [Index, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

def partition (d : ℕ) (hd : (∑ i : Fin D, m i * (i.val+1)) = d) : PartitionOf d :=
  ⟨diagram D m, (diagram_card D m).trans hd⟩

theorem row_product {A : Type*} [CommMonoid A] (P : ℕ → A) :
    (∏ i : Row (diagram D m), P (lengths (diagram D m) i)) =
      ∏ i : Fin D, P (i.val+1) ^ m i := by
  simp_rw [row_length]
  rw [Equiv.prod_comp (rowEquiv D m) (fun i : Index D m => P (i.1.val+1))]
  simp only [Index, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem partition_product (d : ℕ) (hd : (∑ i : Fin D, m i * (i.val+1)) = d)
    {A : Type*} [CommMonoid A] (P : ℕ → A) :
    (∏ i : Row (partition D m d hd).val,
      P (lengths (partition D m d hd).val i)) =
      ∏ i : Fin D, P (i.val+1) ^ m i := row_product D m P

end Feit.FinitePowerMonomialPartitionR8
