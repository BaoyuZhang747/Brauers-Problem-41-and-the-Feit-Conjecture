import Feit.EvenDTrialityA2CocharactersR43
import Mathlib.Data.Fintype.Perm

/-! Finite certificates for the original balanced A1^4 frame. Indices here
are zero based. Factor permutations are not asserted to be permutations of
the four ambient coordinate vectors. Rational groups, Frobenius, cocharacters
as algebraic morphisms, and character induction are separate applications. -/
namespace Feit.D4BalancedOriginalFiniteR53
open scoped Matrix BigOperators

abbrev Label := Fin 4 → Bool
abbrev Vector := Fin 4 → ℤ

def alpha : Fin 4 → Vector :=
  ![![1, -1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 1, 1]]

def size (l : Label) : ℕ := (Finset.univ.filter fun i => l i = true).card

/-- Identity, double transposition, transposition, and a four-cycle. -/
def cycleMap : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![1, 0, 2, 3], ![1, 2, 3, 0]]

/-- The four distinct double-transposition factor maps, including identity. -/
def kleinMap : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

def fixedCount (p : Fin 4 → Fin 4) : ℕ :=
  Fintype.card {l : Label // ∀ i, l (p i) = l i}

def stabilizerCount (l : Label) : ℕ :=
  Fintype.card {v : Fin 4 // ∀ i, l (kleinMap v i) = l i}

/-- For sizes one and three, select the index with the minority Boolean value. -/
def exceptionalIndex (l : Label) : Fin 4 :=
  if l 0 = (size l == 1) then 0 else
  if l 1 = (size l == 1) then 1 else
  if l 2 = (size l == 1) then 2 else 3

/-- Twice the coefficients in the alpha frame; uniform labels use all ones. -/
def weight (l : Label) (i : Fin 4) : ℤ :=
  if size l = 0 ∨ size l = 4 then 1 else
  if size l = 3 then (if l i then 0 else 2) else (if l i then 2 else 0)

def mu (l : Label) : Vector :=
  if size l = 0 ∨ size l = 4 then ![1, 0, 1, 0] else
  if size l = 1 ∨ size l = 3 then alpha (exceptionalIndex l) else
  fun j => ∑ i, if l i then alpha i j else 0

def removed (l : Label) (i : Fin 4) : Prop :=
  if size l = 0 ∨ size l = 4 then True else
  if size l = 1 ∨ size l = 3 then i = exceptionalIndex l else l i = true

instance (l : Label) (i : Fin 4) : Decidable (removed l i) := by
  unfold removed
  infer_instance

theorem cycle_maps_bijective (v : Fin 4) : Function.Bijective (cycleMap v) := by
  revert v
  decide

theorem klein_maps_distinct : Function.Injective kleinMap := by decide

theorem klein_maps_bijective (v : Fin 4) : Function.Bijective (kleinMap v) := by
  revert v
  decide

theorem fixed_label_counts :
    fixedCount (cycleMap 0) = 16 ∧ fixedCount (cycleMap 1) = 4 ∧
    fixedCount (cycleMap 2) = 8 ∧ fixedCount (cycleMap 3) = 2 := by decide

theorem klein_stabilizer_count (l : Label) :
    stabilizerCount l =
      if size l = 0 ∨ size l = 4 then 4 else if size l = 2 then 2 else 1 := by
  revert l
  decide

theorem exceptional_index (l : Label) (h : size l = 1 ∨ size l = 3) :
    ∀ i, (l i = (size l == 1)) ↔ i = exceptionalIndex l := by
  revert l
  decide

theorem sparse_frame (l : Label) (j : Fin 4) :
    2 * mu l j = ∑ i, weight l i * alpha i j := by
  revert l j
  decide

theorem sparse_root_lattice (l : Label) : (∑ j, mu l j) % 2 = 0 := by
  revert l
  decide

theorem sparse_nonzero (l : Label) : mu l ≠ 0 := by
  revert l
  decide

theorem sparse_norm (l : Label) :
    EvenDTrialityA2CocharactersR43.pairing (mu l) (mu l) =
      if size l = 2 then 4 else 2 := by
  revert l
  decide

theorem sparse_pairing (l : Label) (i : Fin 4) :
    EvenDTrialityA2CocharactersR43.pairing (alpha i) (mu l) = weight l i := by
  revert l i
  decide

theorem removed_pairings (l : Label) (i : Fin 4) :
    (0 < EvenDTrialityA2CocharactersR43.pairing (alpha i) (mu l) ↔ removed l i) ∧
    (EvenDTrialityA2CocharactersR43.pairing (alpha i) (mu l) = 0 ↔ ¬ removed l i) := by
  revert l i
  decide

/-- Exact factor-label stabilizers preserve the sparse frame coefficients. -/
theorem coefficients_fixed (l : Label) (p : Equiv.Perm (Fin 4))
    (hp : ∀ i, l (p i) = l i) (i : Fin 4) : weight l (p i) = weight l i := by
  simp only [weight, hp i]

end Feit.D4BalancedOriginalFiniteR53
