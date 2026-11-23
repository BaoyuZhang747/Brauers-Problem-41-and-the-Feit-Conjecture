import Feit.CyclicLatticeCokernelR8

/-! Coordinate-zero inclusion on the adjoint integral cokernel. The opposite
shift and the first return use the reversed order of composition. A literal
telescoping vector proves relation descent without an inverse integral arrow. -/
noncomputable section
namespace Feit.CyclicOppositeCokernelR8
variable (M : Type*) [AddCommGroup M]
variable (A : ℕ → M →+ M) (wrap : M →+ M)

def pushPrefix : ℕ → M →+ M
  | 0 => AddMonoidHom.id M
  | i+1 => (A i).comp (pushPrefix i)

def shift (r : ℕ) : (Fin (r+1) → M) →+ (Fin (r+1) → M) where
  toFun y := Fin.cases (wrap (y (Fin.last r))) (fun i => A i.val (y i.castSucc))
  map_zero' := by ext i; cases i using Fin.cases <;> simp
  map_add' x y := by ext i; cases i using Fin.cases <;> simp

@[simp] theorem shift_zero (r : ℕ) (y : Fin (r+1) → M) :
    shift M A wrap r y 0=wrap (y (Fin.last r)) := rfl
@[simp] theorem shift_succ (r : ℕ) (y : Fin (r+1) → M) (i : Fin r) :
    shift M A wrap r y i.succ=A i.val (y i.castSucc) := rfl

def difference (r : ℕ) : (Fin (r+1) → M) →+ (Fin (r+1) → M) :=
  shift M A wrap r-AddMonoidHom.id _
def firstReturn (r : ℕ) : M →+ M := wrap.comp (pushPrefix M A r)
def returnDifference (r : ℕ) : M →+ M := firstReturn M A wrap r-AddMonoidHom.id _

def diagonal (r : ℕ) : M →+ (Fin (r+1) → M) where
  toFun y i := pushPrefix M A i.val y
  map_zero' := by ext i; exact map_zero _
  map_add' x y := by ext i; exact map_add _ x y

theorem difference_diagonal (r : ℕ) (y : M) :
    difference M A wrap r (diagonal M A r y)=
      CyclicLatticeCokernelR8.insert M r 0 (returnDifference M A wrap r y) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [difference,diagonal,pushPrefix,returnDifference,firstReturn,
      CyclicLatticeCokernelR8.insert]
  | succ i =>
    simp [difference,diagonal,pushPrefix,CyclicLatticeCokernelR8.insert,
      Pi.single_apply,Fin.succ_ne_zero]

abbrev originalCokernel (r : ℕ) := M ⧸ (returnDifference M A wrap r).range
abbrev cyclicCokernel (r : ℕ) := (Fin (r+1) → M) ⧸ (difference M A wrap r).range

def coordinateZero (r : ℕ) : originalCokernel M A wrap r →+ cyclicCokernel M A wrap r :=
  QuotientAddGroup.map _ _ (CyclicLatticeCokernelR8.insert M r 0) (by
    rintro _ ⟨y,rfl⟩
    exact ⟨diagonal M A r y,difference_diagonal M A wrap r y⟩)

theorem coordinateZero_mk (r : ℕ) (y : M) :
    coordinateZero M A wrap r (QuotientAddGroup.mk' (returnDifference M A wrap r).range y)=
      QuotientAddGroup.mk' (difference M A wrap r).range
        (CyclicLatticeCokernelR8.insert M r 0 y) := rfl

theorem coordinateZero_relation (r : ℕ) (y : M) :
    QuotientAddGroup.mk' (difference M A wrap r).range
      (CyclicLatticeCokernelR8.insert M r 0 (returnDifference M A wrap r y))=0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨diagonal M A r y,difference_diagonal M A wrap r y⟩

end Feit.CyclicOppositeCokernelR8
