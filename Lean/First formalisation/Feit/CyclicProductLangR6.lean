import Feit.SkewLeviActionRotation
import Feit.LangFixedTransporterR3

/-! Explicit Lang reconstruction on a cyclic product. The literal action is
right cyclic shift followed by the same automorphism on every coordinate.
A Lang solution for phi^r closes a noncommutative recurrence; no algebraic
geometry, connectedness or additional Lang input is asserted. -/

noncomputable section
namespace Feit.CyclicProductLangR6

variable {G : Type*} [Group G] (φ : MulAut G)

/-- Noncommutative reconstruction from a seed and the original ordered targets. -/
def reconstruct (a : ℕ → G) (b : G) : ℕ → G
  | 0 => b
  | i+1 => φ (reconstruct a b i)*(a i)⁻¹

theorem reconstruct_formula (a : ℕ → G) (b : G) (i : ℕ) :
    reconstruct φ a b i=(φ^i) b*reconstruct φ a 1 i := by
  induction i with
  | zero => simp [reconstruct]
  | succ i ih =>
    rw [reconstruct,ih,map_mul,reconstruct,pow_succ']
    change φ ((φ^i) b)*φ (reconstruct φ a 1 i)*(a i)⁻¹=
      φ ((φ^i) b)*(φ (reconstruct φ a 1 i)*(a i)⁻¹)
    exact mul_assoc _ _ _

/-- The exact ordered target of the single phi^r Lang equation. -/
def cycleTarget (a : ℕ → G) (r : ℕ) : G := (reconstruct φ a 1 r)⁻¹

theorem reconstruct_closed (a : ℕ → G) (r : ℕ) (b : G)
    (hb : b⁻¹*(φ^r) b=cycleTarget φ a r) : reconstruct φ a b r=b := by
  have hp := congrArg (fun c : G => b*c) hb
  simp only [mul_inv_cancel_left] at hp
  rw [reconstruct_formula,hp,cycleTarget]
  simp only [inv_mul_cancel_right]

def diagonalAction (r : ℕ) : MulAut (Fin r → G) where
  toFun x i := φ (x i)
  invFun x i := φ.symm (x i)
  left_inv x := by funext i;exact φ.symm_apply_apply (x i)
  right_inv x := by funext i;exact φ.apply_symm_apply (x i)
  map_mul' x y := by funext i;exact map_mul φ (x i) (y i)

/-- On r+1 coordinates this reuses the original literal inverse rotation. -/
def successorAction (r : ℕ) : MulAut (Fin (r+1) → G) :=
  (diagonalAction φ (r+1)).trans (SkewLeviActionRotation.rotation r (1 : MulAut G)).symm

theorem successorAction_zero (r : ℕ) (x : Fin (r+1) → G) :
    successorAction φ r x 0=φ (x (Fin.last r)) := rfl

theorem successorAction_succ (r : ℕ) (x : Fin (r+1) → G) (i : Fin r) :
    successorAction φ r x i.succ=φ (x i.castSucc) := rfl

theorem successorAction_skewF (r : ℕ) (x : Fin (r+1) → G) :
    successorAction φ r x=SkewFixedPoints.skewF r 1 φ.toMonoidHom x := rfl

/-- The zero-length convention is harmless; surjectivity below uses r>0. -/
def cyclicAction : (r : ℕ) → MulAut (Fin r → G)
  | 0 => 1
  | r+1 => successorAction φ r

/-- Extend the finite target only to permit a literal natural-number recurrence. -/
def targetSequence (r : ℕ) (a : Fin r → G) (i : ℕ) : G :=
  if h:i<r then a ⟨i,h⟩ else 1

theorem targetSequence_at (r : ℕ) (a : Fin r → G) (i : Fin r) :
    targetSequence r a i.val=a i := by simp [targetSequence,i.isLt]

def solutionTuple (r : ℕ) (a : Fin r → G) (b : G) : Fin r → G :=
  fun i => reconstruct φ (targetSequence r a) b (i.val+1)

theorem solutionTuple_equation (r : ℕ) (a : Fin (r+1) → G) (b : G)
    (hb : reconstruct φ (targetSequence (r+1) a) b (r+1)=b) :
    (solutionTuple φ (r+1) a b)⁻¹*
      successorAction φ r (solutionTuple φ (r+1) a b)=a := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change (reconstruct φ (targetSequence (r+1) a) b 1)⁻¹*
      φ (reconstruct φ (targetSequence (r+1) a) b (r+1))=a 0
    rw [hb]
    have ht : targetSequence (r+1) a 0=a 0 := targetSequence_at (r+1) a 0
    simp only [reconstruct,ht,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  | succ i =>
    change (reconstruct φ (targetSequence (r+1) a) b (i.val+1+1))⁻¹*
      φ (reconstruct φ (targetSequence (r+1) a) b (i.val+1))=a i.succ
    have ht : targetSequence (r+1) a (i.val+1)=a i.succ :=
      targetSequence_at (r+1) a i.succ
    rw [reconstruct,ht]
    simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

theorem solutionTuple_of_lang (r : ℕ) (a : Fin (r+1) → G) (b : G)
    (hb : b⁻¹*(φ^(r+1)) b=cycleTarget φ (targetSequence (r+1) a) (r+1)) :
    (solutionTuple φ (r+1) a b)⁻¹*
      successorAction φ r (solutionTuple φ (r+1) a b)=a :=
  solutionTuple_equation φ r a b
    (reconstruct_closed φ (targetSequence (r+1) a) (r+1) b hb)

theorem successor_lang_surjective (r : ℕ)
    (hLang : Function.Surjective (fun b : G => b⁻¹*(φ^(r+1)) b)) :
    Function.Surjective (fun x : Fin (r+1) → G => x⁻¹*successorAction φ r x) := by
  intro a
  obtain ⟨b,hb⟩ := hLang (cycleTarget φ (targetSequence (r+1) a) (r+1))
  exact ⟨solutionTuple φ (r+1) a b,solutionTuple_of_lang φ r a b hb⟩

theorem lang_surjective (r : ℕ) (hr : 0<r)
    (hLang : Function.Surjective (fun b : G => b⁻¹*(φ^r) b)) :
    Function.Surjective (fun x : Fin r → G => x⁻¹*cyclicAction φ r x) := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r => exact successor_lang_surjective φ r hLang

end Feit.CyclicProductLangR6
