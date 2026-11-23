import Feit.CyclicProductLangR6

/-! Explicit Lang reconstruction on a cyclic product with a genuine wrap
holonomy. No commutation between the two automorphisms is assumed. The single
terminal Lang equation is for psi after phi^r, and the reconstructed tuple
retains every original noncommutative target coordinate. -/

noncomputable section
namespace Feit.SkewCyclicProductLangR6

open CyclicProductLangR6

variable {G : Type*} [Group G] (φ ψ : MulAut G)

/-- The holonomy is applied after the last ordinary transition. -/
def successorAction (r : ℕ) : MulAut (Fin (r+1) → G) :=
  (diagonalAction φ (r+1)).trans
    (SkewLeviActionRotation.rotation r ψ.symm).symm

theorem successorAction_zero (r : ℕ) (x : Fin (r+1) → G) :
    successorAction φ ψ r x 0=ψ (φ (x (Fin.last r))) := rfl

theorem successorAction_succ (r : ℕ) (x : Fin (r+1) → G) (i : Fin r) :
    successorAction φ ψ r x i.succ=φ (x i.castSucc) := rfl

theorem successorAction_skewF (r : ℕ) (x : Fin (r+1) → G) :
    successorAction φ ψ r x=SkewFixedPoints.skewF r ψ.symm φ.toMonoidHom x := rfl

/-- Zero coordinates have the identity action; the Lang theorem uses r>0. -/
def skewCyclicAction : (r : ℕ) → MulAut (Fin r → G)
  | 0 => 1
  | r+1 => successorAction φ ψ r

/-- The actual terminal automorphism, with holonomy after the cycle power. -/
def terminalAction (r : ℕ) : MulAut G := (φ^r).trans ψ

/-- Interior targets start at coordinate one, leaving coordinate zero for wrap. -/
def tailTargets (r : ℕ) (a : Fin (r+1) → G) (i : ℕ) : G :=
  targetSequence (r+1) a (i+1)

theorem tailTargets_at (r : ℕ) (a : Fin (r+1) → G) (i : Fin r) :
    tailTargets r a i.val=a i.succ :=
  targetSequence_at (r+1) a i.succ

/-- The ordered norm entering the wrap equation. -/
def wrapNorm (r : ℕ) (a : Fin (r+1) → G) : G :=
  ψ (φ (reconstruct φ (tailTargets r a) 1 r))

/-- The exact right-hand side of the single terminal Lang equation. -/
def cycleTarget (r : ℕ) (a : Fin (r+1) → G) : G :=
  a 0*(wrapNorm φ ψ r a)⁻¹

/-- The seed is the actual zeroth coordinate, so holonomy is not conjugated. -/
def solutionTuple (r : ℕ) (a : Fin (r+1) → G) (b : G) : Fin (r+1) → G :=
  fun i => reconstruct φ (tailTargets r a) b i.val

theorem solutionTuple_zero (r : ℕ) (a : Fin (r+1) → G) (b : G) :
    solutionTuple φ r a b 0=b := rfl

theorem solutionTuple_succ (r : ℕ) (a : Fin (r+1) → G) (b : G) (i : Fin r) :
    solutionTuple φ r a b i.succ=φ (solutionTuple φ r a b i.castSucc)*(a i.succ)⁻¹ := by
  change reconstruct φ (tailTargets r a) b (i.val+1)=_
  rw [reconstruct,tailTargets_at]
  rfl

theorem wrap_formula (r : ℕ) (a : Fin (r+1) → G) (b : G) :
    ψ (φ (solutionTuple φ r a b (Fin.last r)))=
      terminalAction φ ψ (r+1) b*wrapNorm φ ψ r a := by
  change ψ (φ (reconstruct φ (tailTargets r a) b r))=_
  rw [reconstruct_formula,map_mul,map_mul]
  change ψ (φ ((φ^r) b))*wrapNorm φ ψ r a=
    ψ ((φ^(r+1)) b)*wrapNorm φ ψ r a
  rw [pow_succ']
  rfl

theorem solutionTuple_of_lang (r : ℕ) (a : Fin (r+1) → G) (b : G)
    (hb : b⁻¹*terminalAction φ ψ (r+1) b=cycleTarget φ ψ r a) :
    (solutionTuple φ r a b)⁻¹*
      successorAction φ ψ r (solutionTuple φ r a b)=a := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change (solutionTuple φ r a b 0)⁻¹*
      ψ (φ (solutionTuple φ r a b (Fin.last r)))=a 0
    rw [solutionTuple_zero,wrap_formula,← mul_assoc,hb,cycleTarget]
    exact inv_mul_cancel_right _ _
  | succ i =>
    change (solutionTuple φ r a b i.succ)⁻¹*
      φ (solutionTuple φ r a b i.castSucc)=a i.succ
    rw [solutionTuple_succ]
    simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

theorem successor_lang_surjective (r : ℕ)
    (hLang : Function.Surjective (fun b : G => b⁻¹*terminalAction φ ψ (r+1) b)) :
    Function.Surjective (fun x : Fin (r+1) → G => x⁻¹*successorAction φ ψ r x) := by
  intro a
  obtain ⟨b,hb⟩ := hLang (cycleTarget φ ψ r a)
  exact ⟨solutionTuple φ r a b,solutionTuple_of_lang φ ψ r a b hb⟩

theorem lang_surjective (r : ℕ) (hr : 0<r)
    (hLang : Function.Surjective (fun b : G => b⁻¹*terminalAction φ ψ r b)) :
    Function.Surjective (fun x : Fin r → G => x⁻¹*skewCyclicAction φ ψ r x) := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r => exact successor_lang_surjective φ ψ r hLang

end Feit.SkewCyclicProductLangR6
