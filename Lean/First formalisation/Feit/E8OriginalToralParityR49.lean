import Feit.E8OriginalToralSourceR49

/-! In the original toral branch the connected centralizer root system is
a subsystem of E8, hence simply laced. Its actual off-diagonal Coxeter
entries are 2 or 3, excluding a G2 component. The prescribed-field G2 parity
condition is therefore vacuous for every SAME parameter family. No parity
conclusion is supplied as a source input and no root theory is reconstructed.
-/
set_option Elab.async false
namespace Feit.E8OriginalToralParityR49
open HeckePrescribedSplittingInputR28 E8OriginalToralSourceR49

theorem simply_laced_parameter_parity {S : Type*}
    (matrix : CoxeterMatrix S) (a : S → ℕ)
    (hsimply : ∀ i j, i ≠ j → matrix i j = 2 ∨ matrix i j = 3) :
    G2ParameterParity matrix a := by
  intro e he
  have hne : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
  have hentry := hsimply (e 0) (e 1) hne
  have h6 : matrix (e 0) (e 1) = 6 := by
    have h := he.1 (0 : Fin 2) (1 : Fin 2)
    have hG2 : CoxeterMatrix.G₂ (0 : Fin 2) (1 : Fin 2) = 6 := by decide
    exact h.trans hG2
  exfalso
  rcases hentry with h | h <;> omega

/-- The exact same simple-generator dictionary transports the E8-subsystem
entry condition to the native HC matrix and derives its actual parity. -/
theorem original_toral_parameter_parity
    {H L Parameter S S' W : Type*} [Group H] [Group L] [Finite L] [Group W]
    {matrix : CoxeterMatrix S}
    (action : H →* MulAut L) (lambda : Irr L)
    (D : Source (Parameter := Parameter) action lambda)
    (cs : CoxeterSystem matrix W)
    (C : CentralizerCoxeterDictionary (S' := S') action lambda D cs)
    (a : S → ℕ)
    (hsimply : ∀ i j, i ≠ j → C.matrix i j = 2 ∨ C.matrix i j = 3) :
    G2ParameterParity matrix a := by
  apply simply_laced_parameter_parity matrix a
  intro i j hij
  rw [C.entries]
  exact hsimply (C.index i) (C.index j) (fun h => hij (C.index.injective h))

#check simply_laced_parameter_parity
#check original_toral_parameter_parity
end Feit.E8OriginalToralParityR49
