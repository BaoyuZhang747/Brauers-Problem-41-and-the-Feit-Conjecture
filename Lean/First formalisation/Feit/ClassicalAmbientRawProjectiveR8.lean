import Feit.ClassicalAmbientRawActionR8
import Feit.ProjectiveRawWordMultiplicityR8

/-! Exact actual quotient action square for the SAME ambient BlockDatum.
Only the constructed rational-group restrictions are compared; no published
column, series or cross-datum identification is asserted or assumed. -/
noncomputable section
namespace Feit.ClassicalAmbientRawProjectiveR8
open Matrix ClassicalBlockRationalDLInterfaceR7
open ProjectiveRawWordMultiplicityR8 ProjectiveMatrixFrobeniusR7

theorem raw_eq_action (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
    (b : Bool) (sigma : L≃+*L) : raw I L b sigma=action I L 1 b sigma := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  rw [raw_mk,action_mk]
  congr 1
  cases b <;> apply Units.ext <;> rfl

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) (D : BlockDatum F L) (b : Bool) (f : L≃+*L)
  (k : ℕ) (hf : ∀z : L,f z=z^(p^k))

theorem dual_val (x : rationalDual F L D false) :
    (ClassicalAmbientRawActionR8.dualAction F L p D b f k hf x).val=
      raw (Fin D.n) L b f x.val :=
  (ClassicalAmbientRawActionR8.dual_square F L p D b f k hf x).trans
    (congrArg (fun A : MulAut (ProjGenLinGroup (Fin D.n) L) => A x.val)
      (raw_eq_action (Fin D.n) L b f).symm)

theorem dual_symm_val (x : rationalDual F L D false) :
    ((ClassicalAmbientRawActionR8.dualAction F L p D b f k hf).symm x).val=
      (raw (Fin D.n) L b f).symm x.val := by
  have h := (dual_val F L p D b f k hf
    ((ClassicalAmbientRawActionR8.dualAction F L p D b f k hf).symm x)).symm
  have he : raw (Fin D.n) L b f
      ((ClassicalAmbientRawActionR8.dualAction F L p D b f k hf).symm x).val=x.val :=
    h.trans (congrArg Subtype.val
      ((ClassicalAmbientRawActionR8.dualAction F L p D b f k hf).apply_symm_apply x))
  apply (raw (Fin D.n) L b f).injective
  exact he.trans ((raw (Fin D.n) L b f).apply_symm_apply x.val).symm

theorem inverse_conjugacy_val (s x : rationalDual F L D false)
    (he : x*s*x⁻¹=(ClassicalAmbientRawActionR8.dualAction F L p D b f k hf).symm s) :
    x.val*s.val*x.val⁻¹=(raw (Fin D.n) L b f).symm s.val :=
  (congrArg Subtype.val he).trans (dual_symm_val F L p D b f k hf s)

end Feit.ClassicalAmbientRawProjectiveR8
