import Feit.ConductorWidthUnitaryVNorm
import Feit.ConductorWidthUnitaryTransitive
import Feit.ConductorWidthUnitaryReverseEquiv

/-! Transfer of the explicitly proved isotropic transitivity to the original
identity-Gram GU3 action. The change of Hermitian form is constructed. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg

variable (q : ℕ) [Fact q.Prime]

theorem formUnit_value (v : NaturalSpace q) :
    hermitianValue q ((formUnit q).val.mulVec v) = standardValue q v := by
  have hv (x : NaturalSpace q) : hermitianValue q x =
      dotProduct (fun i => frob q (x i)) ((gramUnit q).val.mulVec x) := by
    simp [hermitianValue, gramUnit, reversingGram, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, -QuadraticFiniteFieldTraceOneR2.sigma_apply]
  rw [hv]
  have hm : (fun i => frob q ((formUnit q).val.mulVec v i)) =
      ((formUnit q).val.map (frob q)).mulVec (fun i => frob q (v i)) := by
    funext i
    exact RingHom.map_mulVec (frob q).toRingHom _ _ i
  rw [hm, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, formUnit_gram, Matrix.one_mulVec]
  rfl

theorem formUnit_mulVec_injective : Function.Injective ((formUnit q).val.mulVec) := by
  intro v w he
  have h := congrArg (fun x => (formUnit q).inv.mulVec x) he
  simpa only [Matrix.mulVec_mulVec, (formUnit q).inv_val, Matrix.one_mulVec] using h

def toIsotropic (v : NaturalSpace q) (hv : v ≠ 0) (hn : standardValue q v = 0) :
    IsotropicVector q :=
  ⟨(formUnit q).val.mulVec v, by
    constructor
    · intro h
      exact hv (formUnit_mulVec_injective q (by simpa using h))
    · rw [formUnit_value, hn]⟩

theorem exists_zero_norm_transporter (hq : Admissible q) (v w : NaturalSpace q)
    (hv : v ≠ 0) (hw : w ≠ 0) (hnv : standardValue q v = 0) (hnw : standardValue q w = 0) :
    ∃ g : GU3 q, operator q g v = w := by
  obtain ⟨a, ha⟩ := exists_isotropic_transporter q hq (toIsotropic q v hv hnv)
  obtain ⟨b, hb⟩ := exists_isotropic_transporter q hq (toIsotropic q w hw hnw)
  let h : reversingSU3 q := b * a⁻¹
  have hh : h • toIsotropic q v hv hnv = toIsotropic q w hw hnw := by
    rw [← ha]
    simpa only [h, mul_smul, inv_smul_smul] using hb
  have hx : h.val.val.mulVec ((formUnit q).val.mulVec v) = (formUnit q).val.mulVec w :=
    congrArg Subtype.val hh
  refine ⟨reversingUnitaryEquiv q (reversingToGU q h), ?_⟩
  change ((formUnit q).inv * h.val.val * (formUnit q).val).mulVec v = w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_mulVec, (formUnit q).inv_val, Matrix.one_mulVec]

end Feit.ConductorWidthUnitary
