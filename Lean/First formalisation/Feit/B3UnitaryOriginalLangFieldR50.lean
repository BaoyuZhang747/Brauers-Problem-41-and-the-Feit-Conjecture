import Feit.B3UnitaryOriginalGeometryR50

/-! Exact positive-field transport for the original GU3 twisted model.
The source supplies a Lang witness c with c^-1 F_q(c)=r. The field
automorphism on the twisted model is the transported original F_p,
not the uncorrected entrywise F_p. Its f-th power is Int(r)F_q.
Only the actual Lang witness and original coefficient action are inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOriginalLangFieldR50

variable {D : Type*} [Group D]

def corrected (phi : MulAut D) (c : D) : MulAut D :=
  MulAut.conj (MulAut.conj c).symm phi

theorem corrected_apply (phi : MulAut D) (c x : D) :
    corrected phi c x=(c⁻¹*phi c)*phi x*(c⁻¹*phi c)⁻¹ := by
  change c⁻¹*phi (c*x*c⁻¹)*c=(c⁻¹*phi c)*phi x*(c⁻¹*phi c)⁻¹
  simp only [map_mul,map_inv,mul_inv_rev,inv_inv]
  group

theorem corrected_pow (phi : MulAut D) (c : D) (f : ℕ) :
    (corrected phi c)^f=corrected (phi^f) c :=
  (map_pow (MulAut.conj (MulAut.conj c).symm) phi f).symm

theorem original_transport_square (phi : MulAut D) (c x : D) :
    c*(corrected phi c x)*c⁻¹=phi (c*x*c⁻¹) := by
  change (MulAut.conj c) ((MulAut.conj c).symm (phi ((MulAut.conj c) x)))=
    phi ((MulAut.conj c) x)
  exact (MulAut.conj c).apply_symm_apply _

theorem original_corrected_period (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) :
    (corrected phi c)^f=MulAut.conj r*(phi^f) := by
  rw [corrected_pow]
  apply MulEquiv.ext
  intro x
  rw [corrected_apply,hLang]
  rfl

theorem original_fixed_transport (phi : MulAut D) (c r : D) (f : ℕ)
    (hLang : c⁻¹*(phi^f) c=r) (x : D) :
    (MulAut.conj r*(phi^f)) x=x ↔
      (phi^f) (c*x*c⁻¹)=c*x*c⁻¹ := by
  rw [←original_corrected_period phi c r f hLang,corrected_pow]
  constructor
  · intro hx
    exact (original_transport_square (phi^f) c x).symm.trans
      (congrArg (fun y => c*y*c⁻¹) hx)
  · intro hx
    apply (MulAut.conj c).injective
    exact (original_transport_square (phi^f) c x).trans hx

set_option pp.maxSteps 20000 in
#check corrected
set_option pp.maxSteps 20000 in
#check original_transport_square
set_option pp.maxSteps 20000 in
#check original_corrected_period
set_option pp.maxSteps 20000 in
#check original_fixed_transport
end Feit.B3UnitaryOriginalLangFieldR50
