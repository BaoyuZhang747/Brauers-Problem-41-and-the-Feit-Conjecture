import Feit.LangFixedTransporterR3
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-! A centralizer Lang solution corrects an actual algebraic transporter
between two inner forms of the same automorphism. The original target and
both Frobenius matrices are retained, and the corrected transporter obeys
an exact full-group intertwining equation, not only projective fixedness. -/
noncomputable section
namespace Feit.RationalConjugatorCorrectionR8
variable {G : Type*} [Group G] (A : MulAut G) (P Q k s : G)
  (hs : P*A s*P⁻¹=s)
  (hk : Q*A (k*s*k⁻¹)*Q⁻¹=k*s*k⁻¹)

include hs hk in
theorem discrepancy_mem : k⁻¹*Q*A k*P⁻¹∈Subgroup.centralizer {s} := by
  have hsp : P⁻¹*s*P=A s := by
    calc
      _=P⁻¹*(P*A s*P⁻¹)*P := by rw [hs]
      _=A s := by group
  have hc : (k⁻¹*Q*A k*P⁻¹)*s*(k⁻¹*Q*A k*P⁻¹)⁻¹=s := by
    calc
      _=k⁻¹*Q*A k*(P⁻¹*s*P)*(A k)⁻¹*Q⁻¹*k := by group
      _=k⁻¹*(Q*A (k*s*k⁻¹)*Q⁻¹)*k := by
        rw [hsp,map_mul,map_mul,map_inv]
        group
      _=s := by rw [hk]; group
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (mul_inv_eq_iff_eq_mul).mp hc

include hs hk in
theorem exists_corrected
    (hLang : ∀a:G,a∈Subgroup.centralizer {s} →
      ∃x:G,x∈Subgroup.centralizer {s} ∧ x⁻¹*(P*A x*P⁻¹)=a) :
    ∃k' : G,k'*s*k'⁻¹=k*s*k⁻¹ ∧ Q*A k'=k'*P := by
  obtain ⟨x,hx,hLangx⟩ := hLang (k⁻¹*Q*A k*P⁻¹) (discrepancy_mem A P Q k s hs hk)
  have hxcomm := Subgroup.mem_centralizer_singleton_iff.mp hx
  have hxs : x⁻¹*s*x=s := by
    calc
      _=x⁻¹*(x*s) := by rw [hxcomm]; group
      _=s := by group
  have hstep : Q*A k=k*x⁻¹*P*A x := by
    calc
      _=k*(k⁻¹*Q*A k*P⁻¹)*P := by group
      _=k*(x⁻¹*(P*A x*P⁻¹))*P := by rw [hLangx]
      _=k*x⁻¹*P*A x := by group
  refine ⟨k*x⁻¹,?_,?_⟩
  · calc
      _=k*(x⁻¹*s*x)*k⁻¹ := by group
      _=k*s*k⁻¹ := by rw [hxs]
  · rw [map_mul,map_inv,←mul_assoc,hstep]
    group

theorem conjugation_equivariant (k' : G) (h : Q*A k'=k'*P) (x:G) :
    Q*A (k'*x*k'⁻¹)*Q⁻¹=k'*(P*A x*P⁻¹)*k'⁻¹ := by
  rw [map_mul,map_mul,map_inv]
  have hi := congrArg Inv.inv h
  calc
    _=(Q*A k')*A x*((A k')⁻¹*Q⁻¹) := by group
    _=(k'*P)*A x*(P⁻¹*k'⁻¹) := by rw [h]; simpa only [mul_inv_rev] using congrArg (fun z:G => (k'*P)*A x*z) hi
    _=_ := by group

end Feit.RationalConjugatorCorrectionR8
