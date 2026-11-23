import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The inverse image of the full centralizer in the actual projective
general linear group has a unique scalar multiplier. Its kernel is exactly
the ordinary matrix centralizer. No connectedness or algebraic-torus claim
is inferred from this pointwise group structure. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FullProjectiveCentralizerR6
open Matrix

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]

def fullCentralizer (s : GeneralLinearGroup I K) : Subgroup (GeneralLinearGroup I K) :=
  (Subgroup.centralizer {ProjGenLinGroup.mk s}).comap ProjGenLinGroup.mk

theorem mem_fullCentralizer_iff (s g : GeneralLinearGroup I K) :
    g∈fullCentralizer K I s ↔
      ∃ z : Kˣ, g*s=GeneralLinearGroup.scalar I z*s*g := by
  change ProjGenLinGroup.mk g∈Subgroup.centralizer {ProjGenLinGroup.mk s} ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff,← map_mul,← map_mul,eq_comm,
    ProjGenLinGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    calc
      g*s=(s*g)*GeneralLinearGroup.scalar I z := hz.symm
      _ = GeneralLinearGroup.scalar I z*(s*g) := (GeneralLinearGroup.scalar_commute z (s*g)).symm
      _ = _ := (mul_assoc _ _ _).symm
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [mul_assoc,GeneralLinearGroup.scalar_commute z (s*g)] at hz
    exact hz.symm

variable [Nonempty I]

theorem scalar_injective : Function.Injective (GeneralLinearGroup.scalar I : Kˣ→*GeneralLinearGroup I K) := by
  intro a b he
  obtain ⟨i⟩ := ‹Nonempty I›
  apply Units.ext
  have h := congrArg (fun g : GeneralLinearGroup I K => g.val i i) he
  simpa only [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply_eq] using h

theorem multiplier_unique (s g : GeneralLinearGroup I K) (a b : Kˣ)
    (ha : g*s=GeneralLinearGroup.scalar I a*s*g)
    (hb : g*s=GeneralLinearGroup.scalar I b*s*g) : a=b := by
  apply scalar_injective K I
  apply mul_right_cancel (b := s*g)
  simpa only [mul_assoc] using ha.symm.trans hb

def multiplier (s : GeneralLinearGroup I K) (g : fullCentralizer K I s) : Kˣ :=
  Classical.choose ((mem_fullCentralizer_iff K I s g.val).mp g.property)

omit [Nonempty I] in
theorem multiplier_spec (s : GeneralLinearGroup I K) (g : fullCentralizer K I s) :
    g.val*s=GeneralLinearGroup.scalar I (multiplier K I s g)*s*g.val :=
  Classical.choose_spec ((mem_fullCentralizer_iff K I s g.val).mp g.property)

theorem multiplier_one (s : GeneralLinearGroup I K) : multiplier K I s 1=1 := by
  apply multiplier_unique K I s 1 _ 1 (multiplier_spec K I s 1)
  simp

theorem multiplier_mul (s : GeneralLinearGroup I K) (g h : fullCentralizer K I s) :
    multiplier K I s (g*h)=multiplier K I s g*multiplier K I s h := by
  apply multiplier_unique K I s (g.val*h.val) _ _ (multiplier_spec K I s (g*h))
  calc
    (g.val*h.val)*s=g.val*(h.val*s) := mul_assoc _ _ _
    _ = g.val*(GeneralLinearGroup.scalar I (multiplier K I s h)*s*h.val) := by rw [multiplier_spec]
    _ = GeneralLinearGroup.scalar I (multiplier K I s h)*(g.val*s)*h.val := by
      rw [← mul_assoc,← mul_assoc,← GeneralLinearGroup.scalar_commute]
      group
    _ = GeneralLinearGroup.scalar I (multiplier K I s h)*
        (GeneralLinearGroup.scalar I (multiplier K I s g)*s*g.val)*h.val := by rw [multiplier_spec]
    _ = GeneralLinearGroup.scalar I (multiplier K I s g*multiplier K I s h)*s*(g.val*h.val) := by
      rw [mul_comm (multiplier K I s g),map_mul]
      group

def multiplierHom (s : GeneralLinearGroup I K) : fullCentralizer K I s →* Kˣ where
  toFun := multiplier K I s
  map_one' := multiplier_one K I s
  map_mul' := multiplier_mul K I s

theorem multiplier_eq_iff (s : GeneralLinearGroup I K) (g : fullCentralizer K I s) (z : Kˣ) :
    multiplierHom K I s g=z ↔ g.val*s=GeneralLinearGroup.scalar I z*s*g.val := by
  constructor
  · intro he
    have h := multiplier_spec K I s g
    change multiplier K I s g=z at he
    rwa [he] at h
  · intro hz
    exact multiplier_unique K I s g.val _ z (multiplier_spec K I s g) hz

theorem multiplier_ker (s : GeneralLinearGroup I K) :
    (multiplierHom K I s).ker=(Subgroup.centralizer {s}).subgroupOf (fullCentralizer K I s) := by
  ext g
  change multiplierHom K I s g=1 ↔ g.val∈Subgroup.centralizer {s}
  rw [multiplier_eq_iff,Subgroup.mem_centralizer_singleton_iff,map_one,one_mul]

instance ordinaryCentralizer_normal (s : GeneralLinearGroup I K) :
    ((Subgroup.centralizer {s}).subgroupOf (fullCentralizer K I s)).Normal := by
  rw [← multiplier_ker]
  infer_instance

def centralizerQuotientEquiv (s : GeneralLinearGroup I K) :
    fullCentralizer K I s ⧸ (Subgroup.centralizer {s}).subgroupOf (fullCentralizer K I s) ≃*
      (multiplierHom K I s).range :=
  (QuotientGroup.quotientMulEquivOfEq (multiplier_ker K I s).symm).trans
    (QuotientGroup.quotientKerEquivRange (multiplierHom K I s))

end Feit.FullProjectiveCentralizerR6
