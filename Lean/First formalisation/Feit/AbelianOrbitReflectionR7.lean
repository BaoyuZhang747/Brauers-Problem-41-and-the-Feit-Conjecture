import Mathlib.GroupTheory.GroupAction.Defs

/-! Simultaneous reflection of every orbit of an actual commutative group
action. The SAME reflection inverts every group element. This is a statement
on the action carrier; lifting it through a weighted index quotient remains
a separate obligation. No free-action or finiteness hypothesis is needed. -/

noncomputable section
namespace Feit.AbelianOrbitReflectionR7

variable (G X : Type*) [CommGroup G] [MulAction G X]

abbrev Orbits := Quotient (MulAction.orbitRel G X)

def anchor (o : Orbits G X) : X := Quotient.out o

theorem anchor_orbit (o : Orbits G X) :
    (Quotient.mk _ (anchor G X o) : Orbits G X)=o := Quotient.out_eq o

theorem exists_coordinate (x : X) :
    ∃g : G,g • anchor G X (Quotient.mk _ x)=x :=
  Quotient.exact (anchor_orbit G X (Quotient.mk _ x)).symm

def coordinate (x : X) : G := Classical.choose (exists_coordinate G X x)

theorem coordinate_spec (x : X) :
    coordinate G X x • anchor G X (Quotient.mk _ x)=x :=
  Classical.choose_spec (exists_coordinate G X x)

theorem inverse_smul_eq (x : X) (a b : G) (h : a • x=b • x) :
    a⁻¹ • x=b⁻¹ • x := by
  have hh := congrArg (fun y => (a⁻¹*b⁻¹) • y) h
  have ha : (a⁻¹*b⁻¹)*a=b⁻¹ := by simp [mul_comm]
  have hb : (a⁻¹*b⁻¹)*b=a⁻¹ := by simp [mul_assoc]
  rw [←mul_smul,←mul_smul,ha,hb] at hh
  exact hh.symm

def reflectFun (x : X) : X :=
  (coordinate G X x)⁻¹ • anchor G X (Quotient.mk _ x)

theorem orbit_smul_anchor (o : Orbits G X) (g : G) :
    (Quotient.mk _ (g • anchor G X o) : Orbits G X)=o :=
  (Quotient.sound (show MulAction.orbitRel G X (g • anchor G X o) (anchor G X o)
    from ⟨g,rfl⟩)).trans (anchor_orbit G X o)

theorem reflectFun_smul_anchor (o : Orbits G X) (g : G) :
    reflectFun G X (g • anchor G X o)=g⁻¹ • anchor G X o := by
  have h := coordinate_spec G X (g • anchor G X o)
  rw [orbit_smul_anchor] at h
  unfold reflectFun
  rw [orbit_smul_anchor]
  exact inverse_smul_eq G X (anchor G X o) _ g h

theorem reflectFun_involutive : Function.Involutive (reflectFun G X) := by
  intro x
  change reflectFun G X ((coordinate G X x)⁻¹ • anchor G X (Quotient.mk _ x))=x
  rw [reflectFun_smul_anchor,inv_inv]
  exact coordinate_spec G X x

def reflection : Equiv.Perm X :=
  ⟨reflectFun G X,reflectFun G X,reflectFun_involutive G X,reflectFun_involutive G X⟩

theorem reflection_smul (g : G) (x : X) :
    reflection G X (g • x)=g⁻¹ • reflection G X x := by
  change reflectFun G X (g • x)=g⁻¹ • reflectFun G X x
  calc
    _=reflectFun G X ((g*coordinate G X x) • anchor G X (Quotient.mk _ x)) := by
      rw [mul_smul,coordinate_spec]
    _=(g*coordinate G X x)⁻¹ • anchor G X (Quotient.mk _ x) :=
      reflectFun_smul_anchor G X _ _
    _=_ := by rw [mul_inv,mul_smul]; rfl

theorem reflection_involutive : Function.Involutive (reflection G X) :=
  reflectFun_involutive G X

theorem exists_simultaneous_reflection : ∃r : Equiv.Perm X,
    Function.Involutive r ∧ ∀g : G,∀x : X,r (g • x)=g⁻¹ • r x :=
  ⟨reflection G X,reflection_involutive G X,reflection_smul G X⟩

end Feit.AbelianOrbitReflectionR7
