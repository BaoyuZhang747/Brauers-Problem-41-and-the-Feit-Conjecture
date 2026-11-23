import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Reflection of each literal permutation orbit about a prescribed anchor.
The anchor remains explicit so a later construction can align different
point cycles over the SAME block cycle. Integer periods are retained; no
identity return-permutation hypothesis is used. -/

noncomputable section
open scoped Classical
namespace Feit.PermutationOrbitReflectionR7

variable {I : Type*} (e : Equiv.Perm I)
abbrev Orbits := Quotient (Equiv.Perm.SameCycle.setoid e)

theorem inverse_powers_eq (x : I) (a b : ℤ) (h : (e^a) x=(e^b) x) :
    (e^(-a)) x=(e^(-b)) x := by
  have hh := congrArg (fun y => (e^(-a-b)) y) h
  simp only [← Equiv.Perm.mul_apply,← zpow_add] at hh
  have h1 : -a-b+a=-b := by omega
  have h2 : -a-b+b=-a := by omega
  rw [h1,h2] at hh
  exact hh.symm

variable (anchor : Orbits e → I)
  (ha : ∀ o, (Quotient.mk _ (anchor o) : Orbits e)=o)

def exponent (x : I) : ℤ := Classical.choose (Quotient.exact (ha (Quotient.mk _ x)))

theorem exponent_spec (x : I) :
    (e^(exponent e anchor ha x)) (anchor (Quotient.mk _ x))=x :=
  Classical.choose_spec (Quotient.exact (ha (Quotient.mk _ x)))

def reflectFun (x : I) : I :=
  (e^(-exponent e anchor ha x)) (anchor (Quotient.mk _ x))

include ha in
theorem orbit_power_anchor (o : Orbits e) (z : ℤ) :
    (Quotient.mk _ ((e^z) (anchor o)) : Orbits e)=o :=
  (Quotient.sound (show e.SameCycle (anchor o) ((e^z) (anchor o)) from ⟨z,rfl⟩)).symm.trans (ha o)

theorem reflectFun_power_anchor (o : Orbits e) (z : ℤ) :
    reflectFun e anchor ha ((e^z) (anchor o))=(e^(-z)) (anchor o) := by
  have hx := exponent_spec e anchor ha ((e^z) (anchor o))
  rw [orbit_power_anchor e anchor ha o z] at hx
  unfold reflectFun
  rw [orbit_power_anchor e anchor ha o z]
  exact inverse_powers_eq e (anchor o) _ z hx

theorem reflectFun_involutive : Function.Involutive (reflectFun e anchor ha) := by
  intro x
  change reflectFun e anchor ha ((e^(-exponent e anchor ha x)) (anchor (Quotient.mk _ x)))=x
  rw [reflectFun_power_anchor,neg_neg]
  exact exponent_spec e anchor ha x

def reflection : Equiv.Perm I :=
  ⟨reflectFun e anchor ha,reflectFun e anchor ha,
    reflectFun_involutive e anchor ha,reflectFun_involutive e anchor ha⟩

theorem reflection_power_anchor (o : Orbits e) (z : ℤ) :
    reflection e anchor ha ((e^z) (anchor o))=(e^(-z)) (anchor o) :=
  reflectFun_power_anchor e anchor ha o z

theorem reflection_zpow (x : I) (z : ℤ) :
    reflection e anchor ha ((e^z) x)=(e^(-z)) (reflection e anchor ha x) := by
  calc
    _=reflection e anchor ha ((e^(z+exponent e anchor ha x)) (anchor (Quotient.mk _ x))) := by
      rw [zpow_add,Equiv.Perm.mul_apply,exponent_spec]
    _=(e^(-(z+exponent e anchor ha x))) (anchor (Quotient.mk _ x)) :=
      reflection_power_anchor e anchor ha _ _
    _=_ := by
      change (e^(-(z+exponent e anchor ha x))) (anchor (Quotient.mk _ x))=
        (e^(-z)) ((e^(-exponent e anchor ha x)) (anchor (Quotient.mk _ x)))
      rw [← Equiv.Perm.mul_apply,← zpow_add,neg_add]

theorem reflection_involutive : Function.Involutive (reflection e anchor ha) :=
  reflectFun_involutive e anchor ha

theorem reflection_conjugates :
    reflection e anchor ha * e * (reflection e anchor ha)⁻¹=e⁻¹ := by
  apply Equiv.ext
  intro x
  change reflection e anchor ha (e (reflection e anchor ha x))=e⁻¹ x
  have h := reflection_zpow e anchor ha (reflection e anchor ha x) 1
  simpa only [zpow_one,zpow_neg_one,reflection_involutive e anchor ha x] using h

end Feit.PermutationOrbitReflectionR7
