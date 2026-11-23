import Feit.E7MixedOriginalRootPeriodsR49

/-! The same displayed mixed roots in the coefficient field. These are
the retained canonical roots, with the literal complex image recorded;
no new primitive-root existence or cyclotomic theory is introduced. -/
noncomputable section
namespace Feit.E7MixedOriginalClosureRootsR49
open CanonicalCyclicExtension CyclicComplexPairingR3

def root (n : ℕ) [NeZero n] : cyclotomicClosureˣ :=
  Units.mk0 (primitiveRoot n) ((primitiveRoot_isPrimitive n).ne_zero (NeZero.ne n))

theorem complex_image (n : ℕ) [NeZero n] :
    Units.map cyclotomicClosure.subtype.toMonoidHom (root n)=complexRoot n :=
  Units.ext rfl

theorem root_primitive (n : ℕ) [NeZero n] : IsPrimitiveRoot (root n) n :=
  IsPrimitiveRoot.coe_units_iff.mp (primitiveRoot_isPrimitive n)

theorem root_period (n k : ℕ) [NeZero n] (h : n∣k) : root n^k=1 := by
  obtain ⟨r,rfl⟩ := h
  rw [pow_mul,(root_primitive n).pow_eq_one,one_pow]

theorem eta_negative (p : ℕ) (hp : 1<p) [NeZero (2*(p-1))] :
    root (2*(p-1))^(p-1)=(-1 : cyclotomicClosureˣ) := by
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun x : ℂˣ => x.val)
    (E7MixedOriginalRootPeriodsR49.eta_negative p hp)

theorem phase_power (B F m j : ℕ) [NeZero B] [NeZero F] :
    (root (B*F)^j)^(F*m)=root B^(m*j) := by
  apply Units.ext
  exact primitiveRoot_mul_power_relation B F m j

#check root
#check complex_image
#check root_primitive
#check root_period
#check eta_negative
#check phase_power
end Feit.E7MixedOriginalClosureRootsR49
