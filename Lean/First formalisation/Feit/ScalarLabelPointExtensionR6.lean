import Feit.FinitePointPartitionInjectionR6

/-! Actual scalar-orbit labels as finitely supported partition functions on
the full scalar group. Outside the original fixed torus the value is empty.
The original bounded orbit values, weighted size and Frobenius invariance
are recovered exactly, with no chosen support model or supplied comparison.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.ScalarLabelPointExtensionR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3 SourceScalarDualOrbitsR5

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus φ d)]
local instance torusFintype : Fintype (fixedTorus φ d) := Fintype.ofFinite _

def pointLabel (lam : ScalarLabels L φ d n) : Lˣ → YoungDiagram :=
  FinitePointPartitionInjectionR6.push Subtype.val
    (FinitePointPartitionLabelsR6.points (torusAutomorphism φ d).toEquiv lam)

theorem pointLabel_apply (lam : ScalarLabels L φ d n) (x : fixedTorus φ d) :
    pointLabel L φ d n lam x.val=
      FinitePointPartitionLabelsR6.points (torusAutomorphism φ d).toEquiv lam x :=
  FinitePointPartitionInjectionR6.push_apply Subtype.val Subtype.val_injective _ x

theorem pointLabel_outside (lam : ScalarLabels L φ d n) (x : Lˣ)
    (hx : x∉fixedTorus φ d) : pointLabel L φ d n lam x=⊥ := by
  apply FinitePointPartitionInjectionR6.push_of_not_mem_range
  rintro ⟨y,hy⟩
  exact hx (hy ▸ y.property)

theorem pointLabel_finite_support (lam : ScalarLabels L φ d n) :
    Set.Finite {x:Lˣ | pointLabel L φ d n lam x≠⊥} :=
  FinitePointPartitionInjectionR6.support_finite Subtype.val _

theorem pointLabel_frobenius (lam : ScalarLabels L φ d n) (x : Lˣ) :
    pointLabel L φ d n lam (φ x)=pointLabel L φ d n lam x :=
  FinitePointPartitionInjectionR6.push_invariant Subtype.val Subtype.val_injective _
    (torusAutomorphism φ d).toEquiv φ.toEquiv (fun _ => rfl)
    (FinitePointPartitionLabelsR6.points_invariant (torusAutomorphism φ d).toEquiv lam) x

theorem pointLabel_sum (lam : ScalarLabels L φ d n) :
    ∑x:fixedTorus φ d,(pointLabel L φ d n lam x.val).card=n := by
  simp only [pointLabel_apply]
  exact FinitePointPartitionLabelsR6.points_sum (torusAutomorphism φ d).toEquiv lam

theorem pointLabel_orbit (lam : ScalarLabels L φ d n)
    (o : BoundedOrbits (torusAutomorphism φ d).toEquiv n) :
    pointLabel L φ d n lam o.val.out.val=lam.val o := by
  rw [pointLabel_apply]
  change FinitePointPartitionLabelsR6.extend _ lam (Quotient.mk _ o.val.out)=_
  rw [Quotient.out_eq,FinitePointPartitionLabelsR6.extend_apply]

theorem pointLabel_injective : Function.Injective (pointLabel L φ d n) := by
  intro lam nu h
  apply Subtype.ext
  funext o
  rw [← pointLabel_orbit L φ d n lam o,← pointLabel_orbit L φ d n nu o,h]

end Feit.ScalarLabelPointExtensionR6
