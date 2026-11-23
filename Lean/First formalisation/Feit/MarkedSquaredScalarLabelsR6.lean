import Feit.MarkedScalarLabelsR6

/-! The unitary outside parameter lives on squared-Frobenius orbits. Embed
the original actual torus in the squared-Frobenius torus, extend the marked
point function by the empty partition and descend it there. Its rank and
full scalar point function are proved unchanged, including even-cycle
splitting. No identification with a unitary outside character is made.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MarkedSquaredScalarLabelsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (d : ℕ)

def inclusion (x : fixedTorus φ d) : fixedTorus (φ^2) d :=
  ⟨x.val,by
    change Function.IsPeriodicPt (fun z => (φ^2 : MulAut Lˣ) z) d x.val
    have he : ((φ^2 : MulAut Lˣ):Lˣ→Lˣ)=φ^[2] := funext (aut_pow_apply φ 2)
    rw [he]
    exact x.property.iterate 2⟩

theorem inclusion_injective : Function.Injective (inclusion L φ d) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : fixedTorus (φ^2) d => z.val) h)

theorem inclusion_square (x : fixedTorus φ d) :
    inclusion L φ d (((torusAutomorphism φ d).toEquiv^2) x)=
      torusAutomorphism (φ^2) d (inclusion L φ d x) := by
  apply Subtype.ext
  change φ (φ x.val)=(φ^2) x.val
  rw [pow_two,MulAut.mul_apply]

variable (n : ℕ) [Finite (fixedTorus φ d)] [Finite (fixedTorus (φ^2) d)]
  (Λ : YoungDiagram) (lam : ScalarLabels L φ d n)
local instance oldFintype : Fintype (fixedTorus φ d) := Fintype.ofFinite _
local instance squareFintype : Fintype (fixedTorus (φ^2) d) := Fintype.ofFinite _

def outsidePoints : fixedTorus (φ^2) d → YoungDiagram :=
  FinitePointPartitionInjectionR6.push (inclusion L φ d)
    (MarkedPointPartitionLabelsR6.outside (MarkedScalarLabelsR6.torusLabel L φ d n lam) Λ)

theorem outsidePoints_invariant (x : fixedTorus (φ^2) d) :
    outsidePoints L φ d n Λ lam (torusAutomorphism (φ^2) d x)=outsidePoints L φ d n Λ lam x :=
  FinitePointPartitionInjectionR6.push_invariant _ (inclusion_injective L φ d) _
    ((torusAutomorphism φ d).toEquiv^2) (torusAutomorphism (φ^2) d).toEquiv
    (inclusion_square L φ d)
    (MarkedPointPartitionLabelsR6.outside_square_invariant _ Λ (torusAutomorphism φ d).toEquiv
      (FinitePointPartitionLabelsR6.points_invariant _ lam)) x

theorem outside_sum : (∑x:fixedTorus (φ^2) d,(outsidePoints L φ d n Λ lam x).card)=
    MarkedScalarLabelsR6.outsideRank L φ d n Λ lam :=
  FinitePointPartitionInjectionR6.push_sum _ (inclusion_injective L φ d) _

def outsideLabels : ScalarLabels L (φ^2) d (MarkedScalarLabelsR6.outsideRank L φ d n Λ lam) :=
  (outside_sum L φ d n Λ lam) ▸
    FinitePointPartitionLabelsR6.labels (torusAutomorphism (φ^2) d).toEquiv
      (outsidePoints L φ d n Λ lam) (outsidePoints_invariant L φ d n Λ lam)

theorem outside_points :
    FinitePointPartitionLabelsR6.points (torusAutomorphism (φ^2) d).toEquiv
      (outsideLabels L φ d n Λ lam)=outsidePoints L φ d n Λ lam := by
  have cast_points (m r : ℕ) (h : m=r) (lab : ScalarLabels L (φ^2) d m) :
      FinitePointPartitionLabelsR6.points (torusAutomorphism (φ^2) d).toEquiv (h ▸ lab)=
        FinitePointPartitionLabelsR6.points (torusAutomorphism (φ^2) d).toEquiv lab := by
    subst r
    rfl
  unfold outsideLabels
  rw [cast_points]
  exact FinitePointPartitionLabelsR6.points_labels _ _ _

theorem outside_full_points_eq :
    ScalarLabelPointExtensionR6.pointLabel L (φ^2) d _ (outsideLabels L φ d n Λ lam)=
      ScalarLabelPointExtensionR6.pointLabel L φ d _ (MarkedScalarLabelsR6.outsideLabels L φ d n Λ lam) := by
  unfold ScalarLabelPointExtensionR6.pointLabel
  rw [outside_points,MarkedScalarLabelsR6.outside_points]
  unfold outsidePoints
  rw [FinitePointPartitionInjectionR6.push_comp _ (inclusion_injective L φ d) _
    Subtype.val Subtype.val_injective]
  rfl

end Feit.MarkedSquaredScalarLabelsR6
