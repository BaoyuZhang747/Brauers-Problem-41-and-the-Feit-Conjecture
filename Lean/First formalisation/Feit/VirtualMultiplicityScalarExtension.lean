import Feit.VirtualMultiplicity
import Feit.CliffordHomScalarExtension

/-!
# Actual quotient multiplicity traces commute with coefficient extension

The canonical Hom base-change equivalence intertwines the genuine quotient
operators. Trace invariance and the trace base-change theorem therefore give
the literal character formula over any field embedding. No trace compatibility
or representation realization is included as a premise.
-/

noncomputable section
open scoped TensorProduct
namespace Feit.VirtualMultiplicity

variable {K L G m n : Type*} [Field K] [Field L] [Algebra K L] [Group G]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (N : Subgroup G) [N.Normal] [Fintype N]
  (R : Representation K G (m → K)) (S : Representation K G (n → K))

/-- The canonical Hom scalar extension intertwines the actual genuine quotient action. -/
theorem scalarExtension_intertwines (q : G ⧸ N)
    (t : L ⊗[K] Space N R S) :
    explicitHomScalarExtensionEquiv (L := L) (R.comp N.subtype) (S.comp N.subtype)
      ((representation N R S q).baseChange L t) =
    representation N (coordinateScalarExtension (algebraMap K L) R)
      (coordinateScalarExtension (algebraMap K L) S) q
      (explicitHomScalarExtensionEquiv (L := L) (R.comp N.subtype) (S.comp N.subtype) t) := by
  exact explicitHomScalarExtensionEquiv_quotientAction (genuineExtension N R) S q t

set_option backward.isDefEq.respectTransparency false in
/-- Actual multiplicity traces map entrywise under coefficient extension. -/
theorem character_scalarExtension (q : G ⧸ N) :
    (representation N (coordinateScalarExtension (algebraMap K L) R)
      (coordinateScalarExtension (algebraMap K L) S)).character q =
      algebraMap K L ((representation N R S).character q) := by
  let e := explicitHomScalarExtensionEquiv (L := L) (R.comp N.subtype) (S.comp N.subtype)
  have he : e.conj ((representation N R S q).baseChange L) =
      representation N (coordinateScalarExtension (algebraMap K L) R)
        (coordinateScalarExtension (algebraMap K L) S) q := by
    apply LinearMap.ext
    intro x
    change e ((representation N R S q).baseChange L (e.symm x)) = _
    rw [scalarExtension_intertwines, LinearEquiv.apply_symm_apply]
    rfl
  exact (congrArg (LinearMap.trace L _) he.symm).trans
    ((LinearMap.trace_conj' _ e).trans (LinearMap.trace_baseChange _ L))

end Feit.VirtualMultiplicity
