import Feit.UniversalCentralCover
import Feit.PerfectCentralDefect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Analysis.Complex.Basic

/-! The SAME ambient canonical line descends through the given perfect cover.
Perfectness of S is inherited from the actual cover. The retained perfect-group
theorem kills every abelian line on S, so the quotient line is constructed and
its literal inflation is proved. Injectivity of the actual central duality
and the same geometric nontrivial central point give nontriviality. No quotient
index, algebraic-centre identification or published source inhabitant is proved. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalQuotientLineR57

variable {G U : Type} [Group G] [Group U]
  (S : Subgroup G) [S.Normal] (C0 : UniversalPerfectCentralCover U S)

include C0 in
/-- The given cover makes the restriction of this very line trivial. -/
theorem line_kernel (ell : G →* ℂˣ) : S ≤ ell.ker := by
  letI : Group.IsPerfect U := C0.perfect
  letI : Group.IsPerfect S := Group.IsPerfect.ofSurjective C0.surjective
  intro s hs
  exact perfect_hom_to_abelian_eq_one (ell.comp S.subtype) ⟨s,hs⟩

/-- The quotient character is selected canonically by literal descent. -/
def quotientLine (ell : G →* ℂˣ) : G ⧸ S →* ℂˣ :=
  QuotientGroup.lift S ell (line_kernel S C0 ell)

/-- Inflation recovers the same original line, with no compatibility input. -/
theorem quotientLine_comp (ell : G →* ℂˣ) :
    (quotientLine S C0 ell).comp (QuotientGroup.mk' S) = ell :=
  QuotientGroup.lift_comp_mk' S ell (line_kernel S C0 ell)

/-- The actual dual central point forces the constructed quotient line to
be nontrivial. Z remains the specified algebraic-centre fixed-point image. -/
theorem quotientLine_ne_one
    {Z K : Type*} [Group Z] [Group K]
    (duality : Z →* (G →* ℂˣ)) (hinj : Function.Injective duality)
    (point : Z →* K) (z : Z) (hne : point z ≠ 1) :
    quotientLine S C0 (duality z) ≠ 1 := by
  intro h
  have hc := congrArg
    (fun q : G ⧸ S →* ℂˣ => q.comp (QuotientGroup.mk' S)) h
  rw [quotientLine_comp] at hc
  have hd : duality z = 1 := by simpa using hc
  have hz : z = 1 := hinj (hd.trans (map_one duality).symm)
  apply hne
  rw [hz,map_one]

end Feit.E7A1D6OriginalQuotientLineR57
