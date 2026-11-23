import Feit.TrialityToralBruhatCoverageR56
import Feit.TrialityFixedBorelGeometryR55
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! The SAME ambient torus normalizer quotient, restricted to fixed points.
The Weyl carrier is literally N_A(T)/T. Its projection and torus kernel are
constructed, and graph-fixedness follows from the original quotient diagram
for F. This never identifies N_A(T)^F with N_{A^F}(T^F). Algebraic maximal
torus, Weyl length/pinning and published ordinary Bruhat applicability remain
precise original inputs; no algebraic group classification is reconstructed. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityLiteralWeylQuotientR57
open TrialityFixedBorelGeometryR55

variable {A : Type*} [Group A] (T : Subgroup A)

abbrev Weyl := (Subgroup.normalizer (T : Set A)) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set A))

/-- The actual absolute normalizer quotient map. -/
def quotientMap : (Subgroup.normalizer (T : Set A)) →* Weyl T :=
  QuotientGroup.mk' (T.subgroupOf (Subgroup.normalizer (T : Set A)))

/-- Restriction of the same quotient to the literal fixed normalizer. -/
def fixedQuotient (F : A →* A) : fixedPart F (Subgroup.normalizer (T : Set A)) →* Weyl T :=
  (quotientMap T).comp (ambientHom F (Subgroup.normalizer (T : Set A)))

theorem fixedQuotient_kernel (F : A →* A) :
    (fixedQuotient T F).ker =
      (fixedPart F T).subgroupOf (fixedPart F (Subgroup.normalizer (T : Set A))) := by
  ext n
  change ((ambientHom F (Subgroup.normalizer (T : Set A)) n : (Subgroup.normalizer (T : Set A))) : Weyl T) = 1 ↔
    ((n : SkewFixedPoints.fixedSubgroup F) : A) ∈ T
  exact QuotientGroup.eq_one_iff (ambientHom F (Subgroup.normalizer (T : Set A)) n)

/-- The action of F on the same quotient makes every fixed normalizer
image graph-fixed. No surjectivity or finite-normalizer identity is used. -/
theorem fixedQuotient_graph_fixed (F : A →* A) (a : Equiv.Perm (Weyl T))
    (hFN : ∀ n ∈ (Subgroup.normalizer (T : Set A)), F n ∈ (Subgroup.normalizer (T : Set A)))
    (hquotientF : ∀ n : (Subgroup.normalizer (T : Set A)),
      quotientMap T ⟨F (n : A), hFN n n.property⟩ = a (quotientMap T n))
    (n : fixedPart F (Subgroup.normalizer (T : Set A))) :
    a (fixedQuotient T F n) = fixedQuotient T F n := by
  have he : (⟨F ((n : SkewFixedPoints.fixedSubgroup F) : A),
      hFN _ n.property⟩ : (Subgroup.normalizer (T : Set A))) = ambientHom F (Subgroup.normalizer (T : Set A)) n := by
    apply Subtype.ext
    exact n.val.property
  have h := hquotientF (ambientHom F (Subgroup.normalizer (T : Set A)) n)
  exact h.symm.trans (congrArg (quotientMap T) he)

end Feit.TrialityLiteralWeylQuotientR57
