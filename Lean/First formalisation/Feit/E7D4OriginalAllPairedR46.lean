import Feit.E7D4OriginalFamilyInputsR46

/-! The eighty original D4-toral characters in diagonal pairs, with their
actual full-character-stabilizer matched constructions. The same raw family
supplies census, central sign and matched pair; no second Jordan map or
unidentified constituent set is inserted. The other eighteen original
characters are retained as a disjoint, exhaustive complementary branch.
Their rational-parent construction is separate from this theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalAllPairedR46
open E7D4OriginalFamilyInputsR46 E7D4OriginalLabelActionR45
open E7D4OriginalCentralCensusR45 E7D4OriginalBranchCensusR46
open E7A7OriginalFamilyR44

structure SignedSource (N : Type) [Group N] [Fintype N]
    (zN : Subgroup.center N) (I : Type) (tau : I → I) where
  family : FamilySource N I tau
  Fscalar : Type
  [fieldScalar : Field Fscalar]
  [finiteScalar : Finite Fscalar]
  z : Subgroup.center family.jdM
  hzmap : family.jdEmbedding zN.val = z.val
  w : Subgroup.center family.jdH
  hzw : family.jdM.subtype z.val = w.val
  scalar : Fscalarˣ →* Subgroup.center family.jdH
  hscalar : scalar (-1) = w
  duality : Fscalarˣ ≃* (Fscalarˣ →* ℂˣ)
  inc : Fscalarˣ →* family.jdKˣ
  hinc : Function.Injective inc
  u : Fscalarˣ
  hcoordinate : inc u = family.jdT ^ 2
  hy : family.jdNorm family.jdY = 1
  hcentral : ∀ i c, inc c = family.jdNorm (family.jdIota family.jdT * family.jdY) →
    (family.jdJ.character (family.jdIota family.jdT * family.jdY) i).realization.centralCharacter.comp scalar = duality c

attribute [instance] SignedSource.fieldScalar SignedSource.finiteScalar

namespace SignedSource
variable {N I : Type} [Group N] [Fintype N] {zN : Subgroup.center N} {tau : I → I}

def signSource (P : SignedSource N zN I tau) : SignSource N zN I tau where
  base := P.family.componentSource
  Fscalar := P.Fscalar
  embedding := P.family.jdEmbedding
  z := P.z
  hzmap := P.hzmap
  w := P.w
  hzw := P.hzw
  scalar := P.scalar
  hscalar := P.hscalar
  duality := P.duality
  inc := P.inc
  hinc := P.hinc
  t := P.family.jdT
  u := P.u
  hcoordinate := P.hcoordinate
  y := P.family.jdY
  hparameter := rfl
  hy := P.hy
  hcentral := P.hcentral

def series (P : SignedSource N zN I tau) : Set (Irr N) :=
  originalSeries P.family.jdEmbedding P.family.EN

def paired (P : SignedSource N zN SplitLabel component) : Set (Irr N) :=
  originalSeries P.family.jdEmbedding (pairedSeries P.family.componentSource)

def single (P : SignedSource N zN SplitLabel component) : Set (Irr N) :=
  originalSeries P.family.jdEmbedding (singleSeries P.family.componentSource)

end SignedSource

theorem original_all80 {N : Type} [Group N] [Fintype N] (zN : Subgroup.center N)
    (split : SignedSource N zN SplitLabel component)
    (twisted : SignedSource N zN TwistedLabel id)
    (hsplit : split.family.jdT = 1) (v m : ℕ) (hm : Odd m)
    (hcard : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * m)
    (htwisted : orderOf twisted.family.jdT = 2 ^ (v + 2)) :
    Disjoint (split.paired ∪ twisted.series) split.single ∧
    (split.paired ∪ twisted.series) ∪ split.single = split.series ∪ twisted.series ∧
    Nat.card (split.paired ∪ twisted.series : Set (Irr N)) = 80 ∧
    Nat.card split.single = 18 ∧
    ∀ chi ∈ split.paired ∪ twisted.series,
      (chi ∈ split.paired ∧ split.family.Matched chi) ∨
      (chi ∈ twisted.series ∧ twisted.family.Matched chi) := by
  obtain ⟨hd,hu,h80,h18⟩ := original_eighty_eighteen zN split.signSource twisted.signSource
    hsplit v m hm hcard htwisted
  refine ⟨hd,hu,h80,h18,?_⟩
  intro chi hchi
  rcases hchi with hs | ht
  · exact Or.inl ⟨hs,(split.family.original_split_paired40).2 chi hs⟩
  · exact Or.inr ⟨ht,(twisted.family.original_twisted_paired40).2 chi ht⟩

end Feit.E7D4OriginalAllPairedR46
