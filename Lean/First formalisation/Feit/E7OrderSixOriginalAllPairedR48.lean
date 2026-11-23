import Feit.E7OrderSixOriginalFamilyInputsR48

/-! The same two original order-six families give the exact45-character
census and full-actor matched realizations for the36 paired characters.
The nine moved-label characters remain an explicit disjoint complementary
branch. Both rational-lift orientations are allowed by the exact scalar
source alternatives; q modulo12 determines their applicability. No second
Jordan map, independent constituent set, count, sign or matched conclusion
is supplied as an input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalAllPairedR48
open E7OrderSixOriginalFamilyInputsR48 E7OrderSixOriginalLabelsR48
open E7D4OriginalCentralCensusR45 E7OrderSixOriginalCensusR48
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

def paired (P : SignedSource N zN FactorFixedLabel component) : Set (Irr N) :=
  originalSeries P.family.jdEmbedding (pairedSeries P.family.componentSource)

def single (P : SignedSource N zN FactorFixedLabel component) : Set (Irr N) :=
  originalSeries P.family.jdEmbedding (singleSeries P.family.componentSource)

end SignedSource

theorem original_all36 {N : Type} [Group N] [Fintype N] (zN : Subgroup.center N)
    (fixed : SignedSource N zN FactorFixedLabel component)
    (swapped : SignedSource N zN FactorSwappedLabel id)
    (hforms :
      (fixed.family.jdT = 1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card swapped.Fscalarˣ = 2 ^ (v + 1) * m ∧
        orderOf swapped.family.jdT = 2 ^ (v + 2)) ∨
      (swapped.family.jdT = 1 ∧ ∃ v m : ℕ, Odd m ∧
        Nat.card fixed.Fscalarˣ = 2 ^ (v + 1) * m ∧
        orderOf fixed.family.jdT = 2 ^ (v + 2))) :
    Nat.card (fixed.series ∪ swapped.series : Set (Irr N)) = 45 ∧
    Disjoint (fixed.paired ∪ swapped.series) fixed.single ∧
    (fixed.paired ∪ swapped.series) ∪ fixed.single = fixed.series ∪ swapped.series ∧
    Nat.card (fixed.paired ∪ swapped.series : Set (Irr N)) = 36 ∧
    Nat.card fixed.single = 9 ∧
    ∀ chi ∈ fixed.paired ∪ swapped.series,
      (chi ∈ fixed.paired ∧ fixed.family.Matched chi) ∨
      (chi ∈ swapped.series ∧ swapped.family.Matched chi) := by
  classical
  obtain ⟨hf,hs,hdForms,h45⟩ := original_census45 zN fixed.signSource swapped.signSource hforms
  obtain ⟨hdBranch,huBranch,h18,h9⟩ :=
    original_factor_fixed_partition_on_group fixed.family.componentSource fixed.family.jdEmbedding
  change Nat.card fixed.series = 27 at hf
  change Nat.card swapped.series = 18 at hs
  change Disjoint fixed.series swapped.series at hdForms
  change Nat.card (fixed.series ∪ swapped.series : Set (Irr N)) = 45 at h45
  change Disjoint fixed.paired fixed.single at hdBranch
  change fixed.paired ∪ fixed.single = fixed.series at huBranch
  change Nat.card fixed.paired = 18 at h18
  change Nat.card fixed.single = 9 at h9
  have hpSub : fixed.paired ⊆ fixed.series := by
    intro chi hchi
    rw [← huBranch]
    exact Or.inl hchi
  have hsSub : fixed.single ⊆ fixed.series := by
    intro chi hchi
    rw [← huBranch]
    exact Or.inr hchi
  have hd : Disjoint (fixed.paired ∪ swapped.series) fixed.single := by
    apply Set.disjoint_left.mpr
    rintro chi (hpair | hswap) hsingle
    · exact Set.disjoint_left.mp hdBranch hpair hsingle
    · exact Set.disjoint_left.mp hdForms (hsSub hsingle) hswap
  have hu : (fixed.paired ∪ swapped.series) ∪ fixed.single =
      fixed.series ∪ swapped.series := by
    have hbranch : fixed.paired ∪ fixed.single = fixed.series := huBranch
    rw [← hbranch]
    ext chi
    simp only [Set.mem_union]
    tauto
  have hdPair : Disjoint fixed.paired swapped.series := hdForms.mono_left hpSub
  letI : Finite fixed.paired := Nat.finite_of_card_ne_zero (by rw [h18]; decide)
  letI : Finite swapped.series := Nat.finite_of_card_ne_zero (by rw [hs]; decide)
  have h36 : Nat.card (fixed.paired ∪ swapped.series : Set (Irr N)) = 36 := by
    calc
      Nat.card (fixed.paired ∪ swapped.series : Set (Irr N)) =
          Nat.card (fixed.paired ⊕ swapped.series) := Nat.card_congr (Equiv.Set.union hdPair)
      _ = Nat.card fixed.paired + Nat.card swapped.series := Nat.card_sum
      _ = 36 := by rw [h18,hs]
  refine ⟨h45,hd,hu,h36,h9,?_⟩
  intro chi hchi
  rcases hchi with hpair | hswap
  · exact Or.inl ⟨hpair,(fixed.family.original_factor_fixed_paired18).2 chi hpair⟩
  · exact Or.inr ⟨hswap,(swapped.family.original_factor_swapped_paired18).2 chi hswap⟩

end Feit.E7OrderSixOriginalAllPairedR48
