import Feit.ProjectiveCentralizerCosetsR6
import Feit.ProjectiveCentralizingScalarsR6
import Feit.ScalarLabelWeightedSupportR6

/-! The actual diagonal matrix attached to the original scalar-orbit labels.
Its index cardinal is the original rank and its eigenvalue multiplicity is
exactly the original point-label size. Thus its full projective centralizer
has the original weighted scalar stabilizer, without a comparison premise.
Only matrix groups and their points are asserted here. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelProjectiveCentralizerR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open FullProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6
open WeightedScalarStabilizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

abbrev Index := Σx : fixedTorus phi d, Fin (weight L phi d n lam x.val)

def eigenvalue (i : Index L phi d n lam) : Lˣ := i.1.val

def matrix : GeneralLinearGroup (Index L phi d n lam) L :=
  diagonalUnit L _ (eigenvalue L phi d n lam)

theorem index_card : Fintype.card (Index L phi d n lam)=n := by
  simp only [Index,Fintype.card_sigma,Fintype.card_fin]
  exact pointLabel_sum L phi d n lam

def fiberEquiv (x : fixedTorus phi d) :
    {i : Index L phi d n lam // eigenvalue L phi d n lam i=x.val} ≃
      Fin (weight L phi d n lam x.val) where
  toFun i := by
    have hx : i.val.1=x := Subtype.ext i.property
    exact hx ▸ i.val.2
  invFun j := ⟨⟨x,j⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨y,j⟩,h⟩
    have hy : y=x := Subtype.ext h
    subst y
    rfl
  right_inv := by intro j; rfl

theorem multiplicity_eq (x : Lˣ) :
    multiplicity L (Index L phi d n lam) (eigenvalue L phi d n lam) x=
      weight L phi d n lam x := by
  by_cases hx : x∈fixedTorus phi d
  · exact (Fintype.card_congr (fiberEquiv L phi d n lam ⟨x,hx⟩)).trans (Fintype.card_fin _)
  · have hz : IsEmpty {i : Index L phi d n lam // eigenvalue L phi d n lam i=x} :=
      ⟨fun i => hx (i.property ▸ i.val.1.property)⟩
    letI := hz
    change Fintype.card {i : Index L phi d n lam // eigenvalue L phi d n lam i=x}=_
    rw [Fintype.card_eq_zero]
    unfold weight
    rw [pointLabel_outside L phi d n lam x hx]
    rfl

theorem multiplicity_fun_eq :
    multiplicity L (Index L phi d n lam) (eigenvalue L phi d n lam)=weight L phi d n lam :=
  funext (multiplicity_eq L phi d n lam)

theorem index_nonempty (hn : 0<n) : Nonempty (Index L phi d n lam) :=
  Fintype.card_pos_iff.mp (by rw [index_card]; exact hn)

theorem actual_multiplier_range (hn : 0<n) :
    letI := index_nonempty L phi d n lam hn
    (multiplierHom L (Index L phi d n lam) (matrix L phi d n lam)).range=
      stabilizer (weight L phi d n lam) := by
  letI := index_nonempty L phi d n lam hn
  exact (multiplier_range L _ (eigenvalue L phi d n lam)).trans
    (congrArg stabilizer (multiplicity_fun_eq L phi d n lam))

def actualQuotientEquiv (hn : 0<n) :
    letI := index_nonempty L phi d n lam hn
    fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam) ⧸
      (Subgroup.centralizer {matrix L phi d n lam}).subgroupOf
        (fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) ≃*
      stabilizer (weight L phi d n lam) := by
  letI := index_nonempty L phi d n lam hn
  exact (centralizerQuotientEquiv L _ (matrix L phi d n lam)).trans
    (MulEquiv.subgroupCongr (actual_multiplier_range L phi d n lam hn))

theorem actual_centralizing_scalars (b : Lˣ→Lˣ) :
    diagonalUnit L (Index L phi d n lam) (b∘eigenvalue L phi d n lam)∈
      Subgroup.centralizer ((fullCentralizer L (Index L phi d n lam)
        (matrix L phi d n lam)):Set (GeneralLinearGroup (Index L phi d n lam) L)) ↔
    ∀ z∈stabilizer (weight L phi d n lam), ∀ x : Lˣ,
      weight L phi d n lam x≠0 → b (z*x)=b x := by
  rw [show matrix L phi d n lam=diagonalUnit L _ (eigenvalue L phi d n lam) from rfl,
    ProjectiveCentralizingScalarsR6.mem_centralizer_full_iff,multiplicity_fun_eq]
  constructor
  · intro h z hz x hx
    have ht : x∈fixedTorus phi d := by
      by_contra ht
      apply hx
      unfold weight
      rw [pointLabel_outside L phi d n lam x ht]
      rfl
    exact h z hz ⟨⟨x,ht⟩,⟨0,Nat.pos_iff_ne_zero.mpr hx⟩⟩
  · intro h z hz i
    exact h z hz (eigenvalue L phi d n lam i) (Nat.ne_of_gt (Nat.zero_lt_of_lt i.2.isLt))

end Feit.ScalarLabelProjectiveCentralizerR6
