import Feit.AssociatedProjectivePair
import Feit.CliffordRestriction
import Feit.MatchedIntermediateGroups
import Feit.ProjectiveIntertwiners

/-!
# The same associated matrix pair at every intermediate group

Restrict the fixed upper and lower matrices to J and J ∩ U. Their common
factor and coefficient cochains are restricted along the genuine quotient
inclusion J/N → V/N. No common lift is reselected. This supplies the literal
same-pair assertion needed by `red:compositum`.
-/

noncomputable section
namespace Feit.AssociatedIntermediate

open Feit.CommonLift Feit.AssociatedProjective
open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners

variable {V Ω K ι κ : Type*} [Group V] [Group Ω] [Field K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
  {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}
  (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)
  (S : LowerScalarRepresentation (κ := κ) D R) (J : Subgroup V)

def factor : J ⧸ N.subgroupOf J → J ⧸ N.subgroupOf J → Kˣ :=
  fun q r => R.factor D (CliffordHom.quotientInclusionAt N J q)
    (CliffordHom.quotientInclusionAt N J r)

def upper : J → (Matrix ι ι K)ˣ := fun j => R.projective D (j : V)

def lower : (J ⊓ U : Subgroup V) → (Matrix κ κ K)ˣ :=
  fun u => S.projective D R ⟨(u : V), u.property.2⟩

def lowerQuotient : (J ⊓ U : Subgroup V) →* J ⧸ N.subgroupOf J :=
  Feit.intermediateQuotientMap N U J

include D in
theorem lowerQuotient_surjective (hNJ : N ≤ J) :
    Function.Surjective (lowerQuotient (N := N) (U := U) J) :=
  Feit.intermediateQuotientMap_surjective N U J hNJ D.cover

@[simp]
theorem quotientInclusion_lower (u : (J ⊓ U : Subgroup V)) :
    CliffordHom.quotientInclusionAt N J (lowerQuotient (N := N) J u) =
      QuotientGroup.mk' N (u : V) := rfl

theorem factor_normalized : IsNormalized (factor D R J) := by
  constructor
  · intro q
    simpa only [factor, map_one] using (R.factor_isNormalized D).1
      (CliffordHom.quotientInclusionAt N J q)
  · intro q
    simpa only [factor, map_one] using (R.factor_isNormalized D).2
      (CliffordHom.quotientInclusionAt N J q)

theorem upper_factor : HasMatrixFactor
    (fun j k : J => factor D R J (QuotientGroup.mk' (N.subgroupOf J) j)
      (QuotientGroup.mk' (N.subgroupOf J) k))
    (fun j => (upper D R J j : Matrix ι ι K)) := by
  intro j k
  exact R.hasMatrixFactor D (j : V) (k : V)

theorem lower_factor : HasMatrixFactor
    (fun j k : (J ⊓ U : Subgroup V) => factor D R J
      (lowerQuotient (N := N) J j) (lowerQuotient (N := N) J k))
    (fun j => (lower D R S J j : Matrix κ κ K)) := by
  intro j k
  exact S.hasMatrixFactor D R ⟨(j : V), j.property.2⟩ ⟨(k : V), k.property.2⟩

/-- Literal inclusion of the unchanged normal group at every J containing N. -/
def normalAt (hNJ : N ≤ J) : N →* J := Subgroup.inclusion hNJ

/-- The unchanged lower normal group embeds in J ∩ U. -/
def lowerNormalAt (hNJ : N ≤ J) : (N ⊓ U : Subgroup V) →* (J ⊓ U : Subgroup V) :=
  Subgroup.inclusion (inf_le_inf hNJ le_rfl)

omit [Nonempty ι] in
theorem upper_normal (hNJ : N ≤ J) (n : N) :
    upper D R J (normalAt J hNJ n) = R.representation (D.embed n) :=
  R.projective_normal D n

omit [Nonempty ι] in
theorem lower_normal (hNJ : N ≤ J) (n : (N ⊓ U : Subgroup V)) :
    lower D R S J (lowerNormalAt (U := U) J hNJ n) =
      S.representation ⟨D.embed ⟨(n : V), n.property.1⟩,
        (D.lower_compat ⟨(n : V), n.property.1⟩).mp n.property.2⟩ :=
  S.projective_normal D R ⟨(n : V), n.property.1⟩ n.property.2

theorem upper_quotient_normal (hNJ : N ≤ J) (n : N) :
    QuotientGroup.mk' (N.subgroupOf J) (normalAt J hNJ n) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr n.property

theorem lower_quotient_normal (hNJ : N ≤ J) (n : (N ⊓ U : Subgroup V)) :
    lowerQuotient (N := N) J (lowerNormalAt J hNJ n) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr n.property.1

/-- One cochain on the original quotient restricts to one cochain on J/N. -/
def cochain (b : V ⧸ N → Kˣ) : J ⧸ N.subgroupOf J → Kˣ :=
  b ∘ CliffordHom.quotientInclusionAt N J

theorem cochain_one (b : V ⧸ N → Kˣ) (hb : b 1 = 1) : cochain J b 1 = 1 := by
  simpa [cochain] using hb

omit [Nonempty ι] in
theorem upper_return (σ : K ≃+* K) (b : V ⧸ N → Kˣ)
    (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ (fun v => b (QuotientGroup.mk' N v))
      (R.projective D) T) :
    HasCoefficientReturn σ (fun j => cochain J b (QuotientGroup.mk' (N.subgroupOf J) j))
      (upper D R J) T := fun j => hT (j : V)

omit [Nonempty ι] in
theorem lower_return (σ : K ≃+* K) (b : V ⧸ N → Kˣ)
    (T : (Matrix κ κ K)ˣ)
    (hT : HasCoefficientReturn σ (fun u : U => b (QuotientGroup.mk' N (u : V)))
      (S.projective D R) T) :
    HasCoefficientReturn σ (fun j => cochain J b (lowerQuotient (N := N) J j))
      (lower D R S J) T := fun j => hT ⟨(j : V), j.property.2⟩

end Feit.AssociatedIntermediate
