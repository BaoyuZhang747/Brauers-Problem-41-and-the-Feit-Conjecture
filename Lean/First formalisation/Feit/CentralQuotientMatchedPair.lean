import Feit.CyclotomicMatchedQuotient

/-!
# The manuscript's central-quotient lemma

This is `elem:central-quotient` with its stated hypothesis: the normal
quotient kernel lies in the center of the perfect normal group and in the
kernel of its prescribed ordinary character. Containment in the lower group
and both representation kernels are consequences, not additional inputs.
-/

noncomputable section
namespace Feit.CentralQuotientMatchedPair

open CyclotomicQuotientData

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}

/-- The literal `Z(N) ∩ ker θ`, viewed as a subgroup of the ambient group. -/
def centralKernel (θ : OrdinaryIrreducibleCharacter N) : Subgroup Ω :=
  (Subgroup.center N ⊓ θ.representation.ker).map N.subtype

variable (P : CyclotomicMatchedPairData N H θ A)
  (W : Subgroup Ω) [W.Normal] (hW : W ≤ centralKernel θ)

include hW in
omit [Finite Ω] [N.Normal] [W.Normal] in
theorem kernel_le_normal : W ≤ N := by
  intro w hw
  obtain ⟨n, _, rfl⟩ := hW hw
  exact n.property

include hW in
omit [Finite Ω] [N.Normal] [W.Normal] in
theorem kernel_le_centralizer : W ≤ Subgroup.centralizer (N : Set Ω) := by
  intro w hw
  obtain ⟨n, hn, rfl⟩ := hW hw
  intro x hx
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hn.1 ⟨x, hx⟩)

include P hW in
omit [W.Normal] in
theorem kernel_le_lower : W ≤ H :=
  (kernel_le_centralizer W hW).trans P.geometry.centralizer_le

include hW in
omit [W.Normal] in
theorem kernel_le_upper_representation : W ≤ P.upper.ker := by
  intro w hw
  obtain ⟨n, hn, rfl⟩ := hW hw
  have hker : n ∈ (P.upper.comp N.subtype).ker := by
    rw [CyclotomicCharacterDescent.kernel_eq θ (P.upper.comp N.subtype) P.upper_affords]
    exact hn.2
  exact hker

include hW in
omit [W.Normal] in
theorem kernel_le_lower_representation : W.subgroupOf H ≤ P.lower.ker := by
  intro w hw
  have hc : (w : Ω) ∈ Subgroup.centralizer (N : Set Ω) := kernel_le_centralizer W hW hw
  have hs : P.scalarCharacter ⟨w, hc⟩ = 1 :=
    P.scalarCharacter_eq_one_of_upper_kernel ⟨w, hc⟩
      (kernel_le_upper_representation P W hW hw)
  change P.lower w = 1
  apply LinearMap.ext
  intro v
  have hv := P.lower_scalar ⟨w, hc⟩ v
  simpa only [hs, Units.val_one, one_smul, Module.End.one_apply] using hv

variable [Group.IsPerfect N]

/-- The actual descended ordinary irreducible, with kernel containment proved
from the source hypothesis. -/
def descendedTheta : OrdinaryIrreducibleCharacter (normalImage (N := N) W) :=
  theta P W (kernel_le_upper_representation P W hW)

/-- All four matched-pair clauses descend from precisely the source kernel
hypothesis. In particular the lower group and both killed kernels are derived. -/
def pair : CyclotomicMatchedPairData (normalImage (N := N) W) (lowerImage (H := H) W)
    (descendedTheta P W hW) (conjugationImage (normalImage (N := N) W)) :=
  CyclotomicMatchedQuotient.matchedPair P W
    (kernel_le_normal W hW) (kernel_le_lower P W hW)
    (kernel_le_centralizer W hW) (kernel_le_upper_representation P W hW)
    (kernel_le_lower_representation P W hW)

omit [Group.IsPerfect N] in
@[simp] theorem descendedTheta_field : (descendedTheta P W hW).field = θ.field :=
  theta_field P W (kernel_le_upper_representation P W hW)

@[simp] theorem pair_alpha_field : (pair P W hW).alpha.field = P.alpha.field :=
  alpha_field P W (kernel_le_lower_representation P W hW) (kernel_le_lower P W hW)

include hW in
/-- The entire centralizer is the image of the original centralizer. -/
theorem centralizer_eq :
    Subgroup.centralizer (normalImage (N := N) W : Set (Ω ⧸ W)) =
      (Subgroup.centralizer (N : Set Ω)).map (QuotientGroup.mk' W) :=
  centralizer_quotient_eq_map_of_perfect N W (kernel_le_centralizer W hW)

include P hW in
omit [Group.IsPerfect N] in
/-- The new intersection is the actual image of the original normal/lower intersection. -/
theorem intersection_eq :
    normalImage (N := N) W ⊓ lowerImage (H := H) W =
      (N ⊓ H).map (QuotientGroup.mk' W) :=
  (MatchedQuotientGroups.image_intersection_eq _ _ _
    (by simpa using kernel_le_lower P W hW)).symm

/-- The complete source conclusion: a constructed matched pair, the two
unchanged character fields and equality of full centralizers. -/
theorem exists_pair :
    ∃ Q : CyclotomicMatchedPairData (normalImage (N := N) W) (lowerImage (H := H) W)
      (descendedTheta P W hW) (conjugationImage (normalImage (N := N) W)),
      (descendedTheta P W hW).field = θ.field ∧ Q.alpha.field = P.alpha.field ∧
      Subgroup.centralizer (normalImage (N := N) W : Set (Ω ⧸ W)) =
        (Subgroup.centralizer (N : Set Ω)).map (QuotientGroup.mk' W) :=
  ⟨pair P W hW, descendedTheta_field P W hW, pair_alpha_field P W hW,
    centralizer_eq W hW⟩

end Feit.CentralQuotientMatchedPair
