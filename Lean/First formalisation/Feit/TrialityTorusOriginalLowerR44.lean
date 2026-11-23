import Feit.TrialityTorusOriginalInverterR44
import Feit.OddDualityTheorem
import Feit.SelectorStabilizerGeometryR2
import Feit.VirtualFiberProductSource
import Feit.CharacterExtensionRestriction

/-! The actual potentially nonsplit toral lower group in triality Step5.
B is the original algebraic-torus normalizer inside the original ambient;
N is its finite torus and pi the outer projection. The pair stabilizer and
its E3 inverse image are defined literally. The rational inverter j from
the same-torus Lang calculation preserves these subgroups because inversion
commutes with every automorphism of N. We derive the odd-duality inputs and
obtain a field-preserving extension of the SAME theta. The original T1
intersection and odd cyclic quotient facts remain explicit structural
inputs; no split complement, order-two j or extension is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TrialityTorusOriginalLowerR44
open CharacterExtensions SelectorStabilizerGeometryR2

variable {B E : Type} [Group B] [Finite B] [Group E]
  (N : Subgroup B) [N.Normal] (theta : Irr N)

def pairStabilizer : Subgroup B :=
  (automorphisms theta).comap (conjugationAction N)

def primaryLower (pi : B →* E) (E3 : Subgroup E) : Subgroup B :=
  pairStabilizer N theta ⊓ E3.comap pi

variable (pi : B →* E) (E3 : Subgroup E)
  (j : B) (hinverter : ∀ n : N, conjugationAction N j n = n⁻¹)
  (hpi : pi j = 1)

include hinverter in
/-- The actual action on the finite torus is unchanged by conjugating b by j. -/
theorem conjugation_on_torus (b : B) :
    conjugationAction N (j * b * j⁻¹) = conjugationAction N b := by
  have hi (x : N) : (conjugationAction N j)⁻¹ x = x⁻¹ := by
    apply (conjugationAction N j).injective
    rw [MulAut.apply_inv_self, hinverter, inv_inv]
  rw [map_mul, map_mul, map_inv]
  apply DFunLike.ext
  intro x
  change conjugationAction N j
    (conjugationAction N b ((conjugationAction N j)⁻¹ x)) = conjugationAction N b x
  rw [hi, hinverter, map_inv, inv_inv]

include hinverter in
 theorem pair_conjugate_iff (b : B) :
    j * b * j⁻¹ ∈ pairStabilizer N theta ↔ b ∈ pairStabilizer N theta := by
  change conjugationAction N (j * b * j⁻¹) ∈ automorphisms theta ↔
    conjugationAction N b ∈ automorphisms theta
  rw [conjugation_on_torus N j hinverter]

include hinverter hpi in
 theorem primary_conjugate_iff (b : B) :
    j * b * j⁻¹ ∈ primaryLower N theta pi E3 ↔ b ∈ primaryLower N theta pi E3 := by
  change (j * b * j⁻¹ ∈ pairStabilizer N theta ∧ pi (j * b * j⁻¹) ∈ E3) ↔
    (b ∈ pairStabilizer N theta ∧ pi b ∈ E3)
  rw [pair_conjugate_iff N theta j hinverter]
  simp only [map_mul, map_inv, hpi, one_mul, inv_one, mul_one]

include hinverter hpi in
 theorem inverter_normalizes_primary :
    j ∈ Subgroup.normalizer (primaryLower N theta pi E3 : Set B) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro b
  exact (primary_conjugate_iff N theta pi E3 j hinverter hpi b).symm

def primaryAutomorphism : MulAut (primaryLower N theta pi E3) :=
  (primaryLower N theta pi E3).normalizerMonoidHom
    ⟨j, inverter_normalizes_primary N theta pi E3 j hinverter hpi⟩

variable (hintersection : pairStabilizer N theta ⊓ pi.ker = N)

include hintersection in
 theorem normal_le_primary : N ≤ primaryLower N theta pi E3 := by
  intro n hn
  have h : n ∈ pairStabilizer N theta ⊓ pi.ker := by rwa [hintersection]
  exact ⟨h.1, by change pi n ∈ E3; rw [h.2]; exact E3.one_mem⟩

local notation "U3" => primaryLower N theta pi E3
local notation "N3" => N.subgroupOf U3
local notation "a" => primaryAutomorphism N theta pi E3 j hinverter hpi

 theorem normal_map : (N3).map (a).toMonoidHom = N3 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (inferInstance : N.Normal).conj_mem (y : B) hy j
  · intro hx
    refine ⟨(a).symm x, ?_, (a).apply_symm_apply x⟩
    exact (inferInstance : N.Normal).conj_mem (x : B) hx j⁻¹

include hintersection hpi in
 theorem quotient_fixed (x : U3) :
    QuotientGroup.mk' N3 (a x) = QuotientGroup.mk' N3 x := by
  apply QuotientGroup.eq.mpr
  change ((a x : U3) : B)⁻¹ * (x : B) ∈ N
  apply hintersection.le
  refine ⟨(pairStabilizer N theta).mul_mem
    ((pairStabilizer N theta).inv_mem (a x).property.1) x.property.1, ?_⟩
  change pi (((a x : U3) : B)⁻¹ * (x : B)) = 1
  change pi ((j * (x : B) * j⁻¹)⁻¹ * (x : B)) = 1
  simp only [map_mul, map_inv, hpi, one_mul, inv_one, mul_one, inv_mul_cancel]

include hintersection hinverter hpi in
/-- Apply the retained odd-duality theorem on the literal nonsplit lower
preimage, with all character invariance/duality/quotient equations derived. -/
theorem original_lower_odd_extension
    [IsCyclic (U3 ⧸ N3)] (hodd : Odd (Nat.card (U3 ⧸ N3)))
    (hBrauer : BrauerRealisationInput U3) :
    ∃ Y : CharacterExtensions N3
      (normalCharacter N theta U3 (normal_le_primary N theta pi E3 hintersection)),
      Y.val.field = theta.field := by
  let hle := normal_le_primary N theta pi E3 hintersection
  let theta3 := normalCharacter N theta U3 hle
  have hinv (b : U3) (n : N3) : theta3 (conjugationAction N3 b n) = theta3 n := by
    rw [normalCharacter_apply, normalCharacter_apply]
    have hb : conjugationAction N (b : B) ∈ automorphisms theta := b.property.1
    exact (Irr.automorphism_eq_self_iff _ theta).mp hb
      (Subgroup.subgroupOfEquivOfLe hle n)
  have hdual (n : N3) : theta3 (subgroupAut N3 a (normal_map N theta pi E3 j hinverter hpi) n) =
      star (theta3 n) := by
    rw [normalCharacter_apply, normalCharacter_apply]
    have he : Subgroup.subgroupOfEquivOfLe hle
        (subgroupAut N3 a (normal_map N theta pi E3 j hinverter hpi) n) =
        (Subgroup.subgroupOfEquivOfLe hle n)⁻¹ := by
      apply Subtype.ext
      exact congrArg Subtype.val (hinverter (Subgroup.subgroupOfEquivOfLe hle n))
    rw [he, VirtualFiberProduct.irr_inv]
  obtain ⟨Y, _, hfield, _⟩ := odd_duality N3 theta3 hodd hBrauer hinv a
    (normal_map N theta pi E3 j hinverter hpi) hdual
    (quotient_fixed N theta pi E3 j hinverter hpi hintersection)
  exact ⟨Y, hfield.trans (normalCharacter_field N theta U3 hle)⟩

end Feit.TrialityTorusOriginalLowerR44
