import Feit.E7RationalParentConductorR43
import Feit.SourceCyclicPrescribedExtension

/-! The paired-character upper step used by faithful B3.
An actual odd-middle duality supplies the field-preserving middle extension.
The already proved prescribed-extension theorem then selects one X, and the
fixed-convention conductor theorem bounds this SAME X. Neither extension nor
either desired field bound is supplied. Quadraticity, base ramification and
the original stable basic sets remain explicit original/source inputs. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3PairedUpperR44
open NumberField CyclicSemidirectDetectorGeometry CharacterExtensions
  SourceCyclicConductorR2

variable {A : Type} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (phi : A)
  (hsplit : N.IsComplement' (Subgroup.zpowers phi))
  (a m : ℕ) (ho : orderOf phi = 2 ^ a * m) (hm : Odd m)
  (rho : Irr N)

local notation "B" => overgroup N phi (2 ^ a)
local notation "NB" => N.subgroupOf B
local notation "rhoB" => normalCharacter N rho B le_sup_left

include hsplit ho hm in
/-- The original odd duality and fixed basic sets select the upper character
once, retaining its exact middle restriction and both field bounds. -/
theorem exists_same_upper
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hB : BrauerRealisationInput B)
    (hinv : ∀ g : A, ∀ n : N, rho (MulAut.conjNormal g n) = rho n)
    (j : MulAut B) (hj : (NB).map j.toMonoidHom = NB)
    (hdual : ∀ n : NB, rhoB (subgroupAut NB j hj n) = star (rhoB n))
    (hquot : ∀ b : B, QuotientGroup.mk' NB (j b) = QuotientGroup.mk' NB b)
    (hquadratic : Module.finrank ℚ rho.field ≤ 2)
    (r : ℕ) (hr : 0 < r)
    (hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ r →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 rho.field) = 1)
    (C : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (C ell hell).SerreLatticeIndependenceInput ∧ (C ell hell).NavarroStableTraceInput N)
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt N (complement phi m) rho ell (C ell hell))) :
    ∃ X : CharacterExtensions N rho,
      (∀ b : B, X (b : A) ∈ rho.field) ∧
      (restriction N rho B le_sup_left X).val.field = rho.field ∧
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
      (∀ b : B, X (b : A) ∈ cyclotomicField (8 * r)) ∧
      X.val.conductor ∣ 8 * 2 ^ a * r := by
  letI := overgroup_normal N phi hsplit (2 ^ a)
  letI : IsCyclic (B ⧸ NB) := overgroup_quotient_cyclic N phi hsplit _
  have hodd : Odd (Nat.card (B ⧸ NB)) := by
    rw [E7RationalParentConductorR43.middle_quotient_card N phi hsplit a m ho hm]
    exact hm
  have hinvB (b : B) (n : NB) : rhoB (conjugationAction NB b n) = rhoB n := by
    rw [normalCharacter_apply, normalCharacter_apply]
    exact hinv (b : A) (Subgroup.subgroupOfEquivOfLe (show N ≤ B from le_sup_left) n)
  obtain ⟨alpha, _, halphaField, _⟩ :=
    odd_duality NB rhoB hodd hB hinvB j hj hdual hquot
  have halphaN (n : N) : alpha.val ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = rho n := by
    have h := alpha.property ⟨⟨n.val, (show N ≤ B from le_sup_left) n.property⟩, n.property⟩
    have he : Subgroup.subgroupOfEquivOfLe (show N ≤ B from le_sup_left)
        ⟨⟨n.val, (show N ≤ B from le_sup_left) n.property⟩, n.property⟩ = n := Subtype.ext rfl
    simpa only [normalCharacter_apply, he] using h
  have hfield : alpha.val.field = rho.field := by
    simpa only [normalCharacter_field] using halphaField
  obtain ⟨Z⟩ := SourceCyclicDetectorGroups.nonempty_prescribed_extension N phi hsplit
    (2 ^ a) rho alpha.val hinv halphaN
  let X : CharacterExtensions N rho := ⟨Z.val, fun n =>
    (Z.property ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩).trans (halphaN n)⟩
  have hbound := quadratic_field_and_conductor N phi hsplit a m ho hm hA hN rho hinv
    hquadratic r hr hbase C hpublished hsets alpha.val halphaN hfield Z
  have hC : HasCyclotomicConductor rho.field := by
    rw [← rho.realization_field]
    exact rho.realization.hasCyclotomicConductor
  have hbaseField := (LowerFieldUnramifiedR2.quadratic_field_and_conductor
    rho.field hC hquadratic hr hbase).1
  have hvalues (b : B) : X (b : A) ∈ rho.field := by
    change Z (b : A) ∈ rho.field
    rw [Z.property b, ← hfield]
    exact mem_characterField (alpha.val : B → ℂ) b
  have hrestriction : (restriction N rho B le_sup_left X).val = alpha.val := by
    apply Irr.ext
    intro b
    exact (restriction_apply N rho B le_sup_left X b).trans (Z.property b)
  exact ⟨X, hvalues, by rw [hrestriction, hfield], hbound.1,
    fun b => hbaseField (hvalues b), hbound.2⟩

end Feit.B3PairedUpperR44
