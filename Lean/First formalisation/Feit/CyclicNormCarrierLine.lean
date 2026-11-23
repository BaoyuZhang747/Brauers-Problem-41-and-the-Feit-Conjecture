import Feit.CyclicNormCarrier
import Mathlib.Data.Complex.Basic

/-!
# The prescribed line on the actual cyclic norm carrier

The compatible value on h and the given line on M determine a unique genuine
complex unit-valued homomorphism on <M,h>. The actual power h^f in M is used;
neither splitting nor a direct-product decomposition is assumed.
-/

noncomputable section
namespace Feit.CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]
  (N M : Subgroup A) [N.Normal] (h : A)
  (hMN : M ≤ N) (hc : h ∈ Subgroup.centralizer (M : Set A))
  (hp : h ^ period N h ∈ M)

section Quotient
variable [carrierNormal : (M.subgroupOf (carrier M h)).Normal]

include hMN hc hp in
theorem quotient_generator_order :
    orderOf (QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h)) = period N h := by
  apply orderOf_eq_orderOf_iff.mpr
  intro k
  constructor
  · intro hk
    have hm : generator M h ^ k ∈ M.subgroupOf (carrier M h) :=
      (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h ^ k) = 1
        simpa only [map_pow] using hk)
    have hn : h ^ k ∈ N := hMN hm
    have he : QuotientGroup.mk' N (h ^ k) = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    simpa only [map_pow] using he
  · intro hk
    have hn : h ^ k ∈ N :=
      (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' N (h ^ k) = 1
        simpa only [map_pow] using hk)
    have hm : h ^ k ∈ M := (intersection N M h hMN hc hp).le
      ⟨(carrier M h).pow_mem (generator_mem M h) k, hn⟩
    have he : QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h ^ k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hm
    simpa only [map_pow] using he

include hMN hc hp in
theorem quotient_generator :
    Subgroup.zpowers (QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h)) = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (M.subgroupOf (carrier M h)) q
  obtain ⟨m, i, he⟩ := exists_reduced N M h hMN hc hp x
  let mH : carrier M h := ⟨m, le_carrier M h m.property⟩
  have heH : mH * generator M h ^ (i : ℕ) = x := Subtype.ext he
  have hm : QuotientGroup.mk' (M.subgroupOf (carrier M h)) mH = 1 :=
    (QuotientGroup.eq_one_iff _).mpr m.property
  refine ⟨(i : ℤ), ?_⟩
  have hq := congrArg (QuotientGroup.mk' (M.subgroupOf (carrier M h))) heH
  simpa only [map_mul, map_pow, hm, one_mul, zpow_natCast] using hq

include hMN hc hp in
theorem quotient_card : Nat.card (carrier M h ⧸ M.subgroupOf (carrier M h)) = period N h := by
  have he := Nat.card_zpowers (QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h))
  rw [quotient_generator N M h hMN hc hp, Subgroup.card_top] at he
  exact he.trans (quotient_generator_order N M h hMN hc hp)

include hc in
theorem generator_conjugation_eq_one :
    conjugationAction (M.subgroupOf (carrier M h)) (generator M h) = 1 := by
  apply MulEquiv.ext
  intro m
  apply Subtype.ext
  apply Subtype.ext
  change h * ((m : carrier M h) : A) * h⁻¹ = ((m : carrier M h) : A)
  have he := hc _ m.property
  change ((m : carrier M h) : A) * h = h * ((m : carrier M h) : A) at he
  rw [← he]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- The original line transported to the actual normal subgroup of the carrier. -/
def subgroupLine (β : M →* ℂˣ) : M.subgroupOf (carrier M h) →* ℂˣ :=
  β.comp (Subgroup.subgroupOfEquivOfLe (le_carrier M h)).toMonoidHom

include hc in
theorem line_conjugation (β : M →* ℂˣ) (c : ℂˣ) :
    (subgroupLine M h β).comp
      (conjugationAction (M.subgroupOf (carrier M h)) (generator M h)).toMonoidHom =
      (MulAut.conj c).toMonoidHom.comp (subgroupLine M h β) := by
  rw [generator_conjugation_eq_one M h hc]
  apply MonoidHom.ext
  intro m
  change subgroupLine M h β m = c * subgroupLine M h β m * c⁻¹
  simp [mul_comm, mul_left_comm]

include hMN hc hp in
theorem line_power (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩) :
    c ^ orderOf (QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h)) =
      subgroupLine M h β (CyclicQuotientActionExtension.powerElement
        (M.subgroupOf (carrier M h)) (generator M h)) := by
  rw [quotient_generator_order N M h hMN hc hp, hβ]
  apply congrArg β
  apply Subtype.ext
  change h ^ period N h = h ^ orderOf
    (QuotientGroup.mk' (M.subgroupOf (carrier M h)) (generator M h))
  rw [quotient_generator_order N M h hMN hc hp]

end Quotient

include hMN hc hp in
theorem carrier_ne_top (hproper : M ≠ N) : carrier M h ≠ ⊤ := by
  intro htop
  have he := intersection N M h hMN hc hp
  rw [htop, top_inf_eq] at he
  exact hproper he.symm

/-- A genuine line on the actual carrier, respecting the prescribed power. -/
def line (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩) : carrier M h →* ℂˣ := by
  letI := normal_in_carrier M h hc
  exact CyclicQuotientActionExtension.extend (M.subgroupOf (carrier M h)) (generator M h)
    (subgroupLine M h β) c (line_conjugation M h hc β c)
    (quotient_generator N M h hMN hc hp) (line_power N M h hMN hc hp β c hβ)

@[simp] theorem line_generator (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩) :
    line N M h hMN hc hp β c hβ (generator M h) = c := by
  letI := normal_in_carrier M h hc
  exact CyclicQuotientActionExtension.extend_generator _ _ _ _ _ _ _

@[simp] theorem line_subgroup (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩) (m : M) :
    line N M h hMN hc hp β c hβ (Subgroup.inclusion (le_carrier M h) m) = β m := by
  letI := normal_in_carrier M h hc
  exact CyclicQuotientActionExtension.extend_subgroup _ _ _ _ _ _ _
    ((Subgroup.subgroupOfEquivOfLe (le_carrier M h)).symm m)

include hMN hc in
/-- The two prescribed restrictions determine the line uniquely. -/
theorem existsUnique_line (β : M →* ℂˣ) (c : ℂˣ)
    (hβ : c ^ period N h = β ⟨h ^ period N h, hp⟩) :
    ∃! Y : carrier M h →* ℂˣ,
      Y.comp (Subgroup.inclusion (le_carrier M h)) = β ∧ Y (generator M h) = c := by
  letI := normal_in_carrier M h hc
  refine ⟨line N M h hMN hc hp β c hβ, ⟨?_, line_generator N M h hMN hc hp β c hβ⟩, ?_⟩
  · apply MonoidHom.ext
    exact line_subgroup N M h hMN hc hp β c hβ
  · intro Y hY
    apply CyclicQuotientActionExtension.hom_ext (M.subgroupOf (carrier M h)) (generator M h)
      (quotient_generator N M h hMN hc hp)
    · apply MonoidHom.ext
      intro m
      have he := DFunLike.congr_fun hY.1 (Subgroup.subgroupOfEquivOfLe (le_carrier M h) m)
      exact he.trans (line_subgroup N M h hMN hc hp β c hβ
        (Subgroup.subgroupOfEquivOfLe (le_carrier M h) m)).symm
    · exact hY.2.trans (line_generator N M h hMN hc hp β c hβ).symm

end Feit.CyclicNormCarrier
