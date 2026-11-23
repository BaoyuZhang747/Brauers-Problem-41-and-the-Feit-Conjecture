import Feit.OrdinaryUniformRootCosetR6

/-! Literal graph inversion on scalar cosets. The finite-support application
in typea_assembly.tex 43--60 will use these actual field calculations. -/

noncomputable section
namespace Feit.ScalarGraphFixedCosetsR6

variable {L : Type*} [Field L]

theorem finite_subgroup_eq_roots (H : Subgroup Lˣ) [Finite H] :
    H = rootsOfUnity (Nat.card H) L := by
  letI : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    rw [mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : H)))
  · exact card_rootsOfUnity L (Nat.card H)

def graphFixed (H : Subgroup Lˣ) (z x : Lˣ) : Prop := x⁻¹*(z*x⁻¹) ∈ H

theorem ratio_square_mem (H : Subgroup Lˣ) {z lam x : Lˣ}
    (hlam : graphFixed H z lam) (hx : graphFixed H z x) :
    (lam⁻¹*x)^2 ∈ H := by
  have h := H.mul_mem (H.inv_mem hx) hlam
  convert h using 1
  calc
    _ = (z⁻¹*z)*((lam⁻¹*x)^2) := by simp
    _ = _ := by simp only [pow_two, mul_inv_rev, inv_inv]; ac_rfl

theorem mem_double_coset (k : ℕ) {z lam x : Lˣ}
    (hlam : graphFixed (rootsOfUnity k L) z lam)
    (hx : graphFixed (rootsOfUnity k L) z x) :
    x ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam := by
  have h := ratio_square_mem (rootsOfUnity k L) hlam hx
  rw [mem_rootsOfUnity] at h
  change lam⁻¹*x ∈ rootsOfUnity (2*k) L
  rw [mem_rootsOfUnity, pow_mul]
  exact h

theorem root_power_sign (k : ℕ) {u : Lˣ} (hu : u^(2*k)=1) :
    u^k=1 ∨ u^k= -1 := by
  apply Units.sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa [← pow_mul, Nat.mul_comm] using hu

theorem large_coset_eq_small_union (k : ℕ) (lam mu : Lˣ)
    (hmu : mu ∈ OrdinaryUniformRootCosetR6.coset (2*k) lam)
    (hnot : mu ∉ OrdinaryUniformRootCosetR6.coset k lam) :
    OrdinaryUniformRootCosetR6.coset (2*k) lam =
      OrdinaryUniformRootCosetR6.coset k lam ∪ OrdinaryUniformRootCosetR6.coset k mu := by
  have hm : (lam⁻¹*mu)^k= -1 := by
    have hh : (lam⁻¹*mu)^(2*k)=1 := (mem_rootsOfUnity _ _).mp hmu
    apply (root_power_sign k hh).resolve_left
    intro he
    exact hnot ((mem_rootsOfUnity _ _).mpr he)
  ext x
  constructor
  · intro hx
    have hh : (lam⁻¹*x)^(2*k)=1 := (mem_rootsOfUnity _ _).mp hx
    rcases root_power_sign k hh with hpos | hneg
    · exact Or.inl ((mem_rootsOfUnity _ _).mpr hpos)
    · right
      change mu⁻¹*x ∈ rootsOfUnity k L
      rw [mem_rootsOfUnity]
      have he : mu⁻¹*x = (lam⁻¹*mu)⁻¹*(lam⁻¹*x) := by group
      rw [he, mul_pow, inv_pow, hm, hneg]
      simp
  · rintro (hx | hx)
    · exact rootsOfUnity_le_of_dvd (dvd_mul_left k 2) hx
    · have h1 : lam⁻¹*mu ∈ rootsOfUnity (2*k) L := hmu
      have h2 : mu⁻¹*x ∈ rootsOfUnity (2*k) L :=
        rootsOfUnity_le_of_dvd (dvd_mul_left k 2) hx
      have hh := (rootsOfUnity (2*k) L).mul_mem h1 h2
      simpa [mul_assoc] using hh

end Feit.ScalarGraphFixedCosetsR6
