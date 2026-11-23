import Feit.E7OrderSixSelectedPowersR47

/-! Exact original q=p^f case dispatch. This is only the arithmetic used
to select the fixed-parent, mixed-parent or faithful-parent nine branch;
the actual rational-form/Jordan identification remains a separate original
source application. The retained family input already supplies p coprime12. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalResiduesR50
open E7OrderSixSelectedPowersR47

theorem square_residue (p : ℕ) (hp : p.Coprime 12) : p^2 % 12 = 1 := by
  rcases coprime_residues p hp with h | h | h | h <;>
    norm_num [Nat.pow_mod,h]

theorem even_power_residue (p f : ℕ) (hp : p.Coprime 12) (hf : Even f) :
    p^f % 12 = 1 := by
  obtain ⟨k,rfl⟩ := hf
  rw [show k+k=2*k by omega,pow_mul,Nat.pow_mod,square_residue p hp]
  simp

theorem odd_power_residue (p f : ℕ) (hp : p.Coprime 12) (hf : Odd f) :
    p^f % 12 = p % 12 := by
  obtain ⟨k,rfl⟩ := hf
  rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,square_residue p hp]
  simp

theorem original_residue_branches (p f : ℕ) (hp : p.Coprime 12) :
    ((p%12=1 ∨ p%12=11) ∧ (p^f%12=1 ∨ p^f%12=11)) ∨
    ((p%12=5 ∨ p%12=7) ∧ Even f ∧ p^f%12=1) ∨
    ((p%12=5 ∨ p%12=7) ∧ Odd f ∧ (p^f%12=5 ∨ p^f%12=7)) := by
  have hr := coprime_residues p hp
  by_cases hfixed : p%12=1 ∨ p%12=11
  · apply Or.inl
    refine ⟨hfixed,?_⟩
    rcases Nat.even_or_odd f with he | ho
    · exact Or.inl (even_power_residue p f hp he)
    · rw [odd_power_residue p f hp ho]
      exact hfixed
  · have hmixed : p%12=5 ∨ p%12=7 := by omega
    rcases Nat.even_or_odd f with he | ho
    · exact Or.inr (Or.inl ⟨hmixed,he,even_power_residue p f hp he⟩)
    · apply Or.inr ∘ Or.inr
      refine ⟨hmixed,ho,?_⟩
      rw [odd_power_residue p f hp ho]
      exact hmixed

set_option pp.maxSteps 20000 in
#check original_residue_branches
end Feit.E7OrderSixOriginalResiduesR50
