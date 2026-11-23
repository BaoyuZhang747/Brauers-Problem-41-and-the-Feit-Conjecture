import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-! ED4-O15, the zero-norm obstruction for a regular torus parameter.
On the actual character lattice, a fixed parameter and 1+a+a^2=0 force
every coordinate to have cube one. Four coordinates in a field cannot be
distinct third roots of unity, so a root e_i-e_j has value one. This
contradicts regularity. The character lattice (not a silently substituted
cocharacter lattice), its coordinate weights, the action and parameter are
retained explicitly. Binding the finite rational-matrix certificate to that
actual lattice is an original source-coordinate obligation. -/

set_option Elab.async false
namespace Feit.EvenDTrialityToralNormObstructionR44

variable {L K : Type} [AddCommGroup L] [Field K]

/-- A zero lattice norm, evaluated on the same fixed torus parameter,
forces order dividing three. -/
theorem parameter_cube_one (a : L →+ L) (t : Multiplicative L →* Kˣ)
    (hfixed : ∀ l, t (Multiplicative.ofAdd (a l)) = t (Multiplicative.ofAdd l))
    (hnorm : ∀ l, l + a l + a (a l) = 0) (l : L) :
    t (Multiplicative.ofAdd l) ^ 3 = 1 := by
  calc
    t (Multiplicative.ofAdd l) ^ 3 =
        t (Multiplicative.ofAdd l) * t (Multiplicative.ofAdd l) *
          t (Multiplicative.ofAdd l) := by simp [pow_succ, pow_two]
    _ = t (Multiplicative.ofAdd (l + a l + a (a l))) := by
      change _ = t (Multiplicative.ofAdd l * Multiplicative.ofAdd (a l) *
        Multiplicative.ofAdd (a (a l)))
      simp only [map_mul, hfixed]
    _ = 1 := by rw [hnorm]; exact map_one t

theorem four_cube_roots_collide (z : Fin 4 → Kˣ) (hz : ∀ i, z i ^ 3 = 1) :
    ∃ i j : Fin 4, i < j ∧ z i = z j := by
  classical
  let f : Fin 4 → rootsOfUnity 3 K := fun i => ⟨z i, (mem_rootsOfUnity 3 (z i)).mpr (hz i)⟩
  have hnot : ¬ Function.Injective f := by
    intro hf
    have h := (Nat.card_le_card_of_injective f hf).trans (card_rootsOfUnity K 3)
    norm_num at h
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hnot
  have he : z i = z j := congrArg Subtype.val hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i,j,hlt,he⟩
  · exact ⟨j,i,hgt,he.symm⟩

/-- A regular D4 torus parameter excludes zero norm, already using only
the difference roots among the original four coordinate weights. -/
theorem regular_parameter_norm_not_zero
    (a : L →+ L) (t : Multiplicative L →* Kˣ) (e : Fin 4 → L)
    (hfixed : ∀ l, t (Multiplicative.ofAdd (a l)) = t (Multiplicative.ofAdd l))
    (hregular : ∀ i j : Fin 4, i < j →
      t (Multiplicative.ofAdd (e i - e j)) ≠ 1) :
    ¬ ∀ l, l + a l + a (a l) = 0 := by
  intro hnorm
  obtain ⟨i,j,hij,he⟩ := four_cube_roots_collide
    (fun i => t (Multiplicative.ofAdd (e i)))
    (fun i => parameter_cube_one a t hfixed hnorm (e i))
  apply hregular i j hij
  rw [sub_eq_add_neg]
  change t (Multiplicative.ofAdd (e i) * (Multiplicative.ofAdd (e j))⁻¹) = 1
  rw [map_mul, map_inv, he, mul_inv_cancel]

end Feit.EvenDTrialityToralNormObstructionR44
