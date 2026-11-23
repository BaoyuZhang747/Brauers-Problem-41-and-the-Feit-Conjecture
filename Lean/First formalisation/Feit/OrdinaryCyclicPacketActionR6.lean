import Feit.OrdinaryCyclicPacketSumR6

/-! The actual normal restriction packet carries ambient conjugation. A
subgroup whose product with the normal subgroup is the whole ambient group
already acts transitively. No action on an abstract indexing set is supplied. -/

noncomputable section
namespace Feit.OrdinaryCyclicPacketActionR6
open OrdinaryCyclicPacketSumR6

variable {G A : Type} [Group G] [Group A] [Finite G]
  (N : Subgroup G) [N.Normal] (rho : Irr G) (j : A →* G)

abbrev action : MulAction A (Packet N rho) where
  smul a chi := ⟨Irr.automorphism (MulAut.conjNormal (j a)) chi.val, by
    change characterInnerProduct _ ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [OrdinaryCliffordOrbitR3.pairing_conjugate]
    exact chi.property⟩
  one_smul chi := by
    apply Subtype.ext
    change Irr.automorphism (MulAut.conjNormal (j 1)) chi.val = chi.val
    simp only [map_one, Irr.automorphism_one]
  mul_smul a b chi := by
    apply Subtype.ext
    change Irr.automorphism (MulAut.conjNormal (j (a*b))) chi.val =
      Irr.automorphism (MulAut.conjNormal (j a))
        (Irr.automorphism (MulAut.conjNormal (j b)) chi.val)
    simp only [map_mul, Irr.automorphism_mul]

theorem inner_fixes (n : N) (chi : Irr N) :
    Irr.automorphism (MulAut.conjNormal (n : G)) chi = chi := by
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro x
  change chi (n * x * n⁻¹) = chi x
  exact chi.apply_conj x n

theorem pretransitive
    (cover : ∀ g : G, ∃ n : N, ∃ a : A, g = (n : G) * j a) :
    letI := action N rho j
    MulAction.IsPretransitive A (Packet N rho) := by
  letI := action N rho j
  constructor
  intro chi xi
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho
    chi.val xi.val chi.property xi.property
  obtain ⟨n, a, rfl⟩ := cover g
  refine ⟨a, Subtype.ext ?_⟩
  change Irr.automorphism (MulAut.conjNormal (j a)) chi.val = xi.val
  rw [map_mul, Irr.automorphism_mul, inner_fixes] at hg
  exact hg

end Feit.OrdinaryCyclicPacketActionR6
