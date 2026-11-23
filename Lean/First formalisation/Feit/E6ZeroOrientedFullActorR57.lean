import Feit.E6ZeroOrbitFullActorR57
import Feit.FiniteAdditiveCharacterFieldR2
import Feit.CyclotomicConjugation

/-! The original oriented 012/021 actor on the SAME simple-group character.
The cubic value field excludes complex-conjugation fixation. The actual graph
duality and two-coset automorphism normal form then identify the full stabilizer
of the SAME upper trace. The retained perfect-cover transport preserves the
prescribed character and lift. All original field/graph/model applicability
remains explicit; no three-label or all-automorphism surrogate is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedFullActorR57

universe u

/-- Exact cubic values cannot all be real, using the retained primitive root. -/
theorem cubic_not_real {T : Type u} (chi : T → ℂ)
    (hfield : characterField chi = cyclotomicField 3) :
    ¬ ∀ t, star (chi t) = chi t := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hreal
  have hroot := FiniteAdditiveCharacterFieldR2.root_primitive 3
  have hmem : FiniteAdditiveCharacterFieldR2.root 3 ∈ characterField chi := by
    rw [hfield]
    exact mem_cyclotomicField_of_pow_eq_one hroot.pow_eq_one
  have hr : star (FiniteAdditiveCharacterFieldR2.root 3) =
      FiniteAdditiveCharacterFieldR2.root 3 :=
    (fixes_characterField_iff chi complexConjugationRat).mpr hreal _ hmem
  have hinv : (FiniteAdditiveCharacterFieldR2.root 3)⁻¹ =
      FiniteAdditiveCharacterFieldR2.root 3 :=
    (Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one hroot.pow_eq_one (by decide))).trans hr
  have hsquare : FiniteAdditiveCharacterFieldR2.root 3 ^ 2 = 1 := by
    calc
      FiniteAdditiveCharacterFieldR2.root 3 ^ 2 =
          FiniteAdditiveCharacterFieldR2.root 3 *
            (FiniteAdditiveCharacterFieldR2.root 3)⁻¹ := by rw [hinv, pow_two]
      _ = 1 := mul_inv_cancel₀ (hroot.ne_zero (by decide))
  have hdiv := hroot.dvd_of_pow_eq_one 2 hsquare
  norm_num at hdiv

variable {S A Q : Type u} [Group S] [Group A] [Group Q]

/-- The actual two cosets and graph duality give the entire stabilizer. -/
theorem full_stabilizer_range
    (i : S →* A) (j : A →* MulAut S)
    (hconj : ∀ b s, i (j b s) = b * i s * b⁻¹)
    (rho : Irr S) (upper : Irr A) (htrace : ∀ s, upper (i s) = rho s)
    (hfield : rho.field = cyclotomicField 3)
    (gamma : MulAut S) (hdual : ∀ s, rho (gamma s) = star (rho s))
    (hform : ∀ a : MulAut S, ∃ b : A, a = j b ∨ a = j b * gamma) :
    j.range = rho.realization.automorphismStabilizer := by
  have hfix := E6ZeroOrbitFullActorR57.upper_trace_invariant i j hconj rho upper htrace
  have hnonreal := cubic_not_real (rho : S → ℂ) hfield
  ext a
  constructor
  · rintro ⟨b, rfl⟩ s
    simpa only [Irr.realization_character] using hfix b s
  · intro ha
    obtain ⟨b, heq | heq⟩ := hform a
    · exact ⟨b, heq.symm⟩
    · exfalso
      apply hnonreal
      intro s
      have hafix : rho (a s) = rho s := by
        simpa only [Irr.realization_character] using ha s
      calc
        star (rho s) = rho (gamma s) := (hdual s).symm
        _ = rho ((j b) (gamma s)) := (hfix b _).symm
        _ = rho (a s) := by rw [heq]; rfl
        _ = rho s := hafix

/-- Attach the same perfect cover, character, actor lift and inner maps. -/
theorem exists_natural_cover_actor [Group.IsPerfect Q]
    (i : S →* A) (hi : Function.Injective i)
    (j : A →* MulAut S) (hj : Function.Injective j)
    (hconj : ∀ b s, i (j b s) = b * i s * b⁻¹)
    (rho : Irr S) (upper : Irr A) (htrace : ∀ s, upper (i s) = rho s)
    (hfield : rho.field = cyclotomicField 3)
    (gamma : MulAut S) (hdual : ∀ s, rho (gamma s) = star (rho s))
    (hform : ∀ a : MulAut S, ∃ b : A, a = j b ∨ a = j b * gamma)
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = rho (pi q))
    (lift : A →* MulAut Q)
    (hlift : ∀ b q, pi (lift b q) = j b (pi q))
    (hB : ∀ q : Q, MulAut.conj q ∈ chiQ.automorphismStabilizer) :
    ∃ e : A ≃* chiQ.automorphismStabilizer,
      (∀ b, (e b : MulAut Q) = lift b) ∧
      ∀ q, e (i (pi q)) =
        CentralInflationGeometryR11.innerMap chiQ.automorphismStabilizer hB q := by
  have hrange := full_stabilizer_range i j hconj rho upper htrace hfield gamma hdual hform
  have hinflate' : ∀ q, chiQ.character q = rho.realization.character (pi q) := by
    simpa only [Irr.realization_character] using hinflate
  exact E6OriginalCoverActorR38.exists_natural_actor_equiv pi hpi hker
    chiQ rho.realization hinflate' j hj hrange lift hlift i
    (E6ZeroOrbitFullActorR57.inner_action i hi j hconj) hB

end Feit.E6ZeroOrientedFullActorR57
