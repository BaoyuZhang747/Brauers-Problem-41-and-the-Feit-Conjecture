import Feit.E6OriginalCoverActorR38
import Feit.CharacterTypes

/-! The original ZERO length-three actor. The SAME upper trace proves that
the actual S-by-E actor fixes the selected constituent. The actual three
distinct diagonal labels and the structural three-coset normal form then
identify its entire character stabilizer. These are original geometric
application data, not a published stabilizer conclusion. The final existing
perfect-cover transport preserves the prescribed cover character and lift. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitFullActorR57

universe u
variable {S A Q : Type u} [Group S] [Group A] [Group Q]

/-- The same upper character and literal conjugation give actor invariance. -/
theorem upper_trace_invariant
    (i : S →* A) (j : A →* MulAut S)
    (hconj : ∀ b s, i (j b s) = b * i s * b⁻¹)
    (rho : Irr S) (upper : Irr A) (htrace : ∀ s, upper (i s) = rho s) :
    ∀ b s, rho (j b s) = rho s := by
  intro b s
  rw [← htrace, hconj, Irr.apply_conj, htrace]

/-- Literal inner coordinates; no full-automorphism surjectivity is assumed. -/
theorem inner_action
    (i : S →* A) (hi : Function.Injective i) (j : A →* MulAut S)
    (hconj : ∀ b s, i (j b s) = b * i s * b⁻¹) :
    ∀ s, j (i s) = MulAut.conj s := by
  intro s
  apply MulEquiv.ext
  intro t
  apply hi
  simpa only [MulAut.conj_apply, map_mul, map_inv] using hconj (i s) t

/-- Three distinct actual labels exclude precisely the nontrivial diagonal
cosets. The normal form is structural and does not mention a stabilizer. -/
theorem full_stabilizer_range
    (i : S →* A) (j : A →* MulAut S)
    (hconj : ∀ b s, i (j b s) = b * i s * b⁻¹)
    (rho : Irr S) (upper : Irr A) (htrace : ∀ s, upper (i s) = rho s)
    (delta : MulAut S) (labels : Fin 3 → Irr S)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ s, rho ((delta ^ (k : ℕ)) s) = labels k s)
    (hform : ∀ a : MulAut S, ∃ b : A, ∃ k : Fin 3,
      a = j b * delta ^ (k : ℕ)) :
    j.range = rho.realization.automorphismStabilizer := by
  have hfix := upper_trace_invariant i j hconj rho upper htrace
  ext a
  constructor
  · rintro ⟨b, rfl⟩ s
    simpa only [Irr.realization_character] using hfix b s
  · intro ha
    have hafix (s : S) : rho (a s) = rho s := by
      simpa only [Irr.realization_character] using ha s
    obtain ⟨b, k, heq⟩ := hform a
    have hk : k = 0 := by
      apply hlabels
      apply Irr.ext
      intro s
      calc
        labels k s = rho ((delta ^ (k : ℕ)) s) := (htransport k s).symm
        _ = rho ((j b) ((delta ^ (k : ℕ)) s)) := (hfix b _).symm
        _ = rho (a s) := by rw [heq]; rfl
        _ = rho s := hafix s
        _ = labels 0 s := by rw [hzero]
    refine ⟨b, ?_⟩
    simpa only [hk, Fin.val_zero, pow_zero, mul_one] using heq.symm

/-- Attach the same actual perfect central cover and prescribed character,
using the derived full range and the retained natural-cover theorem. -/
theorem exists_natural_cover_actor [Group.IsPerfect Q]
    (i : S →* A) (hi : Function.Injective i)
    (j : A →* MulAut S) (hj : Function.Injective j)
    (hconj : ∀ b s, i (j b s) = b * i s * b⁻¹)
    (rho : Irr S) (upper : Irr A) (htrace : ∀ s, upper (i s) = rho s)
    (delta : MulAut S) (labels : Fin 3 → Irr S)
    (hlabels : Function.Injective labels) (hzero : labels 0 = rho)
    (htransport : ∀ k : Fin 3, ∀ s, rho ((delta ^ (k : ℕ)) s) = labels k s)
    (hform : ∀ a : MulAut S, ∃ b : A, ∃ k : Fin 3,
      a = j b * delta ^ (k : ℕ))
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
  have hrange := full_stabilizer_range i j hconj rho upper htrace delta labels
    hlabels hzero htransport hform
  have hinflate' : ∀ q, chiQ.character q = rho.realization.character (pi q) := by
    simpa only [Irr.realization_character] using hinflate
  exact E6OriginalCoverActorR38.exists_natural_actor_equiv pi hpi hker
    chiQ rho.realization hinflate' j hj hrange lift hlift i
    (inner_action i hi j hconj) hB

end Feit.E6ZeroOrbitFullActorR57
