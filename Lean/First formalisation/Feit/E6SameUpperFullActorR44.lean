import Feit.E6OriginalCoverActorR38
import Feit.E6LiteralNormalRestrictionR44

/-! The SAME upper character forces invariance under the literal full natural
actor on S. The retained perfect-cover descent then constructs the full
original character stabilizer on N and the exact inner-element map.
Faithful/surjective natural action and its same lift are structural inputs;
no character-stabilizer equality or chosen actor equivalence is assumed. -/
noncomputable section
namespace Feit.E6SameUpperFullActorR44
open CentralInflationGeometryR11 CentralInflationTransportR34

variable {N Q A : Type} [Group N] [Group Q] [Group A] [Group.IsPerfect N]

/-- Derived full natural actor, retaining the same covering character. -/
theorem exists_full_actor (pi : N →* Q) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (rho : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = rho.character (pi n))
    (i : Q →* A) (hi : Function.Injective i)
    (j : A →* MulAut Q) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a q, i (j a q) = a * i q * a⁻¹)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (X : Irr A) (hX : ∀ q, X (i q) = rho.character q)
    (hC : ∀ n : N, MulAut.conj n ∈ chiN.automorphismStabilizer) :
    ∃ e : A ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      i.range.map e.toMonoidHom = innerSubgroup chiN.automorphismStabilizer hC ∧
      ∀ n, e.symm (innerMap chiN.automorphismStabilizer hC n) = i (pi n) := by
  have hfixed : rho.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro alpha _
    obtain ⟨a, rfl⟩ := hjsurj alpha
    intro q
    calc
      rho.character (j a q) = X (i (j a q)) := (hX _).symm
      _ = X (a * i q * a⁻¹) := congrArg X (hconj a q)
      _ = X (i q) := X.apply_conj (i q) a
      _ = rho.character q := hX q
  have hrange : j.range = rho.automorphismStabilizer :=
    (MonoidHom.range_eq_top.mpr hjsurj).trans hfixed.symm
  have hinnerAction (q : Q) : j (i q) = MulAut.conj q := by
    apply MulEquiv.ext
    intro r
    apply hi
    calc
      i (j (i q) r) = i q * i r * (i q)⁻¹ := hconj _ _
      _ = i (MulAut.conj q r) := by simp only [MulAut.conj_apply, map_mul, map_inv]
  obtain ⟨e, he, hinner⟩ := E6OriginalCoverActorR38.exists_natural_actor_equiv
    pi hpi hker chiN rho hinflate j hj hrange lift hlift i hinnerAction hC
  refine ⟨e, he, ?_, ?_⟩
  · ext a
    constructor
    · intro ha
      obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp ha
      obtain ⟨q, rfl⟩ := hg
      obtain ⟨n, rfl⟩ := hpi q
      exact ⟨n, (hinner n).symm.trans hga⟩
    · intro ha
      obtain ⟨n, rfl⟩ := ha
      exact Subgroup.mem_map.mpr ⟨i (pi n), ⟨pi n, rfl⟩, hinner n⟩
  · intro n
    rw [← hinner n, e.symm_apply_apply]

end Feit.E6SameUpperFullActorR44
