import Feit.OddDOriginalProjectorConstituentR54
import Feit.VirtualFiberProductTransport

/-! The case-B character interchange on the SAME original projector space.
The rational element r is the previously constructed Lang-corrected element;
its action on h is internal original geometry. A constituent is selected
from this actual space, and its distinct conjugate and equal multiplicity
are derived. No character swap, occurrence, degree or pairing result is an
input. This does not assert the complete two-character census or weight one. -/
noncomputable section
open scoped commutatorElement
namespace Feit.OddDOriginalCaseBConstituentsR54

variable {G Z W : Type*} [Group G] [Group Z]
  (B : Subgroup G) [B.Normal] [Finite B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (R : Representation ℂ G W)
  (z : Z →* Subgroup.center B) (lambda : Z →* ℂˣ)
  (hscalar : ∀ c : Z, (R.comp B.subtype) (z c : B) =
    (lambda c : ℂ) • (1 : Module.End ℂ W))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)
  (r : G) (c0 : Z) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B)
  (hflip : (MulAut.conjNormal r) (h : B) = (z c0 : B) * (h : B))

include hscalar hcomm hpair hindex hnegative hflip in
/-- Two distinct actual constituents of the same projector have the same
nonzero pairing, and their common degree is the original Heisenberg degree. -/
theorem exists_original_conjugate_constituents :
    ∃ chi psi : OrdinaryIrreducibleCharacter B,
      chi.degree = d ∧ psi.degree = d ∧
      chi.character ≠ psi.character ∧
      characterInnerProduct chi.character (Representation.character (R.comp B.subtype)) ≠ 0 ∧
      characterInnerProduct psi.character (Representation.character (R.comp B.subtype)) =
        characterInnerProduct chi.character (Representation.character (R.comp B.subtype)) ∧
      (∀ n : B, psi.character n = chi.character ((MulAut.conjNormal r) n)) := by
  classical
  obtain ⟨chi, f, hf, hd⟩ :=
    OddDOriginalProjectorConstituentR54.exists_original_constituent
      (R.comp B.subtype) z lambda hscalar hcomm hpair d hindex
  let a : MulAut B := MulAut.conjNormal r
  let psi := chi.pullback a.toMonoidHom a.surjective
  letI : Representation.IsIrreducible chi.representation := chi.irreducible
  have hfinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hzscalar : chi.representation (z c0 : B) =
      (-1 : ℂ) • (1 : Module.End ℂ (Fin chi.dimension → ℂ)) := by
    apply LinearMap.ext
    intro v
    apply hfinj
    rw [f.isIntertwining]
    change (R.comp B.subtype) (z c0 : B) (f v) = f ((-1 : ℂ) • v)
    rw [hscalar, hnegative]
    simp
  have hvalue : psi.character (h : B) = -chi.character (h : B) := by
    change chi.character (a (h : B)) = -chi.character (h : B)
    rw [show a (h : B) = (z c0 : B) * (h : B) from hflip]
    change LinearMap.trace ℂ _ (chi.representation ((z c0 : B) * (h : B))) = _
    rw [map_mul, hzscalar]
    simp [OrdinaryIrreducibleCharacter.character, Representation.character]
  have hnonzero : chi.character (h : B) ≠ 0 := by
    rw [chi.character_center h]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr chi.degree_pos.ne') (chi.centralCharacter h).ne_zero
  have hdistinct : chi.character ≠ psi.character := by
    intro he
    have hv := congrFun he (h : B)
    rw [hvalue] at hv
    exact hnonzero (CharZero.eq_neg_self_iff.mp hv)
  have htrace : (fun n : B => (Representation.character (R.comp B.subtype)) (a n)) =
      (Representation.character (R.comp B.subtype)) := by
    funext n
    change R.character (r * (n : G) * r⁻¹) = R.character (n : G)
    exact R.char_conj (n : G) r
  have hmult := VirtualFiberProduct.pairing_comp_equiv a chi.character
    (Representation.character (R.comp B.subtype))
  rw [htrace] at hmult
  have hnonzeroPair : characterInnerProduct chi.character (Representation.character (R.comp B.subtype)) ≠ 0 :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
      chi.representation (R.comp B.subtype)).mpr ⟨f, hf⟩
  refine ⟨chi, psi, hd, ?_, hdistinct, hnonzeroPair, hmult, ?_⟩
  · exact hd
  · intro n
    rfl

end Feit.OddDOriginalCaseBConstituentsR54
