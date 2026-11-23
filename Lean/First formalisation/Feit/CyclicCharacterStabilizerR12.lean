import Feit.SelectorStabilizerGeometryR2
import Feit.CyclicSubgroupCanonicalGeneratorR6

/-! The actual character stabilizer inside the standard cyclic automorphism
group, with its canonical positive generator. Rational inner conjugation
preserves the SAME character action. No chosen subgroup, character-fixedness
or series-recognition premise is supplied. -/
noncomputable section
open scoped IsMulCommutative
namespace Feit.CyclicCharacterStabilizerR12
open SelectorStabilizerGeometryR2

variable {N : Type} [Group N]

def stabilizer (a : MulAut N) (chi : Irr N) : Subgroup (Subgroup.zpowers a) :=
  (automorphisms chi).comap (Subgroup.zpowers a).subtype

theorem mem_stabilizer (a : MulAut N) (chi : Irr N) (g : Subgroup.zpowers a) :
    g ∈ stabilizer a chi ↔ Irr.automorphism g.val chi = chi := Iff.rfl

theorem stabilizer_image (a : MulAut N) (chi : Irr N) :
    (stabilizer a chi).map (Subgroup.zpowers a).subtype =
      Subgroup.zpowers a ⊓ automorphisms chi := by
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hg, hc⟩
    exact ⟨⟨g, hg⟩, hc, rfl⟩

/-- The canonical power generates exactly the actual character intersection. -/
theorem selected_data [Finite N] (a : MulAut N) (chi : Irr N) :
    let d := orderOf a / Nat.card (stabilizer a chi)
    0 < d ∧
      (stabilizer a chi).map (Subgroup.zpowers a).subtype = Subgroup.zpowers (a ^ d) ∧
      orderOf (a ^ d) = Nat.card (stabilizer a chi) ∧
      Irr.automorphism (a ^ d) chi = chi := by
  letI : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let C := Subgroup.zpowers a
  let E := stabilizer a chi
  let g : C := ⟨a, Subgroup.mem_zpowers a⟩
  have hC : Nat.card C = orderOf a := Nat.card_zpowers a
  have hg : orderOf g = Nat.card C := by
    rw [hC]
    exact (orderOf_injective C.subtype Subtype.val_injective g).symm
  have hval : C.subtype (g ^ (Nat.card C / Nat.card E)) =
      a ^ (orderOf a / Nat.card E) := by
    rw [map_pow, hC]
    rfl
  have hmem := CyclicSubgroupCanonicalGeneratorR6.canonical_generator_mem C g hg E
  have hfix : Irr.automorphism (a ^ (orderOf a / Nat.card E)) chi = chi := by
    have hx : Irr.automorphism (C.subtype (g ^ (Nat.card C / Nat.card E))) chi = chi := hmem
    rw [hval] at hx
    exact hx
  have hgen := congrArg (fun D : Subgroup C => D.map C.subtype)
    (CyclicSubgroupCanonicalGeneratorR6.subgroup_eq_canonical_zpowers C g hg E)
  rw [MonoidHom.map_zpowers, hval] at hgen
  have ho := orderOf_injective C.subtype Subtype.val_injective
    (g ^ (Nat.card C / Nat.card E))
  rw [hval, CyclicSubgroupCanonicalGeneratorR6.canonical_generator_order C g hg E] at ho
  refine ⟨?_, hgen, ho, hfix⟩
  simpa only [hC] using CyclicSubgroupCanonicalGeneratorR6.canonical_step_pos C E

/-- Inner conjugation of an automorphism leaves its action on every actual
irreducible character unchanged. -/
theorem inner_conjugate_character (a : MulAut N) (h : N) (chi : Irr N) :
    Irr.automorphism ((MulAut.conj h)⁻¹ * a * MulAut.conj h) chi =
      Irr.automorphism a chi := by
  have hh (psi : Irr N) : Irr.automorphism (MulAut.conj h) psi = psi :=
    inner_le_automorphisms psi ⟨h, rfl⟩
  have hi (psi : Irr N) : Irr.automorphism ((MulAut.conj h)⁻¹) psi = psi :=
    (automorphisms psi).inv_mem (hh psi)
  simp only [Irr.automorphism_mul, hh, hi]

theorem conjugate_power_character (a b : MulAut N) (h : N)
    (hab : (MulAut.conj h)⁻¹ * a * MulAut.conj h = b)
    (d : ℕ) (chi : Irr N) :
    Irr.automorphism (b ^ d) chi = Irr.automorphism (a ^ d) chi := by
  have hp : (MulAut.conj h)⁻¹ * a ^ d * MulAut.conj h = b ^ d := by
    simpa only [MulAut.conj_apply, inv_inv, hab] using
      (map_pow (MulAut.conj ((MulAut.conj h)⁻¹)) a d)
  rw [← hp]
  exact inner_conjugate_character (a ^ d) h chi

/-- The selected corrected power fixes the original character, derived from
the literal stabilizer and the SAME inner conjugator. -/
theorem selected_corrected_fixed [Finite N] (a b : MulAut N) (h : N)
    (hab : (MulAut.conj h)⁻¹ * a * MulAut.conj h = b) (chi : Irr N) :
    Irr.automorphism (b ^ (orderOf a / Nat.card (stabilizer a chi))) chi = chi :=
  (conjugate_power_character a b h hab _ chi).trans (selected_data a chi).2.2.2

end Feit.CyclicCharacterStabilizerR12
