import Feit.InvariantLinearConstituentR2
import Feit.OrdinaryConstituentCountTransportR6

/-! Actual irreducible covering for arbitrary finite subgroup characters.
Coinduction has nonzero degree, so an actual irreducible constituent exists;
Frobenius reciprocity gives the original restriction occurrence. No
extension or covering theorem is supplied as an input. -/

noncomputable section
namespace Feit.OrdinaryCharacterCoveringR6

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

theorem subgroup_exists_above (N : Subgroup G) (theta : Irr N) :
    ∃ rho : Irr G, Irr.LiesAbove N.subtype theta rho := by
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype N := Fintype.ofFinite N
  let tau := theta.realization
  let sigma := finiteInducedRepresentation N tau.representation
  have hchar : sigma.character 1=(N.index : ℂ)*(tau.degree : ℂ) := by
    rw [finiteInducedRepresentation_character]
    exact NormalizedMackeyRestriction.induced_degree N tau
  letI : Nontrivial (Representation.coindV N.subtype tau.representation) := by
    by_contra hn
    letI : Subsingleton (Representation.coindV N.subtype tau.representation) :=
      not_nontrivial_iff_subsingleton.mp hn
    have hz : sigma.character 1=0 := by
      rw [Representation.char_one,Module.finrank_zero_of_subsingleton,Nat.cast_zero]
    exact (mul_ne_zero
      (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite)
      (Nat.cast_ne_zero.mpr tau.degree_pos.ne')) (hchar.symm.trans hz)
  obtain ⟨rho,f,hf⟩ := exists_ordinary_irreducible_intertwiner sigma
  let e := coindFrobeniusEquiv N tau.representation rho.representation
  have hg : e.symm f≠0 := by
    intro hz
    apply hf
    exact e.symm.injective (hz.trans (map_zero e.symm).symm)
  have hp := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    (rho.representation.comp N.subtype) tau.representation).mpr ⟨e.symm f,hg⟩
  rw [characterInnerProduct_comm] at hp
  change characterInnerProduct tau.character (rho.character ∘ N.subtype)≠0 at hp
  refine ⟨Irr.ofOrdinary rho,?_⟩
  change characterInnerProduct (theta : N → ℂ) (rho.character ∘ N.subtype)≠0
  simpa only [tau,Irr.realization_character] using hp

theorem exists_above (j : H →* G) (hj : Function.Injective j) (theta : Irr H) :
    ∃ rho : Irr G, Irr.LiesAbove j theta rho := by
  let e : H ≃* j.range := MonoidHom.ofInjective hj
  let thetaR := VirtualFiberProduct.pullbackIrr e.symm theta
  obtain ⟨rho,hrho⟩ := subgroup_exists_above j.range thetaR
  have hh := (OrdinaryConstituentCountTransportR6.liesAbove_of_square
    e (MulEquiv.refl G) j j.range.subtype (fun _ => rfl) thetaR rho).mpr hrho
  have he : VirtualFiberProduct.pullbackIrr e thetaR=theta := by
    ext x
    simp only [thetaR,VirtualFiberProduct.pullbackIrr_apply,MulEquiv.symm_apply_apply]
  have hE : VirtualFiberProduct.pullbackIrr (MulEquiv.refl G) rho=rho := by
    ext x
    exact VirtualFiberProduct.pullbackIrr_apply (MulEquiv.refl G) rho x
  exact ⟨rho,by simpa only [he,hE] using hh⟩

end Feit.OrdinaryCharacterCoveringR6
