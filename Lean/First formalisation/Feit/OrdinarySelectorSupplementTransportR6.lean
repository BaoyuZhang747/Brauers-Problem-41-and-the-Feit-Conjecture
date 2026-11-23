import Feit.OrdinaryKernelSelectedConjugationR6
import Feit.EmbeddedPairAutomorphismsR3
import Feit.SelectorRealizationCoordinatesR3

/-! Transport the full character-automorphism supplement through the actual
subgroup and character coordinates. The lower subgroup is the literal mapped
upper subgroup and its character is the existing pullback along upperEquiv.
The target supplement is derived from the source supplement, not supplied.
For a normal-kernel restriction the same Clifford conjugator constructs the
selector, its unchanged eta field, proper lower group and full supplement for
every original constituent. The source selection and supplement remain explicit
premises; this does not prove the OPEN total eta multiplicity-one assertion. -/

noncomputable section
namespace Feit.OrdinarySelectorSupplementTransportR6
open OrdinarySelectorCoordinateTransportR6 SelectorStabilizerGeometryR2
open SelectorAutomorphismGeometryR2 EmbeddedPairAutomorphismsR3

variable {A B : Type} [Group A] [Group B] (e : A ≃* B)
  (U : Subgroup A) (eta0 : Irr U)

theorem pairStabilizer_transport (a : MulAut A) (ha : a ∈ pairStabilizer U eta0) :
    MulAut.congr e a ∈ pairStabilizer (upper e U) (eta e U eta0) := by
  obtain ⟨hU, heta⟩ := (mem_pairStabilizer_iff U eta0 a).mp ha
  apply mem_of_equiv (upper e U) (eta e U eta0) (upperEquiv e U) eta0
    (eta_original e U eta0) (MulAut.congr e a)
    (BKNT.restrictedAutomorphism U ⟨a, hU⟩)
  · intro u
    change e (a u.val) = e (a (e.symm (e u.val)))
    rw [e.symm_apply_apply]
  · exact heta

variable (theta : Irr A) (psi : Irr B) (hchar : ∀ x, theta x = psi (e x))

include hchar in
theorem lowerAutomorphisms_transport (a : MulAut A)
    (ha : a ∈ lowerAutomorphisms theta U eta0) :
    MulAut.congr e a ∈ lowerAutomorphisms psi (upper e U) (eta e U eta0) := by
  refine ⟨pairStabilizer_transport e U eta0 a ha.1, ?_⟩
  rw [← SelectorRealizationCoordinatesR3.automorphisms_map e theta psi hchar]
  exact ⟨a, ha.2, rfl⟩

theorem congr_inner (n : A) : MulAut.congr e (MulAut.conj n) = MulAut.conj (e n) := by
  ext y
  change e (n * e.symm y * n⁻¹) = e n * y * (e n)⁻¹
  simp only [map_mul, map_inv, e.apply_symm_apply]

include hchar in
theorem full_innerProduct_transport
    (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta0)) :
    InnerProduct (automorphisms psi)
      (lowerAutomorphisms psi (upper e U) (eta e U eta0)) := by
  intro a
  have ha : a.val ∈ (automorphisms theta).map (MulAut.congr e).toMonoidHom := by
    rw [SelectorRealizationCoordinatesR3.automorphisms_map e theta psi hchar]
    exact a.property
  obtain ⟨a0, ha0, he⟩ := ha
  obtain ⟨n, b, hb⟩ := hproduct ⟨a0, ha0⟩
  change a0 = MulAut.conj n * b.val at hb
  refine ⟨e n, ⟨MulAut.congr e b.val,
    lowerAutomorphisms_transport e U eta0 theta psi hchar b.val b.property⟩, ?_⟩
  change a.val = MulAut.conj (e n) * MulAut.congr e b.val
  rw [← he, hb, map_mul]
  change MulAut.congr e (MulAut.conj n) * MulAut.congr e b.val = _
  rw [congr_inner]

theorem full_innerProduct_of_pullback
    (hpull : VirtualFiberProduct.pullbackIrr e psi = theta)
    (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta0)) :
    InnerProduct (automorphisms psi)
      (lowerAutomorphisms psi (upper e U) (eta e U eta0)) := by
  apply full_innerProduct_transport e U eta0 theta psi _ hproduct
  intro x
  simpa only [VirtualFiberProduct.pullbackIrr_apply] using
    (congrArg (fun xi : Irr A => xi x) hpull).symm

theorem full_innerProduct_automorphism (alpha : MulAut A)
    (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta0)) :
    InnerProduct (automorphisms (Irr.automorphism alpha theta))
      (lowerAutomorphisms (Irr.automorphism alpha theta)
        (upper alpha U) (eta alpha U eta0)) := by
  apply full_innerProduct_transport alpha U eta0 theta (Irr.automorphism alpha theta)
    _ hproduct
  intro x
  simp only [Irr.automorphism_apply, MulEquiv.symm_apply_apply]

section Kernel
variable {G H C : Type} [Group G] [Group H] [Group C] [Finite G] [Finite H]
  (delta : G →* C) (j : H →* G) (hj : Function.Injective j)
  (hker : delta.ker = j.range) (V : Subgroup H) (eta0 : Irr V)
  (rho : Irr G) (theta psi : Irr H)

/-- A single actual Clifford conjugator gives all four properties for each
original constituent, retaining exactly the same transported pair. -/
theorem exists_selected_supplement_for_constituent
    (htheta : Irr.LiesAbove j theta rho) (hpsi : Irr.LiesAbove j psi rho)
    (hselect : characterInnerProduct (eta0 : V → ℂ) ((theta : H → ℂ) ∘ V.subtype) = 1)
    (hproper : SelectorStabilizerGeometryR2.originalLower V eta0 < ⊤)
    (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta V eta0)) :
    ∃ g : G,
      let alpha := OrdinaryKernelSelectedConjugationR6.conjugation delta j hj hker g
      characterInnerProduct (eta alpha V eta0 : upper alpha V → ℂ)
        (fun u => psi u.val) = 1 ∧
      (eta alpha V eta0).field = eta0.field ∧
      SelectorStabilizerGeometryR2.originalLower (upper alpha V) (eta alpha V eta0) < ⊤ ∧
      InnerProduct (automorphisms psi)
        (lowerAutomorphisms psi (upper alpha V) (eta alpha V eta0)) := by
  obtain ⟨g, hg⟩ := OrdinaryKernelSelectedConjugationR6.constituents_pullback
    delta j hj hker rho theta psi htheta hpsi
  refine ⟨g, ?_, eta_field _ V eta0, lower_lt_top _ V eta0 hproper,
    full_innerProduct_of_pullback _ V eta0 theta psi hg hproduct⟩
  rw [← restriction_pairing, hg]
  exact hselect

end Kernel
end Feit.OrdinarySelectorSupplementTransportR6
