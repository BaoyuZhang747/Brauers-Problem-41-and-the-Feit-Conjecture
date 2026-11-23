import Feit.ModularCyclicCliffordClassification
import Feit.ModularExtensionLineFree
import Feit.InductionScalarTwist

/-!
# Quotient-line fixedness for every simple module above a normal constituent

The inertia induction presentation is constructed internally from an actual
nonzero constituent map. A scalar twist fixing the ambient module must therefore
be trivial on the prescribed constituent's exact inertia subgroup.
-/

noncomputable section
namespace Feit.ModularCyclicTwistFixedness

open Representation NormalSubmoduleConjugation ModularInertiaComponent
  ModularCyclicInertiaRestriction WreathTensor

variable {K G V W : Type*} [Field K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (σ : Representation K G V) [IsIrreducible σ]
  (ρ : Representation K N W) [IsIrreducible ρ]

/-- No nontrivial inertia-quotient line fixes the class of any simple ambient
module above the prescribed normal constituent. -/
theorem line_trivial_on_inertia_of_equiv
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)
    (ℓ : G →* Kˣ) (hℓ : ∀ n : N, ℓ n = 1)
    (E : Equiv σ (scalarTwist ℓ σ)) :
    ℓ.comp (NormalRepresentationInertia.inertia N ρ).subtype = 1 := by
  obtain ⟨S, hS, hI, hR, ⟨eInd⟩, ⟨eRes⟩⟩ :=
    ModularCyclicCliffordClassification.exists_inertia_extension_induction N σ ρ hAbove
  let : IsSimpleModule (MonoidAlgebra K N) S := hS
  let I := inertia N σ S
  let R := representation N σ S
  let hNI : N ≤ I := normal_le_inertia N σ S
  let j : N →* I := Subgroup.inclusion hNI
  let : IsIrreducible R := hR
  let eN : Equiv ρ (R.comp j) :=
    { toLinearEquiv := eRes.toLinearEquiv
      isIntertwining' n := by
        have he := eRes.isIntertwining' ((normalEquiv N σ S).symm n)
        have hn : (normalInertia N σ S).subtype ((normalEquiv N σ S).symm n) = j n := by
          apply Subtype.ext
          rfl
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply, hn] using he }
  have hsimple : IsIrreducible (R.comp j) := by
    apply (irreducible_iff_isSimpleModule_asModule _).mpr
    let A := IntertwiningMap.equivLinearMapAsModule ρ (R.comp j) eN.toIntertwiningMap
    exact (LinearEquiv.ofBijective A eN.bijective).isSimpleModule_iff.mp inferInstance
  let : IsIrreducible (R.comp (Subgroup.inclusion hNI)) := hsimple
  let T := scalarTwist (ℓ.comp I.subtype) R
  let : IsIrreducible T := (Feit.scalarTwist_irreducible_iff _ R).mpr inferInstance
  have hExact : NormalRepresentationInertia.inertia N (R.comp (Subgroup.inclusion hNI)) = I :=
    (NormalRepresentationInertia.inertia_eq_of_equiv N ρ eN).symm.trans hI.symm
  let F : Equiv (ind I.subtype R) (ind I.subtype T) :=
    eInd.trans (E.trans ((InductionScalarTwist.mapEquiv ℓ eInd.symm).trans
      (InductionScalarTwist.inductionEquiv I R ℓ).symm))
  have hline := ModularInertiaExtensionUniqueness.line_eq_one_of_induction_equiv
    I N hNI R T (ℓ.comp I.subtype) (fun n => hℓ n) (fun _ => rfl) hExact F
  apply MonoidHom.ext
  intro g
  have hg : (g : G) ∈ I := by rw [show I = _ from hI]; exact g.property
  exact congrArg (fun f : I →* Kˣ => f ⟨g, hg⟩) hline

theorem not_equiv_of_nontrivial_inertia_line
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)
    (ℓ : G →* Kˣ) (hℓ : ∀ n : N, ℓ n = 1)
    (hne : ℓ.comp (NormalRepresentationInertia.inertia N ρ).subtype ≠ 1) :
    ¬ Nonempty (Equiv σ (scalarTwist ℓ σ)) := by
  rintro ⟨E⟩
  exact hne (line_trivial_on_inertia_of_equiv N σ ρ hAbove ℓ hℓ E)

end Feit.ModularCyclicTwistFixedness
