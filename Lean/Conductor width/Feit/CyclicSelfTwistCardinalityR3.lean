import Feit.CyclicInertiaAnnihilatorR3
import Feit.ExtensionReturnHom

/-!
# Counting actual quotient-linear selftwists

The selftwists are identified with the genuine dual of the quotient by the
actual constituent inertia subgroup.  Normality of inertia follows from its
proved kernel-intersection description; cyclicity and the cardinality of its
complex dual are derived.  The count equals the actual inertia index.
-/

noncomputable section
namespace Feit.CyclicSelfTwistCardinalityR3

variable {G : Type*} [Group G] [Finite G]
  (N I : Subgroup G) [N.Normal] [I.Normal] (hNI : N ≤ I)

/-- Descend a genuine quotient line trivial on the larger subgroup. -/
def quotientLinesEquiv :
    {ℓ : G ⧸ N →* ℂˣ // (ℓ.comp (QuotientGroup.mk' N)).comp I.subtype = 1}
      ≃ (G ⧸ I →* ℂˣ) where
  toFun ℓ := QuotientGroup.lift I (ℓ.val.comp (QuotientGroup.mk' N)) (by
    intro i hi
    exact congrArg (fun f : I →* ℂˣ => f ⟨i, hi⟩) ℓ.property)
  invFun μ := ⟨μ.comp (QuotientGroup.map N I (MonoidHom.id G) hNI), by
    apply MonoidHom.ext
    intro i
    change μ (QuotientGroup.mk' I (i : G)) = 1
    rw [show QuotientGroup.mk' I (i : G) = 1 from
      (QuotientGroup.eq_one_iff _).mpr i.property, map_one]⟩
  left_inv ℓ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    rfl
  right_inv μ := by
    apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective I q
    rfl

include hNI in
theorem quotient_cyclic [IsCyclic (G ⧸ N)] : IsCyclic (G ⧸ I) := by
  let q := QuotientGroup.map N I (MonoidHom.id G) hNI
  apply isCyclic_of_surjective q
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective I x
  exact ⟨QuotientGroup.mk' N g, rfl⟩

include hNI in
theorem quotient_lines_card [IsCyclic (G ⧸ N)] :
    Nat.card {ℓ : G ⧸ N →* ℂˣ //
      (ℓ.comp (QuotientGroup.mk' N)).comp I.subtype = 1} = I.index := by
  let : IsCyclic (G ⧸ I) := quotient_cyclic N I hNI
  calc
    _ = Nat.card (G ⧸ I →* ℂˣ) := Nat.card_congr (quotientLinesEquiv N I hNI)
    _ = Nat.card (G ⧸ I) := ExtensionReturnHom.lineGroup_card
    _ = I.index := rfl

variable {I hNI} [IsCyclic (G ⧸ N)] (χ : Irr G) (θ : Irr N)

/-- The actual inertia subgroup is normal when the ambient normal quotient is cyclic. -/
theorem inertia_normal (hAbove : Irr.LiesAbove N.subtype θ χ) :
    (CyclicOrdinarySelfTwistsR3.inertia N θ).Normal := by
  rw [CyclicInertiaAnnihilatorR3.inertia_eq_iInf_selftwist_kernels N χ θ hAbove]
  constructor
  intro g hg a
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker] at hg ⊢
  intro ℓ
  simp only [map_mul, map_inv, hg ℓ, mul_one, mul_inv_cancel]

/-- The exact number of actual quotient-linear selftwists is the inertia index. -/
theorem selftwists_card (hAbove : Irr.LiesAbove N.subtype θ χ) :
    Nat.card {ℓ : G ⧸ N →* ℂˣ // χ.twist (ℓ.comp (QuotientGroup.mk' N)) = χ} =
      (CyclicOrdinarySelfTwistsR3.inertia N θ).index := by
  let : (CyclicOrdinarySelfTwistsR3.inertia N θ).Normal := inertia_normal N χ θ hAbove
  have he : {ℓ : G ⧸ N →* ℂˣ // χ.twist (ℓ.comp (QuotientGroup.mk' N)) = χ} ≃
      {ℓ : G ⧸ N →* ℂˣ //
        (ℓ.comp (QuotientGroup.mk' N)).comp
          (CyclicOrdinarySelfTwistsR3.inertia N θ).subtype = 1} :=
    Equiv.subtypeEquivRight (fun ℓ =>
      CyclicOrdinarySelfTwistsR3.quotient_twist_eq_iff N χ θ hAbove ℓ)
  rw [Nat.card_congr he]
  exact quotient_lines_card N (CyclicOrdinarySelfTwistsR3.inertia N θ)
    (NormalRepresentationInertia.normal_le_inertia N θ.realization.representation)

end Feit.CyclicSelfTwistCardinalityR3
