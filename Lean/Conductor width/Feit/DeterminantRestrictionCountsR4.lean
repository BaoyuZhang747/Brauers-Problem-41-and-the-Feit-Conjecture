import Feit.CyclicRestrictionCountsR4
import Feit.VirtualFiberProductTransport

/-!
# Restriction counts through a literal determinant kernel

An injective inclusion identifies the original subgroup with the actual
kernel of a surjective cyclic-valued homomorphism.  Characters, restriction
pairings, selftwists and inertia are transported through these proved group
identifications.  No representation label or twist-parameter comparison is
used.
-/

noncomputable section
namespace Feit.DeterminantRestrictionCountsR4

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range)

/-- The original subgroup, with its literal inclusion, is the actual kernel. -/
def kernelEquiv : H ≃* δ.ker :=
  (MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hker.symm)

omit [Finite G] [Finite H] in
@[simp] theorem kernelEquiv_val (x : H) :
    (kernelEquiv δ j hj hker x : G) = j x := rfl

omit [Finite G] [Finite H] in
@[simp] theorem kernelEquiv_symm_val (x : δ.ker) :
    j ((kernelEquiv δ j hj hker).symm x) = (x : G) := by
  exact congrArg Subtype.val ((kernelEquiv δ j hj hker).apply_symm_apply x)

def kernelCharacter (θ : Irr H) : Irr δ.ker :=
  VirtualFiberProduct.pullbackIrr (kernelEquiv δ j hj hker).symm θ

omit [Finite G] [Finite H] in
@[simp] theorem kernelCharacter_original (θ : Irr H) (x : H) :
    kernelCharacter δ j hj hker θ (kernelEquiv δ j hj hker x) = θ x := by
  simp [kernelCharacter]

/-- The transported pairing is precisely the original restriction pairing. -/
theorem kernel_pairing (χ : Irr G) (θ : Irr H) :
    characterInnerProduct (kernelCharacter δ j hj hker θ : δ.ker → ℂ)
      ((χ : G → ℂ) ∘ δ.ker.subtype) =
    characterInnerProduct (θ : H → ℂ) ((χ : G → ℂ) ∘ j) := by
  have he := VirtualFiberProduct.pairing_comp_equiv
    (kernelEquiv δ j hj hker).symm (θ : H → ℂ) ((χ : G → ℂ) ∘ j)
  rw [show (kernelCharacter δ j hj hker θ : δ.ker → ℂ) =
    (fun x => θ ((kernelEquiv δ j hj hker).symm x)) from
      funext (VirtualFiberProduct.pullbackIrr_apply _ _)]
  have hinc : (fun x : δ.ker => ((χ : G → ℂ) ∘ j)
      ((kernelEquiv δ j hj hker).symm x)) = (χ : G → ℂ) ∘ δ.ker.subtype := by
    funext x
    change χ (j ((kernelEquiv δ j hj hker).symm x)) = χ (x : G)
    rw [kernelEquiv_symm_val]
  rw [hinc] at he
  exact he

def kernelConstituentsEquiv (χ : Irr G) :
    {θ : Irr H // Irr.LiesAbove j θ χ} ≃
      {θ : Irr δ.ker // Irr.LiesAbove δ.ker.subtype θ χ} where
  toFun θ := ⟨kernelCharacter δ j hj hker θ.val, by
    unfold Irr.LiesAbove
    rw [kernel_pairing]
    exact θ.property⟩
  invFun θ := ⟨VirtualFiberProduct.pullbackIrr (kernelEquiv δ j hj hker) θ.val, by
    have he := VirtualFiberProduct.pairing_comp_equiv
      (kernelEquiv δ j hj hker) (θ.val : δ.ker → ℂ)
      ((χ : G → ℂ) ∘ δ.ker.subtype)
    change characterInnerProduct _ _ ≠ 0
    rw [show (VirtualFiberProduct.pullbackIrr (kernelEquiv δ j hj hker) θ.val : H → ℂ) =
      (fun x => θ.val (kernelEquiv δ j hj hker x)) from
        funext (VirtualFiberProduct.pullbackIrr_apply _ _)]
    have he' : characterInnerProduct
        (fun x => θ.val (kernelEquiv δ j hj hker x)) ((χ : G → ℂ) ∘ j) =
        characterInnerProduct (θ.val : δ.ker → ℂ) ((χ : G → ℂ) ∘ δ.ker.subtype) := by
      have hinc : (fun x : H => ((χ : G → ℂ) ∘ δ.ker.subtype)
          (kernelEquiv δ j hj hker x)) = (χ : G → ℂ) ∘ j := rfl
      rw [hinc] at he
      exact he
    rw [he']
    exact θ.property⟩
  left_inv θ := by
    apply Subtype.ext
    apply Irr.ext
    intro x
    simp [kernelCharacter]
  right_inv θ := by
    apply Subtype.ext
    apply Irr.ext
    intro x
    simp [kernelCharacter]

variable (hsurj : Function.Surjective δ)

/-- The quotient identification has the original determinant as its value. -/
def quotientEquiv : G ⧸ δ.ker ≃* A :=
  QuotientGroup.quotientKerEquivOfSurjective δ hsurj

omit [Finite G] in
@[simp] theorem quotientEquiv_mk (g : G) :
    quotientEquiv δ hsurj (QuotientGroup.mk' δ.ker g) = δ g := rfl

omit [Finite G] in
@[simp] theorem quotientEquiv_symm_apply (g : G) :
    (quotientEquiv δ hsurj).symm (δ g) = QuotientGroup.mk' δ.ker g := by
  exact (quotientEquiv δ hsurj).symm_apply_apply (QuotientGroup.mk' δ.ker g)

/-- Quotient-linear selftwists are the same actual determinant-linear
selftwists, via the actual quotient isomorphism. -/
def selftwistsEquiv (χ : Irr G) :
    {ℓ : G ⧸ δ.ker →* ℂˣ // χ.twist (ℓ.comp (QuotientGroup.mk' δ.ker)) = χ} ≃
      {ℓ : A →* ℂˣ // χ.twist (ℓ.comp δ) = χ} where
  toFun ℓ := ⟨ℓ.val.comp (quotientEquiv δ hsurj).symm.toMonoidHom, by
    have he : (ℓ.val.comp (quotientEquiv δ hsurj).symm.toMonoidHom).comp δ =
        ℓ.val.comp (QuotientGroup.mk' δ.ker) := by
      apply MonoidHom.ext
      intro g
      change ℓ.val ((quotientEquiv δ hsurj).symm (δ g)) =
        ℓ.val (QuotientGroup.mk' δ.ker g)
      rw [quotientEquiv_symm_apply]
    rw [he]
    exact ℓ.property⟩
  invFun ℓ := ⟨ℓ.val.comp (quotientEquiv δ hsurj).toMonoidHom, ℓ.property⟩
  left_inv ℓ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    simp
  right_inv ℓ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro a
    simp

variable [IsCyclic A]

include hsurj in
omit [Finite G] in
theorem quotient_isCyclic : IsCyclic (G ⧸ δ.ker) :=
  isCyclic_of_injective (quotientEquiv δ hsurj).toMonoidHom
    (quotientEquiv δ hsurj).injective

include hj hker hsurj in
/-- The exact original restriction count equals the number of genuine
determinant-linear selftwists. -/
theorem constituents_card_eq_selftwists_card (χ : Irr G) :
    Nat.card {θ : Irr H // Irr.LiesAbove j θ χ} =
      Nat.card {ℓ : A →* ℂˣ // χ.twist (ℓ.comp δ) = χ} := by
  let : IsCyclic (G ⧸ δ.ker) := quotient_isCyclic δ hsurj
  calc
    _ = Nat.card {θ : Irr δ.ker // Irr.LiesAbove δ.ker.subtype θ χ} :=
      Nat.card_congr (kernelConstituentsEquiv δ j hj hker χ)
    _ = Nat.card {ℓ : G ⧸ δ.ker →* ℂˣ //
        χ.twist (ℓ.comp (QuotientGroup.mk' δ.ker)) = χ} :=
      CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card δ.ker χ
    _ = _ := Nat.card_congr (selftwistsEquiv δ hsurj χ)

include hj hker hsurj in
theorem pairing_zero_or_one (χ : Irr G) (θ : Irr H) :
    characterInnerProduct (θ : H → ℂ) ((χ : G → ℂ) ∘ j) = 0 ∨
    characterInnerProduct (θ : H → ℂ) ((χ : G → ℂ) ∘ j) = 1 := by
  let : IsCyclic (G ⧸ δ.ker) := quotient_isCyclic δ hsurj
  rw [← kernel_pairing δ j hj hker χ θ]
  exact CyclicOrdinaryRestrictionR3.pairing_zero_or_one δ.ker χ _

include hj hker hsurj in
theorem pairing_eq_one (χ : Irr G) (θ : Irr H) (hθ : Irr.LiesAbove j θ χ) :
    characterInnerProduct (θ : H → ℂ) ((χ : G → ℂ) ∘ j) = 1 := by
  rcases pairing_zero_or_one δ j hj hker hsurj χ θ with h | h
  · exact (hθ h).elim
  · exact h

/-- The actual inertia subgroup of the original constituent in the literal
kernel coordinates. -/
abbrev inertia (θ : Irr H) : Subgroup G :=
  CyclicOrdinarySelfTwistsR3.inertia δ.ker (kernelCharacter δ j hj hker θ)

omit [IsCyclic A] in
theorem constituents_card_eq_inertia_index (χ : Irr G) (θ : Irr H)
    (hθ : Irr.LiesAbove j θ χ) :
    Nat.card {ψ : Irr H // Irr.LiesAbove j ψ χ} = (inertia δ j hj hker θ).index := by
  rw [Nat.card_congr (kernelConstituentsEquiv δ j hj hker χ)]
  apply OrdinaryCliffordOrbitR3.constituents_card δ.ker χ (kernelCharacter δ j hj hker θ)
  change characterInnerProduct _ _ ≠ 0
  rw [kernel_pairing]
  exact hθ

include hsurj in
/-- Membership in that same inertia is detected by all actual determinant
selftwists. -/
theorem mem_inertia_iff (χ : Irr G) (θ : Irr H)
    (hθ : Irr.LiesAbove j θ χ) (g : G) :
    g ∈ inertia δ j hj hker θ ↔
      ∀ ℓ : A →* ℂˣ, χ.twist (ℓ.comp δ) = χ → ℓ (δ g) = 1 := by
  let : IsCyclic (G ⧸ δ.ker) := quotient_isCyclic δ hsurj
  have hθ' : Irr.LiesAbove δ.ker.subtype (kernelCharacter δ j hj hker θ) χ := by
    change characterInnerProduct _ _ ≠ 0
    rw [kernel_pairing]
    exact hθ
  rw [CyclicInertiaAnnihilatorR3.mem_inertia_iff δ.ker χ _ hθ' g]
  constructor
  · intro h ℓ hℓ
    exact h (ℓ.comp (quotientEquiv δ hsurj).toMonoidHom) hℓ
  · intro h ℓ hℓ
    have he := h (selftwistsEquiv δ hsurj χ ⟨ℓ, hℓ⟩).val
      (selftwistsEquiv δ hsurj χ ⟨ℓ, hℓ⟩).property
    change ℓ ((quotientEquiv δ hsurj).symm (δ g)) = 1 at he
    rwa [quotientEquiv_symm_apply] at he

end Feit.DeterminantRestrictionCountsR4
