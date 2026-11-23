import Feit.FiniteFieldDiagonalDescent
import Feit.FiniteFieldMuTwoDescent

/-! Transport the constructed algebraic-closure lifting obstruction to the
actual finite-field character-point map. Its kernel is that map's literal
image, and the resulting cokernel is the base field's square-one unit group.
This recovers the earlier index-two count from the explicit Frobenius
obstruction and proves the corresponding diagonal SL8 lifting criterion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable (k : Type*) [Field k] [Fintype k]

theorem finiteFieldCharacterEquiv_mem_range (t : ECharacterTorus k) :
    finiteFieldCharacterEquiv k t ∈
      (fixedCharacterPointMap (finiteFieldClosureFrobenius k)).range ↔
        t ∈ (characterPointMap (A := Additive kˣ)).range := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(finiteFieldCharacterEquiv k).symm u, ?_⟩
    apply (finiteFieldCharacterEquiv k).injective
    rw [← finiteFieldCharacterEquiv_natural, AddEquiv.apply_symm_apply]
    exact hu
  · rintro ⟨u, rfl⟩
    exact ⟨finiteFieldCharacterEquiv k u, finiteFieldCharacterEquiv_natural k u⟩

theorem finiteFieldClosureObstruction_surjective :
    Function.Surjective (fixedPointObstruction (finiteFieldClosureFrobenius k)) := by
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' k
  letI : CharP k p := hp
  letI : Fact p.Prime := ⟨hprime⟩
  rw [finiteFieldClosureFrobenius_eq_iterate k p n hcard]
  exact frobenius_fixedPointObstruction_surjective (AlgebraicClosure k) p n n.pos

/-- The actual obstruction is obtained by embedding, lifting in the closure,
taking F(z)/z, and descending the resulting square-one unit to k. -/
def finiteFieldTorusObstruction : ECharacterTorus k →+ Additive (muTwoUnits k) :=
  (closureKernelMuTwoDescentEquiv k).toAddMonoidHom.comp
    ((fixedPointObstruction (finiteFieldClosureFrobenius k)).comp
      (finiteFieldCharacterEquiv k).toAddMonoidHom)

theorem finiteFieldTorusObstruction_surjective :
    Function.Surjective (finiteFieldTorusObstruction k) :=
  (closureKernelMuTwoDescentEquiv k).surjective.comp
    ((finiteFieldClosureObstruction_surjective k).comp
      (finiteFieldCharacterEquiv k).surjective)

theorem finiteFieldTorusObstruction_zero_iff (t : ECharacterTorus k) :
    finiteFieldTorusObstruction k t = 0 ↔
      t ∈ (characterPointMap (A := Additive kˣ)).range := by
  change closureKernelMuTwoDescentEquiv k
    (fixedPointObstruction (finiteFieldClosureFrobenius k)
      (finiteFieldCharacterEquiv k t)) = 0 ↔ _
  rw [AddEquiv.map_eq_zero_iff]
  change finiteFieldCharacterEquiv k t ∈
    (fixedPointObstruction (finiteFieldClosureFrobenius k)).ker ↔ _
  rw [fixedPointObstruction_kernel]
  exact finiteFieldCharacterEquiv_mem_range k t

theorem finiteFieldTorusObstruction_kernel :
    (finiteFieldTorusObstruction k).ker =
      (characterPointMap (A := Additive kˣ)).range := by
  ext t
  exact finiteFieldTorusObstruction_zero_iff k t

/-- The cokernel of the actual finite-field point map, with its obstruction
map supplied by algebraic-closure lifts rather than a cardinality argument. -/
def finiteFieldTorusCokernelMuTwoEquiv :
    ECharacterTorus k ⧸ (characterPointMap (A := Additive kˣ)).range ≃+
      Additive (muTwoUnits k) :=
  (QuotientAddGroup.quotientAddEquivOfEq (finiteFieldTorusObstruction_kernel k).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (finiteFieldTorusObstruction k)
      (finiteFieldTorusObstruction_surjective k))

theorem finiteFieldTorusCokernel_card (h2 : (2 : k) ≠ 0) :
    Nat.card (ECharacterTorus k ⧸ (characterPointMap (A := Additive kˣ)).range) = 2 := by
  rw [Nat.card_congr (finiteFieldTorusCokernelMuTwoEquiv k).toEquiv,
    ← Nat.card_congr (kernelMuTwoEquiv k).toEquiv]
  exact characterPointMap_kernel_card k h2

/-- The same index two previously obtained by counting now follows from
the explicitly transported Frobenius obstruction quotient. -/
theorem finiteFieldTorusObstruction_index_two (h2 : (2 : k) ≠ 0) :
    (characterPointMap (A := Additive kˣ)).range.index = 2 :=
  finiteFieldTorusCokernel_card k h2

theorem finiteFieldTorusObstruction_diagonal_zero_iff (t : ECharacterTorus k) :
    finiteFieldTorusObstruction k t = 0 ↔
      ∃ g : diagonalSL k, diagonalCharacterMap k g = Multiplicative.ofAdd t := by
  rw [finiteFieldTorusObstruction_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨characterDiagonalEquiv k (Multiplicative.ofAdd s), ?_⟩
    change Multiplicative.ofAdd (characterPointMap
      ((characterDiagonalEquiv k).symm
        (characterDiagonalEquiv k (Multiplicative.ofAdd s))).toAdd) = _
    rw [MulEquiv.symm_apply_apply]
    exact congrArg Multiplicative.ofAdd hs
  · rintro ⟨g, hg⟩
    refine ⟨((characterDiagonalEquiv k).symm g).toAdd, ?_⟩
    exact congrArg Multiplicative.toAdd hg

end Feit.E7CoordinateLattice
