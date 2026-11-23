import Feit.CarterInnerFieldPowerR22
import Feit.CyclicLiftSourceTransportR14

/-! The original normal-coordinate branch of the ambient centralizer lies
in the literal lower subgroup. The reduced-word-product signature is an
original Carter input, restored explicitly here. No assertion is made that
all centralizer elements have trivial right coordinate. -/
noncomputable section
namespace Feit.CarterNormalCentralizerR22
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient (Ambient normal)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hproduct : ReducedWordProductSignature C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hstruct hproduct pin in
theorem center_le_torus : Subgroup.center G ≤ D.T := by
  intro g hg
  apply CarterInnerFieldPowerR22.inner_implementer_mem_torus C
    hstruct.2.2.2.2.1 pin (hproduct hstruct) (1 : MulAut G)
    (Subgroup.map_id D.U) (fun _ => rfl) g
  ext x
  change x = g * x * g⁻¹
  rw [← Subgroup.mem_center_iff.mp hg x, mul_inv_cancel_right]

include hstruct hproduct pin in
theorem center_le_levi (J : Finset I) : Subgroup.center G ≤ C.levi J :=
  (center_le_torus C hstruct hproduct pin).trans le_sup_left

include hstruct hproduct pin in
theorem centralizer_trivial_right (φ : MulAut G) (J : Finset I) (n : G)
    (c : Ambient φ)
    (hc : c ∈ Subgroup.centralizer (normal φ : Set (Ambient φ)))
    (hr : c.right = 1) :
    ∃ z : (Subgroup.center G ⊓ C.levi J : Subgroup G),
      SemidirectProduct.inl z.val = c ∧
      (lowerHom φ (C.levi J) n ⟨z.val, z.property.2⟩ : Ambient φ) = c := by
  have he : SemidirectProduct.inl c.left = c := by
    apply SemidirectProduct.ext
    · rfl
    · exact hr.symm
  have hz : c.left ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply SemidirectProduct.inl_injective (φ := (Subgroup.zpowers φ).subtype)
    have hx : SemidirectProduct.inl x ∈ normal φ :=
      (CyclicAutomorphismAmbient.normalEquiv φ x).property
    have hcomm := Subgroup.mem_centralizer_iff.mp hc (SemidirectProduct.inl x) hx
    rw [← he] at hcomm
    exact (map_mul SemidirectProduct.inl x c.left).trans
      (hcomm.trans (map_mul SemidirectProduct.inl c.left x).symm)
  let z : (Subgroup.center G ⊓ C.levi J : Subgroup G) :=
    ⟨c.left, hz, center_le_levi C hstruct hproduct pin J hz⟩
  exact ⟨z, he, he⟩

include hstruct hproduct pin in
theorem centralizer_trivial_right_mem_lower (φ : MulAut G) (J : Finset I) (n : G)
    (c : Ambient φ)
    (hc : c ∈ Subgroup.centralizer (normal φ : Set (Ambient φ)))
    (hr : c.right = 1) : c ∈ CyclicLiftQuotientR14.carrier φ (C.levi J) n := by
  obtain ⟨z, _, hz⟩ := centralizer_trivial_right C hstruct hproduct pin φ J n c hc hr
  exact hz ▸ (lowerHom φ (C.levi J) n ⟨z.val, z.property.2⟩).property

end Feit.CarterNormalCentralizerR22
