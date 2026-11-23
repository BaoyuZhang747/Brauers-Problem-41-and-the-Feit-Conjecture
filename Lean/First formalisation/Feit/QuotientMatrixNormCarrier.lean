import Feit.MatrixSignQuotient
import Feit.SplitMatrixNormCarrier

/-! The actual diagonal torus and its norm lifts in SL8/{plus/minus identity}.
The cyclic action is transported on this torus, not asserted to extend to an
E7 group or to be its field automorphism. -/

noncomputable section
namespace Feit.QuotientMatrixNormCarrier

variable {E : Type*} [Field E]

def embedding : Eˣ × Eˣ →* MatrixSignQuotient.Quotient E :=
  (MatrixSignQuotient.projection E).comp SplitMatrixNormCarrier.embedding

theorem embedding_injective : Function.Injective (embedding (E := E)) := by
  intro x y h
  have he : (SplitMatrixNormCarrier.diagonalHom x, (1 : Multiplicative E)) =
      (SplitMatrixNormCarrier.diagonalHom y, (1 : Multiplicative E)) :=
    MatrixSignQuotient.carrier_injective E h
  exact SplitMatrixNormCarrier.diagonal_injective (congrArg Prod.fst he)

abbrev Torus := (embedding (E := E)).range

def coordinates : Eˣ × Eˣ ≃* Torus (E := E) :=
  MulEquiv.ofBijective embedding.rangeRestrict
    ⟨fun _ _ h => embedding_injective (congrArg Subtype.val h), embedding.rangeRestrict_surjective⟩

theorem coordinates_image (z : Eˣ × Eˣ) :
    (coordinates z : MatrixSignQuotient.Quotient E) =
      MatrixSignQuotient.projection E (SplitMatrixNormCarrier.coordinates z) := rfl

theorem embedding_order (z : Eˣ × Eˣ) : orderOf (embedding z) = orderOf z :=
  orderOf_injective embedding embedding_injective z

theorem embedding_mem_center_iff (h2 : (2 : E) ≠ 0) (z : Eˣ × Eˣ) :
    embedding z ∈ Subgroup.center (MatrixSignQuotient.Quotient E) ↔ z = 1 := by
  constructor
  · intro hz
    have he := (MatrixSignQuotient.carrier_mem_center_iff E h2
      (SplitMatrixNormCarrier.diagonalHom z, (1 : Multiplicative E))).mp hz
    apply SplitMatrixNormCarrier.diagonal_injective
    simpa using congrArg Prod.fst he
  · rintro rfl
    simp

theorem center_intersection (h2 : (2 : E) ≠ 0) :
    Torus (E := E) ⊓ Subgroup.center (MatrixSignQuotient.Quotient E) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro y ⟨⟨z, rfl⟩, hz⟩
  rw [(embedding_mem_center_iff h2 z).mp hz, map_one]
  exact Subgroup.one_mem _

variable (K E : Type*) [Field K] [Field E] [Algebra K E] [Finite E]
  (p : ℕ) (hcard : Nat.card K = p ^ 2)

def action : Multiplicative (ZMod (SwappedFiniteFieldCarrier.period K E)) →*
    MulAut (Torus (E := E)) :=
  (MulAut.congr (coordinates (E := E))).toMonoidHom.comp
    (SwappedFiniteFieldCarrier.cyclicAction K E p hcard)

abbrev Extension := Torus (E := E) ⋊[action K E p hcard]
  Multiplicative (ZMod (SwappedFiniteFieldCarrier.period K E))

def extensionEquiv : SwappedFiniteFieldCarrier.Extension K E p hcard ≃*
    Extension K E p hcard :=
  SemidirectProduct.congr coordinates (MulEquiv.refl _)
    (by intro q; ext z; simp [action])

theorem generator_action (z : Eˣ × Eˣ) :
    action K E p hcard (Multiplicative.ofAdd 1) (coordinates z) =
      coordinates (z.2 ^ p, z.1 ^ p) := by
  simp only [action, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [SwappedFiniteFieldCarrier.action_generator]
  rfl

theorem exists_lift (a : Kˣ) :
    ∃ h : Extension K E p hcard,
      h.right = Multiplicative.ofAdd (1 : ZMod (SwappedFiniteFieldCarrier.period K E)) ∧
      h ^ SwappedFiniteFieldCarrier.period K E = SemidirectProduct.inl
        (coordinates (SwappedFiniteFieldCarrier.basePair K E p a)) ∧
      ∀ b : Kˣ, Commute h (SemidirectProduct.inl
        (coordinates (SwappedFiniteFieldCarrier.basePair K E p b))) := by
  obtain ⟨h, hr, hp, hc⟩ := SwappedFiniteFieldCarrier.exists_lift K E p hcard a
  refine ⟨extensionEquiv K E p hcard h, hr, ?_, ?_⟩
  · rw [← map_pow, hp]
    rfl
  · intro b
    exact (hc b).map (extensionEquiv K E p hcard).toMonoidHom

end Feit.QuotientMatrixNormCarrier
