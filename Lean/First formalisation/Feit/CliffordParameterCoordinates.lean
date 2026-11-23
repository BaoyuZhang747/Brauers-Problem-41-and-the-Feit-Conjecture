import Feit.CliffordParameterisation

/-! Coordinate transport of actual inverse-factor parameters. -/
noncomputable section

namespace Feit.CliffordHom.InverseParameter

variable {K G E M L : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup M] [Module K M]
  [AddCommGroup L] [Module K L]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N E}
  {P : Extension N ρ} (B : InverseParameter P M)

/-- Actual conjugation of parameter operators by a linear equivalence. -/
def transport (e : M ≃ₗ[K] L) : InverseParameter P L where
  operators q := Units.map (e.conjAlgEquiv K).toMonoidHom (B.operators q)
  mul q r := by
    change (e.conjAlgEquiv K) (B.operators q) * (e.conjAlgEquiv K) (B.operators r) =
      (P.factor q r : K)⁻¹ • (e.conjAlgEquiv K) (B.operators (q * r))
    rw [← map_mul, B.mul, map_smul]

@[simp] theorem transport_apply (e : M ≃ₗ[K] L) (q : G ⧸ N) (m : M) :
    ((B.transport e).operators q : Module.End K L) (e m) =
      e ((B.operators q : Module.End K M) m) := by
  change e ((B.operators q : Module.End K M) (e.symm (e m))) = _
  rw [e.symm_apply_apply]

theorem equivalent_transport (e : M ≃ₗ[K] L) : B.Equivalent (B.transport e) :=
  ⟨e, fun q m => (B.transport_apply e q m).symm⟩

/-- Literal invariant-subspace irreducibility is preserved under change of basis. -/
theorem transport_irreducible (e : M ≃ₗ[K] L)
    (hB : IsProjectivelyIrreducible B.operators) :
    IsProjectivelyIrreducible (B.transport e).operators := by
  letI : Nontrivial M := hB.1
  refine ⟨e.symm.toEquiv.nontrivial, ?_⟩
  intro T hT
  have hs : ∀ q m, m ∈ T.comap e.toLinearMap →
      (B.operators q : Module.End K M) m ∈ T.comap e.toLinearMap := by
    intro q m hm
    change e ((B.operators q : Module.End K M) m) ∈ T
    rw [← B.transport_apply]
    exact hT q (e m) hm
  obtain hzero | htop := hB.2 (T.comap e.toLinearMap) hs
  · left
    apply bot_unique
    intro l hl
    obtain ⟨m, rfl⟩ := e.surjective l
    have hm : m ∈ T.comap e.toLinearMap := hl
    rw [hzero] at hm
    have hm0 : m = 0 := hm
    simp [hm0]
  · right
    apply top_unique
    intro l _
    obtain ⟨m, rfl⟩ := e.surjective l
    have hm : m ∈ T.comap e.toLinearMap := by rw [htop]; trivial
    exact hm

/-- A finite-dimensional parameter in actual finite coordinates. -/
def coordinates [FiniteDimensional K M] :
    InverseParameter P (Fin (Module.finrank K M) → K) :=
  B.transport (Module.finBasis K M).equivFun

theorem coordinates_irreducible [FiniteDimensional K M]
    (hB : IsProjectivelyIrreducible B.operators) :
    IsProjectivelyIrreducible B.coordinates.operators :=
  B.transport_irreducible _ hB

theorem equivalent_coordinates [FiniteDimensional K M] : B.Equivalent B.coordinates :=
  B.equivalent_transport _

end Feit.CliffordHom.InverseParameter
