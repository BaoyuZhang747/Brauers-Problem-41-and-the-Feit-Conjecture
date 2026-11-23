import Feit.CyclicCharacterJoining

/-! Literal subgroup and complement transport through an actual group isomorphism. -/

noncomputable section
namespace Feit.ComplementTransport

variable {F E : Type*} [Group F] [Group E] (e : F ≃* E)

/-- The full preimage of a subgroup is identified with that very subgroup. -/
def factorEquiv (H : Subgroup E) : H.comap e.toMonoidHom ≃* H where
  toFun x := ⟨e (x : F), x.property⟩
  invFun y := ⟨e.symm (y : E), by
    change e (e.symm (y : E)) ∈ H
    rw [e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : F))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : E))
  map_mul' x y := Subtype.ext (e.map_mul _ _)

@[simp] theorem factorEquiv_coe (H : Subgroup E) (x : H.comap e.toMonoidHom) :
    (factorEquiv e H x : E) = e (x : F) := rfl

/-- An actual complementary factor pair stays complementary under full preimage. -/
theorem comap_isComplement (H K : Subgroup E) (hcomp : H.IsComplement' K) :
    (H.comap e.toMonoidHom).IsComplement' (K.comap e.toMonoidHom) := by
  constructor
  · intro x y he
    have hi : (factorEquiv e H x.1, factorEquiv e K x.2) =
        (factorEquiv e H y.1, factorEquiv e K y.2) := by
      apply hcomp.1
      change e (x.1 : F) * e (x.2 : F) = e (y.1 : F) * e (y.2 : F)
      simpa only [map_mul] using congrArg e he
    exact Prod.ext ((factorEquiv e H).injective (congrArg Prod.fst hi))
      ((factorEquiv e K).injective (congrArg Prod.snd hi))
  · intro x
    obtain ⟨⟨h, k⟩, he⟩ := hcomp.2 (e x)
    refine ⟨((factorEquiv e H).symm h, (factorEquiv e K).symm k), ?_⟩
    apply e.injective
    change e (e.symm (h : E) * e.symm (k : E)) = e x
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    exact he

end Feit.ComplementTransport
