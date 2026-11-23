import Feit.CyclotomicMatchedRealization

/-! Reidentify a constructed matched realization with the original normal
group and exact action image, retaining its coefficient representations. -/

noncomputable section
namespace Feit.CyclotomicMatchedPairRealization

universe u
variable {T U : Type u} [Group T] [Group U]
  {ρ : OrdinaryIrreducibleCharacter T} {C : Subgroup (MulAut T)}
  (P : CyclotomicMatchedPairRealization T ρ C)
  (e : T ≃* U) (ψ : OrdinaryIrreducibleCharacter U) (A : Subgroup (MulAut U))
  (htrace : ∀ t, ρ.character t = ψ.character (e t))
  (haction : C.map (MulAut.congr e).toMonoidHom = A)

def originalCoordinates : CyclotomicMatchedPairRealization U ψ A :=
  P.pair.realizationOfUpperTrace ψ A (P.normalEquiv.trans e)
    (fun n => (P.upper_affords_prescribed n).trans (htrace (P.normalEquiv n))) (by
      have he : (MulAut.congr (P.normalEquiv.trans e)).toMonoidHom =
          (MulAut.congr e).toMonoidHom.comp (MulAut.congr P.normalEquiv).toMonoidHom := by
        ext a x
        rfl
      rw [he, ← Subgroup.map_map, P.action_image, haction])

@[simp] theorem originalCoordinates_alpha :
    (P.originalCoordinates e ψ A htrace haction).pair.alpha = P.pair.alpha := rfl

@[simp] theorem originalCoordinates_upper :
    (P.originalCoordinates e ψ A htrace haction).pair.upper = P.pair.upper := rfl

@[simp] theorem originalCoordinates_lower :
    (P.originalCoordinates e ψ A htrace haction).pair.lower = P.pair.lower := rfl

end Feit.CyclotomicMatchedPairRealization
