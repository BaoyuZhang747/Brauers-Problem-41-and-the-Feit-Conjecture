import Feit.CyclotomicMatchedRealization

/-!
# Returning a constructed pair to the prescribed automorphism group

Restriction is to the full inverse image of the prescribed subgroup in the
actual transported action. The normal subgroup is identified with the
original group, the original trace character is retained, and the transported
action image is exactly the prescribed subgroup.
-/

noncomputable section

namespace Feit.CyclotomicMatchedPairRealization

universe u
variable {T : Type u} [Group T] {ρ : OrdinaryIrreducibleCharacter T}
  {C : Subgroup (MulAut T)} (P : CyclotomicMatchedPairRealization T ρ C)

/-- The actual action of an element of the normal subgroup is its transported inner action. -/
theorem action_normal (n : P.normal) : P.action (n : P.ambient) = MulAut.conj (P.normalEquiv n) := by
  ext t
  obtain ⟨m, rfl⟩ := P.normalEquiv.surjective t
  rw [P.action_on_normal]
  have hm : (P.pair.action (n : P.ambient) : MulAut P.normal) m = n * m * n⁻¹ :=
    Subtype.ext (P.pair.action_conjugation (n : P.ambient) m)
  rw [hm]
  simp only [map_mul, map_inv, MulAut.conj_apply]

/-- The concrete group to which all coefficient matrices are restricted. -/
def fullActionPreimage (A : Subgroup (MulAut T)) : Subgroup P.ambient := A.comap P.action

theorem normal_le_fullActionPreimage (A : Subgroup (MulAut T))
    (hinner : ∀ t : T, MulAut.conj t ∈ A) : P.normal ≤ P.fullActionPreimage A := by
  intro x hx
  change P.action x ∈ A
  rw [P.action_normal ⟨x, hx⟩]
  exact hinner (P.normalEquiv ⟨x, hx⟩)

/-- Restrict to a covered subgroup containing all prescribed inner actions.
No larger automorphism group survives in the resulting witness. -/
def restrictTo (A : Subgroup (MulAut T)) (hAC : A ≤ C)
    (hinner : ∀ t : T, MulAut.conj t ∈ A) : CyclotomicMatchedPairRealization T ρ A := by
  let E := P.fullActionPreimage A
  have hNE : P.normal ≤ E := P.normal_le_fullActionPreimage A hinner
  let eN := Subgroup.subgroupOfEquivOfLe hNE
  let e := eN.trans P.normalEquiv
  let Q := P.pair.restrict E hNE
  have hconj : ∀ x : E,
      MulAut.congr e (conjugationAction (P.normal.subgroupOf E) x) = P.action (x : P.ambient) := by
    intro x
    ext t
    obtain ⟨m, rfl⟩ := e.surjective t
    change e (conjugationAction (P.normal.subgroupOf E) x (e.symm (e m))) = _
    rw [e.symm_apply_apply]
    change P.normalEquiv (eN (conjugationAction (P.normal.subgroupOf E) x m)) =
      P.action (x : P.ambient) (P.normalEquiv (eN m))
    rw [P.action_on_normal]
    exact congrArg P.normalEquiv (P.pair.restriction_action_compatible E hNE x m)
  have himage : (conjugationImage (P.normal.subgroupOf E)).map (MulAut.congr e).toMonoidHom = A := by
    ext a
    constructor
    · rintro ⟨b, ⟨x, rfl⟩, rfl⟩
      rw [show (MulAut.congr e).toMonoidHom (conjugationAction (P.normal.subgroupOf E) x) =
        P.action (x : P.ambient) from hconj x]
      exact x.property
    · intro ha
      have haC : a ∈ P.action.range := P.action_range.symm ▸ hAC ha
      obtain ⟨ω, hω⟩ := haC
      have hωE : ω ∈ E := by
        change P.action ω ∈ A
        rwa [hω]
      let x : E := ⟨ω, hωE⟩
      exact ⟨conjugationAction (P.normal.subgroupOf E) x, ⟨x, rfl⟩, (hconj x).trans hω⟩
  exact Q.realizationOfUpperTrace ρ A e
    (fun x => P.upper_affords_prescribed (eN x)) himage

end Feit.CyclotomicMatchedPairRealization

namespace Feit.CyclotomicMatchedPairData

universe u
variable {Ω T : Type u} [Group Ω] [Finite Ω] [Group T]
  {N H : Subgroup Ω} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}
  {C : Subgroup (MulAut N)} (P : CyclotomicMatchedPairData N H θ C)

/-- Final generic assembly: the prescribed character and a covered action
subgroup yield a genuine matched pair over exactly that original subgroup. -/
def realizationOnCoveredActions (ρ : OrdinaryIrreducibleCharacter T)
    (e : N ≃* T) (A : Subgroup (MulAut T))
    (htrace : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ρ.character (e x))
    (hA : A ≤ C.map (MulAut.congr e).toMonoidHom)
    (hinner : ∀ t : T, MulAut.conj t ∈ A) : CyclotomicMatchedPairRealization T ρ A :=
  (P.realizationOfUpperTrace ρ (C.map (MulAut.congr e).toMonoidHom) e htrace rfl).restrictTo
    A hA hinner

end Feit.CyclotomicMatchedPairData
