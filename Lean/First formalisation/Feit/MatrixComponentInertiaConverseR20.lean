import Feit.MatrixComponentAutomorphismInertiaR19
import Feit.CharacterTransport

/-! Preservation of the actual character projector forces invariance of its
constituent character. The converse uses a nonzero constituent map and the
spectral action of the literal weighted sum. The same chosen matrix range then
identifies character inertia with commutation with its full central block. -/

noncomputable section
namespace Feit.MatrixComponentInertiaConverseR20
open Representation IsotypicCharacterProjectorR2
open MatrixComponentAutomorphismInertiaR19 MatrixComponentCharacterProjectorR19
open StandardMatrixProductCornerR2 RepresentationIdempotentCornerR2
open MatrixComponentRangeR14

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (η : Irr G)

/-- A covariant unit preserving the actual projector preserves the character
of its nonzero constituent, without a finite-dimensional ambient premise. -/
theorem character_invariant_of_operator_commutes
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (a g))
    (hcomm : Commute T.val (operator η.realization.representation ρ)) :
    ∀ g, η (a g) = η g := by
  classical
  let τ := η.realization.representation
  let σ := τ.comp a.toMonoidHom
  letI : IsIrreducible τ := η.realization.irreducible
  letI : IsIrreducible σ :=
    (isIrreducible_comp_iff_of_surjective τ a.toMonoidHom a.surjective).mpr inferInstance
  let P := operator τ ρ
  have hleft (v : V) : T.inv (T.val v) = v :=
    congrArg (fun L : Module.End ℂ V => L v) T.inv_val
  have hright (v : V) : T.val (T.inv v) = v :=
    congrArg (fun L : Module.End ℂ V => L v) T.val_inv
  have hinv (g : G) : T.inv * ρ (a g) = ρ g * T.inv := by
    have h := congrArg (fun L : Module.End ℂ V => T.inv * L) (hT g)
    simpa only [← mul_assoc, T.inv_val, one_mul] using h.symm
  let F : IntertwiningMap σ ρ :=
    { toLinearMap := T.inv.comp f.toLinearMap
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro v
        change T.inv (f (τ (a g) v)) = ρ g (T.inv (f v))
        rw [IntertwiningMap.isIntertwining τ ρ f]
        exact LinearMap.congr_fun (hinv g) (f v) }
  have hF : F ≠ 0 := by
    intro hz
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change f v = 0
    have hv := DFunLike.congr_fun hz v
    change T.inv (f v) = 0 at hv
    have hv' := congrArg (fun w : V => T.val w) hv
    simpa only [hright, map_zero] using hv'
  have hself : operator τ τ = 1 := by
    rw [operator_on_irreducible]
    exact if_pos ⟨Representation.Equiv.refl τ⟩
  have hPf (v) : P (f v) = f v := by
    have h := LinearMap.congr_fun (operator_natural τ τ ρ f) v
    rw [hself] at h
    exact h
  have hPInv (v : V) : P (T.inv v) = T.inv (P v) := by
    have h := LinearMap.congr_fun hcomm.eq (T.inv v)
    change T.val (P (T.inv v)) = P (T.val (T.inv v)) at h
    rw [hright] at h
    have h' := congrArg (fun w : V => T.inv w) h
    rw [hleft] at h'
    exact h'
  have hPF (v) : P (F v) = F v := by
    change P (T.inv (f v)) = T.inv (f v)
    rw [hPInv, hPf]
  have heq : Nonempty (Representation.Equiv τ σ) := by
    by_contra hne
    have hzero : operator τ σ = 0 := by
      rw [operator_on_irreducible, if_neg hne]
    apply hF
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun (operator_natural τ σ ρ F) v
    rw [hzero] at h
    change P (F v) = F 0 at h
    rw [hPF, map_zero] at h
    exact h
  intro g
  have h := congrFun (Representation.char_iso heq.some) g
  change τ.character g = τ.character (a g) at h
  have hχ : τ.character = (η : G → ℂ) := η.realization_character
  rw [hχ] at h
  exact h.symm

/-- The actual weighted projector detects both directions of inertia. -/
theorem unit_operator_commutes_iff
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (a g)) :
    Commute T.val (operator η.realization.representation ρ) ↔
      ∀ g, η (a g) = η g :=
  ⟨character_invariant_of_operator_commutes ρ η f hf a T hT,
    fun hη => unit_operator_commutes ρ η a T hη hT⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (φ : MatrixProduct (K := ℂ) n ≃ₐ[ℂ] IntertwiningMap ρ ρ)
  (j₀ : ∀ i, n i)

/-- The SAME chosen primitive range identifies the full-block stabilizer with
the inertia of the original character; no second constituent index is chosen. -/
theorem unit_component_commutes_iff
    (f : IntertwiningMap η.realization.representation ρ) (hf : f ≠ 0)
    (k : ι)
    (hη : Nonempty (Representation.Equiv η.realization.representation
      (rangeRepresentation ρ (MatrixProductRangeIrreducibilityR2.imageIdempotent n ρ φ k (j₀ k)))))
    (a : MulAut G) (T : (Module.End ℂ V)ˣ)
    (hT : ∀ g, T.val * ρ g * T.inv = ρ (a g)) :
    Commute T.val (component n ρ φ k 1).toLinearMap ↔
      ∀ g, η (a g) = η g := by
  letI : IsIrreducible η.realization.representation := η.realization.irreducible
  rw [← character_operator_eq_component n ρ φ j₀
    η.realization.representation k hη]
  exact unit_operator_commutes_iff ρ η f hf a T hT

end Feit.MatrixComponentInertiaConverseR20
