import Feit.CyclicAutomorphismAmbient
import Feit.CentralInflationTransportR34

/-! Change the description of the same Ree cyclic automorphism subgroup
from phi = gamma squared to gamma. The upper character and each quotient
line are transported literally; the new generator value is alpha raised
to the already selected v. No second character extension is chosen. -/
noncomputable section
namespace Feit.ReeCubicGeneratorTransportR37
open CyclicAutomorphismAmbient
open VirtualFiberProduct (pullbackIrr pullbackIrr_apply)

variable {S : Type*} [Group S]

theorem same_cyclic_subgroup (gamma : MulAut S) (v : ℕ)
    (hv : (gamma ^ 2) ^ v = gamma) :
    Subgroup.zpowers gamma = Subgroup.zpowers (gamma ^ 2) := by
  apply le_antisymm
  · apply Subgroup.zpowers_le.mpr
    exact (congrArg (fun x : MulAut S => x ∈ Subgroup.zpowers (gamma ^ 2)) hv).mp
      (Subgroup.npow_mem_zpowers (gamma ^ 2) v)
  · apply Subgroup.zpowers_le.mpr
    exact Subgroup.npow_mem_zpowers gamma 2

/-- The same normal character and prescribed quotient returns survive the
actual change of cyclic generator; the returned upper is an exact pullback. -/
theorem same_upper_returns [Finite S] (gamma : MulAut S) (v : ℕ)
    (hv : (gamma ^ 2) ^ v = gamma) (K : IntermediateField ℚ ℂ)
    (chi : Irr S) (Z : Irr (Ambient (gamma ^ 2)))
    (hZ : ∀ s, Z (SemidirectProduct.inl s) = chi s)
    (alpha : cyclotomicClosureˣ)
    (hPhi : BrauerRealisationInput (Ambient (gamma ^ 2)))
    (hGamma : BrauerRealisationInput (Ambient gamma))
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K tau →
      ∃ ell : Ambient (gamma ^ 2) ⧸ normal (gamma ^ 2) →* ℂˣ,
        Irr.galoisConjugate hPhi tau Z =
          Z.twist (ell.comp (QuotientGroup.mk' (normal (gamma ^ 2)))) ∧
        (ell (generator (gamma ^ 2)) : ℂ) =
          ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ e : Ambient gamma ≃* Ambient (gamma ^ 2),
      (∀ s, e (SemidirectProduct.inl s) = SemidirectProduct.inl s) ∧
      e (SemidirectProduct.inr (generatorAut gamma)) =
        (SemidirectProduct.inr (generatorAut (gamma ^ 2))) ^ v ∧
      ∃ Zgamma : Irr (Ambient gamma), Zgamma = pullbackIrr e Z ∧
        (∀ s, Zgamma (SemidirectProduct.inl s) = chi s) ∧
        ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
          FixesFieldInCyclotomicClosure K tau →
          ∃ ell : Ambient gamma ⧸ normal gamma →* ℂˣ,
            Irr.galoisConjugate hGamma tau Zgamma =
              Zgamma.twist (ell.comp (QuotientGroup.mk' (normal gamma))) ∧
            (ell (generator gamma) : ℂ) =
              ((tau ((alpha ^ v : cyclotomicClosureˣ) : cyclotomicClosure) /
                (alpha ^ v : cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) := by
  let q : Subgroup.zpowers gamma ≃* Subgroup.zpowers (gamma ^ 2) :=
    MulEquiv.subgroupCongr (same_cyclic_subgroup gamma v hv)
  let e : Ambient gamma ≃* Ambient (gamma ^ 2) :=
    SemidirectProduct.congr (MulEquiv.refl S) q (by intro a; ext s; rfl)
  have he (s : S) : e (SemidirectProduct.inl s) = SemidirectProduct.inl s := by
    apply SemidirectProduct.ext <;> rfl
  let Q : Ambient gamma ⧸ normal gamma ≃*
      Ambient (gamma ^ 2) ⧸ normal (gamma ^ 2) :=
    (quotientEquiv gamma).trans (q.trans ((quotientEquiv (gamma ^ 2)).symm))
  have hQ (x : Ambient gamma) : Q (QuotientGroup.mk' (normal gamma) x) =
      QuotientGroup.mk' (normal (gamma ^ 2)) (e x) := by
    apply (quotientEquiv (gamma ^ 2)).injective
    change (quotientEquiv (gamma ^ 2)) ((quotientEquiv (gamma ^ 2)).symm
      (q ((quotientEquiv gamma) (QuotientGroup.mk' (normal gamma) x)))) = _
    rw [MulEquiv.apply_symm_apply, quotientEquiv_mk, quotientEquiv_mk]
    rfl
  have hQgen : Q (generator gamma) = generator (gamma ^ 2) ^ v := by
    apply (quotientEquiv (gamma ^ 2)).injective
    change (quotientEquiv (gamma ^ 2)) ((quotientEquiv (gamma ^ 2)).symm
      (q ((quotientEquiv gamma) (generator gamma)))) = _
    rw [MulEquiv.apply_symm_apply, quotientEquiv_generator, map_pow,
      quotientEquiv_generator]
    change q (generatorAut gamma) = generatorAut (gamma ^ 2) ^ v
    apply Subtype.ext
    exact hv.symm
  have hegen : e (SemidirectProduct.inr (generatorAut gamma)) =
      (SemidirectProduct.inr (generatorAut (gamma ^ 2))) ^ v := by
    calc
      e (SemidirectProduct.inr (generatorAut gamma)) =
          SemidirectProduct.inr (q (generatorAut gamma)) := by
        apply SemidirectProduct.ext <;> rfl
      _ = SemidirectProduct.inr (generatorAut (gamma ^ 2) ^ v) := by
        apply congrArg SemidirectProduct.inr
        apply Subtype.ext
        exact hv.symm
      _ = (SemidirectProduct.inr (generatorAut (gamma ^ 2))) ^ v := map_pow _ _ _
  refine ⟨e, he, hegen, pullbackIrr e Z, rfl, ?_, ?_⟩
  · intro s
    rw [pullbackIrr_apply, he, hZ]
  · intro tau hfix
    obtain ⟨ell, hreturn, hell⟩ := hreturns tau hfix
    let ellGamma := ell.comp Q.toMonoidHom
    have hcomp : ellGamma.comp (QuotientGroup.mk' (normal gamma)) =
        (ell.comp (QuotientGroup.mk' (normal (gamma ^ 2)))).comp e.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      exact congrArg ell (hQ x)
    refine ⟨ellGamma, ?_, ?_⟩
    · rw [hcomp]
      exact CentralInflationTransportR34.pullback_return e Z hGamma hPhi tau
        (ell.comp (QuotientGroup.mk' (normal (gamma ^ 2)))) hreturn
    · change (ell (Q (generator gamma)) : ℂ) = _
      rw [hQgen, map_pow, Units.val_pow_eq_pow_val, hell]
      simp only [Units.val_pow_eq_pow_val, map_pow]
      exact (map_pow cyclotomicClosure.subtype
        (tau (alpha : cyclotomicClosure) / (alpha : cyclotomicClosure)) v).symm.trans
        (congrArg cyclotomicClosure.subtype
          (div_pow (tau (alpha : cyclotomicClosure)) (alpha : cyclotomicClosure) v))

end Feit.ReeCubicGeneratorTransportR37
