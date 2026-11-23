import Feit.DoubleCoverAutomorphismCasesR36

/-! Package the same matched pair on an actual embedded normal subgroup.
The full action image is derived from the same centre quotient and outer
element. No representation, lower subgroup or return witness is reselected. -/
noncomputable section
namespace Feit.DoubleCoverOriginalRealizationR37

universe u
variable {N Q E : Type u} [Group N] [Group Q] [Group E] [Group.IsPerfect N]

theorem conjugation_image_full (j : N →* E) (hj : Function.Injective j)
    [j.range.Normal] (p : N →* Q) (hp : Function.Surjective p)
    (hker : p.ker = Subgroup.center N)
    (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut N)
    (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
      innerAutomorphisms Q) (t : E)
    (hcov : ∀ n : N, j (gamma n) = t * j n * t⁻¹) :
    ((MulAut.conjNormal (H := j.range)).range).map
      (MulAut.congr (MonoidHom.ofInjective hj).symm).toMonoidHom = ⊤ := by
  apply top_unique
  intro a _
  rcases DoubleCoverAutomorphismCasesR36.automorphism_cases
      p hp hker hindex gamma houter a with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · refine ⟨MulAut.conjNormal (H := j.range) (j n), ⟨j n, rfl⟩, ?_⟩
    ext x
    change (MonoidHom.ofInjective hj).symm
      (MulAut.conjNormal (H := j.range) (j n) (MonoidHom.ofInjective hj x)) = n * x * n⁻¹
    apply hj
    rw [MonoidHom.apply_ofInjective_symm]
    change j n * j x * (j n)⁻¹ = j (n * x * n⁻¹)
    simp only [map_mul, map_inv]
  · refine ⟨MulAut.conjNormal (H := j.range) (j n * t), ⟨j n * t, rfl⟩, ?_⟩
    ext x
    change (MonoidHom.ofInjective hj).symm
      (MulAut.conjNormal (H := j.range) (j n * t) (MonoidHom.ofInjective hj x)) =
        n * gamma x * n⁻¹
    apply hj
    rw [MonoidHom.apply_ofInjective_symm]
    change (j n * t) * j x * (j n * t)⁻¹ = j (n * gamma x * n⁻¹)
    simp only [map_mul, map_inv, hcov, mul_inv_rev, mul_assoc]

theorem original_realization [Finite E]
    (j : N →* E) (hj : Function.Injective j) [j.range.Normal]
    (p : N →* Q) (hp : Function.Surjective p) (hker : p.ker = Subgroup.center N)
    (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut N)
    (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
      innerAutomorphisms Q) (t : E)
    (hcov : ∀ n : N, j (gamma n) = t * j n * t⁻¹)
    (rho : OrdinaryIrreducibleCharacter N)
    (hfixed : ∀ n : N, rho.character (gamma n) = rho.character n)
    (H : Subgroup E)
    (P : CyclotomicMatchedPairData j.range H
      (rho.pullbackOfEquiv (MonoidHom.ofInjective hj).symm) ((MulAut.conjNormal (H := j.range)).range)) :
    ∃ D : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer,
      ∃ e : D.ambient ≃* E,
        (∀ n : D.normal, e (n : D.ambient) = j (D.normalEquiv n)) ∧
        D.lower.map e.toMonoidHom = H ∧
        D.pair.alpha.field = P.alpha.field ∧
        D.pair.upperDimension = P.upperDimension ∧ HEq D.pair.upper P.upper ∧
        D.pair.lowerDimension = P.lowerDimension ∧ HEq D.pair.lower P.lower ∧
        HEq D.pair P ∧
        ∀ g : D.ambient, (D.pair.upper.character g : ℂ) =
          (P.upper.character (e g) : ℂ) := by
  have hi := conjugation_image_full j hj p hp hker hindex gamma houter t hcov
  have hs := DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed
    p hp hker hindex gamma houter rho hfixed
  let D : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer := {
    ambient := E
    normal := j.range
    lower := H
    normalEquiv := (MonoidHom.ofInjective hj).symm
    actionGroup := (MulAut.conjNormal (H := j.range)).range
    pair := P
    action_image := hi.trans hs.symm }
  refine ⟨D, MulEquiv.refl E, ?_, ?_, rfl, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, ?_⟩
  · intro n
    exact (MonoidHom.apply_ofInjective_symm hj n).symm
  · change H.map (MonoidHom.id E) = H
    exact H.map_id
  · intro g
    rfl

end Feit.DoubleCoverOriginalRealizationR37
