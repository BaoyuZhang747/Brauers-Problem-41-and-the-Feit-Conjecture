import Feit.DoubleCoverOriginalCentralizerR36

/-! The actual quotient square detects the noninner action on the literal
embedded subgroup. The resulting centralizer is the image of the original
centre through the same inclusion; no alternate ambient model is chosen. -/
noncomputable section
namespace Feit.DoubleCoverQuotientCentralizerR37

variable {N Ω Q : Type*} [Group N] [Group Ω] [Group Q]

/-- Noninner action on the quotient rules out inner conjugation on the
literal embedded normal subgroup, using the two original covariance squares. -/
theorem noninner_on_range
    (j : N →* Ω) (hj : Function.Injective j) [j.range.Normal]
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (gamma : MulAut N) (gammaQ : MulAut Q) (g : Ω)
    (hconj : ∀ n : N, g * j n * g⁻¹ = j (gamma n))
    (hquot : ∀ n : N, pi (gamma n) = gammaQ (pi n))
    (houter : gammaQ ∉ (MulAut.conj : Q →* MulAut Q).range) :
    conjugationAction j.range g ∉
      (MulAut.conj : j.range →* MulAut j.range).range := by
  rintro ⟨t, ht⟩
  obtain ⟨n, hn⟩ := t.property
  apply houter
  refine ⟨pi n, ?_⟩
  apply MulEquiv.ext
  intro q
  obtain ⟨m, rfl⟩ := hpi q
  have hm := congrArg (fun a : MulAut j.range =>
    ((a ⟨j m, ⟨m, rfl⟩⟩ : j.range) : Ω)) ht
  change (t : Ω) * j m * (t : Ω)⁻¹ = g * j m * g⁻¹ at hm
  have hm' : n * m * n⁻¹ = gamma m := hj (by
    simpa only [map_mul, map_inv, hn] using hm.trans (hconj m))
  change pi n * pi m * (pi n)⁻¹ = gammaQ (pi m)
  calc
    _ = pi (n * m * n⁻¹) := by simp only [map_mul, map_inv]
    _ = pi (gamma m) := congrArg pi hm'
    _ = _ := hquot m

/-- The full centralizer is the embedded original centre, for the same
inclusion and the same quotient-action witness used by the published table. -/
theorem centralizer_eq_original_center
    (j : N →* Ω) (hj : Function.Injective j) [j.range.Normal]
    (pi : N →* Q) (hpi : Function.Surjective pi)
    (gamma : MulAut N) (gammaQ : MulAut Q) (g : Ω)
    (hconj : ∀ n : N, g * j n * g⁻¹ = j (gamma n))
    (hquot : ∀ n : N, pi (gamma n) = gammaQ (pi n))
    (houter : gammaQ ∉ (MulAut.conj : Q →* MulAut Q).range)
    (hindex : Nat.card (Ω ⧸ j.range) = 2) :
    Subgroup.centralizer (j.range : Set Ω) = (Subgroup.center N).map j := by
  have hc := DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center
    j.range hindex g (noninner_on_range j hj pi hpi gamma gammaQ g hconj hquot houter)
  refine hc.trans ?_
  let e : N ≃* j.range := MonoidHom.ofInjective hj
  apply le_antisymm
  · rintro x ⟨t, ht, rfl⟩
    let z : Subgroup.center N := (Subgroup.centerCongr e).symm ⟨t, ht⟩
    refine ⟨z, z.property, ?_⟩
    change j (e.symm t) = (t : Ω)
    exact MonoidHom.apply_ofInjective_symm hj t
  · rintro x ⟨n, hn, rfl⟩
    let z : Subgroup.center j.range := Subgroup.centerCongr e ⟨n, hn⟩
    refine ⟨z, z.property, ?_⟩
    change ((e n : j.range) : Ω) = j n
    exact MonoidHom.ofInjective_apply hj

end Feit.DoubleCoverQuotientCentralizerR37
