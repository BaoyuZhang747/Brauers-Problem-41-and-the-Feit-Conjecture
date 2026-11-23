import Feit.CarterOriginalOppositeMatchedPairR29

/-! Cancel the common quotient line using the fixed nonvanishing lower
character. Both characters are fixed before this deduction; no extension
or new character is selected and no cited input is introduced. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7SameReturnCancellationR36
open CyclicAutomorphismAmbient CyclicLiftQuotientR14

variable {G : Type*} [Group G] [Fintype G]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)

/-- The same upper character is fixed when its common return line acts on
a fixed, everywhere nonzero lower character. -/
theorem upper_fixed_of_common_return
    (X : Irr (Ambient phi)) (Y : Irr (carrier phi L n))
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : BrauerRealisationInput (carrier phi L n))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hYfixed : Irr.galoisConjugate hBH tau Y = Y)
    (hYnonzero : ∀ h, Y h ≠ 0)
    (hreturn : letI := lowerNormal phi L n hL hn
      ∃ nu : carrier phi L n ⧸ (CyclicLiftGeometryR14.lower phi L).subgroupOf
          (carrier phi L n) →* ℂˣ,
        Irr.galoisConjugate hBA tau X = X.twist
          ((transportedLine phi L n hL hn r horder hfix hpow nu).comp
            (QuotientGroup.mk' (normal phi))) ∧
        Irr.galoisConjugate hBH tau Y = Y.twist
          ((transportedLine phi L n hL hn r horder hfix hpow nu).comp
            ((QuotientGroup.mk' (normal phi)).comp (carrier phi L n).subtype))) :
    Irr.galoisConjugate hBA tau X = X := by
  letI := lowerNormal phi L n hL hn
  obtain ⟨nu, hX, hY⟩ := hreturn
  have hnu : nu = 1 := by
    apply MonoidHom.ext
    intro q
    refine QuotientGroup.induction_on q ?_
    intro h
    apply Units.ext
    have hv := congrArg (fun Z : Irr (carrier phi L n) => Z h) (hYfixed.symm.trans hY)
    simp only [Irr.twist_apply, MonoidHom.comp_apply] at hv
    have ht :
        ((transportedLine phi L n hL hn r horder hfix hpow nu)
          ((QuotientGroup.mk' (normal phi)) ((carrier phi L n).subtype h)) : ℂ) =
        (nu (QuotientGroup.mk' ((CyclicLiftGeometryR14.lower phi L).subgroupOf
          (carrier phi L n)) h) : ℂ) :=
      congrArg (fun u : ℂˣ => (u : ℂ))
        (transportedLine_mk phi L n hL hn r horder hfix hpow nu h)
    rw [ht] at hv
    have hc := mul_right_cancel₀ (hYnonzero h)
      (hv.symm.trans (one_mul (Y h)).symm)
    simpa only [MonoidHom.one_apply, Units.val_one, QuotientGroup.mk'_apply] using hc
  refine hX.trans ?_
  apply Irr.ext
  intro a
  simp only [Irr.twist_apply, MonoidHom.comp_apply, transportedLine, hnu,
    MonoidHom.one_apply, Units.val_one, one_mul]

end Feit.E7SameReturnCancellationR36
