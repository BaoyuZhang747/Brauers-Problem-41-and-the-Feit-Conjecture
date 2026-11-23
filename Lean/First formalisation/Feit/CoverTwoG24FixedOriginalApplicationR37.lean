import Feit.CoverTwoG24FixedOriginalR37
import Feit.DoubleCoverOriginalAmbientR37
import Feit.DoubleCoverSmallQuadraticFieldsR36
import Feit.CoverTwoG24SeventhFieldR36

/-! The eight fixed rows use the SAME table extension on the printed Omega.
The four literal table fields select the native orders 8, 7 or 3. The chosen
quotient element is lifted through its actual derived preimage; the table's
embedding and outer involution determine the single ambient equivalence. -/
noncomputable section
namespace Feit.CoverTwoG24FixedOriginalApplicationR37
open CyclicAutomorphismAmbient

variable {N Ω : Type*} [Group N] [Finite N] [Nontrivial N] [Group.IsPerfect N]
  [Group Ω] [Finite Ω]

/-- The same original extension and selected quotient element at any positive
order whose cyclotomic field contains the extension field. This is the shared
tail of the fixed-row argument, with no rationality premise on rho. -/
theorem original_fixed_at_n
    (j : N →* Ω) (hj : Function.Injective j) [j.range.Normal]
    (hindexOmega : Nat.card (Ω ⧸ j.range) = 2)
    (t : Ω) (ht : t ^ 2 = 1) (hout : t ∉ j.range)
    (gamma : MulAut N) (hcov : ∀ g, j (gamma g) = t * j g * t⁻¹)
    (hindex : (innerAutomorphisms (N ⧸ Subgroup.center N)).index = 2)
    (houter : CenterQuotientAutomorphisms.automorphismHom
      (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
      (QuotientGroup.ker_mk' _) gamma ∉ innerAutomorphisms (N ⧸ Subgroup.center N))
    (z : Subgroup.center N) (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (hzorder : orderOf z = 2)
    (U : Subgroup (N ⧸ Subgroup.center N)) [Group.IsPerfect U]
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput U)
    (hgamma : ∀ g : N, QuotientGroup.mk' (Subgroup.center N) g ∈ U →
      QuotientGroup.mk' (Subgroup.center N) (gamma g) = QuotientGroup.mk' (Subgroup.center N) g)
    (n : ℕ) (hn : 0 < n) (u : U) (hu : orderOf u = n)
    (rho : OrdinaryIrreducibleCharacter N) (hfaithful : Function.Injective rho.representation)
    (hfixed : ∀ g : N, rho.character (gamma g) = rho.character g)
    (X : OrdinaryIrreducibleCharacter Ω) (hext : ∀ g : N, X.character (j g) = rho.character g)
    (hXfield : X.field ≤ cyclotomicField n)
    (hB : BrauerRealisationInput (Ambient gamma)) :
    ∃ (x : commutator (U.comap (QuotientGroup.mk' (Subgroup.center N))))
      (P : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer)
      (e : P.ambient ≃* Ω),
      QuotientGroup.mk' (Subgroup.center N)
        (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = u ∧
      orderOf (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = n ∧
      P.pair.lowerDimension = 1 ∧ P.pair.alpha.degree = 1 ∧
      P.pair.alpha.field = cyclotomicField n ∧
      (∀ v : P.normal, e (v : P.ambient) = j (P.normalEquiv v)) ∧
      P.lower.map e.toMonoidHom =
        (Subgroup.center N ⊔ Subgroup.zpowers
          (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N))).map j ⊔
          Subgroup.zpowers t ∧
      ∀ g : P.ambient, (P.pair.upper.character g : ℂ) = X.character (e g) := by
  classical
  obtain ⟨x, hx, hxorder⟩ := CoverTwoG24FixedOriginalR37.derived_element U hM u
  have hxn : orderOf (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = n :=
    hxorder.trans hu
  have hgamma2 : gamma ^ 2 = 1 :=
    DoubleCoverOriginalAmbientR37.induced_square j hj gamma t ht hcov
  have hgamma1 : gamma ≠ 1 := by
    intro he
    apply houter
    rw [he, map_one]
    exact (innerAutomorphisms (N ⧸ Subgroup.center N)).one_mem
  let eo : Ambient gamma ≃* Ω :=
    DoubleCoverOriginalAmbientR37.equivalence gamma hgamma2 hgamma1 t ht j hcov
      hj hindexOmega hout
  have heo (g : N) : eo (SemidirectProduct.inl g) = j g :=
    DoubleCoverOriginalAmbientR37.equivalence_inl gamma hgamma2 hgamma1 t ht j hcov
      hj hindexOmega hout g
  have heot : eo (SemidirectProduct.inr (generatorAut gamma)) = t :=
    DoubleCoverOriginalAmbientR37.equivalence_generator gamma hgamma2 hgamma1 t ht j hcov
      hj hindexOmega hout
  let XS := X.pullbackOfEquiv eo
  have hXS (g : N) : XS.character (SemidirectProduct.inl g) = rho.character g := by
    change X.character (eo (SemidirectProduct.inl g)) = rho.character g
    rw [heo]
    exact hext g
  have hXSfield : XS.field ≤ cyclotomicField n := by
    exact (OrdinaryIrreducibleCharacter.pullback_field X eo.toMonoidHom
      eo.surjective).le.trans hXfield
  let zeta : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)
  have hzeta : IsPrimitiveRoot (zeta : ℂ) n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨P, _, _, hdim, hdegree, hPfield, e0, he0, hH0, hPX⟩ :=
    CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element gamma hgamma2
      hindex houter z hz hzorder U hM hgamma x hn hxn zeta hzeta rho hfaithful hfixed
      XS hXS hXSfield hB
  let e : P.ambient ≃* Ω := e0.trans eo
  have hinl : eo.toMonoidHom.comp (SemidirectProduct.inl : N →* Ambient gamma) = j := by
    ext g
    exact heo g
  have hinr : ((SemidirectProduct.inr : Subgroup.zpowers gamma →* Ambient gamma).range).map
      eo.toMonoidHom = Subgroup.zpowers t := by
    apply le_antisymm
    · rintro w ⟨a, ⟨b, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp b.property
      have hb : b = generatorAut gamma ^ k := Subtype.ext hk.symm
      rw [hb, map_zpow, map_zpow]
      change eo (SemidirectProduct.inr (generatorAut gamma)) ^ k ∈ Subgroup.zpowers t
      rw [heot]
      exact (Subgroup.zpowers t).zpow_mem (Subgroup.mem_zpowers t) k
    · apply Subgroup.zpowers_le.mpr
      exact ⟨SemidirectProduct.inr (generatorAut gamma), ⟨generatorAut gamma, rfl⟩, heot⟩
  refine ⟨x, P, e, hx, hxn, hdim, hdegree, hPfield, ?_, ?_, hPX⟩
  · intro v
    change eo (e0 (v : P.ambient)) = j (P.normalEquiv v)
    rw [he0, heo]
  · change P.lower.map (eo.toMonoidHom.comp e0.toMonoidHom) = _
    rw [← Subgroup.map_map, hH0, Subgroup.map_sup, Subgroup.map_map, hinl, hinr]

/-- The exact fixed-eight original application, retaining the table X,
normal inclusion, selected quotient element and literal lower subgroup. -/
theorem original_fixed
    (j : N →* Ω) (hj : Function.Injective j) [j.range.Normal]
    (hindexOmega : Nat.card (Ω ⧸ j.range) = 2)
    (t : Ω) (ht : t ^ 2 = 1) (hout : t ∉ j.range)
    (gamma : MulAut N) (hcov : ∀ g, j (gamma g) = t * j g * t⁻¹)
    (hindex : (innerAutomorphisms (N ⧸ Subgroup.center N)).index = 2)
    (houter : CenterQuotientAutomorphisms.automorphismHom
      (QuotientGroup.mk' (Subgroup.center N)) (QuotientGroup.mk'_surjective _)
      (QuotientGroup.ker_mk' _) gamma ∉ innerAutomorphisms (N ⧸ Subgroup.center N))
    (z : Subgroup.center N) (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (hzorder : orderOf z = 2)
    (U : Subgroup (N ⧸ Subgroup.center N)) [Group.IsPerfect U]
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput U)
    (hgamma : ∀ g : N, QuotientGroup.mk' (Subgroup.center N) g ∈ U →
      QuotientGroup.mk' (Subgroup.center N) (gamma g) = QuotientGroup.mk' (Subgroup.center N) g)
    (u3 u7 u8 : U) (hu3 : orderOf u3 = 3) (hu7 : orderOf u7 = 7) (hu8 : orderOf u8 = 8)
    (rho : OrdinaryIrreducibleCharacter N) (hfaithful : Function.Injective rho.representation)
    (hfixed : ∀ g : N, rho.character (gamma g) = rho.character g)
    (X : OrdinaryIrreducibleCharacter Ω) (hext : ∀ g : N, X.character (j g) = rho.character g)
    (hfield : X.field = IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)} ∨
      X.field = IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 2 : ℂ)} ∨
      X.field = IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 7 : ℂ)} ∨
      X.field = IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 3 : ℂ)})
    (hB : BrauerRealisationInput (Ambient gamma)) :
    ∃ (n : ℕ) (u : U)
      (x : commutator (U.comap (QuotientGroup.mk' (Subgroup.center N))))
      (P : CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer)
      (e : P.ambient ≃* Ω),
      (n = 3 ∨ n = 7 ∨ n = 8) ∧
      (u = u3 ∨ u = u7 ∨ u = u8) ∧ orderOf u = n ∧
      QuotientGroup.mk' (Subgroup.center N)
        (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = u ∧
      orderOf (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N)) = n ∧
      P.pair.lowerDimension = 1 ∧ P.pair.alpha.degree = 1 ∧
      P.pair.alpha.field = cyclotomicField n ∧
      (∀ v : P.normal, e (v : P.ambient) = j (P.normalEquiv v)) ∧
      P.lower.map e.toMonoidHom =
        (Subgroup.center N ⊔ Subgroup.zpowers
          (((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N))).map j ⊔
          Subgroup.zpowers t ∧
      ∀ g : P.ambient, (P.pair.upper.character g : ℂ) = X.character (e g) := by
  classical
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  have hi2 : (Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 = -2 := by
    rw [mul_pow, Complex.I_sq, hs2]
    norm_num
  have hi3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Complex.ofReal_ofNat]
    rw [mul_pow, Complex.I_sq, hs3]
    norm_num
  have hchoose : ∃ (n : ℕ) (u : U), 0 < n ∧ (n = 3 ∨ n = 7 ∨ n = 8) ∧
      (u = u3 ∨ u = u7 ∨ u = u8) ∧ orderOf u = n ∧ X.field ≤ cyclotomicField n := by
    rcases hfield with hf | hf | hf | hf
    · exact ⟨8, u8, by decide, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hu8,
        hf.symm ▸ DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight _ hs2⟩
    · exact ⟨8, u8, by decide, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), hu8,
        hf.symm ▸ DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight _ hi2⟩
    · exact ⟨7, u7, by decide, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), hu7,
        hf.symm ▸ CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le⟩
    · exact ⟨3, u3, by decide, Or.inl rfl, Or.inl rfl, hu3,
        hf.symm ▸ DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three _ hi3⟩
  obtain ⟨n, u, hn, hncase, hucase, hu, hXfield⟩ := hchoose
  obtain ⟨x, P, e, hx, hxn, hdim, hdegree, hPfield, hnormal, hlower, hPX⟩ :=
    original_fixed_at_n j hj hindexOmega t ht hout gamma hcov hindex houter z hz hzorder
      U hM hgamma n hn u hu rho hfaithful hfixed X hext hXfield hB
  exact ⟨n, u, x, P, e, hncase, hucase, hu, hx, hxn, hdim, hdegree, hPfield,
    hnormal, hlower, hPX⟩

end Feit.CoverTwoG24FixedOriginalApplicationR37
