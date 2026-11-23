import Feit.G2SplitOriginalOppositePairR31

/-! The literal lower line in the even E7 argument. The same opposition lift
has trivial even return, and the prescribed value at n*phi is one. The existing
cyclic quotient constructor gives the line; its values and field are derived.
No extension, fixedness, or matched pair is supplied as an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7IsolatedEvenLineR36
open CyclicAutomorphismAmbient CyclicLiftGeometryR14 CyclicLiftQuotientR14
open CyclicLiftSourceTransportR14 CyclicLiftRestrictionR15 CyclicLiftInflatedSourceR14

theorem exists_cubic_line {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L) (hn : n ∈ Subgroup.normalizer (L : Set G))
    (f : ℕ) (hf : Even f) (horder : orderOf phi = f)
    (hfix : phi n = n) (hn2 : n ^ 2 = 1)
    (lam : L →* ℂˣ) (hlam : orderOf lam = 3)
    (hFp : ∀ l : L, lam (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = lam l ^ 2)
    (hN : ∀ l : L, lam (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = (lam l)⁻¹) :
    lift phi n ^ f = 1 ∧
      ∃ Y : carrier phi L n →* ℂˣ,
        (∀ l : L, Y (lowerHom phi L n l) = lam l) ∧
        Y (generator phi L n) = 1 ∧
        (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).field = cyclotomicField 3 ∧
        ∀ l : L, linearCharacterRepresentation Y (lowerHom phi L n l) =
          linearCharacterRepresentation lam l := by
  classical
  have hnf : n ^ f = 1 := by
    obtain ⟨k, hk⟩ := hf
    have hfk : f = 2 * k := by omega
    rw [hfk, pow_mul, hn2, one_pow]
  have hpow : n ^ f ∈ L := by rw [hnf]; exact L.one_mem
  have hlift : lift phi n ^ f = 1 := by
    rw [lift_power phi n f horder hfix, hnf, map_one]
  letI := lowerNormal phi L n hL hn
  let H := (lower phi L).subgroupOf (carrier phi L n)
  let a := generator phi L n
  let e := lowerEquiv phi L n
  let D : H →* ℂˣ := lam.comp e.symm.toMonoidHom
  have hsource : ∀ l,
      (linearCharacterRepresentation lam).character (lowerAction phi L n hL hn l) =
        (linearCharacterRepresentation lam).character l := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31
        `Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) $(Lean.mkIdent `phi) $(Lean.mkIdent `L)
          $(Lean.mkIdent `n) $(Lean.mkIdent `hL) $(Lean.mkIdent `hn)
          $(Lean.mkIdent `lam) $(Lean.mkIdent `hlam) 2 (by decide)
          $(Lean.mkIdent `hFp) $(Lean.mkIdent `hN)))
  have hinv (l : L) : lam (lowerAction phi L n hL hn l) = lam l := by
    apply Units.ext
    have hi := hsource l
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character _ =
      (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character l at hi
    simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using hi
  have hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤ :=
    CyclicLiftInvariantExtensionR31.quotient_generator phi L n hL hn f horder hfix hpow
  have hconj : D.comp (conjugationAction H a).toMonoidHom =
      (MulAut.conj (1 : ℂˣ)).toMonoidHom.comp D := by
    apply MonoidHom.ext
    intro m
    obtain ⟨l, rfl⟩ := e.surjective m
    have he : conjugationAction H a (e l) = e (lowerAction phi L n hL hn l) := by
      apply Subtype.ext
      exact lowerHom_conjugate phi L n hL hn l
    change lam (e.symm (conjugationAction H a (e l))) = 1 * lam (e.symm (e l)) * 1⁻¹
    rw [he, e.symm_apply_apply, e.symm_apply_apply, one_mul, inv_one, mul_one]
    exact hinv l
  have hpe : CyclicQuotientActionExtension.powerElement H a = 1 := by
    apply Subtype.ext
    change a ^ orderOf (QuotientGroup.mk' H a) = 1
    rw [generator_order phi L n hL hn f horder hfix hpow]
    apply Subtype.ext
    exact hlift
  have hp : (1 : ℂˣ) ^ orderOf (QuotientGroup.mk' H a) =
      D (CyclicQuotientActionExtension.powerElement H a) := by
    rw [hpe, map_one, one_pow]
  let Y := CyclicQuotientActionExtension.extend H a D 1 hconj hgen hp
  have hYH (m : H) : Y m = D m :=
    CyclicQuotientActionExtension.extend_subgroup H a D 1 hconj hgen hp m
  have hYa : Y a = 1 :=
    CyclicQuotientActionExtension.extend_generator H a D 1 hconj hgen hp
  have hext (l : L) : Y (lowerHom phi L n l) = lam l := by
    have he := hYH (e l)
    change Y (lowerHom phi L n l) = lam (e.symm (e l)) at he
    simpa only [e.symm_apply_apply] using he
  have hvalue (x : carrier phi L n) : ∃ l : L, Y x = lam l := by
    obtain ⟨v, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective H a hgen x
    refine ⟨e.symm v.left, ?_⟩
    rw [CyclicQuotientActionExtension.toAmbient_apply, map_mul, map_zpow,
      hYa, one_zpow, mul_one, hYH]
    rfl
  have hfield : (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).field =
      (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).field := by
    change characterField (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).character =
      characterField (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character
    apply le_antisymm
    · apply characterField_le_iff.mpr
      intro x
      obtain ⟨l, hl⟩ := hvalue x
      rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character, hl]
      simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using
        mem_characterField (OrdinaryIrreducibleCharacter.ofLinearCharacter lam).character l
    · apply characterField_le_iff.mpr
      intro l
      rw [OrdinaryIrreducibleCharacter.ofLinearCharacter_character, ← hext l]
      simpa only [OrdinaryIrreducibleCharacter.ofLinearCharacter_character] using
        mem_characterField (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).character (lowerHom phi L n l)
  refine ⟨hlift, Y, hext, hYa, hfield.trans
    (G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three lam hlam), ?_⟩
  intro l
  change (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)) (Y (lowerHom phi L n l) : ℂ) =
    (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)) (lam l : ℂ)
  rw [hext]

end Feit.E7IsolatedEvenLineR36
