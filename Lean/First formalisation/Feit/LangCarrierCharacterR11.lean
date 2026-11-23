import Feit.CyclicNormCarrierLine

/-! The literal prescribed character in exc:lang-carrier. The transported
line and its power compatibility are derived from the SAME original line,
element and scalar. Actual Lang geometry supplies e, the period and h^r;
no extension character or Lang-surjectivity conclusion is assumed here. -/
noncomputable section
namespace Feit.LangCarrierCharacterR11
open CyclicNormCarrier

variable {A B : Type*} [Group A] [Finite A] [Group B]
  (S L : Subgroup A) [S.Normal] (h : A)
  (hLS : L ≤ S) (hc : h ∈ Subgroup.centralizer (L : Set A))
  (r : ℕ) (hr : period S h = r) (e : B ≃* L) (n : B)
  (hp : h ^ r = (e n : A)) (lambda0 : B →* ℂˣ)

include hLS hc hr hp in
/-- The actual nonsplit carrier admits the unique prescribed unit-valued line. -/
theorem existsUnique_line_units (alpha : ℂˣ) (halpha : alpha ^ r = lambda0 n) :
    ∃! Y : carrier L h →* ℂˣ,
      (∀ l : B, Y (Subgroup.inclusion (le_carrier L h) (e l)) = lambda0 l) ∧
        Y (generator L h) = alpha := by
  have hmem : h ^ period S h ∈ L := by
    rw [hr, hp]
    exact (e n).property
  let beta : L →* ℂˣ := lambda0.comp e.symm.toMonoidHom
  have hcompatible : alpha ^ period S h = beta ⟨h ^ period S h, hmem⟩ := by
    have he : (⟨h ^ period S h, hmem⟩ : L) = e n :=
      Subtype.ext (by
        change h ^ period S h = (e n : A)
        rw [hr, hp])
    rw [he, hr, halpha]
    exact (congrArg lambda0 (e.symm_apply_apply n)).symm
  obtain ⟨Y, hY, huniq⟩ :=
    CyclicNormCarrier.existsUnique_line S L h hLS hc hmem beta alpha hcompatible
  refine ⟨Y, ⟨?_, hY.2⟩, ?_⟩
  · intro l
    have he := DFunLike.congr_fun hY.1 (e l)
    simpa only [MonoidHom.comp_apply, beta, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using he
  · intro Z hZ
    apply huniq Z
    refine ⟨?_, hZ.2⟩
    apply MonoidHom.ext
    intro x
    obtain ⟨l, rfl⟩ := e.surjective x
    simpa only [MonoidHom.comp_apply, beta, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hZ.1 l

include hLS hc hr hp in
/-- A complex scalar satisfying the source power relation is automatically
nonzero, and defines the same genuine line. No r>1 restriction is imposed. -/
theorem existsUnique_line (alpha : ℂ) (halpha : alpha ^ r = (lambda0 n : ℂ)) :
    ∃! Y : carrier L h →* ℂˣ,
      (∀ l : B, Y (Subgroup.inclusion (le_carrier L h) (e l)) = lambda0 l) ∧
        (Y (generator L h) : ℂ) = alpha := by
  have hrpos : 0 < r := by
    rw [← hr]
    exact orderOf_pos (QuotientGroup.mk' S h)
  have ha : alpha ≠ 0 := by
    intro hz
    rw [hz, zero_pow hrpos.ne'] at halpha
    exact (lambda0 n).ne_zero halpha.symm
  let a : ℂˣ := Units.mk0 alpha ha
  have hap : a ^ r = lambda0 n := by
    apply Units.ext
    exact halpha
  obtain ⟨Y, hY, huniq⟩ :=
    existsUnique_line_units S L h hLS hc r hr e n hp lambda0 a hap
  refine ⟨Y, ⟨hY.1, ?_⟩, ?_⟩
  · exact congrArg (fun z : ℂˣ => (z : ℂ)) hY.2
  · intro Z hZ
    exact huniq Z ⟨hZ.1, Units.ext hZ.2⟩

end Feit.LangCarrierCharacterR11
