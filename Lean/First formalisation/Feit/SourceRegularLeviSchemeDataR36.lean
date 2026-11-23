import Feit.SourceRegularLeviRadicalActionR36
import Feit.StandardRegularPrimeIntertwiningR8
import Feit.StandardKernelSchemeFinitePointsR8

/-! The literal regular Levi inside an original finite semilinear subgroup
supplies its scheme action, radical restriction and original point covariance.
Only normality of that literal subgroup is used from the independent native
quotient construction. No action or covariance is supplied as an input. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceRegularLeviSchemeDataR36
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open FiniteFieldFixedMatricesR3 SpecialLinearInnerGraphSchemeR8

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w
local notation "WF" => w ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
variable (B : Subgroup (StandardLinearRegularExtensionR8.Extension F n p))
local notation "H" => ((LL).map reg).subgroupOf B
variable [Subgroup.Normal (Subgroup.subgroupOf (Subgroup.map (StandardLinearRegularExtensionR8.regular F n p) (SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w)) B)]

include B in
theorem exists_scheme_data :
    ∃ (A : H →* Aut G) (V : H →* Aut U),
      (∀ h : H, A h = innerHom L (Fin n) (unitEmbedding (algebraMap F L) h.val.val.left)) ∧
      (∀ h : H, inc ≫ (A h).hom = (V h).hom ≫ inc) ∧
      (∀ (x : B) (b : Bool) (k : ℕ),
        x.val = StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) k →
        ∀ h : H, (A h).hom ≫ StandardRegularPrimeSchemeR8.Linear.morphism F L n p x.val.left b k =
          StandardRegularPrimeSchemeR8.Linear.morphism F L n p x.val.left b k ≫
            (A (conjugationAction H x h)).hom) ∧
      (∀ (h : H) (g : SpecialLinearGroup (Fin n) F),
        StandardRegularPrimeSchemeR8.Linear.originalPoint F L n g ≫ (A h).hom.hom.hom =
          StandardRegularPrimeSchemeR8.Linear.originalPoint F L n
            (StandardLinearRegularExtensionR8.action F n p h.val.val g)) ∧
      (∀ (h : H) (z : Fˣ), h.val.val.left = GeneralLinearGroup.scalar (Fin n) z → A h = 1) := by
  let intoMap : H →* (LL).map reg :=
    { toFun h := ⟨h.val.val, h.property⟩, map_one' := rfl, map_mul' _ _ := rfl }
  let eL := (LL).equivMapOfInjective reg (StandardLinearRegularExtensionR8.regular_injective F n p)
  let back : H →* LL := eL.symm.toMonoidHom.comp intoMap
  have hback (h : H) : reg (back h).val = h.val.val :=
    congrArg Subtype.val (eL.apply_symm_apply (intoMap h))
  have hleft (h : H) : (back h).val = h.val.val.left :=
    congrArg (fun z : Ext => z.left) (hback h)
  have hright (h : H) : h.val.val.right = 1 :=
    (congrArg (fun z : Ext => z.right) (hback h)).symm
  let kerH : H →* StandardLinearKernelAlgebraicActionR8.kernel F n p :=
    { toFun h := ⟨h.val.val, by
        change h.val.val.right.2 = 1
        exact congrArg Prod.snd (hright h)⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  let A := (StandardKernelSchemeActionR8.Linear.action F L n p).comp kerH
  have hA (h : H) : A h = innerHom L (Fin n) (unitEmbedding (algebraMap F L) h.val.val.left) := by
    change StandardKernelSchemeActionR8.Linear.action F L n p (kerH h) = _
    rw [StandardKernelSchemeActionR8.Linear.action_element]
    change innerHom L (Fin n) (unitEmbedding (algebraMap F L) h.val.val.left) *
      graphHom L (Fin n) h.val.val.right.1 = _
    rw [hright]
    simp only [Prod.fst_one, map_one, mul_one]
  obtain ⟨aL, hs, hz⟩ := SourceRegularLeviRadicalActionR36.Linear.exists_radical_action F L d n lam hn hLang w
  refine ⟨A, aL.comp back, hA, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hA]
    change inc ≫ _ = (aL (back h)).hom ≫ inc
    simpa only [hleft h] using hs (back h)
  · intro x b k hw h
    have he : kerH (conjugationAction H x h) =
        StandardRegularPrimeIntertwiningR8.Linear.conjugateKernel F n p x.val.left b k (kerH h) := by
      apply Subtype.ext
      change x.val * h.val.val * x.val⁻¹ = _
      exact congrArg (fun z : Ext => z * h.val.val * z⁻¹) hw
    change (StandardKernelSchemeActionR8.Linear.action F L n p (kerH h)).hom ≫ _ =
      _ ≫ (StandardKernelSchemeActionR8.Linear.action F L n p (kerH (conjugationAction H x h))).hom
    rw [he]
    exact StandardRegularPrimeIntertwiningR8.Linear.intertwines_kernel F L n p x.val.left b k (kerH h)
  · intro h g
    exact StandardKernelSchemeFinitePointsR8.Linear.finite_point F L n p (kerH h) g
  · intro h z hh
    rw [hA]
    simpa only [hleft h] using hz (back h) z ((hleft h).trans hh)
end Linear

namespace Unitary
open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F = p^f)
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w
local notation "WF" => w ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
variable (B : Subgroup (StandardUnitaryRegularExtensionR8.Extension F K hquad n p))
local notation "H" => ((LL).map reg).subgroupOf B
variable [Subgroup.Normal (Subgroup.subgroupOf (Subgroup.map (StandardUnitaryRegularExtensionR8.regular F K hquad n p) (SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w)) B)]

include B hq in
theorem exists_scheme_data :
    ∃ (A : H →* Aut G) (V : H →* Aut U),
      (∀ h : H, A h = innerHom L (Fin n) (unitEmbedding e.toRingHom h.val.val.left.val)) ∧
      (∀ h : H, inc ≫ (A h).hom = (V h).hom ≫ inc) ∧
      (∀ (x : B) (b : Bool) (k : ℕ),
        x.val = StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) k →
        ∀ h : H, (A h).hom ≫ StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e x.val.left b k =
          StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e x.val.left b k ≫
            (A (conjugationAction H x h)).hom) ∧
      (∀ (h : H) (g : standardSU F K hquad n),
        StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e g ≫ (A h).hom.hom.hom =
          StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e
            (StandardUnitaryRegularExtensionR8.action F K hquad n p h.val.val g)) ∧
      (∀ (h : H) (z : Kˣ), h.val.val.left.val = GeneralLinearGroup.scalar (Fin n) z → A h = 1) := by
  let intoMap : H →* (LL).map reg :=
    { toFun h := ⟨h.val.val, h.property⟩, map_one' := rfl, map_mul' _ _ := rfl }
  let eL := (LL).equivMapOfInjective reg (StandardUnitaryRegularExtensionR8.regular_injective F K hquad n p)
  let back : H →* LL := eL.symm.toMonoidHom.comp intoMap
  have hback (h : H) : reg (back h).val = h.val.val :=
    congrArg Subtype.val (eL.apply_symm_apply (intoMap h))
  have hleft (h : H) : (back h).val = h.val.val.left :=
    congrArg (fun z : Ext => z.left) (hback h)
  have hright (h : H) : h.val.val.right = 1 :=
    (congrArg (fun z : Ext => z.right) (hback h)).symm
  let kerH : H →* StandardUnitaryKernelAlgebraicActionR8.kernel F K hquad n p f :=
    { toFun h := ⟨h.val.val, by
        change UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f h.val.val.right = 1
        rw [hright, map_one]⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  let A := (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom).comp kerH
  have hA (h : H) : A h = innerHom L (Fin n) (unitEmbedding e.toRingHom h.val.val.left.val) := by
    change StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom (kerH h) = _
    rw [StandardKernelSchemeActionR8.Unitary.action_element, StandardKernelSchemeActionR8.Unitary.sign_apply]
    change innerHom L (Fin n) (unitEmbedding e.toRingHom h.val.val.left.val) *
      graphHom L (Fin n) (if h.val.val.right = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
    rw [if_pos (hright h), map_one, mul_one]
  obtain ⟨aL, hs, hz⟩ := SourceRegularLeviRadicalActionR36.Unitary.exists_radical_action F L d n lam hn hLang K hquad e w
  refine ⟨A, aL.comp back, hA, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hA]
    change inc ≫ _ = (aL (back h)).hom ≫ inc
    simpa only [hleft h] using hs (back h)
  · intro x b k hw h
    have he : kerH (conjugationAction H x h) =
        StandardRegularPrimeIntertwiningR8.Unitary.conjugateKernel F K hquad n p f x.val.left b k (kerH h) := by
      apply Subtype.ext
      change x.val * h.val.val * x.val⁻¹ = _
      exact congrArg (fun z : Ext => z * h.val.val * z⁻¹) hw
    change (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom (kerH h)).hom ≫ _ =
      _ ≫ (StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom (kerH (conjugationAction H x h))).hom
    rw [he]
    exact StandardRegularPrimeIntertwiningR8.Unitary.intertwines_kernel F K L hquad n p e f hq x.val.left b k (kerH h)
  · intro h g
    exact StandardKernelSchemeFinitePointsR8.Unitary.finite_point F K L hquad n p e f hq (kerH h) g
  · intro h z hh
    rw [hA]
    simpa only [hleft h] using hz (back h) z ((congrArg Subtype.val (hleft h)).trans hh)
end Unitary
end Feit.SourceRegularLeviSchemeDataR36
