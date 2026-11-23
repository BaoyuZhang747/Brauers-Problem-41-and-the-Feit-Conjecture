import Feit.ModularBlockSupportUniquenessR2
import Feit.StableLatticeDimensionR2
import Feit.FixedGlobalOrdinaryBlockSupportR2
import Feit.RestrictionSelectionDomainR2

/-! Actual same-convention ordinary block support is unique. The reduced
lattice has the original positive dimension, so primitive-idempotent
uniqueness applies. Conjugation invariance is derived from the actual
ordinary character and its same prescribed ambient extension. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GlobalBrauerResidueConvention
open NumberField NumberFieldModularSystem FixedGlobalResidueLocalSystem
open ModularBlocks
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] (C : GlobalBrauerResidueConvention p)
  (F : IntermediateField ℚ ℂ) [NumberField F]
  {G : Type} [Group G] [Finite G]

/-- Positive model dimension makes its actual stable-lattice reduction
nonzero. No ordinary block partition is assumed. -/
theorem eq_of_modelSupported {d : ℕ} (hd : 0 < d)
    (b c : Block C.field G) (ρ : Representation F G (Fin d → F))
    (hb : C.ModelSupported F b ρ) (hc : C.ModelSupported F c ρ) : b = c := by
  let := prime_liesOver F C.reduction p
  let := residueAlgebra F C.reduction
  let O := localRing F (prime F C.reduction)
  let k := residueField F (prime F C.reduction)
  let system := systemOfLiesOver F (prime F C.reduction) (Fact.out : p.Prime)
  let : IsDiscreteValuationRing O := system.dvr
  let L := stableIntegralLattice O ρ
  have hdim : Module.finrank C.field (C.field ⊗[k] (k ⊗[O] L.toSubrepresentation.toSubmodule)) = d := by
    simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] using L.splittingReduction_finrank (k := k) (E := C.field)
  let : Nontrivial (C.field ⊗[k] (k ⊗[O] L.toSubrepresentation.toSubmodule)) :=
    Module.nontrivial_of_finrank_pos (by rw [hdim]; exact hd)
  exact eq_of_jhSupported b c (L.splittingReduction k C.field) hb hc

/-- The ordinary trace at one supplies the positive dimension required
above. Both support witnesses are compared to the same actual model. -/
theorem eq_of_ordinarySupportedAt (hSerre : C.SerreLatticeIndependenceInput)
    (b c : Block C.field G) (χ : Irr G)
    (hb : C.OrdinarySupportedAt F b χ) (hc : C.OrdinarySupportedAt F c χ) : b = c := by
  obtain ⟨d, ρ, hρ, hmodel⟩ := hb
  have he : (d : ℂ) = (χ.realization.degree : ℂ) := by
    calc
      _ = (ρ.character 1 : ℂ) := by simp [Representation.char_one]
      _ = χ 1 := hρ 1
      _ = _ := (congrFun χ.realization_character 1).symm.trans χ.realization.character_one
  have hd : d = χ.realization.degree := Nat.cast_injective he
  exact eq_of_modelSupported C F (hd.symm ▸ χ.realization.degree_pos) b c ρ hmodel
    ((C.ordinarySupportedAt_iff_model F hSerre c χ ρ hρ).mp hc)

/-- Actual group-coordinate transport plus literal character invariance
fixes the unique supporting block. -/
theorem mapBlock_eq_of_ordinary_fixed (hSerre : C.SerreLatticeIndependenceInput)
    (e : MulAut G) (b : Block C.field G) (χ : Irr G)
    (hb : C.OrdinarySupportedAt F b χ) (hχ : ∀ g, χ (e g) = χ g) : mapBlock e b = b := by
  have he : VirtualFiberProduct.pullbackIrr e.symm χ = χ := by
    apply Irr.ext
    intro g
    rw [VirtualFiberProduct.pullbackIrr_apply]
    simpa only [e.apply_symm_apply] using (hχ (e.symm g)).symm
  have hs := (C.ordinarySupportedAt_groupEquiv_iff F hSerre e b χ).mpr hb
  rw [he] at hs
  exact eq_of_ordinarySupportedAt C F hSerre (mapBlock e b) b χ hs hb

variable {E : Type} [Group E] [Finite E] (N : Subgroup E) [N.Normal]

/-- An actual extension of this same lower character derives ambient
conjugation invariance of its genuine supporting block. -/
theorem block_invariant_of_extension (hSerre : C.SerreLatticeIndependenceInput)
    (b : Block C.field N) (θ : Irr N) (X : Irr E)
    (hX : ∀ n : N, X n.val = θ n) (hb : C.OrdinarySupportedAt F b θ) :
    ∀ g : E, mapBlock (conjugationAction N g) b = b := by
  intro g
  apply mapBlock_eq_of_ordinary_fixed C F hSerre (conjugationAction N g) b θ hb
  intro n
  exact RestrictionSelectionDomainR2.invariant_of_extension N (⊤ : Subgroup E) θ X hX
    ⟨g, Subgroup.mem_top g⟩ n

end Feit.GlobalBrauerResidueConvention
