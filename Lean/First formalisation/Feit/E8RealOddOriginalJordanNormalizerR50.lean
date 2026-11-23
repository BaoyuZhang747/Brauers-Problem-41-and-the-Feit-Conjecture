import Feit.E8RealOddOriginalReturnComparisonR50
import Feit.E8RealOddOriginalConjugatorNormalizerR50

/-! Restrict the universal canonical Jordan rational-pair classification
to the SAME rational normalizer. The parameter stratum consists of
coprime powers of the original s. No restricted orbit criterion or
normalizer-membership conclusion is a source input. -/

noncomputable section
namespace Feit.E8RealOddOriginalJordanNormalizerR50
open E8RealOddOriginalFixedQuotientR50
open E8RealOddOriginalConjugatorNormalizerR50
open E8RealOddOriginalUnipotentTransportR50
open E8RealOddOriginalReturnComparisonR50

variable {G Geometric Cplus Cminus B T : Type*}
  [Group G] [Finite G] [Group Geometric]
  [Group Cplus] [Group Cminus] [Group B]
  (D : Source Cplus Cminus B) (s : Geometric) (F : Geometric →* Geometric)
  (parameter : T → Geometric) (power : T → ℕ)
  (hparameter : ∀ t, parameter t = s ^ power t)
  (hcoprime : ∀ t, (power t).Coprime (orderOf s))
  (hinjective : Function.Injective parameter)
  (move : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓
    fixed F : Subgroup Geometric) → T → T)
  (act : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓
    fixed F : Subgroup Geometric) → D.plus → D.plus)
  (hmove : ∀ a t, parameter (move a t) = a.val * parameter t * a.val⁻¹)
  (character : T → D.plus → Irr G)
  (labelTransport : fixed F → D.plus → D.plus → Prop)
  (hcanonical : ∀ t t' u u', character t u = character t' u' ↔
    ∃ a : fixed F, a.val * parameter t' * a.val⁻¹ = parameter t ∧
      labelTransport a u u')
  (hlabel : ∀ a u u', labelTransport ⟨a.val, a.property.2⟩ u u' ↔ u = act a u')

include hparameter hcoprime hinjective hmove hcanonical hlabel in
/-- The label predicate is the universal canonical rational-conjugation
dictionary. Its specialization to a normalizer is the actual label action,
not an existence or orbit outcome. -/
theorem original_normalizer_pair_classification (t t' : T) (u u' : D.plus) :
    character t u = character t' u' ↔
      ∃ a, t = move a t' ∧ u = act a u' := by
  have hC (v : T) : Subgroup.centralizer ({parameter v} : Set Geometric) =
      Subgroup.centralizer ({s} : Set Geometric) := by
    rw [hparameter]
    exact original_coprime_power_centralizer s (power v) (hcoprime v)
  constructor
  · intro h
    obtain ⟨a, ha, hu⟩ := (hcanonical t t' u u').mp h
    have hninv := original_inverse_conjugator_normalizes
      (Subgroup.centralizer ({s} : Set Geometric)) (parameter t') (parameter t)
      a.val⁻¹ (hC t') (hC t) (by simpa only [inv_inv] using ha)
    have hn : a.val ∈ Subgroup.normalizer
        (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) := by
      simpa only [inv_inv] using (Subgroup.normalizer
        (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric)).inv_mem hninv
    let b : (Subgroup.normalizer (Subgroup.centralizer ({s} : Set Geometric) : Set Geometric) ⊓
        fixed F : Subgroup Geometric) := ⟨a.val, hn, a.property⟩
    refine ⟨b, hinjective ?_, (hlabel b u u').mp hu⟩
    exact ha.symm.trans (hmove b t').symm
  · rintro ⟨a, ht, hu⟩
    apply (hcanonical t t' u u').mpr
    refine ⟨⟨a.val, a.property.2⟩, ?_, (hlabel a u u').mpr hu⟩
    exact (hmove a t').symm.trans (congrArg parameter ht.symm)

include hparameter hcoprime hinjective hmove hcanonical hlabel in
/-- The exact original stratum is now a native JordanSource for the
previous return comparison. The canonical character function is unchanged. -/
def originalJordanSource : JordanSource (G := G) D move act where
  character := character
  orbit := original_normalizer_pair_classification D s F parameter power
    hparameter hcoprime hinjective move act hmove character labelTransport hcanonical hlabel

set_option pp.maxSteps 20000 in
#check original_normalizer_pair_classification
set_option pp.maxSteps 20000 in
#check originalJordanSource

end Feit.E8RealOddOriginalJordanNormalizerR50
