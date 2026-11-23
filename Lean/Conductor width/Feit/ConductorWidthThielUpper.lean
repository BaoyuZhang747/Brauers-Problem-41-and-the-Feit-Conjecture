import Feit.ConductorWidthThielValues
import Feit.ConductorWidthThielField
import Feit.ConductorWidthTraceAssembly
import Feit.ConductorWidthFieldSingle
import Feit.ConductorWidthSharpArithmetic

/-! Actual field-generating values and conductor width of Thiel's original
matrix character. Every coordinate value and the full-sign value is explicit. -/
noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel
open Monomial

variable {d : ℕ} (n : Fin d → ℕ)
  (hcop : Pairwise (Nat.Coprime on n)) [NeZero (∏ i, n i)]
  (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i))

theorem coordinate_tuple_field :
    tupleField (ordinary (∏ i, n i)).character (coordinateElement n hcop hpp hodd) =
      cyclotomicField (∏ i, n i) := by
  apply le_antisymm
  · exact (tupleField_le _ _).trans (ordinary_field_le_cyclotomic _)
  · rw [cyclotomicField_eq_adjoin_primitiveRoot (NeZero.pos _) (cyclotomicRoot_primitive _)]
    apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    rw [← phase_one]
    have he : phase (∏ i, n i) 1 = ∏ i, localPhase n hcop 1 i := by
      simpa using phase_coordinate_factor n hcop hpp hodd 1 (1 : Index (∏ i, n i))
    rw [he]
    apply prod_mem
    intro i _
    have hi : cyclotomicField (n i) ≤
        tupleField (ordinary (∏ j, n j)).character (coordinateElement n hcop hpp hodd) := by
      rw [← coordinate_value_field n hcop hpp hodd i]
      exact ConductorWidthTrace.valueField_le_tupleField _ _ i
    exact hi (mem_cyclotomicField_of_pow_eq_one
      (localPhase_one_primitive n hcop (fun j => (hpp j).ne_zero) i).pow_eq_one)

include hcop hpp hodd in
theorem ordinary_fieldWidth_upper : fieldWidth (ordinary (∏ i, n i)).character ≤ d := by
  apply Nat.sInf_le
  refine ⟨coordinateElement n hcop hpp hodd, ?_⟩
  rw [coordinate_tuple_field n hcop hpp hodd, ordinary_characterField]

include hodd in
theorem ordinary_conductor : characterConductor (ordinary (∏ i, n i)).character = ∏ i, n i := by
  change conductor (characterField (ordinary (∏ i, n i)).character) = _
  rw [ordinary_characterField]
  exact conductor_cyclotomic_of_odd (prime_product_odd n hodd)

include hcop hpp hodd in
theorem ordinary_width_one (hd : 0 < d) : width (ordinary (∏ i, n i)).character = 1 := by
  have hw : width (ordinary (∏ i, n i)).character ≤ 1 := by
    apply width_le_of_recovers _ (fun _ : Fin 1 => fullSignElement n hcop hpp hodd)
    change conductor (tupleField _ _) = _
    rw [tupleField_singleton, full_sign_value_conductor, ordinary_conductor n hodd]
  have hm : 1 < ∏ i, n i := by
    let i : Fin d := ⟨0, hd⟩
    exact (hpp i).one_lt.trans_le
      (Nat.le_of_dvd (NeZero.pos _) (Finset.dvd_prod_of_mem n (Finset.mem_univ i)))
  have hz : width (ordinary (∏ i, n i)).character ≠ 0 := by
    intro he
    have ha := width_attained (ordinary (∏ i, n i)).character
    rw [he] at ha
    obtain ⟨g, hg⟩ := ha
    have hc : conductor (⊥ : IntermediateField ℚ ℂ) =
        characterConductor (ordinary (∏ i, n i)).character := by
      simpa only [RecoversConductor, tupleField_zero] using hg
    rw [conductor_bot, ordinary_conductor n hodd] at hc
    omega
  omega

end Feit.ConductorWidth.Thiel
