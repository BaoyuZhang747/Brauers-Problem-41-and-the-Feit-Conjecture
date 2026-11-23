import Feit.CyclicJoiningReturns

/-! The fixed-field specialization of the manuscript's cyclic joining step.
Both local extensions are prescribed on the actual quotient preimages.
Their value fields force trivial local coefficient differences, so the
single joined extension is fixed over the same field. No global extension
or global fixedness is supplied as a hypothesis. -/
noncomputable section
namespace Feit.CyclicJoiningFixedFieldR29
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)
  (K : IntermediateField ℚ ℂ) (htheta : theta.field ≤ K)
  (hA : BrauerRealisationInput A)
  (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
  (E1 E2 : Subgroup (A ⧸ N)) (hcomp : E1.IsComplement' E2)
  (X1 : OnPreimage N theta E1) (X2 : OnPreimage N theta E2)
  (hfield1 : X1.val.field ≤ K) (hfield2 : X2.val.field ≤ K)

include hinv hcomp hfield1 hfield2 in
/-- A single extension retains both prescribed local restrictions and is
fixed by every coefficient automorphism over their common value field. -/
theorem exists_fixed_extension :
    ∃ X : CharacterExtensions N theta,
      restrictionToPreimage N theta E1 X = X1 ∧
      restrictionToPreimage N theta E2 X = X2 ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (hfix : FixesFieldInCyclotomicClosure K tau),
        galois N theta hA tau (fun z hz => hfix z (htheta hz)) X = X := by
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
  obtain ⟨X, hX1, hX2⟩ :=
    simultaneous_restriction_surjective N theta E1 E2 hcomp hinv X1 X2
  refine ⟨X, hX1, hX2, ?_⟩
  intro tau hfix
  have hbase : FixesFieldInCyclotomicClosure theta.field tau :=
    fun z hz => hfix z (htheta hz)
  have hlocal1 : ∀ a : quotientPreimage N E1,
      (tau (X1.val.closureValue a) : ℂ) =
        ((1 : E1 →* ℂˣ) (preimageMap N E1 a) : ℂ) * X1 a := by
    intro a
    have he := (X1.val.fixes_field_iff_fixes_closureValue tau).mp
      (fun z hz => hfix z (hfield1 hz)) a
    rw [he, Irr.closureValue_coe]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  have hlocal2 : ∀ a : quotientPreimage N E2,
      (tau (X2.val.closureValue a) : ℂ) =
        ((1 : E2 →* ℂˣ) (preimageMap N E2 a) : ℂ) * X2 a := by
    intro a
    have he := (X2.val.fixes_field_iff_fixes_closureValue tau).mp
      (fun z hz => hfix z (hfield2 hz)) a
    rw [he, Irr.closureValue_coe]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  have h1 := difference_on_preimage_of_return N theta E1 hA tau hbase
    X X1 hX1 (1 : E1 →* ℂˣ) hlocal1
  have h2 := difference_on_preimage_of_return N theta E2 hA tau hbase
    X X2 hX2 (1 : E2 →* ℂˣ) hlocal2
  have hd : difference N theta (galois N theta hA tau hbase X) X = 1 := by
    apply CyclicCharacterJoining.hom_ext E1 E2 hcomp
    · simpa only [MonoidHom.one_comp] using h1
    · simpa only [MonoidHom.one_comp] using h2
  have he := difference_smul N theta (galois N theta hA tau hbase X) X
  rw [hd] at he
  apply CharacterExtensions.ext N theta
  intro a
  have hv := congrArg (fun Y : CharacterExtensions N theta => Y a) he
  simpa only [CharacterExtensions.smul_apply, MonoidHom.one_apply, Units.val_one, one_mul] using hv.symm

#check exists_fixed_extension

end Feit.CyclicJoiningFixedFieldR29
