import Feit.VirtualFieldModelR12
import Feit.CoinducedScalarExtensionR13
import Feit.MultiplicityOneMackeyR6
import Feit.LinearCharacters

/-! The first-eight odd-C2 upper model uses one actual induced K-module.
Its tensor scalar extension is identified with induction of the SAME lower
line. The literal product Mackey formula then supplies multiplicity one.
No assumption that an entire Hecke commutant splits over Q is used. -/
noncomputable section
open scoped Classical BigOperators TensorProduct
namespace Feit.C2RegularUpperModelR40
open Representation

/-- The actual K-valued lower line yields an upper K-model for the same rho. -/
theorem exists_upper_model {A : Type} [Group A] [Fintype A]
    (N H : Subgroup A) [N.Normal] (K : IntermediateField ℚ ℂ)
    (rho : Irr N) (hfield : rho.field ≤ K) (Y : H →* ℂˣ)
    (hY : characterField (fun h => (Y h : ℂ)) ≤ K)
    (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A))
    (hinv : ∀ a : A, ∀ n : N, rho (conjugationAction N a n) = rho n)
    (hmult : characterInnerProduct (rho : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun c => (Y ⟨((c : N) : A), c.property⟩ : ℂ))) = 1) :
    ∃ (n : ℕ) (T : Representation K A (Fin n → K)),
      IsIrreducible T ∧ IsIrreducible (coordinateScalarExtension K.subtype T) ∧
      ∀ x : N, (coordinateScalarExtension K.subtype T).character (x : A) = rho x := by
  classical
  let ell : H →* K :=
    { toFun := fun h => ⟨(Y h : ℂ), hY (mem_characterField (fun h => (Y h : ℂ)) h)⟩
      map_one' := by apply Subtype.ext; exact congrArg (fun z : ℂˣ => (z : ℂ)) Y.map_one
      map_mul' := by
        intro h k
        apply Subtype.ext
        exact congrArg (fun z : ℂˣ => (z : ℂ)) (Y.map_mul h k) }
  let L : Representation K H (Fin 1 → K) :=
    (Algebra.lsmul K K (Fin 1 → K)).toMonoidHom.comp ell
  have hL : coordinateScalarExtension K.subtype L = linearCharacterRepresentation Y := by
    apply MonoidHom.ext
    intro h
    apply LinearMap.toMatrix'.injective
    rw [toMatrix_coordinateScalarExtension]
    change (LinearMap.toMatrix' ((ell h) • (1 : Module.End K (Fin 1 → K)))).map K.subtype =
      LinearMap.toMatrix' ((Y h : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ)))
    rw [map_smul, map_smul, LinearMap.toMatrix'_one, LinearMap.toMatrix'_one]
    ext i j
    change K.subtype ((ell h) * (if i = j then 1 else 0)) =
      (Y h : ℂ) * (if i = j then 1 else 0)
    by_cases hij : i = j
    · simpa only [hij, ite_true, mul_one] using
        (show K.subtype (ell h) = (Y h : ℂ) from rfl)
    · simp only [hij, ite_false, mul_zero, map_zero]
  let W : Type := Representation.coindV H.subtype L
  let V : Representation K A W := Representation.coind H.subtype L
  let e : (IntegralReduction.baseChange (k := ℂ) (V.comp N.subtype)).Equiv
      ((Representation.coind H.subtype
        (coordinateScalarExtension K.subtype L)).comp N.subtype) :=
    Representation.Equiv.mk
      (CoinducedScalarExtensionR13.baseChangeEquiv (L := ℂ) H.subtype L)
      (fun n => LinearMap.ext (fun t =>
        CoinducedScalarExtensionR13.baseChangeEquiv_right (L := ℂ) H.subtype L (n : A) t))
  have he := Representation.char_iso e
  rw [hL] at he
  have hchar : (linearCharacterRepresentation Y).character = fun h => (Y h : ℂ) := by
    funext h
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y h
  have hrestrict : (IntegralReduction.baseChange (k := ℂ) (V.comp N.subtype)).character =
      inducedCharacterFunction (H.subgroupOf N)
        (fun c => (Y ⟨((c : N) : A), c.property⟩ : ℂ)) := by
    funext n
    calc
      _ = (Representation.coind H.subtype (linearCharacterRepresentation Y)).character (n : A) :=
        congrFun he n
      _ = inducedCharacterFunction H (linearCharacterRepresentation Y).character (n : A) :=
        congrFun (finiteInducedRepresentation_character H (linearCharacterRepresentation Y)) (n : A)
      _ = inducedCharacterFunction (H.subgroupOf N)
          (fun c => (Y ⟨((c : N) : A), c.property⟩ : ℂ)) n := by
        have hYchar : (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).character =
            (fun h => (Y h : ℂ)) := by
          funext h
          exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y h
        simpa only [hchar, hYchar] using
          (MultiplicityOneMackeyR6.restrict_induced H N cover
            (OrdinaryIrreducibleCharacter.ofLinearCharacter Y) n)
  apply VirtualFieldModelR12.exists_extension N K rho hfield
    (fun _ : Unit => W) (fun _ => V) (fun _ => (1 : ℤ)) hinv
  simpa only [hrestrict, hmult, Int.cast_one, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_unit, one_smul]

end Feit.C2RegularUpperModelR40
