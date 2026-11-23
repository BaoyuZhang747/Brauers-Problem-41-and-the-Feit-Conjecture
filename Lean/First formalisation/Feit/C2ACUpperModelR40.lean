import Feit.C2ACMackeyR40
import Feit.C2ACInvariantsR40
import Feit.VirtualFieldModelR12
import Feit.TensorCharacterNormalization

/-! The signed AC character identity is consumed on the literal fixed-vector
modules of the same K-model X. Scalar extension, induction restriction and
signed multiplicity one are derived before the retained field-model theorem. -/
noncomputable section
open scoped Classical BigOperators TensorProduct
namespace Feit.C2ACUpperModelR40
open Representation RepresentationHomBaseChangeR2

/-- The same fixed-vector model and coinduction give the single-parabolic restriction. -/
private theorem fixed_coind_restriction {A I : Type} [Group A] [Fintype A]
    [Fintype I] [DecidableEq I]
    (N : Subgroup A) [N.Normal] (K : IntermediateField ℚ ℂ)
    (X : Representation K A (I → K)) (Q : Subgroup A)
    (U : Subgroup Q) [U.Normal]
    (cover : ∀ a : A, ∃ n : N, ∃ h : Q, a = (n : A) * (h : A)) :
    (IntegralReduction.baseChange (k := ℂ)
      ((Representation.coind Q.subtype
        (coordinates (Representation.toInvariants (X.comp Q.subtype) U))).comp
          N.subtype)).character =
      inducedCharacterFunction (Q.subgroupOf N)
        (fun c => (Representation.toInvariants
          ((coordinateScalarExtension K.subtype X).comp Q.subtype) U).character
            ⟨((c : N) : A), c.property⟩) := by
  classical
  let F := Representation.toInvariants (X.comp Q.subtype) U
  let C := Representation.toInvariants
    ((coordinateScalarExtension K.subtype X).comp Q.subtype) U
  let L := coordinates F
  let V : Representation K A (Representation.coindV Q.subtype L) :=
    Representation.coind Q.subtype L
  have hfixed : (coordinateScalarExtension K.subtype (L)).character =
      (C).character := by
    let e : Representation.Equiv (coordinateScalarExtension K.subtype (L)) (C) :=
      (baseChangeCoordinateEquiv ℂ (F)).symm.trans
        (C2ACInvariantsR40.scalarExtensionEquiv (L := ℂ) (U) (X.comp (Q).subtype))
    exact Representation.char_iso e
  have hrestrict :
      (IntegralReduction.baseChange (k := ℂ) ((V).comp N.subtype)).character =
        inducedCharacterFunction ((Q).subgroupOf N)
          (fun c => (C).character ⟨((c : N) : A), c.property⟩) := by
    let e : Representation.Equiv
        (IntegralReduction.baseChange (k := ℂ) ((V).comp N.subtype))
        ((Representation.coind (Q).subtype
          (coordinateScalarExtension K.subtype (L))).comp N.subtype) :=
      .mk (CoinducedScalarExtensionR13.baseChangeEquiv (L := ℂ) (Q).subtype (L))
        (fun n => LinearMap.ext (fun t =>
          CoinducedScalarExtensionR13.baseChangeEquiv_right (L := ℂ)
            (Q).subtype (L) (n : A) t))
    have he := Representation.char_iso e
    funext n
    calc
      _ = (Representation.coind (Q).subtype
          (coordinateScalarExtension K.subtype (L))).character (n : A) := congrFun he n
      _ = inducedCharacterFunction (Q)
          (coordinateScalarExtension K.subtype (L)).character (n : A) :=
        congrFun (finiteInducedRepresentation_character (G := A)
          (V := Fin (Module.finrank K
            (Representation.invariants ((X.comp (Q).subtype).comp (U).subtype))) → ℂ)
          (Q) (coordinateScalarExtension (K := K) (L := ℂ) (G := Q)
            (m := Fin (Module.finrank K
              (Representation.invariants ((X.comp (Q).subtype).comp (U).subtype))))
            K.subtype (L))) (n : A)
      _ = inducedCharacterFunction (Q) (C).character (n : A) := by rw [hfixed]
      _ = _ := C2ACMackeyR40.restrict_induced_representation (Q) N (C) (cover) n
  exact hrestrict

/-- The supplied signed character identity gives the model for the same family. -/
private theorem model_of_signed_character_sum {A J : Type} [Group A] [Fintype A]
    [Fintype J] (N : Subgroup A) [N.Normal] (K : IntermediateField ℚ ℂ)
    (psi : Irr N) (hfield : psi.field ≤ K)
    (W : J → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    [∀ j, FiniteDimensional K (W j)]
    (V : ∀ j, Representation K A (W j)) (sign : J → ℤ)
    (hinv : ∀ a : A, ∀ n : N, psi (conjugationAction N a n) = psi n)
    (hsum : (fun n : N => ∑ j, (sign j : ℂ) *
      (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character n) =
      (psi : N → ℂ)) :
    ∃ (d : ℕ) (T : Representation K A (Fin d → K)),
      IsIrreducible T ∧ IsIrreducible (coordinateScalarExtension K.subtype T) ∧
      ∀ n : N, (coordinateScalarExtension K.subtype T).character (n : A) = psi n := by
  classical
  have hpair : characterInnerProduct (psi : N → ℂ)
      (fun n => ∑ j, (sign j : ℂ) *
        (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character n) =
      ∑ j, (sign j : ℂ) * characterInnerProduct (psi : N → ℂ)
        (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character := by
    have hlinear (f : J → N → ℂ) :
        characterInnerProduct (psi : N → ℂ) (fun n => ∑ j, (sign j : ℂ) * f j n) =
          ∑ j, (sign j : ℂ) * characterInnerProduct (psi : N → ℂ) (f j) := by
      have hs : characterInnerProduct (psi : N → ℂ) (fun n => ∑ j, (sign j : ℂ) * f j n) =
          ∑ j, characterInnerProduct (psi : N → ℂ) (fun n => (sign j : ℂ) * f j n) := by
        unfold characterInnerProduct
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [hs]
      simp only [characterInnerProduct_const_mul_right]
    exact hlinear (fun j =>
      (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character)
  have hself : characterInnerProduct (psi : N → ℂ) (psi : N → ℂ) = 1 := by
    letI : IsIrreducible psi.realization.representation := psi.realization.irreducible
    rw [← Irr.realization_character]
    change characterInnerProduct psi.realization.representation.character
      psi.realization.representation.character = 1
    rw [characterInnerProduct_eq_finrank, IsIrreducible.finrank_intertwiningMap_self,
      Nat.cast_one]
  apply VirtualFieldModelR12.exists_extension N K psi hfield W V sign hinv
  have h := congrArg (characterInnerProduct (psi : N → ℂ)) hsum
  rw [hpair, hself] at h
  exact h

set_option maxHeartbeats 400000 in
set_option diagnostics true in
/-- The actual signed HC identity supplies an upper K-model for its irreducible dual. -/
theorem exists_upper_model {A J I : Type} [Group A] [Fintype A]
    [Fintype J] [Fintype I] [DecidableEq I]
    (N : Subgroup A) [N.Normal] (K : IntermediateField ℚ ℂ)
    (X : Representation K A (I → K))
    (Q : J → Subgroup A) (U : ∀ j, Subgroup (Q j)) [∀ j, (U j).Normal]
    (cover : ∀ j, ∀ a : A, ∃ n : N, ∃ h : Q j, a = (n : A) * (h : A))
    (psi : Irr N) (hfield : psi.field ≤ K)
    (hinv : ∀ a : A, ∀ n : N, psi (conjugationAction N a n) = psi n)
    (sign : J → ℤ)
    (hAC : ∀ n : N, ∑ j, (sign j : ℂ) *
      inducedCharacterFunction ((Q j).subgroupOf N)
        (fun c => (Representation.toInvariants ((coordinateScalarExtension K.subtype X).comp
          (Q j).subtype) (U j)).character ⟨((c : N) : A), c.property⟩) n = psi n) :
    ∃ (d : ℕ) (T : Representation K A (Fin d → K)),
      IsIrreducible T ∧ IsIrreducible (coordinateScalarExtension K.subtype T) ∧
      ∀ n : N, (coordinateScalarExtension K.subtype T).character (n : A) = psi n := by
  classical
  let F (j : J) := Representation.toInvariants (X.comp (Q j).subtype) (U j)
  let C (j : J) := Representation.toInvariants
    ((coordinateScalarExtension K.subtype X).comp (Q j).subtype) (U j)
  let L (j : J) := coordinates (F j)
  let W (j : J) := Representation.coindV (Q j).subtype (L j)
  letI : ∀ j : J, AddCommGroup ↥(W j) := fun j => inferInstance
  letI : ∀ j : J, Module K ↥(W j) := fun j => inferInstance
  letI : ∀ j : J, FiniteDimensional K ↥(W j) := fun j => inferInstance
  let V (j : J) : Representation K A (W j) := Representation.coind (Q j).subtype (L j)
  have hrestrict (j : J) :
      (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character =
        inducedCharacterFunction ((Q j).subgroupOf N)
          (fun c => (C j).character ⟨((c : N) : A), c.property⟩) := by
    exact fixed_coind_restriction N K X (Q j) (U j) (cover j)
  have hsum : (fun n : N => ∑ j, (sign j : ℂ) *
      (IntegralReduction.baseChange (k := ℂ) ((V j).comp N.subtype)).character n) =
      (psi : N → ℂ) := by
    funext n
    simpa only [hrestrict] using hAC n
  exact model_of_signed_character_sum N K psi hfield (fun j => ↥(W j)) V sign hinv hsum

end Feit.C2ACUpperModelR40
