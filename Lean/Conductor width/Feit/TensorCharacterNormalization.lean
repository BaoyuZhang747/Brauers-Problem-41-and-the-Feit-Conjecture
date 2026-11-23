import Feit.FiniteTensorDecomposition
import Feit.TensorCharacterFields

/-!
# Recovering and normalizing the factors of an invariant tensor character

Single-coordinate values first give proportional factor characters.
Irreducibility and the actual character/Hom pairing then force equality.
For a transitive action with chosen transports from a basepoint, this proves
that all transported factors have the base character and that the conjugated
component maps fix that character, as in `red:components`.
-/

noncomputable section

namespace Feit

section ProportionalCharacters

variable {G : Type*} [Group G] [Finite G]

theorem characterInnerProduct_const_mul_right (θ χ : G → ℂ) (a : ℂ) :
    characterInnerProduct θ (fun g => a * χ g) = a * characterInnerProduct θ χ := by
  classical
  unfold characterInnerProduct
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  ring

namespace OrdinaryIrreducibleCharacter

/-- Nonzero proportional irreducible trace characters are equal. The proof
uses the actual nonzero intertwiner detected by the character pairing. -/
theorem character_eq_of_nonzero_scalar_mul_eq
    (χ ψ : OrdinaryIrreducibleCharacter G) (a b : ℂ) (ha : a ≠ 0)
    (hchar : ∀ g, a * χ.character g = b * ψ.character g) :
    χ.character = ψ.character := by
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  have hself : characterInnerProduct χ.character χ.character = 1 := by
    change characterInnerProduct χ.representation.character χ.representation.character = 1
    rw [characterInnerProduct_eq_finrank,
      Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  have hpair : a = b * characterInnerProduct χ.character ψ.character := by
    have h := congrArg (characterInnerProduct χ.character) (funext hchar)
    rw [characterInnerProduct_const_mul_right, characterInnerProduct_const_mul_right,
      hself, mul_one] at h
    exact h
  have hnonzero : characterInnerProduct χ.character ψ.character ≠ 0 := by
    intro hz
    exact ha (by simpa [hz] using hpair)
  obtain ⟨f, hf⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner χ.representation ψ.representation).mp
      hnonzero
  exact character_eq_of_equiv
    (f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf))

end OrdinaryIrreducibleCharacter

end ProportionalCharacters

section FactorTransport

variable {I T : Type*} [Fintype I] [DecidableEq I] [Group T] [Finite T]

theorem tensorProductCharacter_mulSingle
    (χ : I → OrdinaryIrreducibleCharacter T) (i : I) (t : T) :
    tensorProductCharacter χ (Pi.mulSingle i t) =
      (otherCoordinateDegree χ i : ℂ) * (χ i).character t := by
  convert tensorProductCharacter_one_coordinate χ i t using 1
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · rw [Pi.mulSingle_eq_of_ne hj]
    unfold Function.update
    split_ifs <;> rfl

/-- An actual tensor-character-preserving automorphism transports the
irreducible factors exactly as its coordinate maps do. Factor equality is
deduced, rather than included in the coordinate-action data. -/
theorem tensor_factor_character_transport
    (χ : I → OrdinaryIrreducibleCharacter T) (a : MulAut (I → T))
    (p : Equiv.Perm I) (g : I → MulAut T)
    (hcoord : ∀ i t, a (Pi.mulSingle i t) = Pi.mulSingle (p i) (g i t))
    (hfix : ∀ x, tensorProductCharacter χ (a x) = tensorProductCharacter χ x)
    (i : I) (t : T) :
    (χ (p i)).character (g i t) = (χ i).character t := by
  let ψ := (χ (p i)).pullbackOfEquiv (g i)
  have hscalar : ∀ s : T,
      (otherCoordinateDegree χ (p i) : ℂ) * ψ.character s =
        (otherCoordinateDegree χ i : ℂ) * (χ i).character s := by
    intro s
    have h := hfix (Pi.mulSingle i s)
    rw [hcoord, tensorProductCharacter_mulSingle, tensorProductCharacter_mulSingle] at h
    exact h
  have heq := ψ.character_eq_of_nonzero_scalar_mul_eq (χ i)
    (otherCoordinateDegree χ (p i) : ℂ) (otherCoordinateDegree χ i : ℂ)
    (Nat.cast_ne_zero.mpr (otherCoordinateDegree_pos χ (p i)).ne') hscalar
  exact congrFun heq t

/-- The factor transport theorem using the trace of the actual constructed
irreducible finite tensor representation as its invariance hypothesis. -/
theorem fin_tensor_factor_character_transport
    (n : ℕ) (χ : Fin n → OrdinaryIrreducibleCharacter T)
    (a : MulAut (Fin n → T)) (p : Equiv.Perm (Fin n)) (g : Fin n → MulAut T)
    (hcoord : ∀ i t, a (Pi.mulSingle i t) = Pi.mulSingle (p i) (g i t))
    (hfix : ∀ x, (finExternalTensor n (fun _ => T) χ).character (a x) =
      (finExternalTensor n (fun _ => T) χ).character x)
    (i : Fin n) (t : T) : (χ (p i)).character (g i t) = (χ i).character t := by
  apply tensor_factor_character_transport χ a p g hcoord
  intro x
  simpa only [finExternalTensor_character, tensorProductCharacter] using hfix x

end FactorTransport

section Normalization

variable {I T A : Type*} [Fintype I] [DecidableEq I] [Group T] [Finite T] [Group A]

/-- The component isomorphisms chosen by actual transports from the basepoint. -/
def basepointComponentTransport (g : A → I → MulAut T) (i₀ : I)
    (transport : I → A) (i : I) : MulAut T := g (transport i) i₀

/-- The source's normalized component map `u_(p i)⁻¹ g_i u_i`. -/
def normalizedComponentMap (p : A →* Equiv.Perm I) (g : A → I → MulAut T)
    (i₀ : I) (transport : I → A) (a : A) (i : I) : MulAut T :=
  (basepointComponentTransport g i₀ transport (p a i)).symm * g a i *
    basepointComponentTransport g i₀ transport i

/-- Every transported factor has the basepoint character; this follows from
invariance of the product character and the proved irreducible factor recovery. -/
theorem transported_tensor_factors_equal
    (χ : I → OrdinaryIrreducibleCharacter T)
    (r : A →* MulAut (I → T)) (p : A →* Equiv.Perm I) (g : A → I → MulAut T)
    (hcoord : ∀ a i t, r a (Pi.mulSingle i t) = Pi.mulSingle (p a i) (g a i t))
    (hfix : ∀ a x, tensorProductCharacter χ (r a x) = tensorProductCharacter χ x)
    (i₀ : I) (transport : I → A) (htransport : ∀ i, p (transport i) i₀ = i)
    (i : I) (t : T) :
    (χ i).character (basepointComponentTransport g i₀ transport i t) =
      (χ i₀).character t := by
  have h := tensor_factor_character_transport χ (r (transport i)) (p (transport i))
    (g (transport i)) (hcoord (transport i)) (hfix (transport i)) i₀ t
  simpa only [basepointComponentTransport, htransport] using h

omit [Fintype I] [Finite T] in
/-- The identity transport has identity component; this is deduced from
the actual group action and its coordinate formula. -/
theorem basepointComponentTransport_base
    (r : A →* MulAut (I → T)) (p : A →* Equiv.Perm I) (g : A → I → MulAut T)
    (hcoord : ∀ a i t, r a (Pi.mulSingle i t) = Pi.mulSingle (p a i) (g a i t))
    (i₀ : I) (transport : I → A) (hbase : transport i₀ = 1) :
    basepointComponentTransport g i₀ transport i₀ = 1 := by
  ext t
  have h := congrFun (hcoord 1 i₀ t) i₀
  rw [map_one r, map_one p] at h
  simpa [basepointComponentTransport, hbase] using h.symm

/-- After the chosen basepoint change of coordinates, every actual component
map fixes the common irreducible character. This proves the character part of
the normalization into `Aut(T)_ρ`. -/
theorem normalizedComponentMap_fixes_character
    (χ : I → OrdinaryIrreducibleCharacter T)
    (r : A →* MulAut (I → T)) (p : A →* Equiv.Perm I) (g : A → I → MulAut T)
    (hcoord : ∀ a i t, r a (Pi.mulSingle i t) = Pi.mulSingle (p a i) (g a i t))
    (hfix : ∀ a x, tensorProductCharacter χ (r a x) = tensorProductCharacter χ x)
    (i₀ : I) (transport : I → A) (htransport : ∀ i, p (transport i) i₀ = i)
    (a : A) (i : I) (t : T) :
    (χ i₀).character (normalizedComponentMap p g i₀ transport a i t) =
      (χ i₀).character t := by
  let u := basepointComponentTransport g i₀ transport
  have hnorm := transported_tensor_factors_equal χ r p g hcoord hfix i₀ transport htransport
  have htrans := tensor_factor_character_transport χ (r a) (p a) (g a)
    (hcoord a) (hfix a) i (u i t)
  have hleft := hnorm (p a i) ((u (p a i)).symm (g a i (u i t)))
  have hright := hnorm i t
  change (χ i₀).character ((u (p a i)).symm (g a i (u i t))) = _
  change (χ (p a i)).character
    (u (p a i) ((u (p a i)).symm (g a i (u i t)))) = _ at hleft
  rw [MulEquiv.apply_symm_apply] at hleft
  exact hleft.symm.trans (htrans.trans hright)

end Normalization

end Feit
