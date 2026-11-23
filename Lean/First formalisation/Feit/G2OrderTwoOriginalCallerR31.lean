import Feit.G2BorelOriginalInducedTraceR31
import Feit.G2OriginalSelectedAmbientR31
import Feit.G2OrderTwoJordanRationalityR30
import Feit.FullEndSelectedRationalExtensionR31

/-! The four order-two characters of the original G2 series. A stable nonzero
quadratic torus character is chosen internally. Full-E Borel induction is
restricted to the canonical actual inertia ambient. The literal normal trace
identifies the SAME induced module, so the universal full-commutant/Hom
correspondence supplies multiplicity one through the existing theorem.
This proves rational character values, not a rational form of the module. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OrderTwoOriginalCallerR31
open CyclicAutomorphismAmbient
open G2QuadraticBorelInductionR31 FullEndSelectedRationalExtensionR31

structure QuadraticBorelData {S : Type} [Group S] (phi : MulAut S) where
  B : Subgroup S
  T : Subgroup S
  quotient : B →* T
  quotient_surjective : Function.Surjective quotient
  outerAction : Subgroup.zpowers phi →* MulAut B
  covariance : ∀ e b, (outerAction e b : S) = e.val (b : S)
  tau : MulAut T
  quotient_generator : ∀ b, quotient (outerAction (generatorAut phi) b) = tau (quotient b)
  theta : Fin 3 → T →* ℂˣ
  injective : Function.Injective theta
  nontrivial : ∀ i, theta i ≠ 1
  quadratic : ∀ i t, theta i t ^ 2 = 1
  exhaustive : ∀ eta : T →* ℂˣ, eta ≠ 1 → (∀ t, eta t ^ 2 = 1) → ∃ i, theta i = eta
  permutation : Equiv.Perm (Fin 3)
  transport : ∀ i t, theta (permutation i) t = theta i (tau t)
  frobenius : (∀ t, tau (tau t) = t ^ 3) ∨
    ∃ p : ℕ, Odd p ∧ ∀ t, tau t = t ^ p

def borelCharacter {S : Type} [Group S] {phi : MulAut S}
    (D : QuadraticBorelData phi) (i : Fin 3) : D.B →* ℂˣ :=
  (D.theta i).comp D.quotient

theorem exists_stable_borel {S : Type} [Group S] (phi : MulAut S)
    (D : QuadraticBorelData phi) :
    ∃ i : Fin 3, ∀ b, borelCharacter D i (D.outerAction (generatorAut phi) b) =
      borelCharacter D i b := by
  have hi : ∃ i : Fin 3, ∀ t, D.theta i (D.tau t) = D.theta i t := by
    rcases D.frobenius with he | ⟨p, hp, hpower⟩
    · exact G2QuadraticTorusFixedCharacterR30.exceptional_exists_fixed
        D.theta D.injective D.quadratic D.tau D.permutation D.transport he
    · exact ⟨0, G2QuadraticTorusFixedCharacterR30.ordinary_fixed
        (D.theta 0) (D.quadratic 0) D.tau p hp hpower⟩
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, fun b => ?_⟩
  change D.theta i (D.quotient (D.outerAction (generatorAut phi) b)) = D.theta i (D.quotient b)
  rw [D.quotient_generator, hi]

local instance precomposition {S V : Type} [Group S] [Finite S]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (psi : MulAut S) (chi : Irr S) (mu : Representation ℂ (Ambient psi) V) :
    Module (Module.End (MonoidAlgebra ℂ (normal psi)) (normalModule (normal psi) mu))ᵐᵒᵖ
      (homSpace (normal psi) (normalCharacter psi chi) mu) :=
  FullEndOppositeMultiplicityOneR30.precompositionModule
    (MonoidAlgebra ℂ (normal psi)) (normalModule (normal psi) mu)
    (characterModule (normal psi) (normalCharacter psi chi))

structure FullHeckeModel {S V : Type} [Group S] [Finite S]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (psi : MulAut S) (chi : Irr S) (mu : Representation ℂ (Ambient psi) V)
    (W : Type) [CommGroup W] where
  fullAlgebra :
    (Module.End (MonoidAlgebra ℂ (normal psi)) (normalModule (normal psi) mu))ᵐᵒᵖ
      ≃ₐ[ℂ] MonoidAlgebra ℂ W
  simpleHom : IsSimpleModule
    (Module.End (MonoidAlgebra ℂ (normal psi)) (normalModule (normal psi) mu))ᵐᵒᵖ
    (homSpace (normal psi) (normalCharacter psi chi) mu)
  dimension :
    (Module.finrank ℂ (homSpace (normal psi) (normalCharacter psi chi) mu) : ℂ) =
      characterInnerProduct (normalCharacter psi chi : normal psi → ℂ)
        (mu.character ∘ (normal psi).subtype)

/-- Universal HC theorem after transport to any complex model with the SAME
induced trace. The separate canonical occurrence is required before simplicity.
The fields are full algebra, simple Hom and dimension, not multiplicity one. -/
structure HeckeSource {S Ddual : Type} [Group S] [Finite S] [Group Ddual]
    {phi : MulAut S} (D : QuadraticBorelData phi) (s : Ddual)
    (J : G2OrderTwoJordanRationalityR30.Source (T := S) s)
    (W : Type) [CommGroup W] where
  occurrence : ∀ i j, characterInnerProduct (J.character j : S → ℂ)
    (inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ))) ≠ 0
  modelTransport : ∀ i j (psi : MulAut S) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (mu : Representation ℂ (Ambient psi) V),
    (∀ g, mu.character (SemidirectProduct.inl g) =
      inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ)) g) →
    characterInnerProduct (J.character j : S → ℂ)
      (inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ))) ≠ 0 →
    Nonempty (FullHeckeModel psi (J.character j) mu W)

theorem realization {S Ddual : Type} [Group S] [Fintype S] [Nontrivial S]
    [Group Ddual] (phi : MulAut S) (r : ℕ)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi r)
    (D : QuadraticBorelData phi) (s : Ddual) (hs : orderOf s = 2)
    (J : G2OrderTwoJordanRationalityR30.Source (T := S) s)
    (W : Type) [CommGroup W] (H : HeckeSource D s J W) (j : Fin 2 × Fin 2)
    (hBA : BrauerRealisationInput (Ambient
      (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi (J.character j))))))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer
      (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi (J.character j)))))) :
    Nonempty (CyclotomicMatchedPairRealization S (J.character j).realization
      (characterStabilizer (J.character j))) := by
  classical
  letI : Fintype (Ambient phi) := Fintype.ofFinite _
  obtain ⟨i, hi⟩ := exists_stable_borel phi D
  let theta := borelCharacter D i
  let d := orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi (J.character j))
  let psi := phi ^ d
  let V := Space phi D.B D.outerAction D.covariance theta hi
  let U : Representation ℂ (Ambient phi) V :=
    induced phi D.B D.outerAction D.covariance theta hi
  let mu : Representation ℂ (Ambient psi) V :=
    U.comp (G2OriginalSelectedAmbientR31.inclusion phi d)
  have htrace : ∀ g, mu.character (SemidirectProduct.inl g) =
      inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ)) g := by
    intro g
    change U.character (G2OriginalSelectedAmbientR31.inclusion phi d (SemidirectProduct.inl g)) = _
    rw [G2OriginalSelectedAmbientR31.inclusion_inl]
    exact G2BorelOriginalInducedTraceR31.original_character
      phi D.B D.outerAction D.covariance theta hi g
  obtain ⟨M⟩ := H.modelTransport i j psi V mu htrace (H.occurrence i j)
  have hinv : ∀ g, J.character j (psi g) = J.character j g :=
    (Irr.automorphism_eq_self_iff psi (J.character j)).mp
      (G2OriginalSelectedAmbientR31.selected_fixed phi (J.character j))
  have hrat : ∀ x, ∃ c : ℚ, mu.character x = (c : ℂ) := by
    intro x
    exact induced_rational phi D.B D.outerAction D.covariance theta hi
      (fun b => D.quadratic i (D.quotient b))
      (G2OriginalSelectedAmbientR31.inclusion phi d x)
  have hc := G2OriginalSelectedAmbientR31.centralizer_eq_bot phi r A d
  exact FullEndSelectedRationalExtensionR31.realization psi (J.character j) hinv mu W
    M.fullAlgebra M.simpleHom M.dimension
    (G2OrderTwoJordanRationalityR30.character_rational s hs J j) hrat
    (G2OriginalScalarComplementR28.geometry psi hc) hc hBA hBH
    (characterStabilizer (J.character j))
    (G2OriginalSelectedAmbientR31.selected_action_image phi r A (J.character j))

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 EndomorphismFixedPeriodR11

theorem original_realization
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r)
    (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
    [Fintype (fixed (pointEnd L sigma) r)] (hq : 3 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      (automorphism (pointEnd L sigma) r hr) r)
    (D : QuadraticBorelData (automorphism (pointEnd L sigma) r hr))
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (s : fixed (pointEnd L sigmaDual) f) (hs : orderOf s = 2)
    (J : G2OrderTwoJordanRationalityR30.Source
      (T := fixed (pointEnd L sigma) r) s)
    (W : Type) [CommGroup W] (H : HeckeSource D s J W)
    (hcard : Nat.card (fixed (pointEnd L sigma) r) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (chi : Irr (fixed (pointEnd L sigma) r))
    (hchi : ∃ j : Fin 2 × Fin 2, J.character j = chi)
    (hBA : BrauerRealisationInput (Ambient
      (automorphism (pointEnd L sigma) r hr ^
        (orderOf (automorphism (pointEnd L sigma) r hr) /
          Nat.card (CyclicCharacterStabilizerR12.stabilizer
            (automorphism (pointEnd L sigma) r hr) chi)))))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer
      (automorphism (pointEnd L sigma) r hr ^
        (orderOf (automorphism (pointEnd L sigma) r hr) /
          Nat.card (CyclicCharacterStabilizerR12.stabilizer
            (automorphism (pointEnd L sigma) r hr) chi))))) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  have hbig : 1 < Nat.card (fixed (pointEnd L sigma) r) := by
    have hq2 : 9 ≤ (p ^ f) ^ 2 := by simpa using pow_le_pow_left' hq 2
    have hq6 : 729 ≤ (p ^ f) ^ 6 := by simpa using pow_le_pow_left' hq 6
    have h2 : 8 ≤ (p ^ f) ^ 2 - 1 := by omega
    have h6 : 728 ≤ (p ^ f) ^ 6 - 1 := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hq6 h2) h6
    rw [hcard]
    omega
  have hnontrivial : Nontrivial (fixed (pointEnd L sigma) r) := by
    by_contra hn
    letI : Subsingleton (fixed (pointEnd L sigma) r) := not_nontrivial_iff_subsingleton.mp hn
    have hc : Nat.card (fixed (pointEnd L sigma) r) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    omega
  letI := hnontrivial
  obtain ⟨j, rfl⟩ := hchi
  exact realization (automorphism (pointEnd L sigma) r hr) r A D s hs J W H j hBA hBH

end Feit.G2OrderTwoOriginalCallerR31
