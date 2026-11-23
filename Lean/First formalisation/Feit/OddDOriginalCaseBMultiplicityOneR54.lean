import Feit.OddDOriginalRationalSwapR54
import Feit.OddDOriginalCaseBConstituentsR54
import Feit.OddDOriginalRationalConstituentsR54
import Feit.TwoConstituentDecompositionR16

/-! The original case-B multiplicity-one inference on the SAME projector.
The two actual constituents are derived from the original rational volume
and Lang construction. Their injective sum embedding fills the projector
by the actual Taylor dimension. Existing two-constituent APIs then give
the literal character sum and both multiplicities one. No exhaustive
census or multiplicity-one premise is supplied; geometric and dimension
population remains internal. -/

noncomputable section
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalCaseBMultiplicityOneR54

variable {C Z0 W : Type*} [Group C] [Group Z0] {s : ℕ}
  (F : C →* C)

variable (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0)
  (hdelta : ¬ ∀ i j, delta i = delta j)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B : Subgroup (F.eqLocus (MonoidHom.id C))) [B.Normal] [Finite B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (R : Representation ℂ (F.eqLocus (MonoidHom.id C)) W)
  (z : Z0 →* Subgroup.center B) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0, (R.comp B.subtype) (z c : B) =
    (lambda c : ℂ) • (1 : Module.End ℂ W))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z0, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B)
  (hbase : (((z c0 : B) : (F.eqLocus (MonoidHom.id C))) : C) = z0)
  (hvolume : (((h : B) : (F.eqLocus (MonoidHom.id C))) : C) = volume delta)

variable (htotal : Module.finrank ℂ W = 2 * d)

include hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal in
/-- The original case-B projector has the derived multiplicity-free pair.
The actual Taylor dimension is the only additional input at this join. -/
theorem exists_original_multiplicity_free_pair :
    ∃ r : F.eqLocus (MonoidHom.id C), ∃ chi psi : OrdinaryIrreducibleCharacter B,
      chi.degree = d ∧ psi.degree = d ∧ chi.character ≠ psi.character ∧
      Representation.character (R.comp B.subtype) =
        (fun n => chi.character n + psi.character n) ∧
      characterInnerProduct chi.character (Representation.character (R.comp B.subtype)) = 1 ∧
      characterInnerProduct psi.character (Representation.character (R.comp B.subtype)) = 1 ∧
      (∀ n : B, psi.character n = chi.character ((MulAut.conjNormal r) n)) := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  obtain ⟨r, chi, psi, hdchi, hdpsi, hne, hocc, hmult, htransport⟩ :=
    OddDOriginalRationalConstituentsR54.exists_original_rational_constituents
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B R z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume
  let rho : Representation ℂ B W := R.comp B.subtype
  letI : Representation.IsIrreducible chi.representation := chi.irreducible
  letI : Representation.IsIrreducible psi.representation := psi.irreducible
  obtain ⟨f, hf⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner chi.representation rho).mp hocc
  have hoccPsi : characterInnerProduct psi.character rho.character ≠ 0 := by
    rw [hmult]
    exact hocc
  obtain ⟨g, hg⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner psi.representation rho).mp hoccPsi
  have hi := TwoConstituentDecompositionR16.sumEmbedding_injective
    rho chi.representation psi.representation hne f hf g hg
  have hc : Module.finrank ℂ (Fin chi.dimension → ℂ) = d := by
    simpa using hdchi
  have hp : Module.finrank ℂ (Fin psi.dimension → ℂ) = d := by
    simpa using hdpsi
  have hdim : Module.finrank ℂ ((Fin chi.dimension → ℂ) × (Fin psi.dimension → ℂ)) =
      Module.finrank ℂ W := by
    rw [Module.finrank_prod, hc, hp, htotal, two_mul]
  let e := (TwoConstituentDecompositionR16.sumEmbedding
    rho chi.representation psi.representation f g).ofBijective
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
  have hchar : rho.character = fun n => chi.character n + psi.character n := by
    rw [← Representation.char_iso e]
    funext n
    exact LinearMap.trace_prodMap' (chi.representation n) (psi.representation n)
  have hone : characterInnerProduct chi.character rho.character = 1 := by
    change characterInnerProduct chi.representation.character rho.character = 1
    rw [characterInnerProduct_eq_finrank,
      TwoConstituentDecompositionR16.hom_finrank rho chi.representation psi.representation hne hchar]
    norm_num
  refine ⟨r, chi, psi, hdchi, hdpsi, hne, hchar, hone, ?_, htransport⟩
  exact hmult.trans hone

end Feit.OddDOriginalCaseBMultiplicityOneR54
