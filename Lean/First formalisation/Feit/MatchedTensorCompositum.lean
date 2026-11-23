import Feit.MatchedTensorFixedness
import Feit.GaloisCompositum

/-!
# Field composita from paired projective tensor systems

The packets below contain literal projective matrices, actual irreducible
normal representations and tensor representations, and quotient maps. They
contain no fixedness equivalence, character bijection, or field equality.
Common coefficient-return matrices derive the relative fixedness needed by
the ordinary-character Galois compositum theorem.
-/

namespace Feit.MatchedTensorCompositum

open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners Feit.ProjectiveTensor
open Feit.MatchedTensorFixedness

variable {K Q : Type*} [Field K] [Group Q]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Normalization of a unit-valued projective matrix system follows from
the factor at `(1,1)`; it need not be assumed separately by an adapter. -/
theorem unit_matrix_one_of_factor_one (f : Q → Q → Kˣ)
    (B : Q → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor f (fun q => (B q : Matrix κ κ K))) (hf : f 1 1 = 1) :
    B 1 = 1 := by
  apply mul_left_cancel (a := B 1)
  apply Units.ext
  simpa [hf] using hB 1 1

theorem unit_matrix_one_of_normalized_inverse_factor (f : Q → Q → Kˣ)
    (B : Q → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K)))
    (hf : IsNormalized f) : B 1 = 1 :=
  unit_matrix_one_of_factor_one (fun q r => (f q r)⁻¹) B hB (by rw [hf.1 1, inv_one])

/-- Actual data for one side of the tensor construction on a quotient.
The irreducibility of the tensor is an explicit intermediate hypothesis. -/
structure QuotientTensorSystem (τ : K →+* ℂ) (f : Q → Q → Kˣ)
    (B : Q → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K)))
    (G N ι : Type*) [Group G] [Finite G] [Monoid N] [Fintype ι] [DecidableEq ι] where
  quotient : G →* Q
  quotient_surjective : Function.Surjective quotient
  normalEmbedding : N →* G
  quotient_normal : ∀ n, quotient (normalEmbedding n) = 1
  normalRepresentation : Representation ℂ N (ι → ℂ)
  normal_irreducible : Representation.IsIrreducible normalRepresentation
  projective : G → (Matrix ι ι K)ˣ
  factor : HasMatrixFactor (fun g h => f (quotient g) (quotient h))
    (fun g => (projective g : Matrix ι ι K))
  normal_restriction : ∀ n,
    (matrixUnitMap τ (projective (normalEmbedding n)) : Matrix ι ι ℂ) =
      LinearMap.toMatrixAlgEquiv' (normalRepresentation n)
  tensor_irreducible : Representation.IsIrreducible
    (mappedTensorRepresentation τ (fun g h => f (quotient g) (quotient h)) projective
      (fun g => B (quotient g)) factor
      (matrixFactor_comap quotient (fun q r => (f q r)⁻¹)
        (fun q => (B q : Matrix κ κ K)) hB))

namespace QuotientTensorSystem

variable {τ : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}
  {G N ι : Type*} [Group G] [Finite G] [Monoid N] [Fintype ι] [DecidableEq ι]

def tensorTrace (S : QuotientTensorSystem τ f B hB G N ι) (g : G) : K :=
  Matrix.trace (S.projective g : Matrix ι ι K) * Matrix.trace (B (S.quotient g) : Matrix κ κ K)

/-- One system has the common-quotient fixedness criterion, proved by tensor
injectivity and coefficient changes rather than assumed. -/
theorem fixedness_iff_quotient_equiv [Nonempty ι]
    (S : QuotientTensorSystem τ f B hB G N ι) (hB1 : B 1 = 1)
    (σ : K ≃+* K) (b : Q → Kˣ) (hb1 : b 1 = 1)
    (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ (fun g => b (S.quotient g)) S.projective T) :
    (∀ g, σ (S.tensorTrace g) = S.tensorTrace g) ↔
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ), ∀ q,
      u.toLinearMap.comp (Matrix.toLin' (matrixUnitMap τ (B q) : Matrix κ κ ℂ)) =
      (Matrix.toLin' (matrixUnitMap τ (twistedUnits σ b B q) : Matrix κ κ ℂ)).comp
        u.toLinearMap := by
  let : Representation.IsIrreducible S.normalRepresentation := S.normal_irreducible
  let : Representation.IsIrreducible
      (mappedTensorRepresentation τ (fun g h => f (S.quotient g) (S.quotient h)) S.projective
        (fun g => B (S.quotient g)) S.factor
        (matrixFactor_comap S.quotient (fun q r => (f q r)⁻¹)
          (fun q => (B q : Matrix κ κ K)) hB)) := S.tensor_irreducible
  have hi := fixed_trace_iff_twisted_multiplicity_equiv τ S.normalRepresentation
    S.normalEmbedding (fun g h => f (S.quotient g) (S.quotient h))
    (fun g => b (S.quotient g)) σ S.projective T S.factor hT
    (fun g => B (S.quotient g))
    (matrixFactor_comap S.quotient (fun q r => (f q r)⁻¹)
      (fun q => (B q : Matrix κ κ K)) hB)
    S.normal_restriction
    (by intro n; rw [S.quotient_normal, hB1])
    (by intro n; rw [S.quotient_normal, hb1])
  exact hi.trans (multiplicity_equiv_comap_iff τ S.quotient S.quotient_surjective
    B (twistedUnits σ b B))

/-- The normal trace is the trace of the actual irreducible normal representation. -/
theorem normal_trace (S : QuotientTensorSystem τ f B hB G N ι) (n : N) :
    τ (Matrix.trace (S.projective (S.normalEmbedding n) : Matrix ι ι K)) =
      S.normalRepresentation.character n := by
  have he := congrArg Matrix.trace (S.normal_restriction n)
  rw [coe_matrixUnitMap, ← AddMonoidHom.map_trace] at he
  rw [he, ← Matrix.trace_toLin'_eq]
  change LinearMap.trace ℂ _ (Matrix.toLin' (LinearMap.toMatrix' (S.normalRepresentation n))) = _
  rw [Matrix.toLin'_toMatrix']
  rfl

/-- The lower homogeneous restriction is derived from the tensor formula. -/
theorem tensorTrace_normal (S : QuotientTensorSystem τ f B hB G N ι)
    (hB1 : B 1 = 1) (n : N) :
    τ (S.tensorTrace (S.normalEmbedding n)) =
      (Fintype.card κ : ℂ) * S.normalRepresentation.character n := by
  simp only [tensorTrace, S.quotient_normal, hB1, Units.val_one, Matrix.trace_one, map_mul,
    map_natCast, S.normal_trace]
  exact mul_comm _ _

end QuotientTensorSystem

variable {τ : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}
  {G H N M ι ν : Type*} [Group G] [Finite G] [Group H] [Finite H]
  [Monoid N] [Monoid M] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

/-- Simultaneous coefficient returns on possibly different acting groups,
with one literal cochain on their common quotient. -/
structure PairedReturn (S : QuotientTensorSystem τ f B hB G N ι)
    (T : QuotientTensorSystem τ f B hB H M ν) (σ : K ≃+* K) where
  cochain : Q → Kˣ
  cochain_one : cochain 1 = 1
  upperConjugator : (Matrix ι ι K)ˣ
  lowerConjugator : (Matrix ν ν K)ˣ
  upper_return : HasCoefficientReturn σ (fun g => cochain (S.quotient g)) S.projective upperConjugator
  lower_return : HasCoefficientReturn σ (fun h => cochain (T.quotient h)) T.projective lowerConjugator

/-- Relative trace fixedness follows from the common quotient and cochain. -/
theorem paired_fixedness [Nonempty ι] [Nonempty ν]
    (S : QuotientTensorSystem τ f B hB G N ι) (T : QuotientTensorSystem τ f B hB H M ν)
    (hB1 : B 1 = 1) (σ : K ≃+* K) (R : PairedReturn S T σ) :
    (∀ g, σ (S.tensorTrace g) = S.tensorTrace g) ↔
      ∀ h, σ (T.tensorTrace h) = T.tensorTrace h :=
  (S.fixedness_iff_quotient_equiv hB1 σ R.cochain R.cochain_one
    R.upperConjugator R.upper_return).trans
    (T.fixedness_iff_quotient_equiv hB1 σ R.cochain R.cochain_one
      R.lowerConjugator R.lower_return).symm

/-- The literal inclusion of the coefficient closure into the complex numbers. -/
noncomputable abbrev closureInclusion : cyclotomicClosure →+* ℂ :=
  cyclotomicClosure.subtype

section OrdinaryFields

universe u
variable {A D N₀ M₀ : Type u} [Group A] [Finite A] [Group D] [Finite D]
  [Monoid N₀] [Group M₀] [Finite M₀]

/-- Source-shaped ordinary field compositum from actual paired tensor data.

Relative fixedness is derived from the common cochain. The homogeneous lower
restriction and its positive multiplicity are derived from the tensor trace,
so neither field containment nor field equality is assumed. Constructing the
tensor packets for all ordinary characters remains the Clifford existence step.
-/
theorem field_compositum_of_paired_returns [Nonempty ι] [Nonempty ν] [Nonempty κ]
    (f : Q → Q → cyclotomicClosureˣ) (B : Q → (Matrix κ κ cyclotomicClosure)ˣ)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹)
      (fun q => (B q : Matrix κ κ cyclotomicClosure)))
    (hB1 : B 1 = 1)
    (S : QuotientTensorSystem closureInclusion f B hB A N₀ ι)
    (T : QuotientTensorSystem closureInclusion f B hB D M₀ ν)
    (χ : OrdinaryIrreducibleCharacter A) (ψ : OrdinaryIrreducibleCharacter D)
    (α : OrdinaryIrreducibleCharacter M₀)
    (hχ : ∀ g, χ.character g = (S.tensorTrace g : ℂ))
    (hψ : ∀ h, ψ.character h = (T.tensorTrace h : ℂ))
    (hα : ∀ m, T.normalRepresentation.character m = α.character m)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure α.field σ → Nonempty (PairedReturn S T σ.toRingEquiv)) :
    ψ.field = α.field ⊔ χ.field := by
  have hχK : ∀ g, χ.closureCharacter g = S.tensorTrace g := by
    intro g
    apply Subtype.ext
    exact hχ g
  have hψK : ∀ h, ψ.closureCharacter h = T.tensorTrace h := by
    intro h
    apply Subtype.ext
    exact hψ h
  apply OrdinaryIrreducibleCharacter.field_compositum_of_homogeneous_restriction
    χ ψ α T.normalEmbedding (e := Fintype.card κ) Fintype.card_pos
  · intro m
    rw [hψ, ← hα]
    exact T.tensorTrace_normal hB1 m
  · intro σ hσ
    obtain ⟨R⟩ := returns σ hσ
    simpa only [hχK, hψK, AlgEquiv.coe_ringEquiv] using
      paired_fixedness S T hB1 σ.toRingEquiv R

end OrdinaryFields

end Feit.MatchedTensorCompositum
