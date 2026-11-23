import Feit.CentralInflationTransportR34
import Feit.VirtualCentralizerTheorem

/-! Derive the original common-Levi signed series clauses after actual inner
conjugation. The lower isomorphism is constructed from the literal conjugator
and its subgroup image. The SAME upper chi is unchanged by inner conjugation.

Precise published inputs: Ruhstorfer2022 Lemma2.23 transports the actual
parabolic/radical ordinary induction operator; GM2020 3.3.8 and 3.3.7(4)
identify it with the chosen common ordinary operator in D4, including q=2.
Taylor2018 Proposition7.2 transports the rational series with inverse dual
parameter. These inputs range over the original series and do not assume the
selected lower character's transported signed equality or a matched outcome.
BDR's normal-only comparison remains separately attached to each geometry. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalConjugatedSeriesR46
open VirtualFiberProduct

variable {S : Type} [Group S] [Finite S] (M0 M : Subgroup S) (c : S)
  (hM : M0.map (MulAut.conj c).toMonoidHom=M)

/-- The literal conjugator between the two original lower groups. -/
def lowerConjugation : M0 ≃* M :=
  ((MulAut.conj c).subgroupMap M0).trans (MulEquiv.subgroupCongr hM)

theorem lowerConjugation_val (m : M0) :
    (lowerConjugation M0 M c hM m : S)=c*m.val*c⁻¹ := rfl

/-- Inner conjugation changes neither the prescribed original upper
character nor its arguments up to the actual conjugation map. -/
theorem original_upper_inverse_conjugation (chi : Irr S) (s : S) :
    chi (c⁻¹*s*c)=chi s := by
  simpa only [inv_inv] using chi.apply_conj s c⁻¹

/-- Raw operator covariance for every original series member and the original
signed equation imply the transported signed equation. It is not a new input. -/
theorem transported_signed
    (R0 : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (series0 : Set (Irr M0)) (chi : Irr S) (theta : Irr M0) (hTheta : theta ∈ series0)
    (s0 s : ℕ) (hSign : (-1 : cyclotomicClosure)^s0=(-1 : cyclotomicClosure)^s)
    (hCovariance : ∀ beta : Irr M0, beta ∈ series0 → ∀ g : S,
      R (fun m => beta.closureValue ((lowerConjugation M0 M c hM).symm m)) g=
        R0 beta.closureValue (c⁻¹*g*c))
    (hOriginal : ∀ g, chi g=((-1 : cyclotomicClosure)^s0 * R0 theta.closureValue g : ℂ)) :
    ∀ g, chi g=((-1 : cyclotomicClosure)^s *
      R (pullbackIrr (lowerConjugation M0 M c hM).symm theta).closureValue g : ℂ) := by
  intro g
  have hcl : (pullbackIrr (lowerConjugation M0 M c hM).symm theta).closureValue=
      fun m => theta.closureValue ((lowerConjugation M0 M c hM).symm m) := by
    funext m
    exact CentralInflationTransportR34.pullback_closureValue _ theta m
  rw [hcl,hCovariance theta hTheta]
  calc
    chi g=chi (c⁻¹*g*c) := (original_upper_inverse_conjugation c chi g).symm
    _=((-1 : cyclotomicClosure)^s0 * R0 theta.closureValue (c⁻¹*g*c) : ℂ) := hOriginal _
    _=((-1 : cyclotomicClosure)^s * R0 theta.closureValue (c⁻¹*g*c) : ℂ) := by
      exact congrArg (fun z : cyclotomicClosure =>
        ((z * R0 theta.closureValue (c⁻¹*g*c) : cyclotomicClosure) : ℂ)) hSign

/-- The exact ordinary-series input to the aligned common-fibre theorem is
an output of original conjugacy covariance and inverse-dual series transport. -/
theorem transported_original_source
    (R0 : (M0 → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (series0 : Set (Irr M0)) (series : Set (Irr M))
    (chi : Irr S) (theta : Irr M0) (hTheta : theta ∈ series0)
    (s0 s : ℕ) (hSign : (-1 : cyclotomicClosure)^s0=(-1 : cyclotomicClosure)^s)
    (hSeries : ∀ beta : Irr M0, beta ∈ series0 →
      pullbackIrr (lowerConjugation M0 M c hM).symm beta ∈ series)
    (hCovariance : ∀ beta : Irr M0, beta ∈ series0 → ∀ g : S,
      R (fun m => beta.closureValue ((lowerConjugation M0 M c hM).symm m)) g=
        R0 beta.closureValue (c⁻¹*g*c))
    (hOriginal : ∀ g, chi g=((-1 : cyclotomicClosure)^s0 * R0 theta.closureValue g : ℂ)) :
    pullbackIrr (lowerConjugation M0 M c hM).symm theta ∈ series ∧
      ∀ g, chi g=((-1 : cyclotomicClosure)^s *
        R (pullbackIrr (lowerConjugation M0 M c hM).symm theta).closureValue g : ℂ) :=
  ⟨hSeries theta hTheta,transported_signed M0 M c hM R0 R series0 chi theta hTheta
    s0 s hSign hCovariance hOriginal⟩

end Feit.EvenDOriginalConjugatedSeriesR46
