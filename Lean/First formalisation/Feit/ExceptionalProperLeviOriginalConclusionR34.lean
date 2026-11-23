import Feit.GroupSchemeLeviOriginalNormalizationR34
import Feit.ExceptionalProperLeviNestedSelectionR34
import Feit.ExceptionalProperLeviSelectedEndpointR33

/-! The original proper-Levi conclusion from the actual pair correction.
The raw published dictionary is indexed by the SAME normalized Levi and is
requested only for the SAME b,h certificate. It supplies ordinary DL and
cohomology data, never a chosen lower character, return or matched relation.
The native normalization, canonical selection and finite endpoint are reused. -/
noncomputable section
set_option Elab.async false
set_option diagnostics true
set_option diagnostics.threshold 1000
set_option trace.profiler true
set_option trace.profiler.threshold 1000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ExceptionalProperLeviOriginalConclusionR34
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open ClassicalCompactSupportInterfaceR8

/-- Raw ordinary-series and cohomological data for the literal selected ambient. -/
def RawOriginalData {S : Type} [Group S] [Fintype S]
    (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
    (k : Type) [Field k] (p : ℕ) : Prop :=
  let psi := phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
  let N := normal psi
  let H := CyclicLiftQuotientR14.carrier psi L 1
  let chiN := normalCharacter psi chi
  ∃ (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
    (action : OddDualityFiberGeometryR2.Ambient N H →* Aut X.obj)
    (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf H))) (s d : ℕ),
    IntegerTraceInput C ∧
    (Nat.card L).factorization p < (Nat.card S).factorization p ∧
    (∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
      ∀ n, chiN n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
    (∀ (a : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf H) a) theta ∈ series) ∧
    (∀ (a : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) a) theta).closureValue n =
        R theta.closureValue (conjugationAction N a.val n)) ∧
    (∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n)) ∧
    (∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell action
          (VirtualDiagonalCentralizer.normalProductInclusion N H x)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))

/-- The literal inner part of the original pair stabilizer lies in the Levi. -/
def InnerPartContained {S : Type} [Group S] (a : MulAut S)
    (P : Subgroup (Ambient a)) (L : Subgroup S) : Prop :=
  ∀ z : S, (SemidirectProduct.inl z : Ambient a) ∈ P → z ∈ L

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable {p : ℕ} [CharP k p]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))
variable (i : H ⟶ G) [Mono i.hom.hom] (FH : End H) (F : End G)
variable [Fintype (fixedPoints k F)] (phi : MulAut (fixedPoints k F))
  (chi : Irr (fixedPoints k F))
variable {I : Type*} [MulAction (Subgroup.zpowers phi) I]
  (label : Irr (fixedPoints k F) → I)
  (hlabel : ∀ (g : Subgroup.zpowers phi) (psi : Irr (fixedPoints k F)),
    label (Irr.automorphism g.val psi) = g • label psi)

include hlabel

local notation "Es" => MulAction.stabilizer (Subgroup.zpowers phi) (label chi)
local notation "Ec" => CyclicCharacterStabilizerR12.stabilizer phi chi

/-- Actual pair normalization and its raw published dictionary give the full relation. -/
theorem exists_original_relation
    (hp : p.Prime) (f : ℕ)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (tauH : End H) (sigma : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (hroot : sigma ^ Nat.card Es = F) (y0 : fixedPoints k F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0.val * sigma))
    (hF : FH ≫ i = i ≫ F)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥)
    (hphi : fixedAut k G K sigma F
      (commute_of_power k G sigma F (Nat.card Es) hroot) hDomainG =
        phi ^ (orderOf phi / Nat.card Es))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    let a0 := phi ^ (orderOf phi / Nat.card Es)
    ∀ (P : Subgroup (Ambient a0)),
      CyclicLiftGeometryR14.lift a0 y0 ∈ P →
      InnerPartContained (S := fixedPoints k F) a0 P (fixedMap k i FH F hF).range →
      (∀ (b : base k ⟶ H.X) (h : base k ⟶ G.X)
        (hb : pointEnd k FH b = b)
        (hpH : (innerEnd k H b * tauH) ^ Nat.card Es = FH)
        (hpG : (innerEnd k G (pointMap k i b * y0.val) * sigma) ^ Nat.card Es = F)
        (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0.val)
        (hf : pointEnd k F h = h),
        let j := conjugatedFixedMap k i FH F hF h hf
        j.range.map (phi ^ (orderOf phi / Nat.card Ec)).toMonoidHom = j.range →
        0 < Nat.card Es / Nat.card Ec →
        (sigma ^ (Nat.card Es / Nat.card Ec)) ^ Nat.card Ec = F →
        RawOriginalData phi chi j.range k p) →
      Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
        chi.realization (characterStabilizer chi)) := by
  letI : Finite (MulAut (fixedPoints k F)) :=
    Finite.of_injective (fun f : MulAut (fixedPoints k F) => (f : _ → _))
      DFunLike.coe_injective
  change ∀ P : Subgroup (Ambient (phi ^ (orderOf phi / Nat.card Es))), _
  intro P hword hnormal hData
  have hs := ExceptionalProperLeviNestedSelectionR34.nested_selected_data
    phi chi label hlabel
  have hselected : (sigma ^ (Nat.card Es / Nat.card Ec)) ^ Nat.card Ec = F := by
    rw [← pow_mul, Nat.div_mul_cancel hs.1, hroot]
  have hnormalize :=
    GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization
      K k H G hLang i tauH FH sigma F hDomainH hDomainG (Nat.card Es)
      Nat.card_pos hroot y0 htau hF hcenter
  rw [hphi] at hnormalize
  obtain ⟨y, b, h, hb, hpH, hpG, hh, hf, hn, hnb, hj⟩ :=
    hnormalize P hword hnormal
  let j := conjugatedFixedMap k i FH F hF h hf
  have hL : j.range.map (phi ^ (orderOf phi / Nat.card Ec)).toMonoidHom = j.range := by
    apply ExceptionalProperLeviNestedSelectionR34.selected_range_stable
      phi chi label hlabel
    intro n
    exact (hj.2.2 n).2
  obtain ⟨C, X, ell, action, R, series, s, d, hInt, hOrder,
      hSigned, hSeries, hCovariance, hGalois, hComparison⟩ :=
    hData b h hb hpH hpG hh hf hL hs.2.1 hselected
  exact ExceptionalProperLeviSelectedEndpointR33.exists_original_relation
    phi f A chi j.range hL hp hOrder C hInt X ell hBrauer
    action R series s d hSigned hSeries hCovariance hGalois hComparison

end Feit.ExceptionalProperLeviOriginalConclusionR34
