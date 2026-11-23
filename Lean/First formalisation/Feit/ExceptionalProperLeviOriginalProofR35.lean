import Feit.ExceptionalProperLeviOriginalHeaderR35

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
    Statement (K := K) (k := k) (p := p) (H := H) (G := G)
      (i := i) (FH := FH) (F := F) (phi := phi) (chi := chi) (label := label)
      hlabel hp f A hLang tauH sigma hDomainH hDomainG hroot y0 htau hF hcenter
      hphi hBrauer := by
  unfold Statement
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
