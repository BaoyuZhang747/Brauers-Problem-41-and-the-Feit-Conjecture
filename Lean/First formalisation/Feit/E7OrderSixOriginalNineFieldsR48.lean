import Feit.E7OrderSixOriginalNineRestrictionsR48
import Feit.E7OrderSixMovedFieldR48

/-! For the faithful nine in the original order-six family, assemble the
SAME actual irreducible restrictions, rational fields, field invariance,
and K-valued field-fixed regular parents. The opposition-only and fixed
parameter projection formulas are the precise original F' source inputs;
they are not inferred from the fixed-label component formulas. No desired
irreducibility, rationality, field bound or extension is assumed. The
regular/odd extension, lower subgroup and common-return join remain separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNineFieldsR48
open E7OrderSixOriginalLabelsR48 E7OrderSixOriginalCensusR48
open E7OrderSixOriginalFamilyInputsR48 E7A7OriginalFamilyR44
open E7D4OriginalSelectedJordanR45 E7OrderSixMovedScalarR48

variable {N : Type} [Group N] [Fintype N]
  (P : FamilySource N FactorFixedLabel component)
  (hEpsF : P.jdSigma P.jdEps=P.jdEps)
  (hy6 : P.jdY^6=P.jdIota P.jdEps)
  (oppositionWeyl : SingleIndex → ℕ → P.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    P.jdJ.projection
      (P.jdJ.conjugationLabel ((P.jdIota P.jdT * P.jdY)^(2*m+1))
        (selectedOpposition P.jdU0 (2*m+1)) (singleLabel i)) v =
      P.jdJ.projection (singleLabel i) (oppositionWeyl i m * v * (oppositionWeyl i m)⁻¹))
  (r : ℕ) (ht : P.jdT^(2^(r+1))=1)
  (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi (Nat.lcm 12 (2^(r+1))))
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*P.jdJ.oddExponent gamma+1))
  (fieldWeyl : SingleIndex → P.jdW)
  (hFieldCharacter : ∀ i : SingleIndex, ∀ h,
    P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i) (P.jdFieldH h)=
      P.jdJ.character (P.jdIota P.jdT * P.jdY) (P.jdFieldLabel (singleLabel i)) h)
  (hFieldProjection : ∀ i : SingleIndex, ∀ v,
    P.jdJ.projection (P.jdFieldLabel (singleLabel i)) v=
      P.jdJ.projection (singleLabel i) (fieldWeyl i * v * (fieldWeyl i)⁻¹))

include hEpsF hy6 hOpposition ht hxi hExponent hFieldCharacter hFieldProjection in
theorem original_faithful_nine_fields :
    Nat.card (originalSeries P.jdEmbedding (singleSeries P.componentSource))=9 ∧
    ∀ rho ∈ originalSeries P.jdEmbedding (singleSeries P.componentSource),
      rho.field=⊥ ∧ (∀ n : N, rho (P.phi n)=rho n) ∧
      ∃ i : SingleIndex,
        (∀ n : N, P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
          (P.jdEmbedding n : P.jdH)=rho n) ∧
        (P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)).field ≤
          cyclotomicField (Nat.lcm 12 (2^(r+1))) ∧
        ∀ h, P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i) (P.jdFieldH h)=
          P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i) h := by
  obtain ⟨hcount,hrestr⟩ := E7OrderSixOriginalNineRestrictionsR48.original_nine_on_group
    P.componentSource P.jdEmbedding
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,hi⟩ := hrestr rho hrho
  have htrace : ∀ n : N,
      P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i) (P.jdEmbedding n : P.jdH)=rho n := hi
  have hQ := E7OrderSixMovedJordanR48.original_moved_restricted_field
    P.jdIota P.jdSigma P.jdF P.jdHcentral P.jdT P.jdEps P.jdHeps hEpsF P.jdHt
    P.jdY P.jdU0 P.jdHy12 hy6 P.jdHu P.jdHuF P.jdM P.jdJ P.jdHcoprime
    (oppositionWeyl i) (singleLabel i) (hOpposition i)
  have hK := E7OrderSixMovedFieldR48.original_moved_field_bound
    P.jdIota P.jdSigma P.jdF P.jdHcentral P.jdT P.jdY P.jdHy12 P.jdM P.jdJ
    r ht xi hxi hExponent (singleLabel i)
  have hfix := E7OrderSixMovedJordanR48.original_moved_field_parent
    P.jdIota P.jdSigma P.jdF P.jdT P.jdY P.jdM P.jdJ (singleLabel i)
    P.jdFieldH P.jdFieldLabel (fieldWeyl i) (hFieldCharacter i) (hFieldProjection i)
  refine ⟨?_,?_,i,htrace,hK,hfix⟩
  · change characterField (rho : N → ℂ)=⊥
    have he : (rho : N → ℂ) =
        (fun n : P.jdM => P.jdJ.character (P.jdIota P.jdT * P.jdY) (singleLabel i)
          (n : P.jdH)) ∘ P.jdEmbedding := funext (fun n => (htrace n).symm)
    rw [he,characterField_comp_eq_of_surjective _ _ P.jdEmbedding.surjective]
    exact hQ
  · intro n
    rw [← htrace (P.phi n),← P.jdHfieldEmbedding,hfix,htrace]

end Feit.E7OrderSixOriginalNineFieldsR48
