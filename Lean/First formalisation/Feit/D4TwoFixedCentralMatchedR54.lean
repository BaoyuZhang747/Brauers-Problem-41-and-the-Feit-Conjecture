import Feit.D4TwoFixedCentralCharactersR54
import Feit.E7OrderSixOriginalMatchedJoinR48
import Feit.OuterSemidirectCentralizerR38
import Feit.EvenDOriginalAmbientFibreR44
import Feit.CyclotomicMatchedRealization

/-! The fixed-faithful D4(2) characters are joined on their SAME original
semidirect product. The original outer complement calculates the centralizer;
the inflated upper trace and constructed central line give the same scalar.
Rational fixed models produce the common return using the retained generic
join. No matched pair, selected upper/lower character or scalar agreement is
a public input. Full character-stabilizer identification is a subsequent
original-coordinate join; the W(E8)/cover/table population remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.D4TwoFixedCentralMatchedR54
open E6OriginalBorelAmbientR44 D4TwoFixedCentralCharactersR54
open EvenDOriginalAmbientFibreR44 (normal normalEquiv)

variable {U K W Q : Type} [Group U] [Group K] [Group W] [Group Q]
  (a : Q →* MulAut U)

private theorem lower_cover :
    normal a ⊔ lower a (Subgroup.center U) (centerStable a) = ⊤ := by
  apply top_unique
  intro x _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup
    (show SemidirectProduct.inl x.left ∈ normal a from rfl)
    (show SemidirectProduct.inr x.right ∈ lower a (Subgroup.center U) (centerStable a)
      from (Subgroup.center U).one_mem)

private theorem lower_proper (hproper : Subgroup.center U < ⊤) :
    normal a ⊓ lower a (Subgroup.center U) (centerStable a) < normal a := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply ne_of_lt hproper
  apply top_unique
  intro u _
  have hu : SemidirectProduct.inl u ∈
      normal a ⊓ lower a (Subgroup.center U) (centerStable a) := by
    rw [he]
    rfl
  exact hu.2

private theorem same_characters_matched [Finite (U ⋊[a] Q)]
    (chi : OrdinaryIrreducibleCharacter U)
    (X : OrdinaryIrreducibleCharacter (U ⋊[a] Q))
    (Y : lower a (Subgroup.center U) (centerStable a) →* ℂˣ)
    (hX : ∀ u, X.character (SemidirectProduct.inl u) = chi.character u)
    (hXfield : X.field = ⊥)
    (hY : ∀ z : Subgroup.center U,
      Y ⟨SemidirectProduct.inl z.val, z.property⟩ = chi.centralCharacter z)
    (hYfield : characterField (fun y => (Y y : ℂ)) = ⊥)
    (houter : ∀ q, a q ∈ (MulAut.conj : U →* MulAut U).range → q = 1)
    (hproper : Subgroup.center U < ⊤)
    (hBrauer : BrauerRealisationInput (U ⋊[a] Q)) :
    ∃ P : CyclotomicMatchedPairRealization U chi
      ((conjugationImage (normal a)).map (MulAut.congr (normalEquiv a).symm).toMonoidHom),
      P.pair.alpha.field = ⊥ ∧ P.pair.lowerDimension = 1 := by
  let H := lower a (Subgroup.center U) (centerStable a)
  let rho := chi.pullbackOfEquiv (normalEquiv a).symm
  have hR (n : normal a) : X.character (n : U ⋊[a] Q) = rho.character n := by
    obtain ⟨u, rfl⟩ := (normalEquiv a).surjective n
    change X.character (SemidirectProduct.inl u) =
      chi.character ((normalEquiv a).symm (normalEquiv a u))
    rw [MulEquiv.symm_apply_apply]
    exact hX u
  have hc : Subgroup.centralizer ((normal a) : Set (U ⋊[a] Q)) =
      (Subgroup.center U).map (SemidirectProduct.inl : U →* U ⋊[a] Q) := by
    change Subgroup.centralizer
      ((SemidirectProduct.rightHom : (U ⋊[a] Q) →* Q).ker : Set (U ⋊[a] Q)) = _
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
    exact OuterSemidirectCentralizerR38.centralizer_normal a houter
  have hcentral : Subgroup.centralizer ((normal a) : Set (U ⋊[a] Q)) ≤ H := by
    rw [hc]
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  have hdegree : (X.degree : ℂ) = (chi.degree : ℂ) := by
    simpa only [map_one, OrdinaryIrreducibleCharacter.character_one] using hX 1
  have hTrace (c : Subgroup.centralizer ((normal a) : Set (U ⋊[a] Q))) :
      X.character (c : U ⋊[a] Q) =
        (X.degree : ℂ) * (Y ⟨c, hcentral c.property⟩ : ℂ) := by
    have hz : (c : U ⋊[a] Q) ∈
        (Subgroup.center U).map (SemidirectProduct.inl : U →* U ⋊[a] Q) :=
      hc.le c.property
    obtain ⟨z, hz, he⟩ := hz
    have heY : (⟨c.val, hcentral c.property⟩ : H) =
        ⟨SemidirectProduct.inl z, hz⟩ := Subtype.ext he.symm
    calc
      X.character (c : U ⋊[a] Q) = chi.character z :=
        (congrArg X.character he.symm).trans (hX z)
      _ = (chi.degree : ℂ) * (chi.centralCharacter ⟨z, hz⟩ : ℂ) :=
        chi.character_center ⟨z, hz⟩
      _ = (X.degree : ℂ) * (Y ⟨c, hcentral c.property⟩ : ℂ) :=
        congrArg₂ (fun (n : ℂ) (v : ℂˣ) => n * (v : ℂ)) hdegree.symm
          ((hY ⟨z, hz⟩).symm.trans (congrArg Y heY.symm))
  have hLower : characterField (fun m : (normal a ⊓ H : Subgroup (U ⋊[a] Q)) =>
      (Y ⟨m, m.property.2⟩ : ℂ)) = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply characterField_le_iff.mpr
    intro m
    exact hYfield ▸ mem_characterField (fun y => (Y y : ℂ)) ⟨m, m.property.2⟩
  obtain ⟨P, hf, hd, hupper, _⟩ :=
    E7OrderSixOriginalMatchedJoinR48.same_constructed_pair_matched
      (normal a) H rho X hR Y (lower_cover a) (lower_proper a hproper)
      hcentral ⊥ (le_of_eq hXfield) (le_of_eq hYfield) hLower hTrace hBrauer
  let R := P.realizationOfUpperTrace chi _ (normalEquiv a).symm
    (fun n => (hupper n).trans (hR n)) rfl
  exact ⟨R, hf, hd⟩

variable (pi : U →* K) (j : K →* W) (r : Q →* W)
  (hcov : ∀ q u, j (pi (a q u)) = r q * j (pi u) * (r q)⁻¹)

include hcov in
/-- Construct both original characters from the precise W quotient, and
derive their matched pair with the actual conjugation action of U semidirect Q. -/
theorem original_fixed_relation [Finite (U ⋊[a] Q)]
    (hpi : Function.Surjective pi)
    (hcover : ∀ w : W, ∃ k q, j k * r q = w)
    (rho : OrdinaryIrreducibleCharacter K) (chi : OrdinaryIrreducibleCharacter U)
    (hchi : ∀ u, chi.character u = rho.character (pi u))
    (hpublished : ∃ XW : OrdinaryIrreducibleCharacter W,
      XW.field = ⊥ ∧ ∀ k, XW.character (j k) = rho.character k)
    (houter : ∀ q, a q ∈ (MulAut.conj : U →* MulAut U).range → q = 1)
    (hproper : Subgroup.center U < ⊤)
    (hBrauer : BrauerRealisationInput (U ⋊[a] Q)) :
    ∃ P : CyclotomicMatchedPairRealization U chi
      ((conjugationImage (normal a)).map (MulAut.congr (normalEquiv a).symm).toMonoidHom),
      P.pair.alpha.field = ⊥ ∧ P.pair.lowerDimension = 1 := by
  obtain ⟨X, Y, hX, hXfield, hY, _, hYfield, _, _⟩ :=
    exists_original_characters a pi j r hcov hpi hcover rho chi hchi hpublished
  exact same_characters_matched a chi X Y hX hXfield hY hYfield houter hproper hBrauer

end Feit.D4TwoFixedCentralMatchedR54
