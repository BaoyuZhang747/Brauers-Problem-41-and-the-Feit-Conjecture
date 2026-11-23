import Feit.PacketSelectorChosenFactorR6
import Feit.SelfNormalizingSourceSelectorR6
import Feit.FiniteInductionPairingR3

/-! The final selector step from an actual indexed incidence permutation.
The source's inner adjustment is retained in its original direction. The
incidence and field premises are supplied by the separate packet proof. -/
noncomputable section
open scoped Classical
namespace Feit.IndexedPacketSelectorR13
open SelectorStabilizerGeometryR2

variable {N : Type} [Group N] [Finite N] (P : Subgroup N)
  {r : ℕ} (chi : Fin r → Irr N) (eta : Fin r → Irr P)
  (pi : Equiv.Perm (Fin r))
  (hmat : ∀ i j, characterInnerProduct (chi i : N → ℂ)
    (inducedCharacterFunction P (eta j : P → ℂ)) =
      if pi i = j then 1 else 0)

include hmat in
theorem restriction_indicator (i j : Fin r) :
    characterInnerProduct (eta j : P → ℂ) (fun p => chi i p.val) =
      if pi i = j then 1 else 0 := by
  letI : Fintype N := Fintype.ofFinite N
  rw [← FiniteInductionPairingR3.induced_irr_irr, characterInnerProduct_comm]
  exact hmat i j

include hmat in
theorem selected_pairing (i : Fin r) :
    characterInnerProduct (eta (pi i) : P → ℂ) (fun p => chi i p.val) = 1 := by
  rw [restriction_indicator P chi eta pi hmat]
  simp only [ite_true]

include hmat in
theorem selected_unique (i : Fin r) (beta : Irr P) (hb : beta ∈ Set.range eta)
    (hm : characterInnerProduct (beta : P → ℂ) (fun p => chi i p.val) = 1) :
    beta = eta (pi i) := by
  obtain ⟨j, rfl⟩ := hb
  rw [restriction_indicator P chi eta pi hmat] at hm
  have hj : pi i = j := by
    by_contra hn
    simp only [hn, ite_false] at hm
    exact zero_ne_one hm
  rw [hj]

include hmat in
theorem adjusted_full_innerProduct (i : Fin r)
    (hadjust : ∀ a : automorphisms (chi i), ∃ x : N,
      ∃ b : BKNT.subgroupAutomorphisms P,
        b.val = MulAut.conj x * a.val ∧
          Set.MapsTo (Irr.automorphism (restrictionHom P b))
            (Set.range eta) (Set.range eta)) :
    SelectorAutomorphismGeometryR2.InnerProduct (automorphisms (chi i))
      (lowerAutomorphisms (chi i) P (eta (pi i))) := by
  apply PacketSelectorChosenFactorR6.full_innerProduct P (chi i) (eta (pi i))
    (Set.range eta) (selected_pairing P chi eta pi hmat i)
    (selected_unique P chi eta pi hmat i)
  intro a
  obtain ⟨x, b, hb, hpacket⟩ := hadjust a
  refine ⟨x⁻¹, b, ?_, hpacket (Set.mem_range_self (pi i))⟩
  calc
    a.val = (MulAut.conj x)⁻¹ * b.val := by rw [hb, inv_mul_cancel_left]
    _ = MulAut.conj x⁻¹ * b.val := by rw [map_inv]

variable [Group.IsPerfect N] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (i : Fin r) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hchi : ∀ n, R.character n = chi i n)

include hmat in
theorem matched_pair
    (hnorm : Subgroup.normalizer (P : Set N) = P) (hproper : P < ⊤)
    (hfield : (chi i).field ≤ (eta (pi i)).field)
    (hadjust : ∀ a : automorphisms (chi i), ∃ x : N,
      ∃ b : BKNT.subgroupAutomorphisms P,
        b.val = MulAut.conj x * a.val ∧
          Set.MapsTo (Irr.automorphism (restrictionHom P b))
            (Set.range eta) (Set.range eta))
    (hOmega : BrauerRealisationInput (SourceSelectorCoverR2.Cover (chi i) R hchi))
    (hLower : BrauerRealisationInput
      (SourceSelectorCoverR2.lower (chi i) R hchi P (eta (pi i)))) :
    ∃ Q : CyclotomicMatchedPairRealization N (chi i).realization (automorphisms (chi i)),
      ∃ e : P ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ p, Q.normalEquiv ⟨(e p).val, (e p).property.1⟩ = p.val) ∧
        (∀ p, Q.pair.alpha.character (e p) = eta (pi i) p) := by
  apply SelfNormalizingSourceSelectorR6.source_selector (chi i) R hchi P (eta (pi i))
    hnorm
  · have he : R.character ∘ P.subtype = (fun p : P => chi i p.val) :=
      funext (fun p => hchi p.val)
    rw [he]
    exact selected_pairing P chi eta pi hmat i
  · exact adjusted_full_innerProduct P chi eta pi hmat i hadjust
  · exact hproper
  · exact hfield
  · exact hOmega
  · exact hLower

end Feit.IndexedPacketSelectorR13
