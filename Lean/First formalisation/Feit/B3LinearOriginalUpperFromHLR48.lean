import Feit.B3LinearOriginalUpperModelR48
import Feit.B3LinearOriginalFieldRangesR46

/-! The original HL/Murphy sign block supplies the actual upper character.
The same raw T1,T2,J operators and word/two-coset dictionary derive the
corrected involution and full commutant fixation. Their same cyclic range
extension is then complexified; its irreducibility, literal restriction and
coefficient-field bound are outputs. The coefficient-field identification
with the original rational induced module and the Jordan six-label census
remain precise source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalUpperFromHLR48
open Representation B3LinearOriginalProjectorR46 B3LinearSignProjectorsR46
open B3LinearCrossedOperatorsR46 B3LinearOriginalFieldRangesR46
open HeckeBlockCorrectionR14 CyclicAutomorphismAmbient

variable (K : IntermediateField ℚ ℂ)
  {A G V n Tab : Type*} [Ring A] [Algebra K A] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype n] [DecidableEq n]
  (rho : Representation K G V) (alpha : A ≃ₐ[K] IntertwiningMap rho rho)
  (Phi : (Module.End K V)ˣ) (a b j : Aˣ)
  (ha : Commute Phi (actingUnit rho alpha.toAlgHom a))
  (hb : Commute Phi (actingUnit rho alpha.toAlgHom b))
  (hj : Commute Phi (actingUnit rho alpha.toAlgHom j))
  (eta : Matrix n n K →ₐ[K] A)
  (hwords : ∀ M : Matrix n n K, ∃ coeff : Fin 6 → K,
    eta M = ∑ k, coeff k • word (a : A) (b : A) k)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K,
    x = eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A))
  (hind : ∀ M N : Matrix n n K,
    eta M + eta N * ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A) = 0 → M=0 ∧ N=0)
  (phi : MulAut G)
  (hcov : ∀ g, Phi.val * rho g * Phi.inv = rho (phi g))
  (hpow : Phi ^ orderOf phi = 1)
  (i : n) (shape : Fin 3) (q : K) (hq : q ≠ 0)
  (hbraid : a*b*a=b*a*b) (hja : j*a=b*j) (hjb : j*b=a*j)
  (basis : Module.Basis Tab K V) (labels : Tab → Equiv.Perm (Fin 3))
  (hMurphy : ∀ s k, actionMap rho alpha.toAlgHom (B3LinearA2FullTwistR46.murphy (a : A) (b : A) k) (basis s) =
    q ^ ((k.val : ℤ) + B3LinearA2FullTwistR46.content shape (labels s k)) • basis s)
  (hJ : (j : A) ^ 2 = q ^ 6 • (1 : A))
  (t : K) (ht : t ≠ 0) (htq : t ^ 2 = q ^ residualExponent shape)

include ha hb hj hwords hspan hind hcov hpow hq hbraid hja hjb hMurphy hJ htq in
theorem exists_original_upper :
    ∃ X : OrdinaryIrreducibleCharacter (Ambient phi), X.field ≤ K ∧
      ∀ g : G, X.character (SemidirectProduct.inl g) =
        (IntegralReduction.baseChange (k := ℂ)
          (alpha (originalProjector eta i
            (normalized (B3LinearCrossedOperatorsR46.corrected a b j) t ht))).range.toRepresentation).character g := by
  have hinj : Function.Injective (actionMap rho alpha.toAlgHom) := by
    intro x y h
    apply alpha.injective
    ext v
    exact LinearMap.congr_fun h v
  have hC : ((B3LinearCrossedOperatorsR46.corrected a b j : Aˣ) : A)^2=t^2 • (1:A) := by
    rw [htq]
    exact original_corrected_square shape q hq a b j hbraid hja hjb
      (actionMap rho alpha.toAlgHom) hinj basis labels hMurphy hJ
  let C := B3LinearCrossedOperatorsR46.corrected a b j
  let c := normalized C t ht
  have hc : c*c=1 := normalized_square_from C t ht hC
  have hcomm : ∀ M, Commute (eta M) c :=
    normalized_commutes eta C t ht (corrected_commutes_matrix eta a b j hbraid hja hjb hwords)
  have hspan' : ∀ x : A, ∃ M N : Matrix n n K, x=eta M+eta N*c :=
    normalized_span eta C t ht hspan
  have hind' : ∀ M N : Matrix n n K, eta M+eta N*c=0 → M=0 ∧ N=0 :=
    normalized_independent eta C t ht hind
  have hPhi : ∀ e : IntertwiningMap rho rho, Commute Phi.val e.toLinearMap :=
    original_commutant_fixed rho alpha Phi a b j ha hb hj eta hwords hspan
  exact ⟨B3LinearOriginalUpperModelR48.upper K rho alpha eta i c hc hcomm hspan' hind' Phi hPhi phi hcov hpow,
    B3LinearOriginalUpperModelR48.upper_field_le K rho alpha eta i c hc hcomm hspan' hind' Phi hPhi phi hcov hpow,
    B3LinearOriginalUpperModelR48.upper_restrict K rho alpha eta i c hc hcomm hspan' hind' Phi hPhi phi hcov hpow⟩

end Feit.B3LinearOriginalUpperFromHLR48
