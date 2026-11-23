import Feit.E6O7GammaFixedLangRootR44
import Feit.FiniteModelSteinbergPowerR11
import Feit.FiniteModelSteinbergRootR12

/-! The original pre-conjugation E6 subgroup has a positive-power model.
The SAME fixed involution and actual one-step scheme restrictions determine
both the square certificate and every positive iterate. No target Domain,
f-th restriction, Lang equation or order witness is supplied.
A base certificate (m0,d0) becomes (2*m0,2*d0*f); for the actual prime
Frobenius certificate (1,1), this is (2,2*f). -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6PreConjugationPositiveDomainR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12

theorem original_positive_domain
    (k : Type) [Field k]
    (G BG : Grp (Over (Spec (CommRingCat.of k))))
    (iBG : BG ⟶ G) [Mono iBG]
    (phi : End G) (n : base k ⟶ G.X)
    (hn : n ^ 2 = 1) (hFn : pointEnd k phi n = n)
    (FBG psiBG : End BG)
    (hF : iBG ≫ phi = FBG ≫ iBG)
    (hPsi : iBG ≫ (innerEnd k G n * phi) = psiBG ≫ iBG)
    (K : Type) [Field K] [Fintype K] [Algebra K k]
    (hPrime : FiniteModelSteinbergR11.Domain K k BG FBG)
    (f : ℕ) (hf : 0 < f) :
    (innerEnd k G n * phi) ^ 2 = phi ^ 2 ∧
    psiBG ^ 2 = FBG ^ 2 ∧
    FiniteModelSteinbergR11.Domain K k BG (psiBG ^ f) ∧
    iBG ≫ (innerEnd k G n * phi) ^ f = (psiBG ^ f) ≫ iBG := by
  have hword := E6O7GammaFixedLangRootR44.fixed_word_power k G phi n⁻¹
    (by rw [map_inv, hFn]) 2
  have hAmbient : (innerEnd k G n * phi) ^ 2 = phi ^ 2 := by
    simpa only [inv_inv, hn, map_one, one_mul] using hword
  have transport : ∀ (a : End G) (b : End BG),
      iBG ≫ a = b ≫ iBG → ∀ r : ℕ, iBG ≫ a ^ r = (b ^ r) ≫ iBG := by
    intro a b h r
    induction r with
    | zero => simp only [pow_zero, End.one_def, Category.comp_id, Category.id_comp]
    | succ r ih =>
      calc
        iBG ≫ a ^ (r + 1) = (iBG ≫ a) ≫ a ^ r := by
          simp only [pow_succ, End.mul_def, Category.assoc]
        _ = (b ≫ iBG) ≫ a ^ r := congrArg (fun t => t ≫ a ^ r) h
        _ = b ≫ (iBG ≫ a ^ r) := Category.assoc _ _ _
        _ = b ≫ ((b ^ r) ≫ iBG) := congrArg (fun t => b ≫ t) ih
        _ = (b ^ (r + 1)) ≫ iBG := by
          simp only [pow_succ, End.mul_def, Category.assoc]
  have hRestricted : psiBG ^ 2 = FBG ^ 2 := by
    apply (cancel_mono iBG).1
    calc
      (psiBG ^ 2) ≫ iBG = iBG ≫ (innerEnd k G n * phi) ^ 2 :=
        (transport _ _ hPsi 2).symm
      _ = iBG ≫ phi ^ 2 := congrArg (fun t : End G => iBG ≫ t) hAmbient
      _ = (FBG ^ 2) ≫ iBG := transport _ _ hF 2
  have hTwo := FiniteModelSteinbergPowerR11.domain_power K k BG FBG hPrime 2
    (by decide)
  have hRoot := FiniteModelSteinbergRootR12.domain_root K k BG psiBG (FBG ^ 2) 2
    (by decide) hRestricted hTwo
  exact ⟨hAmbient, hRestricted,
    FiniteModelSteinbergPowerR11.domain_power K k BG psiBG hRoot f hf,
    transport _ _ hPsi f⟩

end Feit.E6PreConjugationPositiveDomainR66
