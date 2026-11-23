import Feit.E6CyclicSubgroupR38
import Feit.B3CentralScalarPowersR44

/-! The a=0 split-GL3 rational parameter at q=3 mod4. The standard
SL2 embedding acts by the same scalar 2-by-2 matrix on the three hyperbolic
pairs. Its membership, scalar sign, multiplier and entrywise Frobenius
maps are the primitive classical dictionary. Existing SL2 diagonal/Weyl
identities derive the rational swap; no symplectic group theory is rebuilt.
For s=iota(t)*y with t^2=-1, the multiplier is -1 but s^2=1. These
are deliberately separate outputs for the original central-character source. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalSplitGL3GeometryR49
open scoped MatrixGroups
open SL2BruhatCoordinatesR19 E6CyclicSubgroupR38

variable {K D : Type*} [Field K] [Group D]

theorem fourth_root_frobenius (t : Kˣ) (ht : t^2=-1)
    (q : ℕ) (hq : q%4=3) : t^q=(-1)*t := by
  have ht4 : t^4=1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,ht]
    simp
  have hq' : q=4*(q/4)+3 := by omega
  rw [hq',pow_add,pow_mul,ht4,one_pow,one_mul,
    show (3:ℕ)=2+1 by decide,pow_add,pow_one,ht]

theorem inverse_fourth_root (t : Kˣ) (ht : t^2=-1) : t⁻¹=(-1)*t := by
  have hm : t*((-1)*t)=1 := by
    rw [mul_left_comm,←pow_two,ht]
    simp
  calc
    t⁻¹ = t⁻¹*(t*((-1)*t)) := by rw [hm,mul_one]
    _ = (-1)*t := by rw [inv_mul_cancel_left]

theorem literal_weyl_inverse_diagonal (t : Kˣ) :
    (weyl : SL(2,K))⁻¹*diagonalHom t*weyl=diagonalHom t⁻¹ := by
  change (weyl : SL(2,K))⁻¹ * diagonal (t : K) t.ne_zero * weyl =
    diagonal ((t⁻¹ : Kˣ) : K) (Units.ne_zero _)
  apply Subtype.ext
  rw [weyl_inv_conjugate_coe]
  simp [diagonal_coe]

variable (iota : Kˣ →* D) (hcentral : ∀ c g, Commute (iota c) g)
  (embedding : SL(2,K) →* D)
  (hminus : embedding (diagonalHom (-1))=iota (-1))
  (multiplier : D →* Kˣ)
  (hScalarMultiplier : ∀ c, multiplier (iota c)=c^2)
  (hSymplecticMultiplier : ∀ g, multiplier (embedding g)=1)
  (sigma : MulAut Kˣ) (F : MulAut D)
  (hScalarFrobenius : ∀ c, F (iota c)=iota (sigma c))
  (q : ℕ) (hq : q%4=3)
  (hUpperFrobenius : ∀ x : K, F (embedding (upper x))=embedding (upper (x^q)))
  (hLowerFrobenius : ∀ x : K, F (embedding (lower x))=embedding (lower (x^q)))
  (hDiagonalFrobenius : ∀ c, F (embedding (diagonalHom c))=embedding (diagonalHom (sigma c)))
  (t : Kˣ) (ht : t^2=-1) (hScalarPower : sigma t=t^q)

include hcentral hminus hScalarMultiplier hSymplecticMultiplier
  hScalarFrobenius hq hUpperFrobenius hLowerFrobenius hDiagonalFrobenius ht hScalarPower in
/-- The actual rational s and rational swap, together with the multiplier
that supplies the same GSpin character's central sign. -/
theorem original_parameter_geometry :
    let y := embedding (diagonalHom t)
    let r := embedding ((weyl : SL(2,K))⁻¹)
    let s := iota t*y
    sigma t=(-1)*t ∧
    y^2=iota (-1) ∧
    F y=iota (-1)*y ∧
    F r=r ∧
    r*y*r⁻¹=iota (-1)*y ∧
    F s=s ∧
    s^2=1 ∧
    multiplier s=-1 ∧
    r*s*r⁻¹=iota (-1)*s := by
  dsimp only
  let y := embedding (diagonalHom t)
  let r := embedding ((weyl : SL(2,K))⁻¹)
  have hsigma : sigma t=(-1)*t := hScalarPower.trans (fourth_root_frobenius t ht q hq)
  have hy2 : y^2=iota (-1) := by
    rw [show y=embedding (diagonalHom t) from rfl,←map_pow,←map_pow,ht,hminus]
  have hyF : F y=iota (-1)*y := by
    rw [show y=embedding (diagonalHom t) from rfl,hDiagonalFrobenius,hsigma,
      map_mul,map_mul,hminus]
  have hqOdd : Odd q := ⟨2*(q/4)+1,by omega⟩
  have hneg : (-1:K)^q=-1 := hqOdd.neg_one_pow
  have hwF : F (embedding (weyl : SL(2,K)))=embedding weyl := by
    simp only [weyl_word,map_mul,hUpperFrobenius,hLowerFrobenius,hneg,one_pow]
  have hrF : F r=r := by
    change F (embedding ((weyl : SL(2,K))⁻¹))=embedding ((weyl : SL(2,K))⁻¹)
    simp only [map_inv,hwF]
  have hry : r*y*r⁻¹=iota (-1)*y := by
    change embedding ((weyl : SL(2,K))⁻¹)*embedding (diagonalHom t)*
      (embedding ((weyl : SL(2,K))⁻¹))⁻¹ = iota (-1)*embedding (diagonalHom t)
    rw [←map_inv,inv_inv,←map_mul,←map_mul,literal_weyl_inverse_diagonal,
      inverse_fourth_root t ht,map_mul,map_mul,hminus]
  have hsF : F (iota t*y)=iota t*y := by
    rw [map_mul,hScalarFrobenius,hyF,←mul_assoc,←map_mul,hsigma]
    have hh : ((-1:Kˣ)*t)*(-1)=t := by simp [mul_assoc,mul_comm,mul_left_comm]
    rw [hh]
  have hs2 : (iota t*y)^2=1 := by
    rw [(hcentral t y).mul_pow,←map_pow,ht,hy2,←map_mul]
    simp
  have hmult : multiplier (iota t*y)=-1 := by
    rw [map_mul,hScalarMultiplier,show y=embedding (diagonalHom t) from rfl,
      hSymplecticMultiplier,mul_one,ht]
  have hrs : r*(iota t*y)*r⁻¹=iota (-1)*(iota t*y) := by
    calc
      r*(iota t*y)*r⁻¹ = iota t*(r*y*r⁻¹) := by
        rw [←mul_assoc r (iota t) y,←(hcentral t r).eq]
        simp only [mul_assoc]
      _ = iota t*(iota (-1)*y) := by rw [hry]
      _ = iota (-1)*(iota t*y) := by
        rw [←mul_assoc,(hcentral t (iota (-1))).eq,mul_assoc]
  exact ⟨hsigma,hy2,hyF,hrF,hry,hsF,hs2,hmult,hrs⟩

set_option pp.maxSteps 20000 in
#check original_parameter_geometry
end Feit.B3OriginalSplitGL3GeometryR49
