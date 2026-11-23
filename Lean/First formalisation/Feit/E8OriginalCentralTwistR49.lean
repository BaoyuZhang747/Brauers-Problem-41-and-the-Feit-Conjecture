import Feit.CyclicAutomorphismCharacters
import Feit.IrrGaloisActions

/-! Original E8 split-prime central-twist deductions, e8_split.tex 96--116.
Here H is the SAME Levi normalizer, M the SAME Levi, and K its original
normal Levi kernel. Relative groups are literal images in H/K, so their
inclusion is constructed rather than supplied as an arbitrary embedding.
The parameter carrier consists of actual CENTRAL dual parameters: disjoint
series and normalizer covariance are precise published source facts. No
series-label fixation, unipotent stabilizer inclusion, lower invariance or
matched outcome is a source field. The actual root-datum identification and
cuspidality transfer used to reach this central-twist source stay separate.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalCentralTwistR49

variable {H M T : Type*} [Group H] [Group M] [Finite M]

/-- The same original central-series and linear-character dictionary.
T denotes central parameters, so rational conjugacy of two labels is equality.
The covariance uses direct precomposition, matching Irr.domainConjugate. -/
structure Source (action : H →* MulAut M) (lambda rho : Irr M) where
  parameter : T
  move : H → T → T
  epsilon : T → M →* ℂˣ
  series : T → Set (Irr M)
  member : lambda ∈ series parameter
  disjoint : ∀ t u chi, chi ∈ series t → chi ∈ series u → t = u
  covariance : ∀ n t chi, chi ∈ series t →
    Irr.domainConjugate (action n) chi ∈ series (move n t)
  line_covariance : ∀ n t m, epsilon (move n t) m = epsilon t (action n m)
  twist : ∀ m, lambda m = (epsilon parameter m : ℂ) * rho m

variable (action : H →* MulAut M) (lambda rho : Irr M)

def stabilizer (chi : Irr M) : Subgroup H :=
  (CyclicAutomorphismAmbient.characterStabilizer chi).comap action

/-- Normalizer fixation of lambda forces fixation of its SAME central label. -/
theorem original_parameter_fixed (D : Source (T := T) action lambda rho)
    (n : H) (hn : n ∈ stabilizer action lambda) :
    D.move n D.parameter = D.parameter := by
  have hc : Irr.domainConjugate (action n) lambda = lambda := by
    apply Irr.ext
    intro m
    simpa only [Irr.domainConjugate_apply] using hn m
  have hm := D.covariance n D.parameter lambda D.member
  rw [hc] at hm
  exact D.disjoint _ _ lambda hm D.member

/-- Cancel the nonzero original linear factor after deriving its fixation. -/
theorem original_stabilizer_le (D : Source (T := T) action lambda rho) :
    stabilizer action lambda ≤ stabilizer action rho := by
  intro n hn m
  have hp := original_parameter_fixed action lambda rho D n hn
  have he : D.epsilon D.parameter (action n m) = D.epsilon D.parameter m := by
    simpa only [hp] using (D.line_covariance n D.parameter m).symm
  have h := hn m
  rw [D.twist, D.twist, he] at h
  exact mul_left_cancel₀ (Units.ne_zero _) h

/-- Positive-field fixation of the same two factors gives the original
cuspidal lambda invariance used by the actual generic HC caller. -/
theorem original_field_invariant (D : Source (T := T) action lambda rho)
    (phi : MulAut M)
    (hline : ∀ m, D.epsilon D.parameter (phi m) = D.epsilon D.parameter m)
    (hunipotent : ∀ m, rho (phi m) = rho m) :
    ∀ m, lambda (phi m) = lambda m := by
  intro m
  rw [D.twist, D.twist, hline, hunipotent]

/-- Derive positive-field fixation from the actual split-torus period and
linear-character Frobenius naturality; factor fixation is not an input. -/
theorem original_field_invariant_of_parameter_power [Group T]
    (D : Source (T := T) action lambda rho) (phi : MulAut M)
    (p : ℕ) (hp : 0 < p) (hperiod : D.parameter ^ (p - 1) = 1)
    (hfieldLine : ∀ t m, D.epsilon (t ^ p) m = D.epsilon t (phi m))
    (hunipotent : ∀ m, rho (phi m) = rho m) :
    ∀ m, lambda (phi m) = lambda m := by
  have hparameter : D.parameter ^ p = D.parameter := by
    have hpred : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hp)
    calc
      D.parameter ^ p = D.parameter ^ (p - 1 + 1) := by rw [hpred]
      _ = D.parameter := by rw [pow_succ, hperiod, one_mul]
  apply original_field_invariant action lambda rho D phi _ hunipotent
  intro m
  simpa only [hparameter] using (hfieldLine D.parameter m).symm

variable (K : Subgroup H) [K.Normal]

/-- The actual stabilizer quotient as a subgroup of the SAME normalizer/Levi quotient. -/
def relativeWeyl (chi : Irr M) : Subgroup (H ⧸ K) :=
  (stabilizer action chi).map (QuotientGroup.mk' K)

theorem original_relativeWeyl_le (D : Source (T := T) action lambda rho) :
    relativeWeyl action K lambda ≤ relativeWeyl action K rho :=
  Subgroup.map_mono (original_stabilizer_le action lambda rho D)

/-- Literal inclusion on original normalizer cosets; no section is chosen. -/
def originalRelativeEmbedding (D : Source (T := T) action lambda rho) :
    relativeWeyl action K lambda →* relativeWeyl action K rho :=
  Subgroup.inclusion (original_relativeWeyl_le action lambda rho K D)

theorem originalRelativeEmbedding_injective (D : Source (T := T) action lambda rho) :
    Function.Injective (originalRelativeEmbedding action lambda rho K D) :=
  Subgroup.inclusion_injective _

@[simp] theorem originalRelativeEmbedding_val (D : Source (T := T) action lambda rho)
    (w : relativeWeyl action K lambda) :
    (originalRelativeEmbedding action lambda rho K D w : H ⧸ K) = (w : H ⧸ K) := rfl

/-- Bind the SAME native relative Coxeter carrier to its actual quotient image.
The identification e belongs to the original HC dictionary; the injection is derived. -/
def nativeRelativeEmbedding {W : Type*} [Group W]
    (D : Source (T := T) action lambda rho)
    (e : W ≃* relativeWeyl action K lambda) : W →* relativeWeyl action K rho :=
  (originalRelativeEmbedding action lambda rho K D).comp e.toMonoidHom

theorem nativeRelativeEmbedding_injective {W : Type*} [Group W]
    (D : Source (T := T) action lambda rho)
    (e : W ≃* relativeWeyl action K lambda) :
    Function.Injective (nativeRelativeEmbedding action lambda rho K D e) :=
  (originalRelativeEmbedding_injective action lambda rho K D).comp e.injective

@[simp] theorem nativeRelativeEmbedding_val {W : Type*} [Group W]
    (D : Source (T := T) action lambda rho)
    (e : W ≃* relativeWeyl action K lambda) (w : W) :
    (nativeRelativeEmbedding action lambda rho K D e w : H ⧸ K) = (e w : H ⧸ K) := rfl

#check Source
#check Source.mk
#check original_parameter_fixed
#check original_stabilizer_le
#check original_field_invariant
#check original_field_invariant_of_parameter_power
#check relativeWeyl
#check original_relativeWeyl_le
#check originalRelativeEmbedding
#check originalRelativeEmbedding_injective
#check originalRelativeEmbedding_val
#check nativeRelativeEmbedding
#check nativeRelativeEmbedding_injective
#check nativeRelativeEmbedding_val
end Feit.E8OriginalCentralTwistR49
