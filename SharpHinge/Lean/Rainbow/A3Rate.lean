import Rainbow.CrossTier
import Rainbow.Quotas
import Rainbow.Simultaneous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Integer conversion adapted from JointRate. -/
namespace Rainbow.Hinge.A3
open Filter Finset Canopy

noncomputable def hingeRate (k : ℕ) : ℝ := (k : ℝ) ^ ((7:ℝ)/6)

theorem hingeRate_pow (k : ℕ) : hingeRate k ^ 6 = (k : ℝ)^7 := by
  unfold hingeRate
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (7:ℝ)/6 * (↑(6:ℕ):ℝ) = (↑(7:ℕ):ℝ) by norm_num,Real.rpow_natCast]

private lemma convert_bound {k t D : ℕ} (hd : 1 ≤ D) (hi : k ≤ D*t^6) :
    hingeRate k ≤ ↑(D^2:ℕ)*((t^7:ℕ):ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  rw [hingeRate_pow]
  exact_mod_cast show k^7 ≤ (D^2*t^7)^6 from calc
    _ ≤ (D*t^6)^7 := Nat.pow_le_pow_left hi _
    _ = D^7*t^42 := by ring
    _ ≤ D^12*t^42 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hd (by decide))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma integralSix (R k : ℕ) (hr : 2 ≤ R) (hk : R*(2*(2^6*R))^6 ≤ k) :
    ∃ t : ℕ, R ≤ t ∧ R*t^6 ≤ k ∧ 2*k ≤ t^7 ∧
      hingeRate k ≤ ↑((2^6*R)^2:ℕ)*((t^7:ℕ):ℝ) := by
  have ex : ∃ u : ℕ, k < R*(u+1)^6 := by
    refine ⟨k,?_⟩
    exact (Nat.lt_succ_self _).trans_le
      ((show k+1 ≤ (k+1)^6 by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k+1) (by decide : 1 ≤ 6)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  let t := Nat.find ex
  have h : k < R*(t+1)^6 := Nat.find_spec ex
  have lt : 2*(2^6*R) ≤ t := by
    by_contra! a
    exact not_le_of_gt h ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*(2^6*R)) 6)).trans hk)
  have pos : 1 ≤ t := by omega
  have lo : R*t^6 ≤ k := by
    have e : ¬ k < R*(t-1+1)^6 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact not_lt.mp e
  have hi : k ≤ (2^6*R)*t^6 := by
    apply h.le.trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 6)).trans_eq
      (by ring)
  refine ⟨t,by omega,lo,?_,?_⟩
  · linarith only [hi,Nat.mul_le_mul_right (t^6) lt]
  exact convert_bound (by omega) hi

end Rainbow.Hinge.A3
