import Rainbow.A3Mass
import Rainbow.A3Cross
import Rainbow.A3Rate

/-! One and the same quota forces a seed in every realization. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

open Filter

set_option maxHeartbeats 1000000 in
theorem finiteSeven {t : ℕ} (hd : 3 ≤ d) (hq : errorFactor d + 2*d + 2 ≤ q)
    (pt : 1 ≤ t) (qt : q ≤ t)
    (size : S.card = t^7) (H : Caps c S B (t^6) (t^8))
    (K : Caps c S D (t^5) (t^8))
    (big : 800*q*t^12 < mass c S B) (tiny : 800*q*t^11 < mass c S D) :
    ∃ x y z w, Seed c d x y z w := by
  by_contra bad
  have no : Absent c d := bad
  let m := 4*t^4
  have pos : 1 ≤ q := by omega
  have pm : 1 ≤ m := by change 0 < 4*t^4; positivity
  have ma : m ≤ t^5 :=
    (Nat.mul_le_mul_right (t^4) (show 4 ≤ t by omega)).trans_eq (by ring)
  have hs : 8*t^8 ≤ m*m := by unfold m; linarith only [Nat.zero_le (t^8)]
  have hb : S.card*(2*t^6) ≤ t^5*m*m := by
    rw [size]
    unfold m
    linarith only [Nat.zero_le (t^13)]
  have ha : S.card*(2*t^5) ≤ t^4*m*m := by
    rw [size]
    unfold m
    linarith only [Nat.zero_le (t^12)]
  have mix : S.card*(2*t^8) ≤ t^6*t^5*m := by
    rw [size]
    unfold m
    linarith only [Nat.zero_le (t^15)]
  have bd := sharpCoverage H no hd hs pm hb
  have ad := sharpCoverage K no hd hs pm ha
  have f : factor (d+1) ≤ q := by unfold errorFactor at hq;omega
  have e : errorFactor d ≤ q := by omega
  have s (i j : ℕ) (l : i ≤ j) : t^i ≤ q*t^j :=
    (pow_le_pow_right₀ pt l).trans (Nat.le_mul_of_pos_left _ pos)
  have large : 14*S.card*t^5 < ∑ x ∈ S, (rows c S B d m x).card := by
    by_contra! low
    rw [size] at bd low
    unfold m at bd
    linarith only [big,low,bd,Nat.mul_le_mul_right (t^12) f,
      Nat.mul_le_mul_right (t^11) e,Nat.mul_le_mul_left q
        (show t^11 ≤ t^12 from pow_le_pow_right₀ pt (by decide)),
      s 11 12 (by decide),s 12 12 le_rfl]
  have sm := cross2 H K no hd pm ma (pm.trans ma) mix large
  rw [size] at ad sm
  unfold m at sm ad
  have r : factor (d+1)*t^10 ≤ q*t^11 :=
    Nat.mul_le_mul f (pow_le_pow_right₀ pt (by decide))
  linarith only [tiny,ad,sm,r,Nat.mul_le_mul_right (t^11) e,Nat.zero_le (q*t^11),
    Nat.mul_le_mul_right (t^11) (show d ≤ q by omega), s 5 11 (by decide), s 11 11 le_rfl]

set_option maxHeartbeats 1000000 in
theorem forceSeven (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, hingeRate k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x y z u, Seed c d x y z u := by
  obtain ⟨q,hq⟩ : ∃ q, errorFactor d + 2*d + 2 ≤ q := ⟨_,le_rfl⟩
  let R := 4000*q
  have pq : 1 ≤ q := by omega
  have pr : 2 ≤ R := by unfold R;omega
  refine ⟨(2^6*R)^2,Nat.pow_pos (Nat.mul_pos (by decide) (by omega)),?_⟩
  filter_upwards [eventually_ge_atTop (R*(2*(2^6*R))^6),eventually_ge_atTop 1] with k hk pk
  obtain ⟨t,rt,lo,hi,rel⟩ := integralSix R k pr hk
  have pt : 1 ≤ t := by omega
  have z := Nat.mul_le_mul_right (t^6) pr
  have p : 1 ≤ t^6 := one_le_pow₀ pt
  obtain ⟨w,B,D,ws,a,small,tiny,bt,dt⟩ := ChainRate.distribute_two k (t^7) (t^5)
    (t^6) (pow_le_pow_right₀ pt (by decide)) pk hi (by omega)
  have cap : (t^7)^2/k+1 ≤ t^8 := by
    have g : (t^7)^2/k < t^8 := by
      rw [Nat.div_lt_iff_lt_mul pk]
      linarith only [Nat.mul_le_mul_left (t^8) (z.trans lo), (show 0 < t^14 by positivity)]
    omega
  refine ⟨_,rel,w,ws,any_budget pk w ws,?_⟩
  rintro c ⟨sc,match'⟩
  have mx (i) := (match' i).le.trans (Nat.mul_le_mul_left _ ((a i).trans cap))
  have H : Caps c univ B (t^6) (t^8) :=
    ⟨sc,p,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (small i h))⟩
  have K : Caps c univ D (t^5) (t^8) :=
    ⟨sc,one_le_pow₀ pt,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (tiny i h))⟩
  have eq (U : Finset (Fin k)) : mass c univ U = 2 * ∑ i ∈ U, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl (fun i _ => match' i)
  unfold R at lo rt
  have lt : 800*q*t^6 < k/4 := by
    rw [mul_assoc] at lo ⊢
    have := Nat.mul_le_mul_right (t^6) pq
    omega
  apply finiteSeven hd (q:=q) hq pt (by omega) (by simp) H K
  · rw [eq]
    linarith only [bt,Nat.mul_lt_mul_of_pos_right lt p,Nat.zero_le ((k/4)*t^6)]
  rw [eq,dt]
  linarith only [Nat.mul_lt_mul_of_pos_right lt (show 0 < t^5 by positivity),
    Nat.zero_le ((k/4)*t^5)]

end Rainbow.Hinge.A3
