import Rainbow.JointRate

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

open Filter

set_option maxHeartbeats 800000 in
theorem finite_seed {t : ℕ} (hd : 3 ≤ d) (hq : errorFactor d + 2*d + 2 ≤ q)
    (pt : 1 ≤ t) (qt : q ≤ t)
    (size : S.card = t^16) (H : Caps c S B (t^15) (t^17))
    (K : Caps c S D (t^14) (t^17))
    (big : 200*q*t^30 < mass c S B) (tiny : 200*q*t^29 < mass c S D) :
    ∃ x y z w, Seed c d x y z w := by
  by_contra bad
  have no : Absent c d := bad
  let m := t^10
  let h := q*t^13
  have q2 : 2 ≤ q := by omega
  have pm : 1 ≤ m := one_le_pow₀ pt
  have ph : 1 ≤ h := Nat.mul_pos (by omega) (one_le_pow₀ pt)
  have ma : m ≤ t^14 := pow_le_pow_right₀ pt (by decide)
  have ha : h ≤ t^14 := (Nat.mul_le_mul_right _ qt).trans_eq (by ring)
  have ab : t^14 ≤ t^15 := pow_le_pow_right₀ pt (by decide)
  have mh : S.card*(2*t^17) ≤ h*m*m := by
    rw [size]
    unfold h m
    linarith only [Nat.mul_le_mul_right (t^33) q2]
  have hs : t^17 ≤ m*m := by
    unfold m
    rw [← pow_add]
    exact pow_le_pow_right₀ pt (by decide)
  have space : S.card*(errorFactor d*m) ≤ h*h := by
    rw [size]
    unfold m h
    have e : errorFactor d ≤ q*q := (show errorFactor d ≤ q by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
    linarith only [Nat.mul_le_mul_right (t^26) e]
  have bnd := coverage H pm ph mh (ha.trans ab) hs space no hd
  have bnd' := coverage K pm ph mh ha hs space no hd
  have large : 14*S.card*t^14 < ∑ x ∈ S, (rows c S B d m x).card := by
    by_contra! low
    rw [size] at bnd low
    unfold h at bnd
    linarith only [big,low,bnd,Nat.mul_le_mul_right (t^30) q2,
      Nat.mul_le_mul_right q (show t^29 ≤ t^30 from pow_le_pow_right₀ pt (by decide))]
  have sm := cross H K no hd pm ma (pm.trans ma) mh large
  rw [size] at bnd' sm
  unfold h at bnd' sm
  have t1 (j : ℕ) (l : j ≤ 29) : t^j ≤ q*t^29 :=
    (pow_le_pow_right₀ pt l).trans (Nat.le_mul_of_pos_left _ (by omega))
  have t2 : 2*d*t^26 ≤ q*t^29 :=
    Nat.mul_le_mul (by omega) (pow_le_pow_right₀ pt (by decide))
  have t3 : q*t^27 ≤ q*t^29 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ pt (by decide))
  unfold m at sm bnd'
  linarith only [tiny,bnd',sm,t1 28 (by decide),t1 29 le_rfl,t1 14 (by decide),t2,t3]

set_option maxHeartbeats 900000 in
theorem force_seed (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, jointRate k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x y z u, Seed c d x y z u := by
  obtain ⟨q,hq⟩ : ∃ q, errorFactor d + 2*d + 2 ≤ q := ⟨_,le_rfl⟩
  let R := 1000*q
  have pq : 1 ≤ q := by omega
  have pr : 2 ≤ R := by unfold R;omega
  refine ⟨(2^15*R)^2,Nat.pow_pos (Nat.mul_pos (by decide) (by omega)),?_⟩
  filter_upwards [eventually_ge_atTop (R*(2*(2^15*R))^15),eventually_ge_atTop 1] with k hk pk
  obtain ⟨t,rt,lo,hi,rel⟩ := integral R k pr hk
  have pt : 1 ≤ t := by omega
  have z := Nat.mul_le_mul_right (t^15) pr
  have p : 1 ≤ t^15 := one_le_pow₀ pt
  obtain ⟨w,B,D,ws,a,small,tiny,bt,dt⟩ := ChainRate.distribute_two k (t^16) (t^14)
    (t^15) (pow_le_pow_right₀ pt (by decide)) pk hi (by omega)
  have cap : (t^16)^2/k+1 ≤ t^17 := by
    have g : (t^16)^2/k < t^17 := by
      rw [Nat.div_lt_iff_lt_mul pk]
      linarith only [Nat.mul_le_mul_left (t^17) (z.trans lo), (show 0 < t^32 by positivity)]
    omega
  refine ⟨_,rel,w,ws,any_budget pk w ws,?_⟩
  rintro c ⟨sc,match'⟩
  have mx (i) := (match' i).le.trans (Nat.mul_le_mul_left _ ((a i).trans cap))
  have H : Caps c univ B (t^15) (t^17) :=
    ⟨sc,p,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (small i h))⟩
  have K : Caps c univ D (t^14) (t^17) :=
    ⟨sc,one_le_pow₀ pt,by rw [← pow_mul]; exact pow_le_pow_right₀ pt (by decide),mx,
      fun i h => (match' i).le.trans (Nat.mul_le_mul_left _ (tiny i h))⟩
  have eq (U : Finset (Fin k)) : mass c univ U = 2 * ∑ i ∈ U, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl (fun i _ => match' i)
  unfold R at lo rt
  have lt : 200*q*t^15 < k/4 := by
    rw [mul_assoc] at lo ⊢
    have := Nat.mul_le_mul_right (t^15) pq
    omega
  apply finite_seed hd (q:=q) hq pt (by omega) (by simp) H K
  · rw [eq]
    linarith only [bt,Nat.mul_lt_mul_of_pos_right lt p,Nat.zero_le ((k/4)*t^15)]
  rw [eq,dt]
  linarith only [Nat.mul_lt_mul_of_pos_right lt (show 0 < t^14 by positivity),
    Nat.zero_le ((k/4)*t^14)]

end Rainbow.Hinge
