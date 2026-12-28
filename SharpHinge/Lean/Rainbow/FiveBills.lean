import Rainbow.FivePair

namespace Rainbow.Five
open Book Finset Cuts
variable {X Y I T : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype T]
  [LinearOrder X] [LinearOrder Y] [LinearOrder I] [LinearOrder T]
  {k s t m h u K r : ℕ}
set_option linter.unusedSectionVars false

noncomputable def due (d : ℕ) (x : X) := price (fun a : X => a) x + d
noncomputable def fee (u h : ℕ) (v : Y → I) (i : I) := price v i + 2*h*u

lemma dueSum (d : ℕ) :
    (∑ x : X, due d x) = edges (Fintype.card X) + Fintype.card X * d := by
  rw [show (fun x : X => due d x) = (fun x => price (fun a : X => a) x+d) from rfl,
    sum_add_distrib,total_price,sum_const,card_univ,smul_eq_mul]

lemma feeSum (v : Y → I) (ci : Fintype.card I = t) (cy : Fintype.card Y = 2*K)
    (eq : t*h = K) (u : ℕ) :
    (∑ i : I, fee u h v i) = edges (2*K) + 2*K*u := by
  unfold fee
  rw [sum_add_distrib,total_price,sum_const,card_univ,smul_eq_mul,ci,cy,← eq]
  ring

lemma payStars (hk : 1 ≤ k) {d R : ℕ} (kd : k ≤ d) (cap : k*d ≤ R)
    {w : Money k} (sum : (∑ i,w i) = (∑ x : X, due d x) + R) :
    ∃ (p : X → Fin k) (w' : Money k), (∑ i,w' i) = R ∧
      ∀ i, w i = bill univ (due d) p i + w' i := by
  apply pay hk (due d) w univ (by simp) sum
  intro Z up x hx
  have sub : univ.filter (fun y => x < y) ⊆ Z :=
    fun _ g => up x hx _ (mem_filter.mp g).2
  have lo : Z.card*d ≤ ∑ y ∈ Z, due d y :=
    below Z _ fun y _ => Nat.le_add_left _ _
  have le : price (fun y : X => y) x ≤ Z.card := by
    rw [star_price]
    exact card_le_card sub
  unfold due
  rw [mul_add]
  exact Nat.add_le_add ((Nat.mul_le_mul kd le).trans ((mul_comm _ _).le.trans lo)) cap

set_option maxHeartbeats 1600000 in
lemma allocate (hk : 1 ≤ k) (big : k ≤ K) (sh : s*h = K*u)
    (th : t*h = K) (hy : h ≤ K) (hu : u ≤ K) (mu : 32*K*K ≤ m*u)
    (room : k*(2*(2*h)*(2*K) + 2*h*u) ≤ edges m)
    (small : k * edges u ≤ edges m)
    (ct : Fintype.card T = m) (cx : Fintype.card X = s)
    (ci : Fintype.card I = t) (cy : Fintype.card Y = 2*K)
    (v : Y → I) (fib : ∀ i, (univ.filter fun y => v y = i).card = 2*h)
    (w : Money k) (ws : (∑ i,w i) = edges (m + (s + 2*K) + u)) :
    ∃ (J : Fin k) (q : I → Fin k) (A : T → Fin k) (P : X → Fin k) (B : T → Fin k)
      (a : Money k), (∑ i,a i) = K*u ∧
      ∀ j, w j = (if J=j then edges u else 0) + (bill univ (fee u h v) q j +
        (bill univ (due (s+2*K)) A j + (bill univ (due (2*K-h+u)) P j +
          (bill univ (fun _ => u) B j + a j)))) := by
  let d := 2*K-h+u
  let M := m*u + K*u
  let R := (∑ x : X, due d x) + M
  let S := (∑ a : T, due (s+2*K) a) + R
  let F := (∑ i, fee u h v i) + S
  have split : (∑ i,w i) = edges u + F := by
    unfold F S R M d
    rw [ws,feeSum v ci cy th,dueSum,dueSum,ct,cx,cross,cross m,cross s]
    have e : 2*K-h+h = 2*K := Nat.sub_add_cancel (by omega)
    linarith only [sh,congrArg (s*·) e]
  have spare : edges m ≤ S := by
    unfold S
    rw [dueSum,ct]
    omega
  have useJ : ∃ J : Fin k, edges u ≤ w J := by
    by_cases z : edges u = 0
    · exact ⟨⟨0,hk⟩,by omega⟩
    have fr : edges m ≤ F := spare.trans (Nat.le_add_left _ _)
    obtain ⟨i,b⟩ := afford (e:=w) (d:=edges u) (by omega)
    exact ⟨i,by omega⟩
  obtain ⟨J,pj⟩ := useJ
  have fsum : (∑ i, spend w J (edges u) i) = (∑ i, fee u h v i) + S := by
    change _ = F
    have := spent pj
    omega
  obtain ⟨q,b,sb,qb⟩ := pay hk (fee u h v) (spend w J (edges u)) univ (by simp) fsum
    (by
      intro Z _ i _
      have z := price_cap v i
      rw [fib,cy] at z
      exact (Nat.mul_le_mul_left k (Nat.add_le_add_right z (2*h*u))).trans
        (room.trans (spare.trans (Nat.le_add_left _ _))))
  have kd : k ≤ d := by unfold d;omega
  have dd : d ≤ 3*K := by unfold d;omega
  have cap : k*d ≤ M := by
    unfold M
    linarith only [Nat.mul_le_mul big dd,mu,Nat.zero_le (K*K),Nat.zero_le (K*u)]
  have cash : k*(s+2*K) ≤ R := by
    unfold R M
    rw [dueSum,cx]
    linarith only [Nat.mul_le_mul_left s kd,mu,Nat.mul_le_mul_right K big,
      Nat.zero_le (K*K),Nat.zero_le (K*u),Nat.zero_le (edges s)]
  obtain ⟨A,b',sb',ab⟩ := payStars (X:=T) hk (by omega : k ≤ s+2*K) cash sb
  obtain ⟨P,b'',sb'',pb⟩ := payStars (X:=X) hk kd cap sb'
  have eq : (∑ i,b'' i) = (∑ _ : T, u) + K*u := by
    rw [sum_const,card_univ,smul_eq_mul,ct]; exact sb''
  obtain ⟨B,a,sa,ba⟩ := pay hk (fun _ : T => u) b'' univ (by simp) eq
    (fun _ _ _ _ => (Nat.mul_le_mul_right u big).trans (Nat.le_add_left _ _))
  refine ⟨J,q,A,P,B,a,sa,fun j => ?_⟩
  have e := refund pj j
  rw [qb,ab,pb,ba] at e
  rw [← e,show (if j=J then edges u else 0) = (if J=j then edges u else 0) by simp [eq_comm]]
  exact Nat.add_comm _ _

lemma bounds (hk : k ≤ r^4) (pr : 1 ≤ r) (bm : 32*r^5 ≤ m) :
    32*r^4*r^4 ≤ m*r^3 ∧
    k*(2*(2*r^2)*(2*r^4) + 2*r^2*r^3) ≤ edges m ∧
    k*edges (r^3) ≤ edges m := by
  have ps : 1 ≤ r^5 := one_le_pow₀ pr
  have mm : 10*r^10 ≤ edges m := by
    have b : 2*m ≤ m*m := Nat.mul_le_mul_right m (by omega)
    linarith only [twice m,b,Nat.mul_le_mul bm bm,Nat.zero_le (r^10)]
  have hi : 2*(2*r^2)*(2*r^4) + 2*r^2*r^3 ≤ 10*r^6 := by
    linarith only [pow_le_pow_right₀ pr (show 5 ≤ 6 by decide)]
  have lo : edges (r^3) ≤ 10*r^6 := by
    linarith only [twice (r^3),Nat.zero_le (r^3),Nat.zero_le (r^6)]
  refine ⟨?_,(Nat.mul_le_mul hk hi).trans ?_,(Nat.mul_le_mul hk lo).trans ?_⟩
  · linarith only [Nat.mul_le_mul_right (r^3) bm]
  all_goals linarith only [mm]

end Rainbow.Five
