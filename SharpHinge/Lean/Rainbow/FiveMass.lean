import Rainbow.FiveFrame
import Rainbow.FiveBills

namespace Rainbow.Five
open Finset Book Cuts
set_option linter.unusedSectionVars false
variable {T X Y I H : Type*} [Fintype T] [Fintype X] [Fintype Y] [Fintype I] [Fintype H]
  [LinearOrder T] [LinearOrder X] [LinearOrder Y] [LinearOrder I] [LinearOrder H]
  {k s t h u K : ℕ}

lemma bridgeMass {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (a : U → U → Fin k) (b : V → V → Fin k) (p : U → Fin k) (j : Fin k) :
    mass (bridge a b p) univ {j} = mass a univ {j} + mass b univ {j} +
      2*(∑ x, if p x = j then Fintype.card V else 0) := by
  rw [mass_eq,mass_eq a,mass_eq b]
  simp only [Fintype.sum_sum_type,sum_add_distrib]
  have ll (x z : U) : hits j (bridge a b p) (.inl x) (.inl z) = hits j a x z := by
    simp [hits,bridge]
  have rr (y z : V) : hits j (bridge a b p) (.inr y) (.inr z) = hits j b y z := by
    simp [hits,bridge]
  have lr (x : U) (y : V) :
      hits j (bridge a b p) (.inl x) (.inr y) = if p x = j then 1 else 0 := by
    simp [hits,bridge]
  have rl (x : U) (y : V) :
      hits j (bridge a b p) (.inr y) (.inl x) = if p x = j then 1 else 0 := by
    simp [hits,bridge]
  have each (x : U) : (∑ _ : V, if p x = j then 1 else 0) =
      if p x = j then Fintype.card V else 0 := by
    by_cases e : p x = j <;> simp [e]
  simp_rw [ll,rr,lr,rl]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset U))]
  simp_rw [each]
  omega

lemma flat (J j : Fin k) :
    mass (fun _ _ : H => J) univ {j} = 2*(if J=j then edges (Fintype.card H) else 0) := by
  rw [mass_eq,internal (fun x : H => x) (fun _ => J)]
  by_cases e : J=j <;> simp [bill,e,total_price]

lemma priorMass (A : T → Fin k) (j : Fin k) :
    mass (prior A) univ {j} = 2*bill univ (price (fun x : T => x)) A j := by
  rw [mass_eq]
  exact internal (fun x : T => x) A j

lemma dueBill (p : X → Fin k) (d : ℕ) (j : Fin k) :
    bill univ (due d) p j = bill univ (price (fun x : X => x)) p j +
      ∑ x, if p x = j then d else 0 := by
  unfold bill
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases e : p x = j <;> simp [due,e]

lemma groupBill (q : I → Fin k) (v : Y → I) (fib : ∀ i, (univ.filter fun y => v y=i).card = 2*h)
    (u : ℕ) (j : Fin k) :
    bill univ (fee u h v) q j = bill univ (price v) q j + ∑ y, if q (v y) = j then u else 0 := by
  have eq (i : I) : (if q i = j then 2*h*u else 0) =
      ∑ y, if v y = i then (if q i = j then u else 0) else 0 := by
    rw [← sum_filter,sum_const,fib,smul_eq_mul]
    by_cases e : q i = j <;> simp [e]
  have a : bill univ (fee u h v) q j = bill univ (price v) q j +
      ∑ i, if q i = j then 2*h*u else 0 := by
    unfold bill
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases e : q i = j <;> simp [fee,e]
  rw [a]
  simp_rw [eq]
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset Y))]
  simp

lemma adjust (p : X → Fin k) (hh : h ≤ K) (u : ℕ) (j : Fin k) :
    (∑ x, if p x = j then 2*K-h+u else 0) + (∑ x, if p x = j then h else 0) =
      (∑ x, if p x = j then 2*K else 0) + (∑ x, if p x = j then u else 0) := by
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases e : p x = j <;> simp only [e,if_true,if_false]
  omega

noncomputable def host (A B : T → Fin k) (P : X → Fin k) (v : Y → I)
    (q : I → Fin k) (f : X → Y → Fin k) (J : Fin k) :
    (T ⊕ (X ⊕ Y)) ⊕ H → (T ⊕ (X ⊕ Y)) ⊕ H → Fin k :=
  joinH (pad A (paint P v q f)) (Sum.elim B (Sum.elim P (q ∘ v))) J

set_option maxHeartbeats 1200000 in
lemma hostMass (A B : T → Fin k) (P : X → Fin k) (v : Y → I)
    (q : I → Fin k) (f : X → Y → Fin k) (J : Fin k) (a : Money k)
    (cx : Fintype.card X = s) (cy : Fintype.card Y = 2*K) (ch : Fintype.card H = u)
    (hh : h ≤ K) (fib : ∀ i, (univ.filter fun y => v y=i).card = 2*h)
    (eq : ∀ j, (∑ x, ∑ y, if f x y = j then 1 else 0) + (∑ x, if P x = j then h else 0) =
        a j + ∑ x, if P x = j then 2*K else 0) (j : Fin k) :
    mass (host (H:=H) A B P v q f J) univ {j} =
      2*((if J=j then edges u else 0) + (bill univ (fee u h v) q j +
        (bill univ (due (s+2*K)) A j + (bill univ (due (2*K-h+u)) P j +
          (bill univ (fun _ => u) B j + a j))))) := by
  unfold host joinH pad
  rw [bridgeMass,bridgeMass,priorMass,paint_mass,flat,Fintype.card_sum,cx,cy,ch,
    Fintype.sum_sum_type,Fintype.sum_sum_type,groupBill q v fib,dueBill,dueBill]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  have b : bill univ (fun _ => u) B j = ∑ x, if B x = j then u else 0 := rfl
  rw [b]
  linarith only [eq j,adjust P hh u j]

end Rainbow.Five
