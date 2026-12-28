import Rainbow.FiveMass
import Rainbow.FiveAvoid

namespace Rainbow.Five
open Book Cuts Finset Hinge Overlap
open Overlap.Example (X V)
open Nine (C)
variable {k n t h r m u K s : ℕ}

abbrev Host (m t u h : ℕ) :=
  (Fin m ⊕ (Points t u ⊕ Columns t h)) ⊕ Fin u

lemma hostCard (m t u h : ℕ) :
    Fintype.card (Host m t u h) = m+(t*u+2*(t*h))+u := by
  simp [Host,Points,Columns]
  ring

set_option maxHeartbeats 1500000 in
lemma make [LinearOrder (Points t u)] [LinearOrder (Columns t h)]
    (hk : 1 ≤ k) (big : k ≤ K) (pos : 1 ≤ u)
    (tu : t*u = s) (th : t*h = K) (hy : h ≤ K) (hu : u ≤ K)
    (mu : 32*K*K ≤ m*u) (room : k*(2*(2*h)*(2*K) + 2*h*u) ≤ edges m)
    (small : k * edges u ≤ edges m)
    (w : Money k) (ws : (∑ i,w i) = edges (m + (s + 2*K) + u)) :
    ∃ c : Host m t u h → Host m t u h → Fin k,
      (∀ x y, c x y = c y x) ∧ (∀ j, mass c univ {j} = 2*w j) ∧ ¬ Graph.Copy c X C := by
  let v := fun y : Columns t h => y.1
  have cs : Fintype.card (Points t u) = s := by simp [Points,tu]
  have cy : Fintype.card (Columns t h) = 2*K := by
    simp [Columns,← mul_assoc,th,mul_comm K 2]
  have fib (i : Fin t) : (univ.filter fun y => v y = i).card = 2*h := by
    rw [card_filter]
    simp only [Columns,Fintype.sum_prod_type,Fintype.sum_bool,v]
    rw [sum_comm]
    simp [sum_add_distrib,mul_comm]
  have sh : s*h = K*u := by rw [← tu,← th]; ring
  obtain ⟨J,q,A,P,B,a,sa,eq⟩ := allocate hk big sh th hy hu mu room small (Fintype.card_fin m)
    cs (Fintype.card_fin t) cy v (by intro i; convert fib i using 1; congr 2) w ws
  obtain ⟨d,f,format,fe⟩ := scaledPair hk big pos th P a sa
  have fr := padFrame (gridFrame format q) A B
  refine ⟨host (H:=Fin u) A B P v q f J,bridgeSym fr.sym (fun _ _ => rfl) _,?_,avoid fr J⟩
  intro j
  rw [eq j]
  convert hostMass A B P v q f J a cs cy (Fintype.card_fin u) hy
    (by intro i; convert fib i using 1; congr 2) fe j using 1
  unfold mass pairs
  congr 1
  ext e
  simp

lemma transport {U : Type*} [Fintype U] [DecidableEq U] {w : Money k}
    (sz : Fintype.card U = n)
    (ex : ∃ c : U → U → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ j, mass c univ {j} = 2*w j) ∧ ¬ Graph.Copy c X C) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Graph.Copy c X C := by
  obtain ⟨c,sc,b,no⟩ := ex
  let e : Fin n ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin,sz])
  let f := fun x y => c (e x) (e y)
  refine ⟨f,⟨fun _ _ => sc _ _,?_⟩,?_⟩
  · intro j
    rw [← b j,mass_eq,mass_eq]
    apply Fintype.sum_equiv e
    intro x
    apply Fintype.sum_equiv e
    intro y
    simp [hits,f,e.injective.eq_iff]
  rintro ⟨g,inj,rain⟩
  exact no ⟨e ∘ g,fun _ a _ b eq => inj a b (e.injective eq),rain⟩

set_option maxHeartbeats 1300000 in
theorem discrete (hk : 1 ≤ k) (kr : k ≤ r^4) (pr : 1 ≤ r) (size : 40*r^5 ≤ n)
    (w : Money k) (ws : (∑ i,w i) = edges n) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Graph.Copy c X C := by
  let m := n - (r^5+2*r^4+r^3)
  have a : r^2 ≤ r^4 := pow_le_pow_right₀ pr (by decide)
  have b : r^3 ≤ r^4 := pow_le_pow_right₀ pr (by decide)
  have e : r^4 ≤ r^5 := pow_le_pow_right₀ pr (by decide)
  have sm : 32*r^5 ≤ m := by unfold m;omega
  have eq : m+(r^5+2*r^4)+r^3 = n := by unfold m;omega
  have tu : r^2*r^3 = r^5 := by ring
  have th : r^2*r^2 = r^4 := by ring
  obtain ⟨mu,room,small⟩ := bounds kr pr sm
  have card : Fintype.card (Host m (r^2) (r^3) (r^2)) = n := by
    rw [hostCard,tu,th,eq]
  letI : LinearOrder (Points (r^2) (r^3)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (Columns (r^2) (r^2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  apply transport card
  exact make hk kr (one_le_pow₀ pr) tu th a b mu room small w (by rw [eq,ws])

end Rainbow.Five
