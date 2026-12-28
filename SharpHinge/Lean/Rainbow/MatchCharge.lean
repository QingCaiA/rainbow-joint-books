import Rainbow.MatchRoute
import Rainbow.MatchWide

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

noncomputable def layerCost (d : ℕ) := levy d + remCost d*(factor (d+1)+1)
noncomputable def good (c : V → V → C) (S : Finset V) (d b : ℕ) :=
  pool c S d \ trouble c S d b

lemma neat (sy : y ∈ S) (hy : Hot c d y) (n : y ∉ good c S d b) : y ∈ trouble c S d b :=
  of_not_not (fun a => n (mem_sdiff.mpr ⟨mem_sel.mpr ⟨sy,hy⟩,a⟩))

lemma regularCount (e : y ∈ good c S d b) : count S (twin c d y) ≤ b := by
  obtain ⟨p,r⟩ := mem_sdiff.mp e
  exact le_of_not_gt (fun t => r (mem_sel.mpr ⟨(mem_sel.mp p).1,(mem_sel.mp p).2,.inl t⟩))

def Table (c : V → V → C) (S : Finset V) (D : Finset C) (d t : ℕ)
    (O : V → Prop) (T : Finset V) : Prop :=
  ∃ (L : V → Finset C) (q : ℕ) (E : V → V → Prop),
    q^2*t^4 ≤ 4*(short d)^2*t^5 ∧ (∀ x, (L x).card ≤ q) ∧
    vol S E ≤ layerCost d*t^7 ∧
    ∀ x ∈ S, O x → ∀ y ∈ T, dotD c D x y → ¬ E x y → c x y ∈ L x

set_option maxHeartbeats 800000 in
lemma charge (P : Locks c d) (K : Caps c S D (t^3) (t^6)) (bad : Absent c d)
    (hd : 3 ≤ d) (pt : 4 ≤ t) (size : S.card=t^5) (O : V → Prop)
    (sub : T ⊆ good c S d (t^4))
    (few : ∀ x ∈ S, O x → count T (fun y => Deep c d x 1 y) ≤ (factor (d+1)+1)*t^4) :
    Table c S D d t O T := by
  have rt : 1 ≤ t := by omega
  have cap : S.card ≤ t^6 := by rw [size];exact pow_le_pow_right₀ rt (by decide)
  have hp : T ⊆ pool c S d := fun _ p => (mem_sdiff.mp (sub p)).1
  have st : T ⊆ S := fun _ p => (mem_sel.mp (hp p)).1
  obtain ⟨U,su,small,L,q,E,qb,lc,cost,hit⟩ := layers P K bad hd cap
    (pow_le_pow_right₀ rt (by decide)) O hp (fun _ p => regularCount (sub p)) few
  have ev : vol S E ≤ levy d*t^7 := by
    rw [size] at cost
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^4*(T.card+t^4) by positivity)
    linarith only [cost,Nat.zero_le (levy d*t^15)]
  let R := fun y x => y ∈ U ∧ expend c D d y x
  have er : vol S (fun x y => R y x) ≤ remCost d*(factor (d+1)+1)*t^7 := by
    rw [volFlip S R]
    exact (expendTotal K bad hd U (su.trans st)).trans
      ((Nat.mul_le_mul_right _ small).trans_eq (by ring))
  let F := fun x y => E x y ∨ R y x
  have bound : vol S F ≤ vol S E + vol S (fun x y => R y x) :=
    volAdd (fun _ _ _ _ q => q)
  refine ⟨L,q,F,qb.trans (Nat.mul_le_mul_left _ ((card_le_card st).trans_eq size)),lc,?_,?_⟩
  · unfold layerCost; linarith only [bound,ev,er]
  intro x sx ox y ty e n
  have ny : y ∉ U := fun p => n (.inr ⟨p,swapD K e,.inl (mem_sel.mp (hp ty)).2⟩)
  exact hit x sx ox y ty ny e (fun t => n (.inl t))

lemma hotTable (P : Locks c d) (K : Caps c S D (t^3) (t^6)) (bad : Absent c d)
    (hd : 3 ≤ d) (pt : 4 ≤ t) (size : S.card=t^5) :
    Table c S D d t (fun x => x ∈ good c S d (t^4)) (good c S d (t^4)) := by
  apply charge P K bad hd pt size _ Subset.rfl
  intro x _ gx
  apply le_trans _ ((regularCount gx).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply card_le_card
  intro y p
  obtain ⟨gy,e⟩ := mem_sel.mp p
  obtain ⟨sy,hy⟩ := mem_sel.mp (mem_sdiff.mp gy).1
  exact mem_sel.mpr ⟨sy,bothInk K bad hd (mem_sel.mp (mem_sdiff.mp gx).1).2 hy e⟩

noncomputable def group (c : V → V → C) (S W : Finset V) (d t h : ℕ) (z : V) :=
  sel (good c S d (t^4)) (Target c S W d (t^3) (t^4) h z)

lemma coldTable (P : Locks c d) (H : Caps c S B (t^4) (t^6))
    (K : Caps c S D (t^3) (t^6)) (bad : Absent c d)
    (hd : 3 ≤ d) (pt : 4 ≤ t) (size : S.card=t^5)
    (u : Band c S B d (t^3) (t^4) h z W) :
    Table c S D d t (fun x => ¬ Hot c d x ∧ x ∉ aligned c S W z h) (group c S W d t h z) := by
  apply charge P K bad hd pt size _ (fun _ e => (mem_sel.mp e).1)
  intro x sx ox
  have cap : Caps c S B (t^4) (t^3*t^3) := by rw [← pow_add];exact H
  have e : 2*t^3 ≤ t^4 := by linarith only [Nat.mul_le_mul_right (t^3) pt,Nat.zero_le (t^3)]
  exact coldCount cap bad hd u u.mh e sx ox.1 ox.2
    (fun _ p => (mem_sel.mp (mem_sdiff.mp (mem_sel.mp p).1).1).1) (fun _ p => (mem_sel.mp p).2)

noncomputable def totalCost (d : ℕ) := 2*(zoneConst d*(factor (d+1)+1) +
  2*lengthLocal d + 2*layerCost d) + 3*(8*short d + 2*lengthLocal d)

lemma rowProduct (pt : 4 ≤ t) (h : q^2*t^4 ≤ 4*(short d)^2*t^5) :
    q*(Nat.sqrt (t^3)+1) ≤ 4*short d*t^2 := by
  have one : 1 ≤ t^3 := one_le_pow₀ (by omega)
  have f : 1 ≤ Nat.sqrt (t^3) := Nat.le_sqrt.mpr (by simpa)
  have sq : (Nat.sqrt (t^3)+1)^2 ≤ 4*t^3 := by
    have p := Nat.pow_le_pow_left (show Nat.sqrt (t^3)+1 ≤ 2*Nat.sqrt (t^3) by omega) 2
    linarith only [p,Nat.sqrt_le' (t^3)]
  have low : q^2 ≤ 4*(short d)^2*t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<t^4 by positivity)
    linarith only [h]
  apply (Nat.mul_self_le_mul_self_iff).mp
  linarith only [Nat.mul_le_mul low sq]

end Rainbow.Hinge.Match
