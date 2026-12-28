import Rainbow.MatchCharge

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

set_option maxHeartbeats 2200000 in
lemma bill (H : Caps c S B (t^4) (t^6)) (K : Caps c S D (t^3) (t^6))
    (bad : Absent c d) (hd : 3 ≤ d) (pt : 4 ≤ t) (size : S.card = t^5)
    (u : Band c S B d (t^3) (t^4) h z W) :
    mass c S D ≤ 2*vol S (rareBill c S D d (t^3) z) + totalCost d*t^7 := by
  obtain ⟨P⟩ := lockExists c d
  obtain ⟨L,q,E,qb,l,ev,hit⟩ := hotTable P K bad hd pt size
  obtain ⟨M,r,F,rb,m,fv,get⟩ := coldTable P H K bad hd pt size u
  let J := localList P W h z
  let T := zone c S W d (t^4) z h
  let R := rareBill c S D d (t^3) z
  let U := fun x y => x ∈ T ∧ expend c D d x y
  let V₁ := Debt c S (t^4) J
  let G := fun x y => R x y ∨ U x y ∨ V₁ x y ∨ E x y ∨ F x y
  have pos : 1 ≤ t := by omega
  have p : 1 ≤ t^4 := one_le_pow₀ pos
  have sq : t^6 ≤ t^3*t^3 := by rw [← pow_add]
  have ab : t^3 ≤ t^4 := pow_le_pow_right₀ pos (by decide)
  have j : ∀ x, (J x).card ≤ lengthLocal d := lenLocal P u bad hd
  have len (x) : ((L x ∪ M x) ∪ J x).card ≤ q+r+lengthLocal d :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (l x) (m x))) (j x))
  let s := Nat.sqrt (t^3)+1
  have ss : t^3 ≤ s*s := (Nat.lt_succ_sqrt (t^3)).le
  have goal : mass c S D ≤ 2*vol S G + 3*S.card*(q+r+lengthLocal d)*s := by
    apply combine K G (fun x => (L x ∪ M x) ∪ J x) len ss
    intro x sx y sy e nx ny
    have a : ¬ U x y := fun f => nx (.inr (.inl f))
    have b : ¬ U y x := fun f => ny (.inr (.inl f))
    have ry : ¬ rare c S d (t^3) z y := fun f => ny (.inl ⟨f,swapD K e⟩)
    have gy (hy : Hot c d y) : y ∈ good c S d (t^4) := of_not_not (fun n =>
      b ⟨mem_union_left _ (neat sy hy n),swapD K e,.inl hy⟩)
    rcases route P H K bad hd ab u sx sy e a b ry with i|i|⟨hx,hy⟩|⟨hx,yt⟩
    · exact mem_union_right _ i
    · exact (nx (.inr (.inr (.inl i)))).elim
    · have gx : x ∈ good c S d (t^4) := of_not_not (fun n =>
        a ⟨mem_union_left _ (neat sx hx n),e,.inl hx⟩)
      exact mem_union_left _ (mem_union_left _ (hit x sx gx y (gy hy) e
        (fun g => nx (.inr (.inr (.inr (.inl g)))))))
    have hy : Hot c d y := ⟨z,climb u sy yt.1 yt.2.1⟩
    exact mem_union_left _ (mem_union_right _ (get x sx hx y (mem_sel.mpr ⟨gy hy,yt⟩)
      e (fun g => nx (.inr (.inr (.inr (.inr g)))))))
  have rel : S.card*t^3 ≤ t^4*t^4 := by rw [size]; exact le_of_eq (by ring)
  have dim : T.card ≤ zoneConst d*t^4 := by
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (troubleBound K bad hd p sq rel) (alignedSize H u))
    unfold zoneConst
    exact le_of_eq (by ring)
  have st : T ⊆ S := fun _ e => (mem_union.mp e).elim
    (fun a => (mem_sel.mp a).1) (fun a => (mem_sel.mp a).1)
  have b1 : vol S U ≤ zoneConst d*t^4*((factor (d+1)+1)*t^3) :=
    (expendTotal K bad hd T st).trans (Nat.mul_le_mul_right _ dim)
  have b2 : vol S V₁ ≤ S.card*(lengthLocal d*(2*t^2)) :=
    debtBound K j p (le_of_eq (by ring))
  have b3 : vol S G ≤ vol S R + vol S (fun x y => U x y ∨ V₁ x y ∨ E x y ∨ F x y) :=
    volAdd (fun _ _ _ _ m => m)
  have b4 : vol S (fun x y => U x y ∨ V₁ x y ∨ E x y ∨ F x y) ≤
      vol S U + vol S (fun x y => V₁ x y ∨ E x y ∨ F x y) := volAdd (fun _ _ _ _ m => m)
  have b5 : vol S (fun x y => V₁ x y ∨ E x y ∨ F x y) ≤
      vol S V₁ + vol S (fun x y => E x y ∨ F x y) := volAdd (fun _ _ _ _ m => m)
  have b6 : vol S (fun x y => E x y ∨ F x y) ≤ vol S E + vol S F :=
    volAdd (fun _ _ _ _ m => m)
  have small : s ≤ 2*t^2 := by
    have e : Nat.sqrt (t^3) ≤ t^2 := (Nat.mul_self_le_mul_self_iff).mp (by
      linarith only [ab,Nat.sqrt_le' (t^3)])
    have := one_le_pow₀ (n:=2) pos
    unfold s;omega
  have b7 : q*s ≤ 4*short d*t^2 := rowProduct pt qb
  have b8 : r*s ≤ 4*short d*t^2 := rowProduct pt rb
  rw [size] at goal b2
  change mass c S D ≤ 2*vol S R + totalCost d*t^7
  unfold totalCost
  linarith only [goal,ev,fv,b1,b2,b3,b4,b5,b6,Nat.mul_le_mul_left (t^5) b7,
    Nat.mul_le_mul_left (t^5) b8,Nat.mul_le_mul_left (t^5*lengthLocal d) small]

noncomputable def threshold (d : ℕ) := first d + 2*totalCost d + 1

theorem finite (hd : 3 ≤ d) (pt : 4 ≤ t) (size : S.card = t^5)
    (H : Caps c S B (t^4) (t^6)) (K : Caps c S D (t^3) (t^6))
    (big : threshold d*t^8 < mass c S B) (tiny : threshold d*t^7 < mass c S D) :
    ∃ x y z w, Seed c d x y z w := by
  by_contra bad
  have no : Absent c d := bad
  let Z := full c S B d (t^3) (t^4)
  have sz : Z ⊆ S := fun _ e => (mem_sel.mp e).1
  have wide : 4*t^3 < Z.card :=
    many H no hd pt size (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold threshold;omega)) big)
  have step (z) (hz : z ∈ Z) :
      mass c S D ≤ 2*vol S (rareBill c S D d (t^3) z) + totalCost d*t^7 := by
    obtain ⟨_,_,u⟩ := band pt hz
    exact bill H K no hd pt size u
  have g := below Z _ step
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at g
  have r := rareSum no hd D sz (t^3)
  have bound : 2*totalCost d*t^7 < mass c S D :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold threshold;omega)) tiny
  have p : 0 < Z.card := Nat.zero_lt_of_lt wide
  linarith only [g,r,Nat.mul_le_mul_right (mass c S D) wide.le,
    Nat.mul_lt_mul_of_pos_left bound p]

end Rainbow.Hinge.Match
