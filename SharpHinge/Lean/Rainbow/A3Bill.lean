import Rainbow.A3Edge

/-! Summing lists at the two endpoints and averaging over the large rows. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a t r s : ℕ}

def rareBill (c : V → V → C) (S : Finset V) (D : Finset C) (d a : ℕ) (z x y : V) :=
  rare c S d a z x ∧ dotD c D x y

theorem rareSum (bad : Absent c d) (hd : 3 ≤ d) (D : Finset C) (sz : Z ⊆ S) (a : ℕ) :
    (∑ z ∈ Z, vol S (rareBill c S D d a z)) ≤ a * mass c S D := by
  have few (x : V) : count Z (fun z => rare c S d a z x) ≤ a :=
    (card_le_card (show sel Z (fun z => rare c S d a z x) ⊆
      sel S (fun z => Incoming c S a univ z x ∧ c x z ∈ ink c d x) from
      fun _ p => mem_sel.mpr ⟨sz (mem_sel.mp p).1,(mem_sel.mp p).2⟩)).trans
      (payInk bad hd x)
  rw [← volMass]
  unfold vol
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  have eq (z : V) : count S (rareBill c S D d a z x) =
      if rare c S d a z x then count S (dotD c D x) else 0 := by
    change count S (fun y => rare c S d a z x ∧ dotD c D x y) = _
    by_cases p : rare c S d a z x <;> simp [p,count,sel]
  simp_rw [eq]
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (few x)

theorem combine (K : Caps c S D a A) (E : V → V → Prop) (L : V → Finset C)
    (len : ∀ x, (L x).card ≤ q) (ss : a ≤ s*s)
    (one : ∀ x ∈ S, ∀ y ∈ S, dotD c D x y → ¬ E x y → ¬ E y x → c x y ∈ L x) :
    mass c S D ≤ 2*vol S E + 3*S.card*q*s := by
  let R (x y : V) := x ≠ y ∧ c x y ∈ D ∧ c x y ∈ L x ∧ c x y ∈ L y
  have cost : vol S R ≤ 3*S.card*q*s := both Subset.rfl L K.small (fun x _ => len x) ss
  have u : vol S (dotD c D) ≤ vol S (fun x y => E x y ∨ E y x) + vol S R := by
    apply volAdd
    intro x sx y sy e
    apply or_iff_not_imp_left.mpr
    intro n
    obtain ⟨l,r⟩ := not_or.mp n
    exact ⟨e.1,e.2,one _ sx _ sy e l r,by rw [K.sym];exact one _ sy _ sx (swapD K e) r l⟩
  have v : vol S (fun x y => E x y ∨ E y x) ≤ vol S E + vol S (fun x y => E y x) :=
    volAdd (fun _ _ _ _ h => h)
  rw [volFlip S E] at v
  rw [← volMass,two_mul]
  exact u.trans (Nat.add_le_add v cost)

noncomputable def zoneConst (d : ℕ) := 20*d+16+mult d

noncomputable def feeConst (d : ℕ) :=
  2*(zoneConst d * (factor (d+1)+1) + 2*d + 2*lengthLocal d) +
  3*d + 3*lengthLocal d

set_option maxHeartbeats 900000 in
theorem oneBill (H : Caps c S B (t^5) (t^7)) (K : Caps c S D (t^4) (t^7))
    (bad : Absent c d) (hd : 3 ≤ d) (pt : 1 ≤ t) (size : S.card = t^6)
    (u : Band c S B d (t^4) (4*t^4) h z W) :
    mass c S D ≤ 2*vol S (rareBill c S D d (t^4) z) + feeConst d*t^9 := by
  obtain ⟨P⟩ := lockExists c d
  let J := hotList P S (t^5)
  let L := localList P W h z
  let T := zone c S W d (t^5) z h
  let R := rareBill c S D d (t^4) z
  let U (x y : V) := x ∈ T ∧ expend c D d x y
  let V₁ := Debt c S (t^5) J
  let V₂ := Debt c S (t^4) L
  let E (x y : V) := R x y ∨ U x y ∨ V₁ x y ∨ V₂ x y
  have p : 1 ≤ t^5 := one_le_pow₀ pt
  have sq : t^7 ≤ t^4*t^4 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ pt (by decide)
  have ab : t^4 ≤ t^5 := pow_le_pow_right₀ pt (by decide)
  have w : (pool c S d).card ≤ t*t^5 := by
    apply le_trans (card_le_card (show pool c S d ⊆ S from fun _ a => (mem_sel.mp a).1))
    rw [size]
    exact le_of_eq (by ring)
  have j : ∀ x, (J x).card ≤ t*d := popSize P w p
  have l : ∀ x, (L x).card ≤ lengthLocal d := lenLocal P u bad hd
  have len (x) : (J x ∪ L x).card ≤ t*d + lengthLocal d :=
    (card_union_le _ _).trans (Nat.add_le_add (j x) (l x))
  have goal : mass c S D ≤ 2*vol S E + 3*S.card*(t*d+lengthLocal d)*t^2 := by
    apply combine K E (fun x => J x ∪ L x) len (le_of_eq (by ring))
    intro x sx y sy e nx ny
    have a : ¬ U x y := fun g => nx (.inr (.inl g))
    have b : ¬ U y x := fun g => ny (.inr (.inl g))
    have r : ¬ rare c S d (t^4) z y := fun g => ny (.inl ⟨g,swapD K e⟩)
    exact (oneEnd P H K bad hd ab u sx sy e a b r).resolve_right
      (fun g => nx (.inr (.inr g)))
  have rel : S.card*t^4 ≤ t^5*t^5 := by rw [size]; exact le_of_eq (by ring)
  have dim : T.card ≤ zoneConst d*t^5 := by
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (troubleBound K bad hd p sq rel) (alignedSize H u))
    unfold zoneConst
    exact le_of_eq (by ring)
  have st : T ⊆ S := fun _ e => (mem_union.mp e).elim
    (fun a => (mem_sel.mp a).1) (fun a => (mem_sel.mp a).1)
  have bill : vol S U ≤ zoneConst d*t^5*((factor (d+1)+1)*t^4) :=
    (expendTotal K bad hd T st).trans (Nat.mul_le_mul_right _ dim)
  have f : vol S V₁ ≤ S.card*(t*d*(2*t^2)) := debtBound K j p (le_of_eq (by ring))
  have g : vol S V₂ ≤ S.card*(lengthLocal d*(2*t^3)) :=
    debtBound K l u.pos (le_of_eq (by ring))
  have e : vol S E ≤ vol S R + vol S (fun x y => U x y ∨ V₁ x y ∨ V₂ x y) :=
    volAdd (fun _ _ _ _ m => m)
  have e' : vol S (fun x y => U x y ∨ V₁ x y ∨ V₂ x y) ≤
      vol S U + vol S (fun x y => V₁ x y ∨ V₂ x y) :=
    volAdd (fun _ _ _ _ m => m)
  have e'' : vol S (fun x y => V₁ x y ∨ V₂ x y) ≤ vol S V₁ + vol S V₂ :=
    volAdd (fun _ _ _ _ m => m)
  rw [size] at goal f g
  change mass c S D ≤ 2*vol S R + feeConst d*t^9
  unfold feeConst
  linarith only [goal,e,e',e'',bill,f,g,Nat.mul_le_mul_left (lengthLocal d)
    (show t^8 ≤ t^9 from pow_le_pow_right₀ pt (by decide))]

theorem twoBills (H : Caps c S B (t^5) (t^7)) (K : Caps c S D (t^4) (t^7))
    (bad : Absent c d) (hd : 3 ≤ d) (pt : 1 ≤ t) (size : S.card = t^6)
    (sz : Z ⊆ S) (many : 4*t^4 < Z.card)
    (bands : ∀ z ∈ Z, ∃ W h, Band c S B d (t^4) (4*t^4) h z W) :
    mass c S D ≤ 2*feeConst d*t^9 := by
  have step (z) (hz : z ∈ Z) :
      mass c S D ≤ 2*vol S (rareBill c S D d (t^4) z) + feeConst d*t^9 := by
    obtain ⟨_,_,u⟩ := bands z hz
    exact oneBill H K bad hd pt size u
  have e := below Z _ step
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at e
  have cap := rareSum bad hd D sz (t^4)
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt many)
  linarith only [e,cap,Nat.mul_le_mul_right (mass c S D) many.le]

end Rainbow.Hinge.A3
