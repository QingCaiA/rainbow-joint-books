import Rainbow.MatchRows

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

set_option maxHeartbeats 1200000 in
theorem middle (H : Caps c S B b (a*a)) (bad : Absent c d) (hd : 3 ≤ d)
    (si : I ⊆ S) (lo : ∀ x ∈ I, 1000*a ≤ (rows c S B d (4*a) x).card)
    (hi : ∀ x ∈ I, (rows c S B d (4*a) x).card ≤ q*b) :
    (∑ x ∈ I, (rows c S B d (4*a) x).card) ≤ 4*(q+1)*b*b := by
  let R := rows c S B d (4*a)
  let P := ∑ x ∈ I, (R x).card
  let L := b*(q*b)+b*b+I.card*(2*(4*a))
  let F := fun z x => ∑ w ∈ R z, count (R x) (Miss c z x w)
  have one (z) (_ : z ∈ I) : (∑ x ∈ I, F z x) ≤ (R z).card*L := by
    unfold F
    rw [sum_comm]
    exact times (R z) L (fun _ p => acrossRows H bad hd si p hi)
  have l : (∑ z ∈ I, ∑ x ∈ I, F z x) ≤ P*L := by
    unfold P
    rw [sum_mul]
    exact sum_le_sum one
  have r : (∑ z ∈ I, ∑ x ∈ I, F x z) ≤ P*L := by rw [sum_comm];exact l
  have box (z x) : (R z).card * (R x).card ≤ F z x + F x z + 6*a*((R z).card+(R x).card) :=
    denseBox H bad (z:=z) (x:=x) (m:=4*a) Subset.rfl Subset.rfl
  have cost : P*P ≤ P*L+P*L+6*a*(P*I.card+I.card*P) := by
    have g := sum_le_sum (s:=I) (fun z _ => sum_le_sum (s:=I) (fun x _ => box z x))
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← sum_mul] at g
    unfold P at *
    linarith only [g,l,r]
  have few : I.card*(1000*a) ≤ P := below I _ lo
  change P ≤ _
  by_cases hp : P=0
  · omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P by omega)
  unfold L at cost
  linarith only [cost,Nat.mul_le_mul_left P few,Nat.zero_le (P*I.card*a)]

noncomputable def full (c : V → V → C) (S : Finset V) (B : Finset C) (d a b : ℕ) :=
  sel S (fun z => mult d * b < (rows c S B d (4*a) z).card)

noncomputable def first (d : ℕ) := 10000*(errorFactor d + mult d + 1)

set_option maxHeartbeats 1300000 in
lemma many (H : Caps c S B (t^4) (t^6)) (bad : Absent c d) (hd : 3 ≤ d)
    (pt : 4 ≤ t) (size : S.card=t^5) (big : first d*t^8 < mass c S B) :
    4*t^3 < (full c S B d (t^3) (t^4)).card := by
  by_contra! few
  let R := rows c S B d (4*t^3)
  let Z := full c S B d (t^3) (t^4)
  let I := sel S (fun x => 1000*t^3 ≤ (R x).card ∧ (R x).card ≤ mult d*t^4)
  have zsub : Z ⊆ S := fun _ e => (mem_sel.mp e).1
  have isub : I ⊆ S := fun _ e => (mem_sel.mp e).1
  have cap : Caps c S B (t^4) (t^3*t^3) := by rw [← pow_add];exact H
  have mid : (∑ x ∈ I, (R x).card) ≤ 4*(mult d+1)*t^4*t^4 :=
    middle cap bad hd isub (fun _ e => (mem_sel.mp e).2.1) (fun _ e => (mem_sel.mp e).2.2)
  have cost (x) (sx : x ∈ S) : (R x).card ≤
      1000*t^3 + (if x ∈ I then (R x).card else 0) + (if x ∈ Z then S.card else 0) := by
    have small : (R x).card ≤ S.card := card_le_card (filter_subset _ _)
    by_cases u : x ∈ I
    · rw [if_pos u];omega
    by_cases v : x ∈ Z
    · rw [if_pos v];omega
    have l : (R x).card ≤ mult d*t^4 := le_of_not_gt (fun p => v (mem_sel.mpr ⟨sx,p⟩))
    have s : (R x).card < 1000*t^3 := lt_of_not_ge (fun p => u (mem_sel.mpr ⟨sx,p,l⟩))
    omega
  have e := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr isub,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr zsub,sum_const,smul_eq_mul,
    sum_const,smul_eq_mul,size] at e
  have m : 1 ≤ 4*t^3 := by change 0 < 4*t^3; positivity
  have hs : 8*t^6 ≤ 4*t^3*(4*t^3) := by linarith only [Nat.zero_le (t^6)]
  have hm : S.card*(2*t^4) ≤ t^3*(4*t^3)*(4*t^3) := by rw [size];linarith only [Nat.zero_le (t^9)]
  have eq := sharpCoverage H bad hd hs m hm
  rw [size] at eq
  change Z.card ≤ _ at few
  unfold R at e mid
  unfold first at big
  have f : factor (d+1) ≤ errorFactor d := by unfold errorFactor;omega
  linarith only [e,mid,eq,big,Nat.mul_le_mul_right (t^5) few,Nat.mul_le_mul_right (t^8) f,
    Nat.zero_le (mult d*t^8),Nat.zero_le (errorFactor d*t^8),Nat.zero_le (t^8)]

lemma band (pt : 4 ≤ t) (e : z ∈ full c S B d (t^3) (t^4)) :
    ∃ W h, Band c S B d (t^3) (t^4) h z W := by
  let W := rows c S B d (t^4) z
  let l := 32*(d+1)
  let h := W.card/l
  have eq : mult d = 2*l := by unfold mult l;ring
  have pl : 0 < l := by unfold l; positivity
  have ok : 4*t^3 ≤ t^4 := by linarith only [Nat.mul_le_mul_right (t^3) pt]
  have large : mult d * t^4 < W.card := by
    apply lt_of_lt_of_le (mem_sel.mp e).2
    apply card_le_card
    intro v p
    obtain ⟨sv,cold,deep,⟨ne,low⟩,i⟩ := mem_sel.mp p
    exact mem_sel.mpr ⟨sv,cold,deep,⟨ne,low.trans ok⟩,i⟩
  have lo : t^4 ≤ h := by
    apply (Nat.le_div_iff_mul_le pl).mpr
    rw [eq] at large
    linarith only [large,Nat.zero_le (l*t^4)]
  have ph : 1 ≤ h := (one_le_pow₀ (by omega : 1 ≤ t)).trans lo
  refine ⟨W,h,rfl,by omega,lo,one_le_pow₀ (by omega),?_,?_⟩
  · exact Nat.mul_div_le W.card l
  have f : W.card < (h+1)*l := (Nat.div_lt_iff_lt_mul pl).mp (Nat.lt_succ_self h)
  rw [eq]
  linarith only [f,Nat.mul_le_mul_right l ph]

end Rainbow.Hinge.Match
