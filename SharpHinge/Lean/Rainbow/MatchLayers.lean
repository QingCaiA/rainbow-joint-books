import Rainbow.MatchLocal

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

noncomputable def width (d : ℕ) := 8*(20*d+13)
noncomputable def short (d : ℕ) := 2*width d*d
noncomputable def remCost (d : ℕ) := width d*(factor (d+1)+1)
noncomputable def levy (d : ℕ) := 64*width d*short d

/- A telescoping estimate adapted from the Gem layers argument. -/
private lemma accumulate (u v b A d e K : ℕ)
    (hp : 0 < b) (h : 4*v ≤ u) (h' : b ≤ u)
    (old : b*(v+b)*e ≤ v*K*A) (inc : 8*u*d ≤ K*A) :
    b*(u+b)*(d+e) ≤ u*K*A := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v+b by omega)
  have a : (v+b)*(u+b)*d ≤ (u-v)*K*A := by
    calc
      _ ≤ (2*u)*(2*u)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (u-v)*(8*u*d) := by
        have : u ≤ 2*(u-v) := by omega
        linarith only [Nat.mul_le_mul_right (u*d) this]
      _ ≤ _ := by rw [mul_assoc (u-v) K]; exact Nat.mul_le_mul_left _ inc
  have eq : (u-v)+v = u := Nat.sub_add_cancel (by omega)
  linarith only [Nat.mul_le_mul_left b a,Nat.mul_le_mul_left (u+b) old,
    congrArg (fun z : ℕ => z*b*K*A) eq]

set_option maxHeartbeats 1800000 in
lemma layers (P : Locks c d) (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (cap : S.card ≤ A) (ab : a ≤ b)
    (O : V → Prop) (sub : T ⊆ pool c S d)
    (ok : ∀ y ∈ T, count S (twin c d y) ≤ b)
    (few : ∀ x ∈ S, O x → count T (fun y => Deep c d x 1 y) ≤ (factor (d+1)+1)*b) :
    ∃ U ⊆ T, U.card ≤ remCost d*b ∧ ∃ (L : V → Finset C) (q : ℕ) (E : V → V → Prop),
      q^2*b ≤ 4*(short d)^2*T.card ∧ (∀ x, (L x).card ≤ q) ∧
      b*(T.card+b)*vol S E ≤ T.card*levy d*(A*S.card) ∧
      ∀ x ∈ S, O x → ∀ y ∈ T, y ∉ U → dotD c D x y → ¬ E x y → c x y ∈ L x := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ remCost d*b
    · exact ⟨T,Subset.rfl,sm,fun _ => ∅,0,fun _ _ => False,by simp,by simp,
        by simp [vol,count,sel],fun _ _ _ _ p n => (n p).elim⟩
    let M := width d
    let l := T.card/M
    have pm : 1 ≤ M := by unfold M width;omega
    have low : (factor (d+1)+1)*b ≤ l := by
      apply (Nat.le_div_iff_mul_le pm).mpr
      unfold remCost at sm
      apply le_trans _ (le_of_not_ge sm)
      unfold M; exact le_of_eq (by ring)
    have bl : b ≤ l := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans low
    have pb := K.pos.trans ab
    have pl := pb.trans bl
    have lo : M*l ≤ T.card := Nat.mul_div_le _ _
    have ls : l ≤ T.card := Nat.div_le_self _ _
    have hi : T.card ≤ 2*M*l := by
      have n : T.card < T.card/M*M+M := Nat.lt_div_mul_add pm
      rw [mul_comm (T.card/M)] at n
      change T.card < M*l+M at n
      linarith only [n,Nat.le_mul_of_pos_right M pl]
    have st : T ⊆ S := fun _ e => (mem_sel.mp (sub e)).1
    let R := sel T fun y => ¬ ∃ i, Star c T l y i
    have sr : R ⊆ T := fun _ p => (mem_sel.mp p).1
    have half : 4*R.card ≤ T.card := by
      have h := thinLocal K bad hd pl (sr.trans sub) sr
        (fun y p => (ok y (sr p)).trans bl) (fun _ p => (mem_sel.mp p).2)
      unfold M width at lo
      linarith only [lo,h,Nat.zero_le (d*l),Nat.zero_le l]
    have tp := lt_of_lt_of_le pl ls
    have fin : R ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨sr,fun g => by rw [g] at half;omega⟩
    obtain ⟨U,su,small,L,q,E,qb,lc,cost,hit⟩ := ih R fin (sr.trans sub)
      (fun _ p => ok _ (sr p)) (fun x sx ox =>
        (card_le_card (filter_subset_filter _ sr)).trans (few x sx ox))
    let J := fun x => popular T (P.L x) l
    have jc (x) : (J x).card ≤ short d := popSize P hi pl x
    let V₀ := Debt c S l J
    let E' := fun x y => V₀ x y ∨ E x y
    refine ⟨U,su.trans sr,small,fun x => J x ∪ L x,short d+q,E',?_,?_,?_,?_⟩
    · have hu : (short d+q)^2*b ≤ 2*(short d)^2*b + 2*q^2*b := by
        have e : (short d+q)^2 ≤ 2*(short d)^2+2*q^2 := by
          have z := sq_nonneg ((short d:ℤ)-q)
          exact_mod_cast (show ((short d:ℤ)+q)^2 ≤ 2*(short d:ℤ)^2+2*(q:ℤ)^2 by linarith)
        linarith only [Nat.mul_le_mul_right b e]
      linarith only [hu,qb,Nat.mul_le_mul_left ((short d)^2) half,
        Nat.mul_le_mul_left ((short d)^2) (bl.trans ls)]
    · exact fun x => (card_union_le _ _).trans (Nat.add_le_add (jc x) (lc x))
    · let s := 2*A/l+1
      have enough : 2*A ≤ l*s := by
        have h0 : 2*A < 2*A/l*l+l := Nat.lt_div_mul_add pl
        unfold s
        rw [mul_add,mul_one,mul_comm l]
        exact h0.le
      have cheap : l*s ≤ 3*A := by
        unfold s
        rw [mul_add,mul_one]
        have := Nat.mul_div_le (2*A) l
        have := ls.trans ((card_le_card st).trans cap)
        omega
      have inc : 8*T.card*vol S V₀ ≤ levy d*(A*S.card) := by
        have bd : vol S V₀ ≤ S.card*(short d*s) := debtBound K jc pl enough
        apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hi) bd)
        unfold levy
        change 8*(2*M*l)*(S.card*(short d*s)) ≤ 64*M*short d*(A*S.card)
        linarith only [Nat.mul_le_mul_left (M*short d*S.card) cheap,
          Nat.zero_le (M*short d*A*S.card)]
      have ev : vol S E' ≤ vol S V₀ + vol S E := volAdd (fun _ _ _ _ h => h)
      exact (Nat.mul_le_mul_left _ ev).trans (accumulate _ _ _ _ _ _ _ pb half (bl.trans ls) cost inc)
    intro x sx ox y ty nu e n
    by_cases m : y ∈ R
    · exact mem_union_right _ (hit x sx ox y m nu e (fun r => n (.inr r)))
    have star : ∃ i, Star c T l y i := of_not_not (fun g => m (mem_sel.mpr ⟨ty,g⟩))
    exact mem_union_left _ ((starEntry P K st ((few x sx ox).trans low) (ab.trans bl)
      (st ty) star e).resolve_right (fun f => n (.inl f)))

end Rainbow.Hinge.Match
