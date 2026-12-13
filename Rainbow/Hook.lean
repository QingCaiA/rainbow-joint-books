import Rainbow.Assembly
namespace Rainbow.Hinge
open Finset Canopy Defect
variable {V W C : Type*} [DecidableEq W] {c : V → V → C} {d : ℕ} {x y z w : V}
  {b j a t i u : W} {G : W → W → Prop} {S T L P : Finset W}

structure Hook (c : V → V → C) (d : ℕ) (x y z w : V) : Prop where
  book : Deep c d x d y
  cone : z ≠ w
  xz : x ≠ z
  xw : x ≠ w
  zy : z ≠ y
  yw : y ≠ w
  diff : c x y ≠ c z y
  one : c z w ≠ c x y
  two : c z w ≠ c z y
  three : c y w ≠ c x y
  four : c y w ≠ c z y
  five : c z w ≠ c y w

theorem toHook [Fintype C] (hd : 3 ≤ d) (h : Seed c d x y z w) :
    ∃ X Z U, Hook c d X y Z U := by
  classical
  rcases h.choice with l|l
  · exact ⟨x,z,w,l,neDeep h.cone,h.xz,h.xw,h.zy,h.yw,h.diff,h.one,h.two,h.three,h.four,h.five⟩
  obtain ⟨v,n,yv,dif,r,s⟩ := h.book.2 {c z y,c x y,c x z}
    (by have u := card_insert_le (c z y) {c x y,c x z}
        have g := card_insert_le (c x y) {c x z}
        rw [card_singleton] at g
        omega)
  simp only [mem_insert,mem_singleton,not_or] at r s
  exact ⟨z,x,v,l,n,h.xz.symm,fun eq => r.2.2 (by rw [eq]),h.book.1,yv,h.diff.symm,
    r.1,r.2.1,s.1,s.2.1,dif⟩

set_option maxHeartbeats 1200000 in
theorem hookStart [Fintype C] (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Hook c d x y z w)
    (bj : b ≠ j) (ba : b ≠ a) (ja : j ≠ a) (tb : t ≠ b) (tj : t ≠ j) (ta : t ≠ a)
    (ab : ¬ G a b) (bt : ¬ G b t) :
    Draw c d z y x G a j b {b,j,a,t} {j} := by
  classical
  let f (v : W) := if v=b then x else if v=j then y else if v=a then z else w
  have fb : f b = x := by simp [f]
  have fj : f j = y := by simp [f,bj.symm]
  have fa : f a = z := by simp [f,ba.symm,ja.symm]
  have ft : f t = w := by simp [f,tb,tj,ta]
  let S : Finset W := {b,j,a,t}
  have edge (v) (hv : v ∈ S) (u) (hu : u ∈ S) (e : G v u) :
      (v=b ∧ u=j) ∨ (u=b ∧ v=j) ∨ (v=a ∧ u=j) ∨ (u=a ∧ v=j) ∨
      (v=a ∧ u=t) ∨ (u=a ∧ v=t) ∨ (v=j ∧ u=t) ∨ (u=j ∧ v=t) := by
    simp only [S,mem_insert,mem_singleton] at hv hu
    have e' := sym _ _ e
    rcases hv with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl <;>
      first | exact (loop _ e).elim | exact (ab e).elim | exact (ab e').elim |
        exact (bt e).elim | exact (bt e').elim | simp
  refine ⟨by simp,by simp,by simp,by simp,f,⟨?_,?_⟩,fa,fj,fb,?_⟩
  · intro l hl r hr
    have xy := neDeep h.book
    have xz := h.xz
    have xw := h.xw
    have zy := h.zy
    have yw := h.yw
    have zw := h.cone
    simp only [mem_coe,mem_insert,mem_singleton] at hl hr
    rcases hl with rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl <;>
      simp [fb,fj,fa,ft,xy,xy.symm,xz,xz.symm,xw,xw.symm,zy,zy.symm,yw,yw.symm,zw,zw.symm]
  · intro v hv u hu e r hr s hs g
    have diff := h.diff
    have p := h.one
    have q := h.two
    have l := h.three
    have m := h.four
    have n := h.five
    rcases edge _ hv _ hu e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases edge _ hr _ hs g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [fb,fj,fa,ft,sc y x,sc y z,sc w z,sc w y,diff,diff.symm,p,p.symm,q,q.symm,
        l,l.symm,m,m.symm,n,n.symm]
  intro v hv
  rw [mem_singleton.mp hv,fj]
  exact reduceDeep (Nat.sub_le ..) h.book


variable [Fintype C]
open Graph
theorem hookDraw (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Hook c d x y z w)
    (bj : b ≠ j) (ba : b ≠ a) (ja : j ≠ a) (ab : ¬ G a b) (bj0 : ¬ G b j)
    (free : ∀ u ∈ L, u ≠ b ∧ u ≠ j ∧ u ≠ a ∧ (u ≠ t → ¬ G j u ∧ ¬ G a u))
    (tree : Leaves G L) (tl : t ∈ L)
    (sz : (insert b (insert j (insert a L))).card^2 ≤ d) :
    Draw c d z y x G a t b (insert b (insert j (insert a L))) L := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases ex : ∃ u ∈ L, u ≠ t
    · obtain ⟨u,hu,ne,one⟩ := spare_leaf sym loop tree ex
      let T := L.erase u
      let S := insert b (insert j (insert a T))
      obtain ⟨ub,uj,ua,guard⟩ := free u hu
      obtain ⟨no,no2⟩ := guard ne
      have eq : insert u S = insert b (insert j (insert a L)) := by
        unfold S T
        rw [insert_comm u b,insert_comm u j,insert_comm u a,insert_erase hu]
      have st : T ⊆ L := erase_subset ..
      have tt : t ∈ T := mem_erase.mpr ⟨ne.symm,tl⟩
      rw [← eq] at sz ⊢
      have old : Draw c d z y x G a t b S T := ih T (erase_ssubset hu)
        (fun v hv => free _ (st hv)) (fun _ g => tree _ (g.trans st)) tt
        ((Nat.pow_le_pow_left (card_le_card (subset_insert ..)) _).trans sz)
      refine addStep sc sym loop old (by simp [S,T,ub,uj,ua]) sz (.inr ⟨(insert_erase hu).symm,?_⟩) (fun eq => (not_mem_erase u L (Eq.mp (congrArg (fun R : Finset W => u ∈ R) eq) hu)).elim)
      have cases' (v) (hv : v ∈ S) (g : G v u) : v = b ∨ v ∈ T := by
        simp only [S,mem_insert] at hv
        rcases hv with rfl|rfl|m
        · exact .inl rfl
        · exact (no g).elim
        rcases m with rfl|m
        · exact (no2 g).elim
        exact .inr m
      by_cases meet : ∃ v ∈ T, G v u
      · obtain ⟨v,hv,g⟩ := meet
        exact ⟨v,hv,fun i hi e => (cases' _ hi e).imp_right
          (fun it => one _ (st it) _ (st hv) (sym _ _ e) (sym _ _ g))⟩
      exact ⟨t,tt,fun v hv g => .inl ((cases' _ hv g).resolve_right fun l => meet ⟨v,l,g⟩)⟩
    have eq : L = {t} := Subset.antisymm
      (fun u hu => mem_singleton.mpr (of_not_not (fun e => ex ⟨u,hu,e⟩))) (singleton_subset_iff.mpr tl)
    obtain ⟨tb,tj,ta,_⟩ := free _ tl
    rw [eq]
    rw [show ({b,j,a,t} : Finset W) = {b,t,a,j} by ext; simp only [mem_insert,mem_singleton];tauto]
    exact hookStart sc sym loop h tb.symm ba ta bj.symm tj.symm ja ab bj0

end Rainbow.Hinge
