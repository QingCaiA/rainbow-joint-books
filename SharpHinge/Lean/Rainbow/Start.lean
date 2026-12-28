import Rainbow.TwoEmbed
import Rainbow.Separate

namespace Rainbow.Hinge
open Finset Canopy Defect
variable {V W C : Type*} [DecidableEq W] {c : V → V → C} {d : ℕ} {x y z w : V}
  {b j a t i u : W} {G : W → W → Prop} {S T L P : Finset W}

def Draw (c : V → V → C) (d : ℕ) (x y z : V) (G : W → W → Prop)
    (b j a : W) (S T : Finset W) :=
  b ∈ S ∧ j ∈ S ∧ a ∈ S ∧ T ⊆ S ∧ ∃ f, Fit c G S f ∧ f b = x ∧ f j = y ∧ f a = z ∧
    ∀ v ∈ T, Deep c d z (d-S.card) (f v)

set_option maxHeartbeats 1200000 in
theorem start [Fintype C] (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Seed c d x y z w)
    (bj : b ≠ j) (ba : b ≠ a) (ja : j ≠ a) (tb : t ≠ b) (tj : t ≠ j) (ta : t ≠ a)
    (ab : ¬ G a b) (bt : ¬ G b t) :
    Draw c d x y z G b j a {b,j,a,t} {t} := by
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
  refine ⟨by simp,by simp,by simp,by simp,f,⟨?_,?_⟩,fb,fj,fa,?_⟩
  · intro l hl r hr
    have xy := h.book.1
    have xz := h.xz
    have xw := h.xw
    have zy := h.zy
    have yw := h.yw
    have zw := neDeep h.cone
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
  rw [mem_singleton.mp hv,ft]
  exact reduceDeep (Nat.sub_le ..) h.cone

end Rainbow.Hinge
