import Rainbow.Contrast
import Rainbow.BookCap
namespace Rainbow.Hinge.Nine
open Filter Finset Overlap
open Overlap.Example (V X)

noncomputable def subBook (v : Book.Node 3) : V :=
  v.elim 7 (fun u => u.elim 8 (fun i => ⟨3+i.val,by omega⟩))

theorem contains {U K : Type*} {c : U → U → K} (g : Graph.Copy c X C) :
    Graph.Copy c univ (Book.adj 3) := by
  obtain ⟨f,inj,rain⟩ := g
  have sub : ∀ i, subBook i ∈ X := by decide
  have one : ∀ i j, subBook i = subBook j → i = j := by decide
  have edge : ∀ i j, Book.adj 3 i j → C (subBook i) (subBook j) := by
    unfold Book.adj Book.arc
    decide
  refine ⟨f ∘ subBook,fun i _ j _ eq => one _ _ (inj (sub i) (sub j) eq),?_⟩
  intro i _ j _ e r _ s _ h eq
  rcases rain _ (sub i) _ (sub j) (edge i j e) _ (sub r) _ (sub s) (edge r s h) eq with a|a
  · exact .inl ⟨one _ _ a.1,one _ _ a.2⟩
  exact .inr ⟨one _ _ a.1,one _ _ a.2⟩

theorem bounds :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X C k n} N ∧
        jointRate k < (L:ℝ)*N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  obtain ⟨L,pos,h⟩ := caseC.1
  refine ⟨L,pos,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk pk
  obtain ⟨N,m,low,_⟩ := hk
  have up : Graph.Universal X C k ⌈12288*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨sc,e⟩,_,free⟩ := Book.all_books (n:=n) pk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) hw
    exact ⟨c,sc,e,fun cp => free 3 le_rfl (contains cp)⟩
  have big : 1 ≤ cubeScale k := Real.one_le_rpow (by exact_mod_cast pk) (by norm_num)
  have hn : (N:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (m.2 up)
  have u := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  exact ⟨N,m,low,by linarith only [hn,u,big]⟩

end Rainbow.Hinge.Nine
