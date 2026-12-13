import P13.CrossingCut
/-! Identify and graft a whole crossing piece by its two exact literal offsets. -/
namespace P13.Crossing

/-- Recover all three literal pieces of a graftable cut from its
two offsets and a full piece between them. The residual words
are determined by the fixed neighbor words and the offsets. -/
theorem split_by_neighbors {A : Type*} (U L P R V pre body post : List A)
    (he : pre++body++post=U++L++P++R++V)
    (hUL : U.length≤pre.length) (hL : pre.length≤U.length+L.length)
    (hR : U.length+L.length+P.length≤pre.length+body.length)
    (hRV : pre.length+body.length≤U.length+L.length+P.length+R.length) :
    let i := pre.length-U.length
    let j := pre.length+body.length-(U.length+L.length+P.length)
    pre=U++L.take i ∧ body=L.drop i++P++R.take j ∧ post=R.drop j++V := by
  dsimp only
  let i := pre.length-U.length
  let j := pre.length+body.length-(U.length+L.length+P.length)
  have hi : i≤L.length := by dsimp [i]; omega
  have hj : j≤R.length := by dsimp [j]; omega
  have hpl : (U++L.take i).length=pre.length := by
    rw [List.length_append,List.length_take,Nat.min_eq_left hi]
    dsimp only [i]; omega
  have hbl : (L.drop i++P++R.take j).length=body.length := by
    simp only [List.length_append,List.length_drop,List.length_take,Nat.min_eq_left hj]
    dsimp only [i,j]; omega
  have hc : (U++L.take i)++(L.drop i++P++R.take j)++(R.drop j++V) =
      U++L++P++R++V := by
    calc
      _ = U++(L.take i++L.drop i)++P++(R.take j++R.drop j)++V := by simp only [List.append_assoc]
      _ = _ := by rw [List.take_append_drop,List.take_append_drop]
  have h := he.trans hc.symm
  rw [List.append_assoc pre, List.append_assoc (U++L.take i)] at h
  obtain ⟨h1,h2⟩ := List.append_inj h hpl.symm
  obtain ⟨h3,h4⟩ := List.append_inj h2 hbl.symm
  exact ⟨h1,h3,h4⟩


open P11.FixedTyping P11.FixedTyping.BinaryCFG
variable {A N : Type*} {G : BinaryCFG N A}

structure Layout (A : Type*) where
  before : List A
  left : List A
  inside : List A
  right : List A
  after : List A

def Layout.word (x : Layout A) := x.before++x.left++x.inside++x.right++x.after

structure Cut (G : BinaryCFG N A) (x : Layout A) (Λ : ℕ) where
  root : N
  initial : root∈G.initial
  label : N
  focus : Parse G label
  ctx : ParseContext G label root
  leftOffset : Fin (Λ+1)
  rightOffset : Fin (Λ+1)
  prefix_eq : ctx.prefixWord=x.before++x.left.take leftOffset.val
  focus_eq : focus.yield=x.left.drop leftOffset.val++x.inside++x.right.take rightOffset.val
  suffix_eq : ctx.suffixWord=x.right.drop rightOffset.val++x.after

theorem cut_from_bounds (x : Layout A) {Λ : ℕ} {root label : N}
    (hRoot : root∈G.initial) (q : Parse G label) (C : ParseContext G label root)
    (hW : C.prefixWord++q.yield++C.suffixWord=x.word) (hLen : x.word.length≤Λ)
    (hUL : x.before.length≤C.prefixWord.length)
    (hL : C.prefixWord.length≤x.before.length+x.left.length)
    (hR : x.before.length+x.left.length+x.inside.length≤C.prefixWord.length+q.yield.length)
    (hRV : C.prefixWord.length+q.yield.length≤x.before.length+x.left.length+x.inside.length+x.right.length) :
    Nonempty (Cut G x Λ) := by
  have hB := split_by_neighbors x.before x.left x.inside x.right x.after
    C.prefixWord q.yield C.suffixWord hW hUL hL hR hRV
  have hSize := hLen
  simp only [Layout.word,List.length_append] at hSize
  exact ⟨⟨root,hRoot,label,q,C,⟨_,by omega⟩,⟨_,by omega⟩,hB.1,hB.2.1,hB.2.2⟩⟩

private theorem cast_yield {n n' : N} (h : n=n') (q : Parse G n') :
    (h.symm ▸ q : Parse G n).yield=q.yield := by cases h; rfl

/-- Equal labels and offsets, with the same literal neighbors,
allow exactly one whole piece to be exchanged. -/
theorem Cut.graft {x y : Layout A} {Λ : ℕ} (a : Cut G x Λ) (b : Cut G y Λ)
    (hlabel : a.label=b.label) (hl : a.leftOffset=b.leftOffset) (hr : a.rightOffset=b.rightOffset)
    (hleft : x.left=y.left) (hright : x.right=y.right) :
    FreeMonoid.ofList (x.before++x.left++y.inside++x.right++x.after)∈G.lang := by
  let donor : Parse G a.label := hlabel.symm ▸ b.focus
  have hD : donor.yield=b.focus.yield := cast_yield hlabel b.focus
  have hL := a.ctx.plug_mem_lang a.initial donor
  rw [a.prefix_eq,hD,b.focus_eq,a.suffix_eq,←hl,←hr,←hleft,←hright] at hL
  rw [←FreeMonoid.ofList_append,←FreeMonoid.ofList_append] at hL
  have hWord : (x.before++x.left.take a.leftOffset.val)++
      (x.left.drop a.leftOffset.val++y.inside++x.right.take a.rightOffset.val)++
      (x.right.drop a.rightOffset.val++x.after) =
        x.before++x.left++y.inside++x.right++x.after := by
    calc
      _ = x.before++(x.left.take a.leftOffset.val++x.left.drop a.leftOffset.val)++
          y.inside++(x.right.take a.rightOffset.val++x.right.drop a.rightOffset.val)++x.after := by
            simp only [List.append_assoc]
      _ = _ := by rw [List.take_append_drop,List.take_append_drop]
  rwa [hWord] at hL

/-- A contiguous interval meeting exactly two of four ordered
marks must meet one of the three consecutive pairs. The strict
bounds are on starting positions, not on the sizes of the pieces. -/
theorem consecutive_pair {a b c d l r : ℕ} (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hw : (intervalMarks {a,b,c,d} l r).card=2) :
    (l≤a ∧ b<l+r ∧ l+r≤c) ∨
    (a<l ∧ l≤b ∧ c<l+r ∧ l+r≤d) ∨
    (b<l ∧ l≤c ∧ d<l+r) := by
  have hab' : a≠b := by omega
  have hac' : a≠c := by omega
  have had' : a≠d := by omega
  have hbc' : b≠c := by omega
  have hbd' : b≠d := by omega
  have hcd' : c≠d := by omega
  rw [show ({a,b,c,d} : Finset ℕ)=insert a (insert b (insert c (insert d ∅))) by ext k; simp] at hw
  by_cases ha : l≤a ∧ a<l+r <;>
    by_cases hb : l≤b ∧ b<l+r <;>
    by_cases hc : l≤c ∧ c<l+r <;>
    by_cases hd : l≤d ∧ d<l+r <;>
    simp only [intervalMarks,Finset.filter_insert,ha,hb,hc,hd,if_true,if_false,true_and,
      Finset.filter_empty,Finset.mem_insert,Finset.not_mem_empty,
      hab',hac',had',hbc',hbd',hcd',or_false,not_false_eq_true,Finset.card_insert_of_not_mem,
      Finset.card_empty] at hw <;> omega

end P13.Crossing
