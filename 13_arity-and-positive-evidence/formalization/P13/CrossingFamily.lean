import P13.CrossingAlignment

namespace P13.Crossing
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {m Λ : ℕ}

def crossed (pre post : List A) (x y : Fin m → List A) (i j : Fin m) : List A :=
  pre++x i++x j++y i++y j++post

def layout (pre post : List A) (x y : Fin m → List A) (i j : Fin m) (side : Fin 3) : Layout A :=
  if side=0 then ⟨[],pre,x i,x j,y i++y j++post⟩ else
  if side=1 then ⟨pre,x i,x j,y i,y j++post⟩ else
    ⟨pre++x i,x j,y i,y j++post,[]⟩

def partner (i j : Fin m) (side : Fin 3) : Fin m :=
  if side=1 then i else j

private theorem side_cases (side : Fin 3) : side=0 ∨ side=1 ∨ side=2 := by
  have h := side.isLt
  have hc : side.val=0 ∨ side.val=1 ∨ side.val=2 := by omega
  rcases hc with h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

theorem layout_word (pre post : List A) (x y : Fin m → List A) (i j : Fin m) (side : Fin 3) :
    (layout pre post x y i j side).word=crossed pre post x y i j := by
  rcases side_cases side with rfl | rfl | rfl <;> simp [layout,Layout.word,crossed,List.append_assoc]

theorem crossed_has_cut (pre post : List A) (x y : Fin m → List A) (i j : Fin m)
    (hpos_x : ∀ i, x i≠[]) (hpos_y : ∀ i, y i≠[])
    (good : FreeMonoid.ofList (crossed pre post x y i j)∈G.lang)
    (short : (crossed pre post x y i j).length≤Λ) :
    ∃ side : Fin 3, Nonempty (Cut G (layout pre post x y i j side) Λ) := by
  obtain ⟨root,hRoot,p,hw⟩ := good
  have he := congrArg FreeMonoid.toList hw
  change p.yield=crossed pre post x y i j at he
  let a := pre.length
  let b := a+(x i).length
  let c := b+(x j).length
  let d := c+(y i).length
  have ha' : 0<(x i).length := List.length_pos_iff.mpr (hpos_x i)
  have hb' : 0<(x j).length := List.length_pos_iff.mpr (hpos_x j)
  have hc' : 0<(y i).length := List.length_pos_iff.mpr (hpos_y i)
  have hd' : 0<(y j).length := List.length_pos_iff.mpr (hpos_y j)
  have hab : a<b := by dsimp only [b]; omega
  have hbc : b<c := by dsimp only [c]; omega
  have hcd : c<d := by dsimp only [d]; omega
  have hab' : a≠b := hab.ne
  have hac' : a≠c := (hab.trans hbc).ne
  have had' : a≠d := (hab.trans (hbc.trans hcd)).ne
  have hbc' : b≠c := hbc.ne
  have hbd' : b≠d := (hbc.trans hcd).ne
  have hcd' : c≠d := hcd.ne
  have hWordLen : p.yield.length = d+(y j).length+post.length := by
    rw [he]
    simp only [crossed,List.length_append,d,c,b,a]
  have hFour : ({a,b,c,d} : Finset ℕ).card=4 := by
    simp [Finset.card_insert_of_not_mem,hab',hac',had',hbc',hbd',hcd']
  have hIn (u : ℕ) (hu : u∈({a,b,c,d} : Finset ℕ)) : u<p.yield.length := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    omega
  obtain ⟨Y,q,C,_,hEq,hTwo⟩ := four_mark_cut p {a,b,c,d} hFour hIn
  let l := C.prefixWord.length
  let r := q.yield.length
  have hEnd : l+r≤p.yield.length := by
    rw [hEq]
    simp only [List.length_append,l,r]
    omega
  have cs := consecutive_pair hab hbc hcd hTwo
  have cutFor (side : Fin 3) :
      let L := layout pre post x y i j side
      L.before.length≤l → l≤L.before.length+L.left.length →
      L.before.length+L.left.length+L.inside.length≤l+r →
      l+r≤L.before.length+L.left.length+L.inside.length+L.right.length →
      Nonempty (Cut G L Λ) := by
    intro L h1 h2 h3 h4
    apply cut_from_bounds L hRoot q C _ _ h1 h2 h3 h4
    · exact hEq.symm.trans (he.trans (layout_word pre post x y i j side).symm)
    · exact (layout_word pre post x y i j side).symm ▸ short
  rcases cs with h | h | h
  · refine ⟨0,cutFor 0 ?_ ?_ ?_ ?_⟩ <;>
      simp only [layout,if_true,List.length_nil,Nat.zero_add,a,b,c] at * <;> omega
  · refine ⟨1,cutFor 1 ?_ ?_ ?_ ?_⟩ <;>
      simp only [layout,show (1 : Fin 3)≠0 by decide,if_false,if_true,a,b,c,d] at * <;> omega
  · refine ⟨2,cutFor 2 ?_ ?_ ?_ ?_⟩ <;>
      simp only [layout,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,if_false,
        List.length_append,a,b,c,d] at * <;> omega

private theorem FiniteCut_inj {pre post : List A} {x y : Fin m → List A}
    {i j i' j' : Fin m} {side : Fin 3}
    {C : Cut G (layout pre post x y i j side) Λ}
    {D : Cut G (layout pre post x y i' j' side) Λ}
    (hpartner : partner i j side=partner i' j' side)
    (hlabel : C.label=D.label) (hLeft : C.leftOffset=D.leftOffset) (hRight : C.rightOffset=D.rightOffset)
    (bad₁ : i'≠i → FreeMonoid.ofList (pre++x i'++x j++y i++y j++post)∉G.lang)
    (bad₂ : j'≠j → FreeMonoid.ofList (pre++x i++x j'++y i++y j++post)∉G.lang)
    (bad₃ : i'≠i → FreeMonoid.ofList (pre++x i++x j++y i'++y j++post)∉G.lang) :
    (i,j)=(i',j') := by
  rcases side_cases side with rfl | rfl | rfl
  · have hj := show j=j' by simpa [partner] using hpartner
    subst j'
    have hg := C.graft D hlabel hLeft hRight (by simp [layout]) (by simp [layout])
    have hh : FreeMonoid.ofList (pre++x i'++x j++y i++y j++post)∈G.lang := by
      simpa [layout,List.append_assoc] using hg
    exact Prod.ext (by by_contra hn; exact bad₁ (Ne.symm hn) hh) rfl
  · have hi := show i=i' by simpa [partner] using hpartner
    subst i'
    have hg := C.graft D hlabel hLeft hRight (by simp [layout]) (by simp [layout])
    have hh : FreeMonoid.ofList (pre++x i++x j'++y i++y j++post)∈G.lang := by
      simpa [layout,List.append_assoc] using hg
    exact Prod.ext rfl (by by_contra hn; exact bad₂ (Ne.symm hn) hh)
  · have hj := show j=j' by simpa [partner] using hpartner
    subst j'
    have hg := C.graft D hlabel hLeft hRight (by simp [layout]) (by simp [layout])
    have hh : FreeMonoid.ofList (pre++x i++x j++y i'++y j++post)∈G.lang := by
      simpa [layout,List.append_assoc] using hg
    exact Prod.ext (by by_contra hn; exact bad₃ (Ne.symm hn) hh) rfl

private theorem transfer_cut {u v : Layout A} (b : Cut G v Λ) (h : u=v) :
    ∃ a : Cut G u Λ, a.label=b.label ∧ a.leftOffset=b.leftOffset ∧ a.rightOffset=b.rightOffset := by
  cases h
  exact ⟨b,rfl,rfl,rfl⟩

/-- Paper 13 Lemma 5.1. No agreement of the lengths of the variable
pieces is assumed. -/
theorem crossing_bound [Fintype N] (pre post : List A) (x y : Fin m → List A)
    (hpos_x : ∀ i, x i≠[]) (hpos_y : ∀ i, y i≠[])
    (good : ∀ i j, FreeMonoid.ofList (crossed pre post x y i j)∈G.lang)
    (short : ∀ i j, (crossed pre post x y i j).length≤Λ)
    (bad₁ : ∀ i j i', i'≠i → FreeMonoid.ofList (pre++x i'++x j++y i++y j++post)∉G.lang)
    (bad₂ : ∀ i j j', j'≠j → FreeMonoid.ofList (pre++x i++x j'++y i++y j++post)∉G.lang)
    (bad₃ : ∀ i j i', i'≠i → FreeMonoid.ofList (pre++x i++x j++y i'++y j++post)∉G.lang) :
    m≤3*Fintype.card N*(Λ+1)^2 := by
  classical
  choose side witness using (fun i j => crossed_has_cut pre post x y i j hpos_x hpos_y (good i j) (short i j))
  let cut i j := Classical.choice (witness i j)
  let record (z : Fin m × Fin m) := (side z.1 z.2,(cut z.1 z.2).label,
    (cut z.1 z.2).leftOffset,(cut z.1 z.2).rightOffset,partner z.1 z.2 (side z.1 z.2))
  apply bound_from_crossing_records record
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  obtain ⟨hs,hl,hi,hj,hp⟩ := by simpa only [record,Prod.mk.injEq] using he
  -- Use the same selected role before transporting the cut.
  obtain ⟨D,hD,hL,hR⟩ := transfer_cut (cut i' j') (congrArg (layout pre post x y i' j') hs)
  apply FiniteCut_inj (C:=cut i j) (D:=D)
  · exact hp.trans (congrArg (partner i' j') hs.symm)
  · exact hl.trans hD.symm
  · exact hi.trans hL.symm
  · exact hj.trans hR.symm
  · exact bad₁ i j i'
  · exact bad₂ i j j'
  · exact bad₃ i j i'

end P13.Crossing
