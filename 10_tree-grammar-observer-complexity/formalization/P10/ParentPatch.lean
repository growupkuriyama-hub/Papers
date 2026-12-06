import P10.OccurrenceEmitter

namespace P10.Reconstruction

theorem checkedIndex_of_lt {n a : Nat} (h : a < n) :
    checkedIndex n a = some ⟨a,h⟩ := by simp [checkedIndex,h]

theorem rawParents_fold_exact {n : Nat}
    (rows : List RawParentLink) (ps : Vector (Option (Fin n × Nat)) n)
    (bounds : ∀ l ∈ rows, l.child < n ∧ l.parent < n)
    (unique : (rows.map RawParentLink.child).Nodup)
    (blank : ∀ i : Fin n, i.val ∈ rows.map RawParentLink.child → regRead ps i = none) :
    ∃ vs : Vector (Option (Fin n × Nat)) n,
      rows.foldlM patchParent ps = some vs ∧
      (∀ (i j : Fin n) slot, regRead vs i = some (j,slot) ↔
        ⟨i.val,j.val,slot⟩ ∈ rows ∨ regRead ps i = some (j,slot)) := by
  induction rows generalizing ps with
  | nil => exact ⟨ps,rfl,by simp⟩
  | cons l ls ih =>
    obtain ⟨lc,lp⟩ := bounds l List.mem_cons_self
    let c : Fin n := ⟨l.child,lc⟩
    let p : Fin n := ⟨l.parent,lp⟩
    let ps' := ps.set c (some (p,l.slot))
    have hb : regRead ps c = none := blank c (by simp [c])
    have hstep : patchParent ps l = some ps' := by
      simp [patchParent,checkedIndex_of_lt lc,checkedIndex_of_lt lp,c,p,ps',hb]
    have huni := List.nodup_cons.mp (show (l.child :: ls.map RawParentLink.child).Nodup from unique)
    have hblank : ∀ i : Fin n, i.val ∈ ls.map RawParentLink.child → regRead ps' i = none := by
      intro i hi
      have ni : i ≠ c := by
        intro he
        subst i
        exact huni.1 hi
      rw [regRead_set_other _ _ _ _ ni]
      exact blank i (List.mem_cons_of_mem _ hi)
    obtain ⟨vs,hr,he⟩ := ih ps' (fun l h => bounds l (List.mem_cons_of_mem _ h)) huni.2 hblank
    refine ⟨vs,?_,?_⟩
    · simp only [List.foldlM_cons,hstep]
      change ls.foldlM patchParent ps' = some vs
      exact hr
    · intro i j k
      rw [he,List.mem_cons]
      by_cases hic : i = c
      · subst i
        rw [regRead_set_self, hb]
        have h : some (p,l.slot) = some (j,k) ↔
            ({child := c.val,parent := j.val,slot := k} : RawParentLink) = l := by
          cases l
          simp only [c,p,Option.some.injEq,Prod.mk.injEq,RawParentLink.mk.injEq,true_and]
          constructor
          · rintro ⟨h₁,h₂⟩
            exact ⟨(congrArg Fin.val h₁).symm,h₂.symm⟩
          · rintro ⟨h₁,h₂⟩
            exact ⟨Fin.ext h₁.symm,h₂.symm⟩
        rw [h]
        simp only [reduceCtorEq,or_false]
        exact or_comm
      · rw [regRead_set_other _ _ _ _ hic]
        have nn : ({child := i.val,parent := j.val,slot := k} : RawParentLink) ≠ l :=
          fun he => hic (Fin.ext (congrArg RawParentLink.child he))
        simp [nn]

theorem rawParents_exact {n : Nat} (e : OccurrenceEmission) (eh : e.next = n)
    (ordered : e.linksOrdered) (unique : (e.links.map RawParentLink.child).Nodup) :
    ∃ vs : Vector (Option (Fin n × Nat)) n, rawParents e n = some vs ∧
      ∀ (i j : Fin n) slot, regRead vs i = some (j,slot) ↔
        ⟨i.val,j.val,slot⟩ ∈ e.links := by
  have b : ∀ l ∈ e.links, l.child < n ∧ l.parent < n := by
    intro l hl
    obtain ⟨hc,hp⟩ := ordered l hl
    rw [eh] at hp
    exact ⟨hc.trans hp,hp⟩
  obtain ⟨ps,hp,he⟩ := rawParents_fold_exact e.links (Vector.replicate n none) b unique
    (by intros; simp [regRead])
  exact ⟨ps,hp,by simpa [regRead] using he⟩

end P10.Reconstruction
