import P13.FanOneProjectionParse

/-! Restoring the independent child slots of a projected CFG parse.
The slot is identified by its original variable, not its nonterminal:
two slots of the same label may yield unrelated words. -/
namespace P13.MCFG.FanOneProjection
open P11.FixedTyping P13.Lower P13.OriginalThickness FreeMonoid MCFG.FanOne

variable {A N : Type*} (G : CountedMCFG A N)
variable (hFan : ∀ X, G.grammar.fan X=1)

inductive Forest : List (A⊕N) → Type _
  | nil : Forest []
  | letter (a : A) {ss} (rest : Forest ss) : Forest (.inl a::ss)
  | child {X : N} (t : Tree G.grammar X) {ss} (rest : Forest ss) : Forest (.inr X::ss)

def Forest.word : {ss : List (A⊕N)} → Forest G ss → Word A
  | _, .nil => 1
  | _, .letter a rest => FreeMonoid.of a * rest.word
  | _, .child t rest => value G hFan t * rest.word

theorem Forest.word_cast {xs ys : List (A⊕N)} (e : xs=ys) (f : Forest G xs) :
    Forest.word G hFan (e ▸ f : Forest G ys)=Forest.word G hFan f := by
  cases e
  rfl

variable {G} {X : N} {r : Shape A N G.grammar.fan X}

abbrev Key (r : Shape A N G.grammar.fan X) := Var (fun i => G.grammar.fan (r.child i))
abbrev Parts (r : Shape A N G.grammar.fan X) := List (Symbol A (fun i => G.grammar.fan (r.child i)))
abbrev Binding (r : Shape A N G.grammar.fan X) := (v : Key r) × Tree G.grammar (r.child v.1)

/-- Restore each child variable as a key on its parsed subtree. -/
def bind : (ps : Parts r) → Forest G (ps.map (proj G r)) → List (Binding r)
  | [], .nil => []
  | .inl _::ps, .letter _ rest => bind ps rest
  | .inr v::ps, .child t rest => ⟨v,t⟩::bind ps rest

theorem bind_keys (ps : Parts r) (f : Forest G (ps.map (proj G r))) :
    (bind ps f).map Sigma.fst=readVars ps := by
  induction ps with
  | nil => cases f; rfl
  | cons p ps ih =>
    cases p with
    | inl a =>
      cases f with
      | letter _ fs => exact ih fs
    | inr v =>
      cases f with
      | child _ fs => exact congrArg (v::·) (ih fs)

private theorem bind_spell (ps : Parts r) (f : Forest G (ps.map (proj G r)))
    (kids : (i : Fin r.rank) → Tree G.grammar (r.child i))
    (hKids : ∀ e∈bind ps f, kids e.1.1=e.2) :
    spell (fun i => (kids i).eval) ps=Forest.word G hFan f := by
  induction ps with
  | nil => cases f; rfl
  | cons p ps ih =>
    cases p with
    | inl a =>
      cases f with
      | letter _ fs =>
        exact congrArg (FreeMonoid.of a * ·) (ih fs hKids)
    | inr v =>
      cases f with
      | child t fs =>
        have he : kids v.1=t := hKids ⟨v,t⟩ List.mem_cons_self
        have hf := ih fs (fun e h => hKids e (List.mem_cons_of_mem _ h))
        simp only [spell_cons,Symbol.render,Forest.word,value]
        rw [he,hf,slot_eq G hFan _ v.2]

private theorem binding_unique (es : List (Binding r)) (hk : (es.map Sigma.fst).Nodup)
    {a b : Binding r} (ha : a∈es) (hb : b∈es) (he : a.1=b.1) : a=b := by
  induction es with
  | nil => contradiction
  | cons p es ih =>
    rw [List.map_cons,List.nodup_cons] at hk
    rw [List.mem_cons] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · rfl
    · exact False.elim (hk.1 (he.symm ▸ List.mem_map_of_mem hb))
    · exact False.elim (hk.1 (he ▸ List.mem_map_of_mem ha))
    · exact ih hk.2 ha hb

private theorem restored_rule (hr : r∈G.grammar.rules X)
    (f : Forest G (rhs G hFan ⟨X,r⟩)) :
    ∃ tree : Tree G.grammar X, value G hFan tree=Forest.word G hFan f := by
  classical
  let ps := row G hFan r
  let es := bind ps f
  have all (i : Fin r.rank) : ∃ e∈es, e.1=(⟨i,slot G hFan (r.child i)⟩ : Key r) := by
    have h := row_mem G hFan r ⟨i,slot G hFan (r.child i)⟩
    change _ ∈ readVars ps at h
    rw [←bind_keys ps f] at h
    exact List.mem_map.mp h
  choose selected hm hkey using all
  let kids (i : Fin r.rank) : Tree G.grammar (r.child i) :=
    cast (congrArg (fun k : Key r => Tree G.grammar (r.child k.1)) (hkey i)) (selected i).2
  refine ⟨.node r hr kids,?_⟩
  change spell (fun i => (kids i).eval) ps=_
  apply bind_spell hFan ps f kids
  intro e hE
  have hN : (es.map Sigma.fst).Nodup := by
    change ((bind ps f).map Sigma.fst).Nodup
    rw [bind_keys]
    exact row_nodup G hFan r
  have he : (selected e.1.1).1=e.1 := by
    rw [hkey]
    exact congrArg (Sigma.mk e.1.1) (slot_eq G hFan _ e.1.2).symm
  have hs := binding_unique es hN (hm e.1.1) hE he
  exact (Sigma.mk.inj_iff.mp (show (⟨(selected e.1.1).1,(selected e.1.1).2⟩ : Binding r) =
      ⟨e.1,e.2⟩ from hs)).2 |> fun hh => eq_of_heq
        ((cast_heq _ _).trans hh)

variable (G)

theorem parse_to_forest {ss : List (A⊕N)} {u : List A} (p : (cfg G hFan).Parse ss u) :
    ∃ f : Forest G ss, Forest.word G hFan f=FreeMonoid.ofList u := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @letter a ss w p ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨.letter a f,by rw [Forest.word,hf]; rfl⟩
  | @step X rhs rest u v hR p q ih₁ ih₂ =>
    obtain ⟨f,hf⟩ := ih₁
    obtain ⟨z,hz⟩ := ih₂
    obtain ⟨r,hr,he⟩ := cfg_open G hFan (X,rhs) hR
    change FanOneProjection.rhs G hFan ⟨X,r⟩=rhs at he
    obtain ⟨t,ht⟩ := restored_rule hFan hr (he.symm ▸ f)
    exact ⟨.child t z,by rw [Forest.word,ht,Forest.word_cast,hf,hz,ofList_append]⟩

theorem cfg_lang :
    (cfg G hFan).lang=G.lang := by
  ext w
  constructor
  · rintro ⟨Y,hY,u,hU,rfl⟩
    have hy : Y=G.start := Finset.mem_singleton.mp hY
    subst Y
    obtain ⟨f,hf⟩ := parse_to_forest G hFan hU
    cases f with
    | child t f =>
      cases f
      refine ⟨t,?_⟩
      change (t.eval (⟨0,by rw [G.rootFan]; decide⟩ : Fin (G.grammar.fan G.start))).val=_
      rw [slot_eq G hFan G.start (⟨0,by rw [G.rootFan]; decide⟩)]
      simpa only [Forest.word,mul_one] using hf
  · rintro ⟨t,rfl⟩
    refine ⟨G.start,by exact Finset.mem_singleton_self _,_,tree_to_parse G hFan t,?_⟩
    rw [ofList_toList]
    exact congrArg (fun j => (t.eval j).val) (slot_eq G hFan G.start _).symm

end P13.MCFG.FanOneProjection
