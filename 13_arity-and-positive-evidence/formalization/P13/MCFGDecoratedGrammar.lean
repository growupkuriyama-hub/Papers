import P13.MCFGErasedRule
import P13.MCFGAnnotatedTree

/-! A native grammar may independently decorate each literal.
A concrete run with erased output lifts to this grammar without
changing any original parse. Conversely each decorated parse
erases to an actual original tree. -/
namespace P13.MCFG.ErasedPath
open P11.FixedTyping

variable {A B N Q : Type*} {k : ℕ} {a : Fin k → ℕ}

def Deco {fan : N→ℕ} {X : N} (r : Shape A N fan X)
    (s : Rule B (fan X) (fun i => fan (r.child i))) : Shape B N fan X :=
  ⟨r.rank,r.child,s⟩

def grammar (f : B→A) (G : Grammar A N) : Grammar B N where
  fan := G.fan
  fan_pos := G.fan_pos
  rules X := {z | ∃ r∈G.rules X, ∃ s, (∀ j,(s.body j).map (erase f)=r.template.body j) ∧ Deco r s=z}

theorem shape_legal (f : B→A) {G : Grammar A N} {X : N} (r : Shape A N G.fan X)
    (hr : r∈G.rules X) (s : Rule B (G.fan X) (fun i => G.fan (r.child i)))
    (hs : ∀ j,(s.body j).map (erase f)=r.template.body j) :
    Deco r s ∈ (grammar f G).rules X :=
  ⟨r,hr,s,hs,rfl⟩

theorem spell_erase (f : B→A) (y : ∀ i,Tuple B (a i)) (x : ∀ i,Tuple A (a i))
    (hy : ∀ v : Var a,(y v.1 v.2).val.toList.map f=(x v.1 v.2).val.toList)
    (u : List (Symbol B a)) :
    (spell y u).toList.map f=(spell x (u.map (erase f))).toList := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    cases v with
    | inl b =>
      simp only [erase,Sum.map_inl,Symbol.render,spell_cons,FreeMonoid.toList_mul,
        FreeMonoid.toList_of,List.map_cons,List.singleton_append,ih]
    | inr v =>
      simp only [erase,Sum.map_inr,Symbol.render,spell_cons,FreeMonoid.toList_mul,
        List.map_cons,List.map_append,id_eq,hy v,ih]

theorem erase_derivation (f : B→A) {G : Grammar A N} {X : N} (t : Tree (grammar f G) X) :
    ∃ u : Tree G X, ∀ j, (t.eval j).val.toList.map f=(u.eval j).val.toList := by
  induction t with
  | node s hs kids ih =>
    obtain ⟨r,hr,z,hZ,rfl⟩ := hs
    choose old hOld using ih
    refine ⟨.node r hr old,fun j => ?_⟩
    change (spell (fun i => (kids i).eval) (z.body j)).toList.map f=
      (spell (fun i => (old i).eval) (r.template.body j)).toList
    rw [spell_erase f (fun i => (kids i).eval) (fun i => (old i).eval) (fun v => hOld v.1 v.2),hZ]

theorem lift_derivation (f : B→A) (E : Q→B→Q→Prop) {G : Grammar A N}
    {X : N} (t : Tree G X) (o : Fin (G.fan X)→Q×Q) (z : Fin (G.fan X)→List B)
    (hMap : ∀ j,(z j).map f=(t.eval j).val.toList)
    (hPath : ∀ j, Path E (o j).1 (z j) (o j).2) :
    ∃ b : ATree (grammar f G) E ⟨X,o⟩, ∀ j,(b.eval j).val.toList=z j := by
  induction t with
  | @node X r hr kids ih =>
    obtain ⟨s,ys,jump,hS,hRows,hChild⟩ := decorated_rule f E r.template
      (fun i => (kids i).eval) o z hMap hPath
    have hK (i : Fin r.rank) := ih i (fun j => jump ⟨i,j⟩) (fun j => (ys i j).val.toList)
      (fun j => (hChild ⟨i,j⟩).1) (fun j => (hChild ⟨i,j⟩).2)
    choose sub hu using hK
    refine ⟨.node (Deco r s) (shape_legal f r hr s hS) jump (fun j => (hRows j).2) sub,?_⟩
    have hEq (i : Fin r.rank) : (sub i).eval=ys i :=
      funext fun j => Subtype.ext (FreeMonoid.toList.injective (hu i j))
    intro j
    change (s.eval (fun i => (sub i).eval) j).val.toList=z j
    rw [funext hEq]
    exact (hRows j).1

end P13.MCFG.ErasedPath
