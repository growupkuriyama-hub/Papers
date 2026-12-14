import P13.MCFGAlphabetWeight
import P13.FanOneProjectionParse

/-! Finish the commutative shadow: make a real finite CFG, expanding
each old rule into its local literals and its children in slot order.
The CFG yields precisely the traversal spellings, so letter counts
agree both ways with the native grammar. -/
namespace P13.MCFG.ParikhShadow
open P11.FixedTyping P13.Lower P13.MCFG.FanOne

variable {A N : Type*} [DecidableEq A] [DecidableEq N] (G : CountedMCFG A N)

def shadowRhs (q : RuleId G.grammar) : List (A⊕N) :=
  (literalWord (List.ofFn q.2.template.body).flatten).map Sum.inl ++
    List.ofFn (fun j => Sum.inr (q.2.child j))

def shadow : GeneralCFG N A :=
  ⟨{G.start},G.ruleTable.image (fun q => (q.1,shadowRhs G q))⟩

theorem shadow_rule {X : N} (r : Shape A N G.grammar.fan X) (hr : r∈G.grammar.rules X) :
    (X,shadowRhs G ⟨X,r⟩)∈(shadow G).rules :=
  Finset.mem_image.mpr ⟨⟨X,r⟩,(G.exactRules _).mpr hr,rfl⟩

theorem literal_parse (w : List A) : (shadow G).Parse (w.map Sum.inl) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .letter ih

theorem children_parse {r : ℕ} (label : Fin r→N) (out : Fin r→List A)
    (h : ∀ i, (shadow G).Parse [.inr (label i)] (out i)) :
    (shadow G).Parse (List.ofFn (fun i => .inr (label i))) (List.ofFn out).flatten := by
  induction r with
  | zero => exact .nil
  | succ k ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih _ _ (fun i => h i.succ))

theorem shadow_parse {X : N} (t : Tree G.grammar X) :
    (shadow G).Parse [.inr X] (traversalLiterals t) := by
  induction t with
  | @node X r h kids ih =>
    apply P13.OriginalThickness.parse_singleton (shadow_rule G r h)
    exact (literal_parse G _).append (children_parse G r.child (fun i => traversalLiterals (kids i)) ih)

inductive Forest (G : CountedMCFG A N) : List (A⊕N)→Type _
  | nil : Forest G []
  | literal (a : A) {w} : Forest G w→Forest G (Sum.inl a::w)
  | child {X : N} (t : Tree G.grammar X) {w} : Forest G w→Forest G (Sum.inr X::w)

def Forest.trace {w : List (A⊕N)} : Forest G w→List A
  | .nil => []
  | .literal a rest => a::rest.trace
  | .child t rest => traversalLiterals t++rest.trace

omit [DecidableEq A] [DecidableEq N] in
theorem Forest.cut (u v : List (A⊕N)) (F : Forest G (u++v)) :
    ∃ L : Forest G u, ∃ R : Forest G v, L.trace++R.trace=F.trace := by
  induction u with
  | nil => exact ⟨.nil,F,rfl⟩
  | cons z u ih =>
    cases z with
    | inl a =>
      cases F with
      | literal a F =>
        obtain ⟨l,r,he⟩ := ih F
        exact ⟨.literal a l,r,congrArg (a::·) he⟩
    | inr X =>
      cases F with
      | child t F =>
        obtain ⟨l,r,he⟩ := ih F
        exact ⟨.child t l,r,by simpa only [trace,List.append_assoc] using
          (congrArg (traversalLiterals t++·) he)⟩

omit [DecidableEq A] [DecidableEq N] in
theorem Forest.literal_trace (w : List A) (t : Forest G (w.map Sum.inl)) : t.trace=w := by
  induction w with
  | nil => cases t; rfl
  | cons a w ih => cases t with | literal a t => exact congrArg (a::·) (ih t)

omit [DecidableEq A] [DecidableEq N] in
theorem Forest.trace_cast {u v : List (A⊕N)} (h : u=v) (F : Forest G u) :
    (cast (congrArg (Forest G) h) F).trace=F.trace := by
  subst v
  rfl

omit [DecidableEq A] [DecidableEq N] in
theorem Forest.child_trace {r : ℕ} (label : Fin r→N) (F : Forest G (List.ofFn fun i => Sum.inr (label i))) :
    ∃ kids : ∀ i, Tree G.grammar (label i),
      (List.ofFn fun i => traversalLiterals (kids i)).flatten=F.trace := by
  induction r with
  | zero =>
    cases F
    exact ⟨fun j => Fin.elim0 j,rfl⟩
  | succ k ih =>
    let rhs := Sum.inr (label 0)::List.ofFn (fun i : Fin k => (Sum.inr (label i.succ) : A⊕N))
    have hEq : List.ofFn (fun i => (Sum.inr (label i) : A⊕N))=rhs := List.ofFn_succ
    have solve (F' : Forest G rhs) :
        ∃ kids : ∀ i, Tree G.grammar (label i),
          (List.ofFn fun i => traversalLiterals (kids i)).flatten=F'.trace := by
      unfold rhs at F'
      cases F' with
      | child t rest =>
        obtain ⟨kids,hK⟩ := ih (fun i => label i.succ) rest
        refine ⟨Fin.cases t kids,?_⟩
        simp only [List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.flatten_cons,trace,hK]
    obtain ⟨kids,hK⟩ := solve (cast (congrArg (Forest G) hEq) F)
    exact ⟨kids,hK.trans (Forest.trace_cast G hEq F)⟩

omit [DecidableEq A] [DecidableEq N] in
theorem forest_restore {X : N} (r : Shape A N G.grammar.fan X) (hr : r∈G.grammar.rules X)
    (f : Forest G (shadowRhs G ⟨X,r⟩)) :
    ∃ t : Tree G.grammar X, traversalLiterals t=f.trace := by
  obtain ⟨l,v,he⟩ := Forest.cut G _ _ f
  have hL := Forest.literal_trace G _ l
  obtain ⟨kids,hK⟩ := Forest.child_trace G _ v
  exact ⟨.node r hr kids,by rw [traversalLiterals,hK,←hL,he]⟩

theorem parse_forest {ss : List (A⊕N)} {w : List A} (p : (shadow G).Parse ss w) :
    ∃ t : Forest G ss, t.trace=w := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @letter a ss w p ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨.literal a t,congrArg (a::·) ht⟩
  | @step X rhs ss a b hr pa pb iha ihb =>
    obtain ⟨x,hx⟩ := iha
    obtain ⟨y,hy⟩ := ihb
    obtain ⟨⟨X',r⟩,hR,hEq⟩ := Finset.mem_image.mp hr
    have hSome : X'=X := congrArg Prod.fst hEq
    subst X'
    have hRhs : shadowRhs G ⟨X,r⟩=rhs := congrArg Prod.snd hEq
    subst rhs
    obtain ⟨t,ht⟩ := forest_restore G r ((G.exactRules _).mp hR) x
    exact ⟨.child t y,by simp only [Forest.trace,ht,hx,hy]⟩

theorem shadow_language :
    (shadow G).lang={w | ∃ t : Tree G.grammar G.start, FreeMonoid.ofList (traversalLiterals t)=w} := by
  ext w
  constructor
  · rintro ⟨X,hX,out,hP,rfl⟩
    have h : X=G.start := Finset.mem_singleton.mp hX
    subst X
    obtain ⟨f,hf⟩ := parse_forest G hP
    cases f with
    | child t f =>
      cases f
      refine ⟨t,congrArg FreeMonoid.ofList ?_⟩
      simpa only [Forest.trace,List.append_nil] using hf
  · rintro ⟨t,rfl⟩
    exact ⟨G.start,Finset.mem_singleton_self _,traversalLiterals t,shadow_parse G t,rfl⟩

theorem shadow_parikh (target : A→ℕ) :
    wordWeight target '' (shadow G).lang=wordWeight target '' G.lang := by
  ext k
  rw [shadow_language]
  constructor
  · rintro ⟨w,⟨t,rfl⟩,rfl⟩
    refine ⟨(t.eval (Fin.cast G.rootFan.symm 0)).val,⟨t,rfl⟩,?_⟩
    exact (traversal_wordWeight target t G.rootFan).symm
  · rintro ⟨w,⟨t,rfl⟩,rfl⟩
    exact ⟨_,⟨t,rfl⟩,traversal_wordWeight target t G.rootFan⟩

theorem shadow_joint_parikh (weights : A→Fin d→ℕ) :
    (fun w i => wordWeight (fun a => weights a i) w) '' (shadow G).lang=
      (fun w i => wordWeight (fun a => weights a i) w) '' G.lang := by
  ext k
  rw [shadow_language]
  constructor
  · rintro ⟨w,⟨t,rfl⟩,rfl⟩
    exact ⟨(t.eval (Fin.cast G.rootFan.symm 0)).val,⟨t,rfl⟩,
      funext fun i => (traversal_wordWeight (fun a => weights a i) t G.rootFan).symm⟩
  · rintro ⟨w,⟨t,rfl⟩,rfl⟩
    exact ⟨_,⟨t,rfl⟩,funext fun i => traversal_wordWeight (fun a => weights a i) t G.rootFan⟩

end P13.MCFG.ParikhShadow
