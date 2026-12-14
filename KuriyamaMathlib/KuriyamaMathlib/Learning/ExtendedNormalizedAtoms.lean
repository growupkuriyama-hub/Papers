import KuriyamaMathlib.Learning.ExtendedMarkedPresentation
import KuriyamaMathlib.Learning.DualRootContexts

/-! Structural part of length-lex normalization of the quotient
atoms in the WoLLIC 2023 extension. The prefix comparison is separated
from the suffix comparison; the order on letters remains explicit
in the subsequent lexicographic bridge. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

theorem Tree.serialize_eq_unary_of_min {n : Nat} (t : Tree n)
    (h : t.serialize.length = 2*n+1) : t.serialize=unaryWord n := by
  induction t with
  | leaf => rfl
  | @unary n t ih =>
    have ht : t.serialize.length=2*n+1 := by
      simp only [Tree.serialize,List.length_append,List.length_singleton] at h
      omega
    rw [Tree.serialize,ih ht,unaryWord_succ]
  | @binary n l r ihl ihr =>
    have hl := l.length_lower
    have hr := r.length_lower
    simp only [Tree.serialize,List.length_append,List.length_singleton] at h
    omega

theorem TreeSlot.prefix_length_lower {n i : Nat} {p q : Word Letter}
    (h : TreeSlot n i p q) : i ≤ n ∧ n-i≤p.length := by
  induction h with
  | root n => simp
  | unary h ih => simp only [List.length_cons]; omega
  | left r h ih => simp only [List.length_cons]; omega
  | right l h ih =>
    simp only [List.length_cons,List.length_append]
    omega

theorem TreeSlot.min_prefix_letters {n i : Nat} {p q : Word Letter}
    (h : TreeSlot n i p q) (hp : p.length=n-i) :
    ∀ a∈p, a=unaryOpen ∨ a=binaryOpen := by
  induction h with
  | root n => simp
  | unary h ih =>
    have hh := h.prefix_length_lower
    simp only [List.length_cons] at hp
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inl rfl
    · exact ih (by omega) a ha
  | left r h ih =>
    have hh := h.prefix_length_lower
    simp only [List.length_cons] at hp
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr rfl
    · exact ih (by omega) a ha
  | right l h ih =>
    have hh := h.prefix_length_lower
    have hl := l.length_lower
    simp only [List.length_cons,List.length_append] at hp
    omega

theorem unaryFrame_prefix (d : Nat) :
    (unaryFrame d).1=List.replicate d unaryOpen := by
  induction d with
  | zero => rfl
  | succ d ih => simp [unaryFrame,List.replicate_succ,ih]

def shortBinaryFrame (i : Nat) : Nat → Context Letter
  | 0 => ([],[])
  | d+1 => (binaryOpen :: (shortBinaryFrame i d).1,
      (shortBinaryFrame i d).2 ++ unaryWord (i+d) ++ [binaryClose])

theorem shortBinaryFrame_prefix (i d : Nat) :
    (shortBinaryFrame i d).1=List.replicate d binaryOpen := by
  induction d with
  | zero => rfl
  | succ d ih => simp [shortBinaryFrame,List.replicate_succ,ih]

theorem shortBinaryFrame_slot (i d : Nat) :
    TreeSlot (i+d) i (shortBinaryFrame i d).1 (shortBinaryFrame i d).2 := by
  induction d with
  | zero => exact TreeSlot.root i
  | succ d ih => exact TreeSlot.left (unaryTree (i+d)) ih

theorem TreeSlot.unary_prefix_unique {n i : Nat} {p q : Word Letter}
    (h : TreeSlot n i p q) (hp : p=List.replicate (n-i) unaryOpen) :
    q=(unaryFrame (n-i)).2 := by
  induction h with
  | root n => simp [unaryFrame]
  | @unary n i p q h ih =>
    have hh := h.prefix_length_lower
    have he : n+1-i=(n-i)+1 := by omega
    rw [he,List.replicate_succ] at hp
    have hq := ih (List.cons.inj hp).2
    simp [he,unaryFrame,hq]
  | @left n i p q r h ih =>
    have hh := h.prefix_length_lower
    have he : n+1-i=(n-i)+1 := by omega
    rw [he,List.replicate_succ] at hp
    cases (List.cons.inj hp).1
  | @right n i p q l h ih =>
    have hh := h.prefix_length_lower
    have he : n+1-i=(n-i)+1 := by omega
    rw [he,List.replicate_succ] at hp
    cases (List.cons.inj hp).1

theorem TreeSlot.binary_prefix_suffix_min {n i : Nat} {p q : Word Letter}
    (h : TreeSlot n i p q) (hp : p=List.replicate (n-i) binaryOpen) :
    (shortBinaryFrame i (n-i)).2.length≤q.length ∧
      (q.length=(shortBinaryFrame i (n-i)).2.length →
        q=(shortBinaryFrame i (n-i)).2) := by
  induction h with
  | root n => simp [shortBinaryFrame]
  | @unary n i p q h ih =>
    have hh := h.prefix_length_lower
    have he : n+1-i=(n-i)+1 := by omega
    rw [he,List.replicate_succ] at hp
    cases (List.cons.inj hp).1
  | @left n i p q r h ih =>
    have hh := h.prefix_length_lower
    have he : n+1-i=(n-i)+1 := by omega
    rw [he,List.replicate_succ] at hp
    obtain ⟨hmin,huniq⟩ := ih (List.cons.inj hp).2
    have hr := r.length_lower
    have hj : i+(n-i)=n := by omega
    rw [he]
    simp only [shortBinaryFrame,List.length_append,List.length_singleton,unaryWord_length,hj]
    constructor
    · omega
    · intro hlen
      have hq : q.length=(shortBinaryFrame i (n-i)).2.length := by omega
      have hr' : r.serialize.length=2*n+1 := by omega
      rw [huniq hq,r.serialize_eq_unary_of_min hr']
  | @right n i p q l h ih =>
    have hh := h.prefix_length_lower
    have hl := l.length_lower
    have hlen := congrArg List.length hp
    simp only [List.length_cons,List.length_append,List.length_replicate] at hlen
    omega

theorem exact_quotient_slot (n i : Nat) (c : Context Letter)
    (h : contextQuotient (deletedLanguage n) c=fullLanguage i) :
    TreeSlot n i c.1 c.2 := by
  have hc : cleanWord i∈contextQuotient (deletedLanguage n) c := h.symm ▸ cleanWord_mem i
  have hw := hc c (by simp)
  obtain ⟨t,ht⟩ := hw.1
  have he : t.serialize++[]=c.1++(cleanTree i).serialize++c.2 := by simpa [cleanWord] using ht
  have hp : c.1.length < t.serialize.length := by
    rw [ht]
    have hl := (cleanTree i).length_lower
    simp only [List.length_append,cleanWord]
    omega
  obtain ⟨q,hq,hqe⟩ := t.locate_slot (cleanTree i) c.1 c.2 [] he hp
  have hq' : c.2=q := by simpa using hqe
  rw [hq']
  exact hq

def shortSpine : (n : Nat) → Tree n
  | 0 => .leaf
  | n+1 => .binary (shortSpine n) (unaryTree n)

def shortSpineWord (n : Nat) : Word Letter := (shortSpine n).serialize

theorem shortSpineWord_length (n : Nat) :
    (shortSpineWord n).length=(n+1)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ([binaryOpen]++shortSpineWord n++unaryWord n++[binaryClose]).length=(n+1+1)^2
    simp only [List.length_append,List.length_singleton,ih,unaryWord_length]
    ring

theorem shortSpineWord_plug (i d : Nat) :
    (shortBinaryFrame i d).1++shortSpineWord i++(shortBinaryFrame i d).2=
      shortSpineWord (i+d) := by
  induction d with
  | zero => simp [shortBinaryFrame]
  | succ d ih =>
    rw [show i+(d+1)=i+d+1 by omega]
    change (binaryOpen::(shortBinaryFrame i d).1)++shortSpineWord i++
      ((shortBinaryFrame i d).2++unaryWord (i+d)++[binaryClose])=
      [binaryOpen]++shortSpineWord (i+d)++unaryWord (i+d)++[binaryClose]
    rw [← ih]
    simp only [List.cons_append,List.singleton_append,List.append_assoc,List.nil_append]

theorem shortSpineWord_deleted (n : Nat) (hn : 2 ≤ n) :
    shortSpineWord n∈deletedLanguage n := by
  apply (deleted_iff_marked (show shortSpineWord n∈fullLanguage n from ⟨shortSpine n,rfl⟩)).mpr
  cases n with
  | zero => omega
  | succ n =>
    have hm := unaryWord_has_mark n (by omega)
    change unaryOpen∈[binaryOpen]++shortSpineWord n++unaryWord n++[binaryClose]
    simp [List.mem_append,hm]

theorem shortBinaryFrame_occurs (i n : Nat) (hi : i ≤ n) :
    shortBinaryFrame i (n-i)∈ContextsOf ({shortSpineWord n} : Set (Word Letter)) := by
  refine ⟨shortSpineWord i,?_⟩
  change _=shortSpineWord n
  rw [shortSpineWord_plug,show i+(n-i)=n by omega]

theorem binary_atom_cover (n : Nat) (hn : 2 ≤ n) :
    ∃ d∈deletedLanguage n, d.length≤(n+1)^2 ∧
      ∀ A : MarkNT n, shortBinaryFrame (markLevel A) (n-markLevel A)∈
        ContextsOf ({d} : Set (Word Letter)) := by
  refine ⟨shortSpineWord n,shortSpineWord_deleted n hn,by rw [shortSpineWord_length],?_⟩
  intro A
  exact shortBinaryFrame_occurs (markLevel A) n (markLevel_le A)


theorem shortBinaryFrame_full_iff (i d : Nat) (w : Word Letter) :
    (shortBinaryFrame i d).1++w++(shortBinaryFrame i d).2∈fullLanguage (i+d) ↔
      w∈fullLanguage i := by
  induction d with
  | zero => simp [shortBinaryFrame]
  | succ d ih =>
    rw [show i+(d+1)=i+d+1 by omega]
    have he : (shortBinaryFrame i (d+1)).1++w++(shortBinaryFrame i (d+1)).2=
        binaryWord ((shortBinaryFrame i d).1++w++(shortBinaryFrame i d).2) (unaryWord (i+d)) := by
      simp [shortBinaryFrame,binaryWord,List.append_assoc]
    rw [he,binary_left_root_iff (unaryWord_mem (i+d)),ih]

theorem shortBinaryFrame_quotient (i d : Nat) (hn : 2 ≤ i+d+1) :
    contextQuotient (deletedLanguage (i+d+1)) (shortBinaryFrame i (d+1))=
      fullLanguage i := by
  ext w
  constructor
  · intro hw
    have hh := (hw (shortBinaryFrame i (d+1)) (by simp)).1
    exact (shortBinaryFrame_full_iff i (d+1) w).mp (by
      simpa only [Nat.add_assoc] using hh)
  · intro hw c hc
    have he : c=shortBinaryFrame i (d+1) := hc
    subst c
    have hf := (shortBinaryFrame_full_iff i (d+1) w).mpr hw
    apply (deleted_iff_marked (show _∈fullLanguage (i+d+1) from by
      simpa only [Nat.add_assoc] using hf)).mpr
    have hm := unaryWord_has_mark (i+d) (by omega)
    simp [shortBinaryFrame,List.mem_append,hm]


/-- Lexicographic comparison, then length-first comparison of words.
The actual letter order is a parameter. -/
def atomLex (lt : Letter → Letter → Prop) : Word Letter → Word Letter → Prop
  | [], [] => False
  | [], _::_ => True
  | _::_, [] => False
  | a::p, b::q => lt a b ∨ (a=b ∧ atomLex lt p q)

def atomShortlex (lt : Letter → Letter → Prop) (p q : Word Letter) : Prop :=
  p.length < q.length ∨ (p.length=q.length ∧ atomLex lt p q)

def atomPairOrder (lt : Letter → Letter → Prop) (c d : Context Letter) : Prop :=
  atomShortlex lt c.1 d.1 ∨ (c.1=d.1 ∧ atomShortlex lt c.2 d.2)

theorem atomLex_irrefl (lt : Letter → Letter → Prop)
    (hi : ∀ a, ¬ lt a a) (p : Word Letter) : ¬ atomLex lt p p := by
  induction p with
  | nil => simp [atomLex]
  | cons a p ih => simp [atomLex,hi a,ih]

theorem atomShortlex_irrefl (lt : Letter → Letter → Prop)
    (hi : ∀ a, ¬ lt a a) (p : Word Letter) : ¬ atomShortlex lt p p := by
  simp [atomShortlex,atomLex_irrefl lt hi p]

theorem atomLex_replicate_min (lt : Letter → Letter → Prop)
    (a : Letter) (d : Nat) (p : Word Letter)
    (hlen : p.length=d) (hletters : ∀ b∈p, ¬ lt b a) :
    ¬ atomLex lt p (List.replicate d a) := by
  induction d generalizing p with
  | zero =>
    have hp : p=[] := List.length_eq_zero_iff.mp hlen
    simp [hp,atomLex]
  | succ d ih =>
    cases p with
    | nil => simp at hlen
    | cons b p =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      have hb := hletters b (by simp)
      have hp := ih p hlen (fun c hc => hletters c (List.mem_cons_of_mem _ hc))
      simp [List.replicate_succ,atomLex,hb,hp]

theorem unaryFrame_normal_min (lt : Letter → Letter → Prop)
    (hi : ∀ a, ¬ lt a a) (horder : ¬ lt binaryOpen unaryOpen)
    (i d : Nat) (c : Context Letter)
    (hc : contextQuotient (deletedLanguage (i+d)) c=fullLanguage i) :
    ¬ atomPairOrder lt c (unaryFrame d) := by
  have hslot := exact_quotient_slot (i+d) i c hc
  have hl := hslot.prefix_length_lower
  have hd : i+d-i=d := by omega
  have hp := unaryFrame_prefix d
  have hlen : (unaryFrame d).1.length=d := by rw [hp,List.length_replicate]
  intro h
  rcases h with h | ⟨he,h⟩
  · rcases h with h | ⟨he,h⟩
    · omega
    · have hletters := hslot.min_prefix_letters (by omega)
      have hnot := atomLex_replicate_min lt unaryOpen d c.1 (by omega)
        (fun b hb => by
          rcases hletters b hb with rfl | rfl
          · exact hi _
          · exact horder)
      rw [hp] at h
      exact hnot h
  · have hq := hslot.unary_prefix_unique (by rw [hd,← hp,he])
    rw [hd] at hq
    rw [hq] at h
    exact atomShortlex_irrefl lt hi _ h

theorem binaryFrame_normal_min (lt : Letter → Letter → Prop)
    (hi : ∀ a, ¬ lt a a) (horder : ¬ lt unaryOpen binaryOpen)
    (i d : Nat) (c : Context Letter)
    (hc : contextQuotient (deletedLanguage (i+d)) c=fullLanguage i) :
    ¬ atomPairOrder lt c (shortBinaryFrame i d) := by
  have hslot := exact_quotient_slot (i+d) i c hc
  have hl := hslot.prefix_length_lower
  have hd : i+d-i=d := by omega
  have hp := shortBinaryFrame_prefix i d
  have hlen : (shortBinaryFrame i d).1.length=d := by rw [hp,List.length_replicate]
  intro h
  rcases h with h | ⟨he,h⟩
  · rcases h with h | ⟨he,h⟩
    · omega
    · have hletters := hslot.min_prefix_letters (by omega)
      have hnot := atomLex_replicate_min lt binaryOpen d c.1 (by omega)
        (fun b hb => by
          rcases hletters b hb with rfl | rfl
          · exact horder
          · exact hi _)
      rw [hp] at h
      exact hnot h
  · obtain ⟨hmin,huniq⟩ := hslot.binary_prefix_suffix_min (by rw [hd,← hp,he])
    rw [hd] at hmin huniq
    rcases h with h | ⟨he',h⟩
    · omega
    · rw [huniq he'] at h
      exact atomLex_irrefl lt hi _ h

end KuriyamaMathlib.BracketedDoubling
