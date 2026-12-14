import P13.DiagnosticSupport.TransitionInductiveCounting

/-! The configuration graph of the streamed three-path verifier.
Start and accept are extra vertices. Every work configuration consists
of one ticket, one control phase, one current pair and one countdown. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Config

open Relation

variable {Q A : Type*} {B : ℕ}

abbrev Ticket (Q A : Type*) := (Q × Q) × Q × A × A

def Ticket.pair (t : Ticket Q A) : Q × Q := t.1
def Ticket.diag (t : Ticket Q A) : Q × Q := (t.2.1,t.2.1)
def Ticket.a (t : Ticket Q A) : A := t.2.2.1
def Ticket.b (t : Ticket Q A) : A := t.2.2.2

def Ticket.Valid (t : Ticket Q A) : Prop :=
  t.pair.1 ≠ t.pair.2 ∧ t.a ≠ t.b

abbrev Vertex (Q A : Type*) (B : ℕ) :=
  Option (Option (Fin 3 × Ticket Q A × (Q × Q) × Fin (B+1)))

def start : Vertex Q A B := some none
def accept : Vertex Q A B := none

def running (phase : Fin 3) (t : Ticket Q A) (cur : Q × Q) (fuel : Fin (B+1)) :
    Vertex Q A B := some (some (phase,t,cur,fuel))

def full (B : ℕ) : Fin (B+1) := ⟨B,Nat.lt_succ_self _⟩

inductive Edge (d : Q → A → Q) (B : ℕ) :
    Vertex Q A B → Vertex Q A B → Prop
  | begin (t : Ticket Q A) : t.Valid →
      Edge d B start (running 0 t (pairStep d t.pair t.a) (full B))
  | read {phase t cur fuel fuel'} (a : A) : fuel'.val+1 = fuel.val →
      Edge d B (running phase t cur fuel) (running phase t (pairStep d cur a) fuel')
  | first {t fuel} :
      Edge d B (running 0 t t.pair fuel) (running 1 t (pairStep d t.pair t.b) (full B))
  | second {t fuel} :
      Edge d B (running 1 t t.pair fuel) (running 2 t t.pair (full B))
  | third {t fuel} :
      Edge d B (running 2 t t.diag fuel) accept

private def Prefix (d : Q → A → Q) (B : ℕ) (seed cur : Q × Q) (r : Fin (B+1)) : Prop :=
  ∃ w, LabelledGraph.read (pairStep d) seed w = cur ∧ w.length+r.val ≤ B

private theorem Prefix.start (d : Q → A → Q) (B : ℕ) (p : Q × Q) :
    Prefix d B p p (full B) := ⟨[],rfl,by simp [full]⟩

private theorem Prefix.step {d : Q → A → Q} {B : ℕ} {seed cur : Q × Q}
    {r r' : Fin (B+1)} (h : Prefix d B seed cur r) (a : A) (hr : r'.val+1 = r.val) :
    Prefix d B seed (pairStep d cur a) r' := by
  obtain ⟨w,hw,hl⟩ := h
  refine ⟨w ++ [a],by rw [read_append,hw]; rfl,?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem Prefix.finish {d : Q → A → Q} {B : ℕ} {seed cur : Q × Q}
    {r : Fin (B+1)} (h : Prefix d B seed cur r) : Walk (pairStep d) cur B seed := by
  obtain ⟨w,hw,hl⟩ := h
  exact (walk_spec _ _ _ _).mpr ⟨w,hw,by omega⟩

private def Inv (d : Q → A → Q) (B : ℕ) : Vertex Q A B → Prop
  | none => VerifiesFailure d B
  | some none => True
  | some (some (phase,t,cur,fuel)) =>
    t.Valid ∧
    (if phase=0 then Prefix d B (pairStep d t.pair t.a) cur fuel
    else Walk (pairStep d) t.pair B (pairStep d t.pair t.a) ∧
      if phase=1 then Prefix d B (pairStep d t.pair t.b) cur fuel
      else Walk (pairStep d) t.pair B (pairStep d t.pair t.b) ∧
        Prefix d B t.pair cur fuel)

private theorem preserves {d : Q → A → Q} {B : ℕ} {p q : Vertex Q A B}
    (h : Edge d B p q) (hp : Inv d B p) : Inv d B q := by
  cases h with
  | begin t ht => exact ⟨ht,Prefix.start d B _⟩
  | @read phase t cur fuel fuel' a hr =>
    by_cases hZ : phase=0
    · simp only [Inv,running,hZ,if_true] at hp ⊢
      exact ⟨hp.1,hp.2.step a hr⟩
    · by_cases hO : phase=1
      · simp only [Inv,running,hZ,hO,if_true,if_false] at hp ⊢
        exact ⟨hp.1,hp.2.1,hp.2.2.step a hr⟩
      · simp only [Inv,running,hZ,hO,if_false] at hp ⊢
        exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.step a hr⟩
  | @first t r =>
    change t.Valid ∧ Prefix d B _ _ _ at hp
    change t.Valid ∧ Walk _ t.pair B _ ∧ Prefix d B _ _ _
    exact ⟨hp.1,hp.2.finish,Prefix.start d B _⟩
  | @second t r =>
    change t.Valid ∧ Walk _ t.pair B _ ∧ Prefix d B _ _ _ at hp
    change t.Valid ∧ Walk _ t.pair B _ ∧ Walk _ t.pair B _ ∧ Prefix d B _ _ _
    exact ⟨hp.1,hp.2.1,hp.2.2.finish,Prefix.start d B _⟩
  | @third t r =>
    change t.Valid ∧ Walk _ t.pair B _ ∧ Walk _ t.pair B _ ∧ Prefix d B _ _ _ at hp
    exact ⟨t.pair,hp.1.1,t.2.1,t.a,t.b,hp.1.2,hp.2.1,hp.2.2.1,hp.2.2.2.finish⟩

private theorem extends_walk (d : Q → A → Q) (B : ℕ) (phase : Fin 3) (t : Ticket Q A)
    (cur goal : Q × Q) (r : Fin (B+1)) (h : Walk (pairStep d) goal r.val cur) :
    ∃ r', ReflTransGen (Edge d B) (running phase t cur r) (running phase t goal r') := by
  obtain ⟨w,hw,hl⟩ := (walk_spec _ _ _ _).mp h
  clear h
  induction w generalizing cur r with
  | nil =>
    change cur=goal at hw
    subst cur
    exact ⟨r,.refl⟩
  | cons a w ih =>
    let r' : Fin (B+1) := ⟨r.val-1,lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
    have hh : r'.val+1 = r.val := by
      simp only [List.length_cons] at hl
      dsimp [r']
      omega
    have hl' : w.length ≤ r'.val := by simp only [List.length_cons] at hl; omega
    obtain ⟨r'',hp⟩ := ih (pairStep d cur a) r' hw hl'
    exact ⟨r'',ReflTransGen.head (Edge.read a hh) hp⟩

theorem accepts_iff_stream (d : Q → A → Q) (B : ℕ) :
    ReflTransGen (Edge d B) start accept ↔ VerifiesFailure d B := by
  constructor
  · intro h
    have hI {x : Vertex Q A B} (hc : ReflTransGen (Edge d B) start x) : Inv d B x := by
      induction hc with
      | refl => trivial
      | tail _ hh ih => exact preserves hh ih
    exact hI h
  · rintro ⟨p,hp,z,a,b,hab,h₁,h₂,h₃⟩
    let t : Ticket Q A := (p,z,a,b)
    have ht : t.Valid := ⟨hp,hab⟩
    obtain ⟨r₁,hr₁⟩ := extends_walk d B 0 t (pairStep d p a) p (full B) h₁
    obtain ⟨r₂,hr₂⟩ := extends_walk d B 1 t (pairStep d p b) p (full B) h₂
    obtain ⟨r₃,hr₃⟩ := extends_walk d B 2 t p (z,z) (full B) h₃
    exact ReflTransGen.head (Edge.begin t ht)
      (hr₁.trans (ReflTransGen.head Edge.first
        (hr₂.trans (ReflTransGen.head Edge.second (hr₃.tail Edge.third)))))

theorem vertex_card (n m B : ℕ) :
    Fintype.card (Vertex (Fin n) (Fin m) B) = 3*n^5*m^2*(B+1)+2 := by
  simp only [Vertex,Ticket,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

theorem vertex_bound (n m : ℕ) :
    Fintype.card (Vertex (Fin n) (Fin m) (n^2-1)) ≤ 3*(n+m+2)^9+2 := by
  cases n with
  | zero => simp [vertex_card]
  | succ n =>
    rw [vertex_card, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos _))]
    simp only [Nat.succ_eq_add_one]
    calc
      _ = 3*(n+1)^7*m^2+2 := by ring
      _ ≤ 3*(n+1+m+2)^7*(n+1+m+2)^2+2 := by gcongr <;> omega
      _ = _ := by ring

end P11.FixedTyping.LabelledGraph.Stream.Config
