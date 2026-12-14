import P13.DiagnosticSupport.DFSKosaraju

/-! Root identifiers written to an indexed output store. The extensional
function updates below model single writes, not function lookup chains
as the cost model. -/
namespace P11.GraphDFS

variable {V : Type*} [DecidableEq V]

def put (labels : V → V) (p root : V) : V → V :=
  fun q => if q=p then root else labels q

def labelRow (root : V) (ps : List V) (labels : V → V) : V → V :=
  ps.foldr (fun p f => put f p root) labels

theorem labelRow_hit (root : V) (ps : List V) (labels : V → V)
    (x : V) (hx : x ∈ ps) : labelRow root ps labels x = root := by
  induction ps with
  | nil => simp at hx
  | cons p ps ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [labelRow,put]
    · by_cases h : x=p
      · simp [labelRow,put,h]
      ·
          change (if x=p then root else labelRow root ps labels x) = root
          rw [if_neg h,ih hx]

theorem labelRow_miss (root : V) (ps : List V) (labels : V → V)
    (x : V) (hx : x ∉ ps) : labelRow root ps labels x = labels x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons,not_or] at hx
    change (if x=p then root else labelRow root ps labels x) = labels x
    rw [if_neg hx.1,ih hx.2]

def assign (C : List (V × List V)) : V → V :=
  C.foldr (fun row f => labelRow row.1 row.2 f) id

def writes : List (V × List V) → ℕ
  | [] => 0
  | c::C => c.2.length+writes C

omit [DecidableEq V] in
theorem writes_eq (C : List (V × List V)) :
    writes C = (C.map Prod.snd).flatten.length := by
  induction C with
  | nil => rfl
  | cons c C ih => simp only [writes,List.map_cons,List.flatten_cons,List.length_append,ih]

theorem assign_label (C : List (V × List V)) (hN : (C.map Prod.snd).flatten.Nodup)
    {c : V × List V} (hc : c ∈ C) {x : V} (hx : x ∈ c.2) :
    assign C x = c.1 := by
  induction C with
  | nil => simp at hc
  | cons row C ih =>
    change labelRow row.1 row.2 (assign C) x = c.1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact labelRow_hit _ _ _ _ hx
    · change (row.2 ++ (C.map Prod.snd).flatten).Nodup at hN
      obtain ⟨_,ht,hd⟩ := List.nodup_append.mp hN
      have hx' : x ∈ (C.map Prod.snd).flatten :=
        List.mem_flatten.mpr ⟨c.2,List.mem_map.mpr ⟨c,hc,rfl⟩,hx⟩
      rw [labelRow_miss _ _ _ _ (fun h => hd h hx'),ih ht hc]

theorem Blocks.assign_iff {adj : V → List V} {out : List V} {C : List (V × List V)}
    (B : Blocks adj out C) (all : ∀ x, x ∈ out) (hn : out.Nodup) (p q : V) :
    assign C p = assign C q ↔ Same adj p q := by
  have hN : (C.map Prod.snd).flatten.Nodup := B.grouping.symm ▸ hn
  constructor
  · intro he
    have hcomp (x : V) : ∃ c ∈ C, x ∈ c.2 := by
      obtain ⟨c,hc,hx,_⟩ := (B.share_iff all x x).mp (Same.refl _ _)
      exact ⟨c,hc,hx⟩
    obtain ⟨c,hc,hp⟩ := hcomp p
    obtain ⟨d,hd,hq⟩ := hcomp q
    rw [assign_label C hN hc hp,assign_label C hN hd hq] at he
    exact ((B.exactClass c hc p).mp hp).symm.trans
      (he.symm ▸ (B.exactClass d hd q).mp hq)
  · intro h
    obtain ⟨c,hc,hp,hq⟩ := (B.share_iff all p q).mp h
    rw [assign_label C hN hc hp,assign_label C hN hc hq]

end P11.GraphDFS
