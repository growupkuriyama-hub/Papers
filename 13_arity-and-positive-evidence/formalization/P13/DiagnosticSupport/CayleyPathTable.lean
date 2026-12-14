import P13.DiagnosticSupport.CayleyShortPaths
import P13.DiagnosticSupport.WordWork

/-! A polynomial reference path search with materialized lists per round.
It reuses the first word found and never enumerates all paths. -/
namespace P11.FixedTyping.Cayley

open WordWork
variable {A Q : Type*} [DecidableEq Q]

abbrev Table (Q A : Type*) := List (Q × Option (List A))

def get (q : Q) : Table Q A → Work (Option (List A))
  | [] => ⟨none, 1⟩
  | (p,w) :: T => if q = p then ⟨w, 2⟩ else
      let z := get q T
      ⟨z.value,z.steps+2⟩

theorem get_steps (q : Q) (T : Table Q A) : (get q T).steps ≤ 2*T.length+1 := by
  induction T with
  | nil => rfl
  | cons p T ih =>
    by_cases h : q = p.1 <;> simp only [get,h,if_true,if_false,List.length_cons] <;> omega

theorem get_map (nodes : List Q) (g : Q → Option (List A)) {q : Q} (hq : q ∈ nodes) :
    (get q (nodes.map fun p => (p,g p))).value = g q := by
  induction nodes with
  | nil => simp at hq
  | cons p nodes ih =>
    by_cases hp : q=p
    · subst p; simp [get]
    · have hi := ih ((List.mem_cons.mp hq).resolve_left hp)
      simpa only [List.map_cons,get,if_neg hp] using hi

def extend (step : Q → A → Q) (T : Table Q A) (p : Q) : List A → Work (Option (List A))
  | [] => ⟨none, 1⟩
  | a :: L =>
    let h := get (step p a) T
    match h.value with
    | some w => ⟨some (a :: w),h.steps+4⟩
    | none => let r := extend step T p L
              ⟨r.value,h.steps+r.steps+4⟩

theorem extend_steps (step : Q → A → Q) (T : Table Q A) (p : Q) (L : List A) :
    (extend step T p L).steps ≤ 1+L.length*(2*T.length+5) := by
  induction L with
  | nil => simp [extend]
  | cons a L ih =>
    have hget := get_steps (step p a) T
    cases h : (get (step p a) T).value <;>
      simp only [extend,h,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

theorem extend_sound (step : Q → A → Q) (T : Table Q A) (p : Q) (L : List A) {w : List A}
    (h : (extend step T p L).value = some w) :
    ∃ a ∈ L, ∃ v, w = a :: v ∧ (get (step p a) T).value = some v := by
  induction L with
  | nil => simp [extend] at h
  | cons a L ih =>
    cases hs : (get (step p a) T).value with
    | none =>
      obtain ⟨b,hb,v,hw,hv⟩ := ih (by simpa only [extend,hs] using h)
      exact ⟨b,List.mem_cons_of_mem _ hb,v,hw,hv⟩
    | some v =>
      simp only [extend,hs,Option.some.injEq] at h
      exact ⟨a,List.mem_cons_self ..,v,h.symm,hs⟩

theorem extend_complete (step : Q → A → Q) (T : Table Q A) (p : Q)
    {a : A} {v : List A} (L : List A) (ha : a ∈ L)
    (hv : (get (step p a) T).value = some v) :
    ∃ w, (extend step T p L).value = some w := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    cases h : (get (step p b) T).value with
    | none =>
      rcases List.mem_cons.mp ha with h' | h'
      · subst b; rw [h] at hv; contradiction
      · simpa only [extend,h] using ih h'
    | some z => exact ⟨b :: z,by simp only [extend,h]⟩

def advance (step : Q → A → Q) (L : List A) (T : Table Q A) (p : Q) :
    Work (Option (List A)) :=
  let h := get p T
  match h.value with
  | some w => ⟨some w,h.steps+2⟩
  | none => let r := extend step T p L
            ⟨r.value,h.steps+r.steps+2⟩

theorem advance_steps (step : Q → A → Q) (L : List A) (T : Table Q A) (p : Q) :
    (advance step L T p).steps ≤ (L.length+1)*(2*T.length+5) := by
  have hget := get_steps p T
  have hext := extend_steps step T p L
  cases h : (get p T).value <;> simp only [advance,h,Nat.add_mul,Nat.one_mul] <;> omega

def settle (step : Q → A → Q) (nodes : List Q) (L : List A) (target : Q) :
    ℕ → Work (Table Q A)
  | 0 => WordWork.map (fun p => ⟨(p,if p=target then some [] else none),2⟩) nodes
  | n+1 => (settle step nodes L target n).thenDo
      (fun T => WordWork.map (fun p => (advance step L T p).thenDo
        (fun w => Work.ret (p,w))) nodes)

theorem settle_length (step : Q → A → Q) (nodes : List Q) (L : List A) (target : Q) (n : ℕ) :
    (settle step nodes L target n).value.length = nodes.length := by
  cases n <;> simp only [settle,Work.thenDo,map_value,List.length_map]

theorem settle_steps (step : Q → A → Q) (nodes : List Q) (L : List A) (target : Q) (n : ℕ) :
    (settle step nodes L target n).steps ≤
      1+3*nodes.length+n*(2+nodes.length*((L.length+1)*(2*nodes.length+5)+3)) := by
  induction n with
  | zero =>
    simpa [settle,Nat.mul_comm] using
      (map_steps (fun p : Q => (⟨(p,if p=target then some [] else none),2⟩ :
        Work (Q × Option (List A)))) nodes 2 (fun _ _ => le_rfl))
  | succ n ih =>
    let T := (settle step nodes L target n).value
    have hlen : T.length = nodes.length := settle_length step nodes L target n
    have hrow := map_steps (fun p : Q => (advance step L T p).thenDo
      (fun w => Work.ret (p,w))) nodes ((L.length+1)*(2*nodes.length+5)+2) (by
        intro p _
        have h := advance_steps step L T p
        rw [hlen] at h
        exact (show (advance step L T p).steps+1+1 ≤ _ by omega))
    change (settle step nodes L target n).steps + (WordWork.map
      (fun p : Q => (advance step L T p).thenDo (fun w => Work.ret (p,w))) nodes).steps + 1 ≤ _
    have hunfold (x : ℕ) : (n+1)*x = n*x+x := Nat.succ_mul n x
    rw [hunfold]
    rw [show ∀ x : ℕ, x+2+1=x+3 from fun _ => rfl] at hrow
    omega

theorem settle_get_zero (step : Q → A → Q) (nodes : List Q) (L : List A) (target p : Q)
    (hp : p ∈ nodes) :
    (get p (settle step nodes L target 0).value).value = if p=target then some [] else none := by
  rw [settle,map_value]
  exact get_map nodes _ hp

theorem settle_get_succ (step : Q → A → Q) (nodes : List Q) (L : List A) (target p : Q)
    (hp : p ∈ nodes) (n : ℕ) :
    (get p (settle step nodes L target (n+1)).value).value =
      (advance step L (settle step nodes L target n).value p).value := by
  simp only [settle,Work.thenDo,map_value,Work.ret]
  exact get_map nodes _ hp

theorem settle_target (step : Q → A → Q) (nodes : List Q) (L : List A) (target : Q)
    (h : target ∈ nodes) (n : ℕ) :
    (get target (settle step nodes L target n).value).value = some [] := by
  induction n with
  | zero => simp [settle_get_zero step nodes L target target h]
  | succ n ih => rw [settle_get_succ step nodes L target target h,advance,ih]

theorem settle_sound (step : Q → A → Q) (nodes : List Q) (L : List A) (target : Q) (n : ℕ)
    (hnodes : ∀ p, p ∈ nodes) (p : Q) {w : List A}
    (h : (get p (settle step nodes L target n).value).value = some w) :
    run step p w = target ∧ w.length ≤ n := by
  induction n generalizing p w with
  | zero =>
    rw [settle_get_zero step nodes L target p (hnodes p)] at h
    split at h
    · next hpt =>
      have hw := Option.some.inj h
      subst w
      exact ⟨hpt,le_rfl⟩
    · contradiction
  | succ n ih =>
    rw [settle_get_succ step nodes L target p (hnodes p) n] at h
    let T := (settle step nodes L target n).value
    cases h' : (get p T).value with
    | some v =>
      change (advance step L T p).value = some w at h
      simp only [advance,h',Option.some.injEq] at h
      subst v
      obtain ⟨hr,hl⟩ := ih p h'
      exact ⟨hr,hl.trans (Nat.le_succ n)⟩
    | none =>
      change (advance step L T p).value = some w at h
      simp only [advance,h'] at h
      obtain ⟨a,_,v,rfl,hv⟩ := extend_sound step T p L h
      obtain ⟨hr,hl⟩ := ih (step p a) hv
      exact ⟨hr,Nat.succ_le_succ hl⟩

theorem settle_complete (step : Q → A → Q) (nodes : List Q) (L : List A) (target : Q)
    (hnodes : ∀ p, p ∈ nodes) (hL : ∀ a, a ∈ L) (n : ℕ) (p : Q) {w : List A}
    (h : run step p w = target) (hl : w.length ≤ n) :
    ∃ v, (get p (settle step nodes L target n).value).value = some v := by
  induction n generalizing p w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst w
    change p = target at h
    subst p
    exact ⟨[],settle_target step nodes L target (hnodes _) 0⟩
  | succ n ih =>
    cases w with
    | nil =>
      change p = target at h
      subst p
      exact ⟨[],settle_target step nodes L target (hnodes _) _⟩
    | cons a v =>
      rw [settle_get_succ step nodes L target p (hnodes p) n]
      let T := (settle step nodes L target n).value
      change ∃ u, (advance step L T p).value = some u
      cases hp : (get p T).value with
      | some u => exact ⟨u,by simp only [advance,hp]⟩
      | none =>
        have hl' : v.length ≤ n := Nat.le_of_succ_le_succ hl
        obtain ⟨z,hz⟩ := ih (step p a) h hl'
        simpa only [advance,hp] using extend_complete step T p L (hL a) hz

end P11.FixedTyping.Cayley
