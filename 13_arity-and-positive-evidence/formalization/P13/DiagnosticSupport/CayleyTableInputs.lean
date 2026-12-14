import P13.DiagnosticSupport.CayleyFibreCertificate
import P13.DiagnosticSupport.CayleyPathTable

namespace P11.FixedTyping.Cayley

open WordWork
variable {A S : Type*} [Semigroup S] [DecidableEq S]
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def vertices (nodes : List S) : List (WithOne S) := 1 :: nodes.map (fun p : S => ↑p)

omit [Semigroup S] [DecidableEq S] in
theorem vertices_complete (nodes : List S) (h : ∀ p : S, p ∈ nodes) :
    ∀ p, p ∈ vertices nodes := by
  intro p
  induction p using WithOne.recOneCoe with
  | one => exact List.mem_cons_self ..
  | coe p => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h p,rfl⟩)

omit [Semigroup S] [DecidableEq S] in
@[simp] theorem vertices_length (nodes : List S) : (vertices nodes).length = nodes.length+1 := by
  simp [vertices]

def pathBudget (q a n : ℕ) : ℕ :=
  1+3*q+n*(2+q*((a+1)*(2*q+5)+3))

/-- Compute one prefix table. The word to an old vertex is the stored
start entry for one path calculation with that vertex as target. -/
def prefixes (f : A → S) (nodes : List S) (L : List A) : Work (Table (WithOne S) A) :=
  let Q := vertices nodes
  WordWork.map (fun p => (settle (step f) Q L p nodes.length).thenDo
    (fun T => (get 1 T).thenDo (fun x => Work.ret (p,x)))) Q

theorem prefixes_length (f : A → S) (nodes : List S) (L : List A) :
    (prefixes f nodes L).value.length = nodes.length+1 := by
  simp only [prefixes,map_value,List.length_map,vertices_length]

theorem prefixes_steps (f : A → S) (nodes : List S) (L : List A) :
    (prefixes f nodes L).steps ≤
      1+(nodes.length+1)*(pathBudget (nodes.length+1) L.length nodes.length+
        2*(nodes.length+1)+5) := by
  let Q := vertices nodes
  unfold prefixes
  have h := map_steps (fun p => (settle (step f) Q L p nodes.length).thenDo
    (fun T => (get 1 T).thenDo (fun x => Work.ret (p,x)))) Q
    (pathBudget Q.length L.length nodes.length+2*Q.length+4) (by
      intro p _
      have hs := settle_steps (step f) Q L p nodes.length
      have hg := get_steps 1 (settle (step f) Q L p nodes.length).value
      rw [settle_length] at hg
      simp only [Work.thenDo,Work.ret,pathBudget]
      omega)
  simpa only [Q,vertices_length,show ∀ x y : ℕ, x+y+4+1=x+y+5 from fun _ _ => rfl] using h

theorem prefix_get (f : A → S) (nodes : List S) (L : List A)
    (hnodes : ∀ p : S, p ∈ nodes) (p : WithOne S) :
    (get p (prefixes f nodes L).value).value =
      (get 1 (settle (step f) (vertices nodes) L p nodes.length).value).value := by
  simp only [prefixes,map_value,Work.thenDo,Work.ret]
  exact get_map _ _ (vertices_complete nodes hnodes p)

def suffixes (f : A → S) (nodes : List S) (L : List A) (e : S) :
    Work (Table (WithOne S) A) :=
  settle (step f) (vertices nodes) L e (nodes.length-1)

theorem suffixes_steps (f : A → S) (nodes : List S) (L : List A) (e : S) :
    (suffixes f nodes L e).steps ≤ pathBudget (nodes.length+1) L.length (nodes.length-1) := by
  simpa only [suffixes,pathBudget,vertices_length] using
    settle_steps (step f) (vertices nodes) L (e : WithOne S) (nodes.length-1)

section Correctness
variable [Fintype S]

omit [Semigroup S] in
private theorem card_eq_length {nodes : List S} (hN : nodes.Nodup) (h : ∀ p : S, p ∈ nodes) :
    Fintype.card S = nodes.length := by
  rw [← List.toFinset_card_of_nodup hN,show nodes.toFinset = Finset.univ by ext p; simp [h p],
    Finset.card_univ]

theorem prefix_complete (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (nodes : List S) (hN : nodes.Nodup) (hnodes : ∀ p : S, p ∈ nodes)
    (L : List A) (hL : ∀ a, a ∈ L) (p : WithOne S) :
    ∃ w, (get p (prefixes (fun a => s (letter a)) nodes L).value).value = some w := by
  let f := fun a => s (letter a)
  obtain ⟨w,hw,hl⟩ := exists_prefix f p (run_onto s onto p)
  rw [card_eq_length hN hnodes] at hl
  rw [prefix_get f nodes L hnodes]
  exact settle_complete (step f) (vertices nodes) L p (vertices_complete nodes hnodes) hL
    nodes.length 1 hw hl

theorem suffix_complete (f : A → S) (nodes : List S) (hN : nodes.Nodup)
    (hnodes : ∀ p : S, p ∈ nodes) (L : List A) (hL : ∀ a, a ∈ L) {p e : S}
    (h : ∃ w, run (step f) p w = (e : WithOne S)) :
    ∃ w, (get (p : WithOne S) (suffixes f nodes L e).value).value = some w := by
  obtain ⟨w,hw,hl⟩ := exists_suffix f h
  rw [card_eq_length hN hnodes] at hl
  exact settle_complete (step f) (vertices nodes) L e (vertices_complete nodes hnodes) hL
    (nodes.length-1) p hw (by omega)

noncomputable def tableNames (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (nodes : List S) (hN : nodes.Nodup) (hnodes : ∀ p : S, p ∈ nodes) (L : List A)
    (hL : ∀ a, a ∈ L) (e : S) : Names (fun a => s (letter a)) e nodes.length := by
  let f := fun a => s (letter a)
  let U := (prefixes f nodes L).value
  let V := (suffixes f nodes L e).value
  let u (p : WithOne S) := (get p U).value.getD []
  let v (p : S) := (get (p : WithOne S) V).value.getD []
  refine ⟨u,v,?_,?_,?_,?_,?_,?_⟩
  · have h₀ := settle_target (step f) (vertices nodes) L 1
      (vertices_complete nodes hnodes 1) nodes.length
    simp only [u,U,prefix_get f nodes L hnodes,h₀,Option.getD_some]
  · intro p
    obtain ⟨w,hw⟩ := prefix_complete s onto nodes hN hnodes L hL p
    change run (step f) 1 (u p) = p
    simp only [u,show (get p U).value = some w from hw,Option.getD_some]
    rw [prefix_get f nodes L hnodes] at hw
    exact (settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ hw).1
  · intro p
    obtain ⟨w,hw⟩ := prefix_complete s onto nodes hN hnodes L hL p
    simp only [u,show (get p U).value = some w from hw,Option.getD_some]
    rw [prefix_get f nodes L hnodes] at hw
    exact (settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ hw).2
  · simp only [v,V,suffixes]
    rw [settle_target (step f) (vertices nodes) L e (vertices_complete nodes hnodes _) _]
    rfl
  · intro p hp
    obtain ⟨w,hw⟩ := suffix_complete f nodes hN hnodes L hL hp
    change run (step f) p (v p) = (e : WithOne S)
    simp only [v,show (get (p : WithOne S) V).value = some w from hw,Option.getD_some]
    exact (settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ hw).1
  · intro p hp
    obtain ⟨w,hw⟩ := suffix_complete f nodes hN hnodes L hL hp
    simp only [v,show (get (p : WithOne S) V).value = some w from hw,Option.getD_some]
    have hlen := (settle_sound _ _ _ _ _ (vertices_complete nodes hnodes) _ hw).2
    change w.length ≤ nodes.length-1 at hlen
    have hpos : 0 < nodes.length := List.length_pos_of_mem (hnodes p)
    omega

end Correctness
end P11.FixedTyping.Cayley
