import P13.AppendixHeavyTokens
import P13.AppendixHeavyBufferList

/-! Spacing selection: reserve k active sites before each chosen
site and k after the last. Since each reserved site is positive,
its original material supplies a buffer of at least k letters. -/
namespace P13.AppendixHeavy
variable {A : Type*}

structure BufferedGroup (A : Type*) where
  gap : List (Token A)
  old : List A
  short : List A

def BufferedGroup.tokens (b : BufferedGroup A) := b.gap++[Token.site b.old b.short]
def BufferedGroup.entry (b : BufferedGroup A) : Entry A := ⟨oldTokens b.gap,b.old,b.short⟩

def asTokens (rs : List (BufferedGroup A)) : List (Token A) :=
  (rs.map BufferedGroup.tokens).flatten

def asEntries (rs : List (BufferedGroup A)) : List (Entry A) := rs.map BufferedGroup.entry

@[simp] theorem asTokens_append (rs ss : List (BufferedGroup A)) :
    asTokens (rs++ss)=asTokens rs++asTokens ss := by
  simp only [asTokens,List.map_append,List.flatten_append]

theorem collect_buffers (k c : ℕ) (xs : List (Token A))
    (hGood : ∀ x∈xs,x.Good) (hc : k+(k+1)*c≤countSites xs) :
    ∃ rs : List (BufferedGroup A),∃ tail : List (Token A),rs.length=c ∧
      asTokens rs++tail=xs ∧ k≤(oldTokens tail).length ∧
      ∀ b∈rs,k≤b.entry.gap.length ∧ b.short.length < b.old.length := by
  induction c generalizing xs with
  | zero =>
    have hk : k≤countSites xs := by simpa using hc
    exact ⟨[],xs,rfl,rfl,hk.trans (count_le_letters xs hGood),by simp⟩
  | succ c ih =>
    have hk : k<countSites xs := by
      rw [Nat.mul_succ] at hc
      omega
    obtain ⟨u,v,x,y,he,hu,hv⟩ := split_site xs k hk
    have hU : ∀ b∈u,b.Good := by
      intro b hb
      apply hGood b
      rw [he]
      exact List.mem_append_left _ hb
    have hV : ∀ b∈v,b.Good := by
      intro b hb
      apply hGood b
      rw [he]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    have hy : y.length < x.length := by
      apply hGood (.site x y)
      rw [he]
      exact List.mem_append_right _ List.mem_cons_self
    have hC : k+(k+1)*c≤countSites v := by
      rw [Nat.mul_succ,hv] at hc
      omega
    obtain ⟨rs,tail,hLen,hEq,hT,hEach⟩ := ih v hV hC
    let b : BufferedGroup A := ⟨u,x,y⟩
    refine ⟨b::rs,tail,by simp [hLen],?_,hT,?_⟩
    · change (u++[Token.site x y])++asTokens rs++tail=xs
      rw [List.append_assoc,hEq,List.append_assoc]
      exact he.symm
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|hr
      · exact ⟨hu ▸ count_le_letters u hU,hy⟩
      · exact hEach a hr

theorem rendered_replay (b : Bool) (rs : List (BufferedGroup A)) :
    Replay (asTokens rs) (render b (asEntries rs)) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    have ht : Token.Allows (.site r.old r.short) (middle b r.entry) := by
      cases b
      · exact .inl rfl
      · exact .inr rfl
    have hh := (Replay.old r.gap).append (Replay.cons ht Replay.nil)
    have he : Replay r.tokens (r.entry.gap++middle b r.entry) := by
      simpa only [BufferedGroup.tokens,BufferedGroup.entry,List.append_nil] using hh
    exact he.append ih

theorem rendering_old (rs : List (BufferedGroup A)) :
    render false (asEntries rs)=oldTokens (asTokens rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change r.entry.gap++r.old++render false (asEntries rs)=oldTokens (r.tokens++asTokens rs)
    simp [BufferedGroup.tokens,BufferedGroup.entry,ih,List.append_assoc,Token.old,oldTokens]

theorem replay_onlyInterval (rs : List (BufferedGroup A)) (tail : List (Token A)) {i j : ℕ}
    (h : i≤j) : Replay (asTokens rs++tail)
      (onlyInterval (asEntries rs) (oldTokens tail) i j) := by
  have hp : rs=rs.take i++(rs.drop i).take (j-i)++rs.drop j := by
    have hh := List.take_append_drop (j-i) (rs.drop i)
    rw [List.drop_drop,show i+(j-i)=j by omega] at hh
    rw [List.append_assoc,hh,List.take_append_drop]
  have hFirst := rendered_replay false (rs.take i)
  have hMiddle := rendered_replay true ((rs.drop i).take (j-i))
  have hLast := rendered_replay false (rs.drop j)
  have he := ((hFirst.append hMiddle).append hLast).append (Replay.old tail)
  have hTok : asTokens (rs.take i)++asTokens ((rs.drop i).take (j-i))++asTokens (rs.drop j)=asTokens rs := by
    rw [←asTokens_append,←asTokens_append,←hp]
  rw [hTok] at he
  simpa only [onlyInterval,asEntries,List.map_take,List.map_drop] using he

end P13.AppendixHeavy
