import P13.WordRuntime.MeteredSpanSemantics

/-! Link the measured reconstruction and measured span membership
without a noncomputable label enumeration. -/
namespace P11.WordWork.Span

open FreeMonoid P11.WordWork.Factors P11.FixedTyping P11.FixedTyping.DirectWordRec
variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]

variable (f : A → S) (ds : List (List A)) (w : List A)

private theorem boundedName {x : List A} (hx : x ∈ (compile f ds).value.names) :
    x.length+1≤budget ds := by
  obtain ⟨l,r,hr⟩ := compile_names.mp hx
  have h := datum_le_budget hr
  simp only [List.length_append] at h
  omega

private theorem names_of_append {x y : List A}
    (h : x++y ∈ (compile f ds).value.names) :
    x ∈ (compile f ds).value.names ∧ y ∈ (compile f ds).value.names := by
  obtain ⟨l,r,hm⟩ := compile_names.mp h
  exact ⟨compile_names.mpr ⟨l,y++r,by simpa only [List.append_assoc] using hm⟩,
    compile_names.mpr ⟨l++x,r,by simpa only [List.append_assoc] using hm⟩⟩

theorem compiled_closed (q : Chart.Rule (Cell w))
    (hq : q ∈ (combined (compile f ds).value w).value) :
    q.1.1 ∈ (compile f ds).value.names ∧
      ∀ c ∈ q.2, c.1 ∈ (compile f ds).value.names := by
  have h := (combined_mem _ _ q).mp hq
  cases h with
  | empty h => exact ⟨(compile_empty.mp h).1,by simp⟩
  | letter h _ _ => exact ⟨(compile_letter.mp h).1,by simp⟩
  | single h _ =>
    obtain ⟨_,l,r,hl,hr⟩ := compile_unit.mp h
    refine ⟨compile_names.mpr ⟨l,r,hl⟩,?_⟩
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact compile_names.mpr ⟨l,r,hr⟩
  | pair h _ _ =>
    obtain ⟨hx,he⟩ := compile_pair.mp h
    obtain ⟨hl,hr⟩ := names_of_append f ds (he.symm ▸ hx)
    refine ⟨hx,?_⟩
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact hl
    · exact hr

theorem compiled_finals (c : Cell w) (hc : c ∈ (finals (compile f ds).value w).value) :
    c.1 ∈ (compile f ds).value.names := by
  simp only [finals,map_value,Work.ret,List.mem_map] at hc
  obtain ⟨x,hx,rfl⟩ := hc
  exact compile_names.mpr ⟨[],[],by simpa [compile,Work.thenDo] using hx⟩

def query : Work Bool :=
  (compile f ds).thenDo (fun G => accept G w)

theorem query_raw_spec : (query f ds w).value=true ↔ ofList w ∈ (compile f ds).value.raw.lang :=
  accept_spec _ _ (fun q hq => (compiled_closed f ds w q hq).1)

theorem query_spec [Fintype A] :
    (query f ds w).value=true ↔ ofList w ∈ (grammar (tableTyping f) (data ds.toFinset)).lang := by
  rw [query_raw_spec,compile_lang]

end P11.WordWork.Span
