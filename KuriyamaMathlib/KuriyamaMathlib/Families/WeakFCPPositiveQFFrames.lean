import KuriyamaMathlib.Families.WeakFCPPositiveBinaryFrames
import KuriyamaMathlib.Families.WeakFCPPositiveS23Sound

/-! Two frame tests determine the balanced first block.
For Q, a hash inside the candidate would make the two
opposite inequalities inconsistent. For F, the absence
of a hash would make them inconsistent instead. -/
namespace KuriyamaMathlib.WeakFCPWitness
open Letter
open PositiveNT

theorem hashTail_empty_or_cons (y : Word Letter) (hy : y∈HashTail) :
    y=[] ∨ ∃ v∈V, y=[hash]++v := by
  obtain ⟨blocks,hb,he⟩ := hy
  cases blocks with
  | nil => exact Or.inl (by simpa using he)
  | cons w ws =>
    refine Or.inr ⟨w++(ws.map (fun x => hash::x)).flatten,?_ ,?_⟩
    · exact V_append _ _ (V0_subset_V (hb w (by simp)))
        (hashTail_subset_V ⟨ws,fun x hx => hb x (List.mem_cons_of_mem _ hx),rfl⟩)
    · simpa using he

theorem Q_frames_iff (x : Word Letter) :
    (x++[hash,c,d]∈Lplus ∧ [a]++x++[b,hash,d,e]∈Lplus) ↔ x∈Balanced := by
  constructor
  · rintro ⟨h1,h2⟩
    have hg := (cd_suffix_iff (x++[hash])).mp (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
    have hl := (binary_de_suffix_iff ([a]++x++[b]) hash (Or.inr (Or.inr rfl))).mp
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2)
    have hx : x∈V := V_left_of_append (firstGE_V hg)
    obtain ⟨w,hw,y,hy,he⟩ := V_decompose x hx
    rcases hashTail_empty_or_cons y hy with hnil | ⟨v,hv,hy'⟩
    · have hx' : x=w := by simpa [hnil] using he
      subst y
      simp only [List.append_nil] at *
      subst x
      have hge := firstGE_at_hash w [] hw (by simpa using hg)
      have hab : [a]++w++[b]∈V0 :=
        V0_append _ _ (V0_append _ _ (by simp [V0]) hw) (by simp [V0])
      have hle := firstLE_at_hash ([a]++w++[b]) [] hab (by simpa using hl)
      refine ⟨hw,?_⟩
      simp [List.count_append] at hle
      omega
    · have hx' : x=w++[hash]++v := by simp only [he,hy',List.append_assoc]
      have hge := firstGE_at_hash w (v++[hash]) hw (by
        simpa only [hx',List.append_assoc] using hg)
      have hwa : [a]++w∈V0 := V0_append _ _ (by simp [V0]) hw
      have hle := firstLE_at_hash ([a]++w) (v++[b]++[hash]) hwa (by
        simpa only [hx',List.append_assoc] using hl)
      simp [List.count_append] at hle
      omega
  · intro hx
    have hhash : [hash]∈HashTail := ⟨[[]],by simp [V0],rfl⟩
    have hg : FirstGE (x++[hash]) := ⟨x,hx.1,[hash],hhash,rfl,by have h:=hx.2; omega⟩
    have hab : [a]++x++[b]∈V0 :=
      V0_append _ _ (V0_append _ _ (by simp [V0]) hx.1) (by simp [V0])
    have hl : FirstLE (([a]++x++[b])++[hash]) := by
      refine ⟨_,hab,[hash],hhash,rfl,?_⟩
      simp [List.count_append]
      have hb := hx.2
      omega
    constructor
    · have h := (cd_suffix_iff _).mpr hg
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
    · have h := (binary_de_suffix_iff _ hash (Or.inr (Or.inr rfl))).mpr hl
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem F_frames_iff (x : Word Letter) :
    (x++[c,d]∈Lplus ∧ x++[a,d,e]∈Lplus) ↔ x∈positiveYield F := by
  constructor
  · rintro ⟨h1,h2⟩
    have hg := (cd_suffix_iff x).mp h1
    have hl := (binary_de_suffix_iff x a (Or.inl rfl)).mp h2
    obtain ⟨w,hw,y,hy,he,hge⟩ := hg
    rcases hashTail_empty_or_cons y hy with hnil | ⟨v,hv,hy'⟩
    · have hx : x=w := by simpa [hnil] using he
      subst y
      simp only [List.append_nil] at *
      subst x
      have hwa : w++[a]∈V0 := V0_append _ _ hw (by simp [V0])
      have hle := firstLE_binary (w++[a]) hwa hl
      simp [List.count_append] at hle
      omega
    · have hx : x=w++[hash]++v := by simp only [he,hy',List.append_assoc]
      have hle := firstLE_at_hash w (v++[a]) hw
        (by simpa only [hx,List.append_assoc] using hl)
      exact ⟨w,⟨hw,by omega⟩,v,hv,hx⟩
  · rintro ⟨w,hw,v,hv,rfl⟩
    have h1 : [hash]++v∈HashTail := hash_cons_mem v hv
    have hv' : v++[a]∈V := V_append _ _ hv (by simp [V])
    have h2 : [hash]++(v++[a])∈HashTail := hash_cons_mem _ hv'
    have hg : FirstGE (w++[hash]++v) :=
      ⟨w,hw.1,_,h1,by simp only [List.append_assoc],by have h:=hw.2; omega⟩
    have hl : FirstLE ((w++[hash]++v)++[a]) :=
      ⟨w,hw.1,_,h2,by simp only [List.append_assoc],by have h:=hw.2; omega⟩
    exact ⟨(cd_suffix_iff _).mpr hg,(binary_de_suffix_iff _ a (Or.inl rfl)).mpr hl⟩

theorem positive_Q_frame_identity :
    exemplars Lplus (↑(positiveFrames Q) : Set (Context Letter))=positiveYield Q := by
  ext x
  change (∀ C∈(↑(positiveFrames Q) : Set (Context Letter)), C.1++x++C.2∈Lplus) ↔ x∈Balanced
  constructor
  · intro h
    apply (Q_frames_iff x).mp
    exact ⟨by simpa using h ([],[hash,c,d]) (by simp [positiveFrames]),
      h ([a],[b,hash,d,e]) (by simp [positiveFrames])⟩
  · intro h C hc
    have hh := (Q_frames_iff x).mpr h
    have hC : C=([],[hash,c,d]) ∨ C=([a],[b,hash,d,e]) := by
      simpa [positiveFrames] using hc
    rcases hC with rfl | rfl
    · simpa using hh.1
    · exact hh.2

theorem positive_F_frame_identity :
    exemplars Lplus (↑(positiveFrames F) : Set (Context Letter))=positiveYield F := by
  ext x
  change (∀ C∈(↑(positiveFrames F) : Set (Context Letter)), C.1++x++C.2∈Lplus) ↔ x∈positiveYield F
  constructor
  · intro h
    apply (F_frames_iff x).mp
    exact ⟨by simpa using h ([],[c,d]) (by simp [positiveFrames]),
      by simpa using h ([],[a,d,e]) (by simp [positiveFrames])⟩
  · intro h C hc
    have hh := (F_frames_iff x).mpr h
    have hC : C=([],[c,d]) ∨ C=([],[a,d,e]) := by
      simpa [positiveFrames] using hc
    rcases hC with rfl | rfl
    · simpa using hh.1
    · simpa using hh.2

end KuriyamaMathlib.WeakFCPWitness
