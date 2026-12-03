import KuriyamaMathlib.Distribution.FiniteFrameObstruction
import KuriyamaMathlib.CFG.ObservationInterface

/-! The concrete languages of the weak-FCP counterexample in
Paper 09, prop:weak-not-preserved. All words use the enlarged alphabet;
Lprime is the old language, not an approximation by bounded words. -/
namespace KuriyamaMathlib.WeakFCPWitness

inductive Letter
  | a | b | c | d | e | f | hash | dollar | percent | atSign
  deriving DecidableEq, Fintype, Repr
open Letter

def V0 : Set (Word Letter) := {w | ∀ x ∈ w, x=a ∨ x=b}
def V : Set (Word Letter) := {w | ∀ x ∈ w, x=a ∨ x=b ∨ x=hash}

def HashTail : Set (Word Letter) :=
  {w | ∃ blocks : List (Word Letter), (∀ x ∈ blocks, x ∈ V0) ∧
    w=(blocks.map (fun x => hash::x)).flatten}

def eraseHash (w : Word Letter) : Word Letter := w.filter (· != hash)
def powWord (x : Letter) (n : Nat) : Word Letter := List.replicate n x

def mirrorLang (marker : Letter) : Set (Word Letter) :=
  {w | ∃ v ∈ V, w=v++[marker]++(eraseHash v).reverse}

def L1 := mirrorLang dollar
def L1at := mirrorLang atSign

def L2 : Set (Word Letter) :=
  {s | ∃ w ∈ V0, ∃ y ∈ HashTail, ∃ z ∈ V0, ∃ i j : Nat,
    w.count b ≤ w.count a ∧ s=w++y++powWord c i++powWord d i++powWord e j++z}

def L3 : Set (Word Letter) :=
  {s | ∃ w ∈ V0, ∃ y ∈ HashTail, ∃ z ∈ V0, ∃ i j : Nat,
    w.count a ≤ w.count b ∧ s=w++y++powWord c i++powWord d j++powWord e j++z}

def L4 : Set (Word Letter) :=
  {s | ∃ v ∈ V, ∃ z ∈ V0, ∃ k l : Nat,
    s=v++[dollar]++z++powWord c k++[percent]++powWord f l}

def L5 : Set (Word Letter) :=
  {s | ∃ v ∈ V, ∃ z ∈ V0, ∃ i j k l : Nat, j≠k ∧
    s=v++powWord c i++powWord d i++powWord e j++z++powWord c k++[percent]++powWord f l}

def J0 : Set (Word Letter) :=
  {s | ∃ v ∈ V, ∃ z ∈ V0, ∃ i : Nat,
    s=v++powWord c i++powWord d i++powWord e i++z}

def L123 := (L1 ∪ L2) ∪ L3
def Lprime := (L123 ∪ L4) ∪ L5
def Lplus := Lprime ∪ L1at

theorem V0_subset_V : V0 ⊆ V := by
  intro w hw x hx
  rcases hw x hx with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem V_append (u v : Word Letter) (hu : u∈V) (hv : v∈V) : u++v∈V := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hu x h
  · exact hv x h

theorem V0_append (u v : Word Letter) (hu : u∈V0) (hv : v∈V0) : u++v∈V0 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hu x h
  · exact hv x h

theorem hashTail_subset_V : HashTail ⊆ V := by
  rintro w ⟨blocks,hb,rfl⟩
  induction blocks with
  | nil => simp [V]
  | cons x xs ih =>
    have hx := V0_subset_V (hb x (by simp))
    have hs : (xs.map (fun x => hash::x)).flatten ∈ V :=
      ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    apply V_append _ _ _ hs
    intro a' ha'
    rcases List.mem_cons.mp ha' with h | h
    · exact Or.inr (Or.inr h)
    · exact hx a' h

theorem V_decompose (v : Word Letter) (hv : v ∈ V) :
    ∃ w ∈ V0, ∃ y ∈ HashTail, v=w++y := by
  induction v with
  | nil => exact ⟨[],by simp [V0],[],⟨[],by simp,rfl⟩,rfl⟩
  | cons x xs ih =>
    obtain ⟨w,hw,y,hy,he⟩ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
    rcases hv x (by simp) with h | h | h
    · subst x
      refine ⟨a::w,?_,y,hy,by rw [he]; rfl⟩
      intro t ht
      rcases List.mem_cons.mp ht with h | h
      · exact Or.inl h
      · exact hw t h
    · subst x
      refine ⟨b::w,?_,y,hy,by rw [he]; rfl⟩
      intro t ht
      rcases List.mem_cons.mp ht with h | h
      · exact Or.inr h
      · exact hw t h
    · subst x
      obtain ⟨blocks,hb,hblocks⟩ := hy
      refine ⟨[],by simp [V0],hash::xs,?_,rfl⟩
      refine ⟨w::blocks,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hw
        · exact hb t ht
      · rw [he,hblocks]
        rfl

theorem J0_subset_L23 : J0 ⊆ L2 ∪ L3 := by
  rintro s ⟨v,hv,z,hz,i,rfl⟩
  obtain ⟨w,hw,y,hy,rfl⟩ := V_decompose v hv
  rcases le_total (w.count b) (w.count a) with h | h
  · exact Or.inl ⟨w,hw,y,hy,z,hz,i,i,h,rfl⟩
  · exact Or.inr ⟨w,hw,y,hy,z,hz,i,i,h,rfl⟩

theorem V_subset_J0 : V ⊆ J0 := by
  intro v hv
  exact ⟨v,hv,[],by simp [V0],0,by simp [powWord]⟩

theorem V_subset_L23 : V ⊆ L2 ∪ L3 :=
  V_subset_J0.trans J0_subset_L23

def Plain (w : Word Letter) : Prop := atSign ∉ w

theorem V_plain {w : Word Letter} (hw : w∈V) : Plain w := by
  intro h
  rcases hw atSign h with h | h | h <;> cases h

theorem V0_plain {w : Word Letter} (hw : w∈V0) : Plain w :=
  V_plain (V0_subset_V hw)

theorem plain_append (u v : Word Letter) : Plain (u++v) ↔ Plain u ∧ Plain v := by
  simp [Plain,List.mem_append]

theorem plain_pow (x : Letter) (h : x≠atSign) (n : Nat) : Plain (powWord x n) := by
  intro hm
  have he := List.eq_of_mem_replicate hm
  exact h he.symm

theorem eraseHash_reverse_plain {w : Word Letter} (hw : Plain w) :
    Plain (eraseHash w).reverse := by
  intro hm
  exact hw (List.mem_filter.mp (List.mem_reverse.mp hm)).1

theorem Lprime_plain : Lprime ⊆ {w | Plain w} := by
  intro s hs
  change Plain s
  change s ∈ (((L1 ∪ L2) ∪ L3) ∪ L4) ∪ L5 at hs
  rcases hs with ((h1 | h2) | h4) | h5
  · rcases h1 with h | h
    · obtain ⟨v,hv,rfl⟩ := h
      exact (plain_append _ _).mpr ⟨(plain_append _ _).mpr ⟨V_plain hv,by simp [Plain]⟩,
        eraseHash_reverse_plain (V_plain hv)⟩
    · obtain ⟨w,hw,y,hy,z,hz,i,j,_,rfl⟩ := h
      simp only [plain_append]
      exact ⟨⟨⟨⟨⟨V0_plain hw,V_plain (hashTail_subset_V hy)⟩,
        plain_pow c (by decide) i⟩,plain_pow d (by decide) i⟩,
        plain_pow e (by decide) j⟩,V0_plain hz⟩
  · obtain ⟨w,hw,y,hy,z,hz,i,j,_,rfl⟩ := h2
    simp only [plain_append]
    exact ⟨⟨⟨⟨⟨V0_plain hw,V_plain (hashTail_subset_V hy)⟩,
      plain_pow c (by decide) i⟩,plain_pow d (by decide) j⟩,
      plain_pow e (by decide) j⟩,V0_plain hz⟩
  · obtain ⟨v,hv,z,hz,k,l,rfl⟩ := h4
    simp only [plain_append]
    exact ⟨⟨⟨⟨⟨V_plain hv,by simp [Plain]⟩,V0_plain hz⟩,
      plain_pow c (by decide) k⟩,by simp [Plain]⟩,plain_pow f (by decide) l⟩
  · obtain ⟨v,hv,z,hz,i,j,k,l,_,rfl⟩ := h5
    simp only [plain_append]
    exact ⟨⟨⟨⟨⟨⟨⟨V_plain hv,plain_pow c (by decide) i⟩,
      plain_pow d (by decide) i⟩,plain_pow e (by decide) j⟩,V0_plain hz⟩,
      plain_pow c (by decide) k⟩,by simp [Plain]⟩,plain_pow f (by decide) l⟩

theorem L1at_marked {w : Word Letter} (hw : w∈L1at) : atSign∈w := by
  obtain ⟨v,hv,rfl⟩ := hw
  simp

theorem Lplus_plain_iff (w : Word Letter) (hw : Plain w) :
    w∈Lplus ↔ w∈Lprime := by
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · exact False.elim (hw (L1at_marked h))
  · exact Or.inl

end KuriyamaMathlib.WeakFCPWitness
