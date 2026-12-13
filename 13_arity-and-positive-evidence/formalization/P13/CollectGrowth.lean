import P13.CollectShape

/-! The sharp growth degree in Paper 13, Theorem 3.5: exactly one
unbounded exponent is needed for each key of the executable scan. -/
namespace P13.Collect

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A S : Type*} [Semigroup S]

abbrev Frame (A : Type*) (c : ℕ) := ShortWord A c × ShortWord A c × ShortWord A c

def Frame.spell {c : ℕ} (f : Frame A c) (n : ℕ) : Word A :=
  f.1.val * f.2.1.val^n * f.2.2.val

abbrev Skeleton (A : Type*) (c k : ℕ) := (Fin k → Frame A c) × ShortWord A c

def spell {c k : ℕ} (f : Skeleton A c k) (e : Fin k → ℕ) : Word A :=
  (List.ofFn fun i => (f.1 i).spell (e i)).prod * f.2.val

def OnePowerShape (c k : ℕ) (w : Word A) : Prop :=
  ∃ (f : Skeleton A c k) (e : Fin k → ℕ), spell f e = w

private theorem word_length_le_prod {w : Word A} {xs : List (Word A)} (h : w ∈ xs) :
    w.length ≤ xs.prod.length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.prod_cons,FreeMonoid.length_mul]
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (ih hx).trans (Nat.le_add_left _ _)

private theorem exponent_le {c k N : ℕ} (f : Skeleton A c k) (e : Fin k → ℕ)
    (h : (spell f e).length ≤ N) (i : Fin k) (hne : (f.1 i).2.1.val ≠ 1) :
    e i ≤ N := by
  have hp : 1 ≤ (f.1 i).2.1.val.length := Nat.pos_of_ne_zero
    (fun hz => hne (FreeMonoid.length_eq_zero.mp hz))
  have hm : (f.1 i).spell (e i) ∈ List.ofFn (fun j => (f.1 j).spell (e j)) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  have h1 := word_length_le_prod hm
  simp only [Frame.spell,FreeMonoid.length_mul,len_pow] at h1
  have h2 : e i ≤ (f.1 i).2.1.val.length * e i := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (e i) hp
  simp only [spell,Frame.spell,FreeMonoid.length_mul] at h
  omega

private def Coord (A : Type*) (c k N : ℕ) := Skeleton A c k × (Fin k → Fin (N+1))
private instance [Finite A] (c k N : ℕ) : Finite (Coord A c k N) := by
  unfold Coord
  infer_instance

private def decode {c k N : ℕ} (x : Coord A c k N) : Word A :=
  spell x.1 (fun i => (x.2 i).val)

private theorem encode {c k N : ℕ} {w : Word A}
    (h : OnePowerShape c k w) (hw : w.length ≤ N) :
    ∃ x : Coord A c k N, decode x = w := by
  classical
  obtain ⟨f,e,rfl⟩ := h
  let clip (i : Fin k) : Fin (N+1) :=
    if h : (f.1 i).2.1.val=1 then ⟨0,Nat.succ_pos _⟩
    else ⟨e i,Nat.lt_succ_of_le (exponent_le f e hw i h)⟩
  refine ⟨⟨f,clip⟩,?_⟩
  have hs (i : Fin k) : (f.1 i).spell (clip i).val = (f.1 i).spell (e i) := by
    by_cases h : (f.1 i).2.1.val=1 <;> simp [clip,Frame.spell,h]
  change (List.ofFn fun i => (f.1 i).spell (clip i).val).prod * f.2.val = _
  simp only [hs,spell]

theorem one_power_card [Finite A] (c k : ℕ) :
    ∀ N : ℕ, ({w : Word A | w.length≤N ∧ OnePowerShape c k w}).ncard ≤
      Nat.card (Skeleton A c k)*(N+1)^k := by
  classical
  intro N
  let U : Set (Coord A c k N) := Set.univ
  have hf : U.Finite := Set.toFinite _
  have hs : {w : Word A | w.length≤N ∧ OnePowerShape c k w} ⊆ decode '' U := by
    intro w hw
    obtain ⟨x,hx⟩ := encode hw.2 hw.1
    exact ⟨x,Set.mem_univ _,hx⟩
  calc
    _ ≤ (decode '' U).ncard := Set.ncard_le_ncard hs (hf.image _)
    _ ≤ U.ncard := Set.ncard_image_le hf
    _ = Nat.card (Skeleton A c k)*(N+1)^k := by
      letI : Fintype (Skeleton A c k) := Fintype.ofFinite _
      letI : Fintype (Coord A c k N) := Fintype.ofFinite _
      change (Set.univ : Set (Coord A c k N)).ncard = _
      rw [Set.ncard_univ]
      change Nat.card (Skeleton A c k × (Fin k → Fin (N+1))) = _
      rw [Nat.card_prod]
      simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

private def blank (c : ℕ) : ShortWord A c := ⟨1,by simp⟩

private def emptySlot (c : ℕ) : Frame A c × ℕ := (⟨blank c,blank c,blank c⟩,0)

private theorem emptySlots_render (c t : ℕ) :
    ((List.replicate t (emptySlot (A:=A) c)).map (fun p => p.1.spell p.2)).prod = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ,ih,Frame.spell,blank,emptySlot]

private theorem pad_frames {c k : ℕ} (ps : List (Frame A c × ℕ))
    (hp : ps.length≤k) (r : ShortWord A c) :
    OnePowerShape c k ((ps.map fun p => p.1.spell p.2).prod * r.val) := by
  let qs := ps ++ List.replicate (k-ps.length) (emptySlot c)
  have hq : qs.length=k := by
    simp only [qs,List.length_append,List.length_replicate]
    omega
  let f (i : Fin k) : Frame A c × ℕ := qs[i.val]'(hq.symm ▸ i.isLt)
  have he : List.ofFn f = qs := by
    apply List.ext_getElem (by rw [List.length_ofFn,hq])
    intro i hi _
    simp only [List.getElem_ofFn,f]
  refine ⟨(fun i => (f i).1,r), fun i => (f i).2,?_⟩
  change (List.ofFn ((fun p : Frame A c × ℕ => p.1.spell p.2) ∘ f)).prod * r.val = _
  rw [← List.map_ofFn,he]
  simp only [qs,List.map_append,List.prod_append,emptySlots_render,mul_one]

private def toFrame {c : ℕ} (e : Entry A) (he : e.key.length=c) : Frame A c := by
  simp only [Entry.key,LoopCut.z,pow_one,FreeMonoid.length_mul] at he
  exact ⟨⟨e.cut.pre.val,by omega⟩,⟨e.cut.u,by omega⟩,
    ⟨e.cut.anchor.val*e.cut.post.val,by simp only [FreeMonoid.length_mul]; omega⟩⟩

private theorem frame_spells {c : ℕ} (e : Entry A) (he : e.key.length=c) :
    (toFrame e he).spell (e.extra+1) = e.render := by
  simp [toFrame,Frame.spell,Entry.render,LoopCut.z,mul_assoc]

private theorem frames_of_entries {c : ℕ} (es : List (Entry A))
    (h : ∀ e ∈ es, e.key.length=c) :
    ∃ ps : List (Frame A c × ℕ), ps.length=es.length ∧
      (ps.map fun p => p.1.spell p.2).prod = render es := by
  induction es with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨ps,hL,hR⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    let f := toFrame e (h e List.mem_cons_self)
    exact ⟨(f,e.extra+1)::ps,by simp [hL],
      by simp only [List.map_cons,List.prod_cons,hR,render_cons,f,frame_spells]⟩

theorem scan_one_power [Fintype A] (s : PosWord A →ₙ* S) {c : ℕ}
    {es : List (Entry A)} {r : Word A} (hI : Invariant s c es) (hr : r.length<c) :
    OnePowerShape c (Fintype.card A^c) (render es*r) := by
  obtain ⟨ps,hL,hR⟩ := frames_of_entries es (fun e he => (hI.2 e he).1)
  have h := pad_frames ps (hL ▸ keys_card s hI) (⟨r,hr.le⟩ : ShortWord A c)
  simpa only [hR] using h

theorem normalize_one_power [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : Word A) :
    let c := blockLength A S
    OnePowerShape c (Fintype.card A^c) (normalize s w) := by
  have hI : Invariant s (blockLength A S) [] := ⟨List.nodup_nil,by simp⟩
  have h := scan_correct s w.length [] w (Nat.le_refl _) hI
  exact scan_one_power s h.2.1 h.1

end P13.Collect
