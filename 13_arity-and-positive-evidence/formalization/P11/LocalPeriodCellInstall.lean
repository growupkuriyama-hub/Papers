import P11.LocalPeriodTripleCuts

/-! Relate the actual word mask of the cell construction to its
corner product and to strict shortening. -/

namespace P11.FixedTyping.LocalPeriod

open FreeMonoid

variable {A : Type*}

def vectorCells (part mid : List A) : List (List A) → List Bool → List A
  | m::ms,b::bs => part ++ (if b then m else mid) ++ part ++ vectorCells part mid ms bs
  | _,_ => []

private theorem cellWords_shift (part mid : List A) (f : ℕ → Bool) (xs : List (List A))
    (k i : ℕ) : cellWords part mid f xs (k+i)=cellWords part mid (fun j => f (k+j)) xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [cellWords,Nat.add_assoc,ih]

theorem vectorCells_eq (part mid : List A) {mids : List (List A)} {flags : List Bool}
    (h : mids.length=flags.length) :
    vectorCells part mid mids flags = cellWords part mid (fun j => flags[j]?.getD false) mids 0 := by
  induction mids generalizing flags with
  | nil => cases flags <;> rfl
  | cons x xs ih =>
    cases flags with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.add_left_inj] at h
      simp only [vectorCells,cellWords,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add,ih h]
      rw [show (1:ℕ)=1+0 by rfl,cellWords_shift]
      simp only [Nat.add_comm 1,List.getElem?_cons_succ]

theorem vectorCells_savings (part mid : List A) {mids : List (List A)} {flags : List Bool}
    (h : mids.length=flags.length) (hshort : ∀ m∈mids, m.length<mid.length) :
    (vectorCells part mid mids flags).length+flags.count true ≤
      mids.length*(part.length+mid.length+part.length) := by
  induction mids generalizing flags with
  | nil =>
    have hn : flags=[] := by simpa using h.symm
    simp [hn,vectorCells]
  | cons x xs ih =>
    cases flags with
    | nil => simp at h
    | cons b bs =>
      have hs := hshort x List.mem_cons_self
      have hh := ih (by simpa using h) (fun m hm => hshort m (List.mem_cons_of_mem _ hm))
      cases b <;>
        simp [vectorCells,List.length_append,Nat.add_mul,Nat.one_mul,List.count_cons_of_ne] <;> omega

theorem selectedCells_zip {M : Type*} [Monoid M] [DecidableEq M] (t : M)
    (r : ℕ) (xs : List M) :
    List.zipWith (fun x (b : Bool) => if b then x else 1) xs ((selectedCells t r xs).map Prod.fst) =
      (selectedCells t r xs).map Prod.snd := by
  induction xs generalizing r with
  | nil => simp [selectedCells]
  | cons x xs ih =>
    cases r with
    | zero => simp [selectedCells,List.zipWith_cons_cons,ih]
    | succ r =>
      by_cases hx : x=t <;> simp [selectedCells,hx,List.zipWith_cons_cons,ih]

section Corner

variable {S : Type*} [Semigroup S] {e : S} (he : e*e=e)
variable (s : PosWord A →ₙ* S)

noncomputable def proposedCorner (xs : List A) : Corner e :=
  Corner.cap he (extendTyping s (ofList xs))

theorem cell_type {part mid candidate : List A}
    (ht : extendTyping s (ofList part)=(e : WithOne S))
    (hm : extendTyping s (ofList mid)=(e : WithOne S)) (b : Bool) :
    letI := Corner.monoid e he
    extendTyping s (ofList (part++(if b then candidate else mid)++part)) =
      (↑(if b then proposedCorner he s candidate else (1 : Corner e)).val : WithOne S) := by
  letI := Corner.monoid e he
  cases b
  · simp only [Bool.false_eq_true,if_false,ofList_append,map_mul,ht,hm,Corner.val_one]
    rw [← WithOne.coe_mul,he,← WithOne.coe_mul,he]
  · simp only [if_true,ofList_append,map_mul,ht,proposedCorner,Corner.coe_cap]

theorem vectorCells_type {part mid : List A} {mids : List (List A)} {flags : List Bool}
    (ht : extendTyping s (ofList part)=(e : WithOne S))
    (hm : extendTyping s (ofList mid)=(e : WithOne S))
    (hn : mids≠[]) (h : mids.length=flags.length) :
    letI := Corner.monoid e he
    extendTyping s (ofList (vectorCells part mid mids flags)) =
      (((List.zipWith (fun x (b : Bool) => if b then x else 1) (mids.map (proposedCorner he s))
        flags).prod.val : S) : WithOne S) := by
  letI := Corner.monoid e he
  induction mids generalizing flags with
  | nil => exact (hn rfl).elim
  | cons x xs ih =>
    cases flags with
    | nil => simp at h
    | cons b bs =>
      have heq : xs.length=bs.length := by simpa using h
      by_cases hw : xs=[]
      · subst xs
        have hb : bs=[] := by simpa using heq.symm
        subst bs
        simpa only [vectorCells,List.append_nil,List.map_cons,List.map_nil,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.prod_cons,List.prod_nil,mul_one] using cell_type he s ht hm b
      · simp only [vectorCells,List.map_cons,List.zipWith_cons_cons,List.prod_cons,Corner.val_mul,WithOne.coe_mul]
        rw [ofList_append,map_mul,cell_type he s ht hm,ih hw heq]

end Corner


private theorem old_cells_type {S : Type*} [Semigroup S] {e : S}
    (he : e*e=e) (s : PosWord A →ₙ* S) {part mid : List A}
    (ht : extendTyping s (ofList part)=(e : WithOne S))
    (hm : extendTyping s (ofList mid)=(e : WithOne S)) (n : ℕ) :
    extendTyping s (ofList (List.replicate (n+1) (part++mid++part)).flatten)=(e : WithOne S) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil,ofList_append,map_mul,ht,hm,← WithOne.coe_mul,he]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ofList_append,map_mul,ih]
    simp only [ofList_append,map_mul,ht,hm,← WithOne.coe_mul,he]

open BinaryCFG

/-- Construct a genuinely shorter interval in the minimal ideal by
choosing equal proposed corner types in the independently replayable
cells. The surrounding two words are unchanged. -/
theorem exists_short_minimal_cells {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    {e : S} (he : e*e=e) (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition K s) (onto : Function.Surjective s)
    {T r n : ℕ} (short : ShortChoice G T) (p : Parse G X) (hmin : p.typedShortest (extendTyping s))
    (pre part mid post : List A)
    (hOld : p.yield=pre++(List.replicate n (part++mid++part)).flatten++post)
    (ht : extendTyping s (ofList part)=(e : WithOne S))
    (hm : extendTyping s (ofList mid)=(e : WithOne S))
    (hSize : (2*p.height+1)*T<mid.length)
    (hr : 0<r) (hn : r*Fintype.card (Corner e)≤n)
    (hid : letI := Corner.monoid e he; ∀ x : Corner e, x^r*x^r=x^r) :
    ∃ (q : Parse G X) (v : PosWord A),
      q.yield=pre++v.val.toList++post ∧ s v ∈ K.carrier ∧
      s v*s v=s v ∧ e*s v=s v ∧ s v*e=s v ∧
      v.val.length<n*(part.length+mid.length+part.length) := by
  classical
  letI := Corner.monoid e he
  obtain ⟨mids,hLen,hBound,hReplay⟩ := replay_cell_middles short p pre part mid post n hOld
  let ps := mids.map (proposedCorner he s)
  have hp : r*Fintype.card (Corner e)≤ps.length := by simp [ps,hLen,hn]
  obtain ⟨t,hChosen,hCount,hProd,hIdem⟩ := repeated_idempotent_cells r hr hid ps hp
  let codes := selectedCells t r ps
  let flags := codes.map Prod.fst
  have hflags : mids.length=flags.length := by simp [flags,codes,ps] at hChosen ⊢; exact hChosen.symm
  have hflagCount : flags.count true=r := by
    dsimp only [flags,codes]
    rw [List.count_eq_countP,List.countP_map]
    simpa [Function.comp_def] using hCount
  let use : ℕ → Bool := fun j => flags[j]?.getD false
  obtain ⟨q,hq⟩ := hReplay use
  let txt := vectorCells part mid mids flags
  have htxt : q.yield=pre++txt++post := by
    rw [hq]
    exact congrArg (fun w => pre++w++post) (vectorCells_eq part mid hflags).symm
  let k : Corner e := t^r
  have hn₀ : 0<n :=
    (Nat.mul_pos hr (show 0<Fintype.card (Corner e) from Fintype.card_pos)).trans_le hn
  have hne : mids≠[] := fun h => by simp [h] at hLen; omega
  have hσ : extendTyping s (ofList txt)=(k.val : WithOne S) := by
    have hh := vectorCells_type he s ht hm hne hflags
    change extendTyping s (ofList txt) =
      (↑(List.zipWith (fun x (b : Bool) => if b then x else 1) ps flags).prod.val : WithOne S) at hh
    dsimp only [flags,codes] at hh
    rw [selectedCells_zip,hProd] at hh
    exact hh
  have hpos : ofList txt ≠ 1 := by
    intro h
    rw [h,map_one] at hσ
    exact WithOne.one_ne_coe hσ
  let v : PosWord A := ⟨ofList txt,hpos⟩
  have hv : s v=k.val := by
    change extendTyping s v.val=(k.val : WithOne S) at hσ
    rw [extendTyping_pos] at hσ
    exact WithOne.coe_inj.mp hσ
  have hsh : txt.length < n*(part.length+mid.length+part.length) := by
    have hh := vectorCells_savings part mid hflags (fun w hw => (hBound w hw).trans_lt hSize)
    change txt.length+flags.count true≤mids.length*(part.length+mid.length+part.length) at hh
    rw [hflagCount,hLen] at hh
    omega
  let un := (List.replicate n (part++mid++part)).flatten
  have hOldType : extendTyping s (ofList un)=(e : WithOne S) := by
    obtain ⟨m,hm'⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
    unfold un
    rw [hm']
    exact old_cells_type he s ht hm m
  have hupos : ofList un ≠ 1 := by
    intro h
    rw [h,map_one] at hOldType
    exact WithOne.one_ne_coe hOldType
  let u : PosWord A := ⟨ofList un,hupos⟩
  have hu : s u=e := by
    change extendTyping s u.val=(e : WithOne S) at hOldType
    rw [extendTyping_pos] at hOldType
    exact WithOne.coe_inj.mp hOldType
  have hId : s v*s v=s v := by
    rw [hv]
    exact congrArg Subtype.val hIdem
  have hl : e*s v=s v := by rw [hv]; exact k.property.1
  have hh : s v*e=s v := by rw [hv]; exact k.property.2
  have hlen : un.length=n*(part.length+mid.length+part.length) := by
    simp [un,List.length_flatten,List.sum_replicate,Nat.nsmul_eq_mul,Nat.add_assoc]
  have hshort : q.yield.length<p.yield.length := by
    rw [htxt,hOld]
    simp only [List.length_append]
    change pre.length+txt.length+post.length<pre.length+un.length+post.length
    omega
  have hU : ofList p.yield=ofList pre*u.val*ofList post := by rw [hOld]; simp [u,un,ofList_append,mul_assoc]
  have hV : ofList q.yield=ofList pre*v.val*ofList post := by rw [htxt]; simp [v,ofList_append,mul_assoc]
  have hK := shorter_idempotent_in_minimal K s hF onto hmin hshort hU hV
    (by rw [hu,he]) hId (by rwa [hu])
  refine ⟨q,v,htxt,hK,hId,hl,hh,?_⟩
  simpa [v] using hsh


theorem powerWord_add (a : List A) (i j : ℕ) :
    powerWord a (i+j)=powerWord a i++powerWord a j := by
  induction i with
  | zero => simp [powerWord]
  | succ i ih =>
    rw [Nat.succ_add,powerWord,powerWord,ih,List.append_assoc]

theorem powerWord_ofList (a : List A) (i : ℕ) :
    ofList (powerWord a i)=(ofList a)^i := by
  induction i with
  | zero => simp [powerWord]
  | succ i ih => rw [powerWord,ofList_append,ih,pow_succ']

private theorem word_tiling (a : List A) (H n : ℕ) :
    (List.replicate n (a++powerWord a (H+1)++a)).flatten=
      powerWord a (n*(H+3)) := by
  have hc : a++powerWord a (H+1)++a=powerWord a (H+3) := by
    calc
      _ = powerWord a 1 ++ (powerWord a (H+1) ++ powerWord a 1) := by
        rw [show powerWord a 1 = a by simp [powerWord],List.append_assoc]
      _ = powerWord a (1+((H+1)+1)) := by
        rw [powerWord_add a 1 ((H+1)+1),powerWord_add a (H+1) 1]
      _ = _ := by rw [show 1+((H+1)+1)=H+3 by omega]
  induction n with
  | zero => simp [powerWord]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,hc,Nat.succ_mul,Nat.add_comm (n*(H+3))]
    exact (powerWord_add a (H+3) (n*(H+3))).symm

private theorem idempotent_pow_succ {S : Type*} [Monoid S] {x : S} (hx : x*x=x) (n : ℕ) :
    x^(n+1)=x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+1=(n+1)+1 by rfl,pow_succ,ih,hx]

/-- The full cell alternative inside an aligned power in one actual
typed-shortest source. A fixed suitable corner exponent suffices;
the manuscript can choose any witness bounded in the typing. -/
theorem exists_power_cell_alternative {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    {e : S} (he : e*e=e) (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition K s) (onto : Function.Surjective s)
    {T r H : ℕ} (short : ShortChoice G T) (p : Parse G X) (hmin : p.typedShortest (extendTyping s))
    (pre a post : List A) (ha : 0<a.length)
    (hH : (2*p.height+1)*T≤H)
    (hOld : p.yield=pre++powerWord a ((r*Fintype.card S)*(H+3))++post)
    (ht : extendTyping s (ofList a)=(e : WithOne S))
    (hr : 0<r) (hid : letI := Corner.monoid e he; ∀ x : Corner e, x^r*x^r=x^r) :
    ∃ (q : Parse G X) (v : PosWord A),
      q.yield=pre++v.val.toList++post ∧ s v ∈ K.carrier ∧
      s v*s v=s v ∧ e*s v=s v ∧ s v*e=s v ∧
      v.val.length<((r*Fintype.card S)*(H+3))*a.length := by
  have hOld' := hOld
  rw [← word_tiling] at hOld'
  have he' : (e : WithOne S)*(e : WithOne S)=(e : WithOne S) := by rw [← WithOne.coe_mul,he]
  have hmid : extendTyping s (ofList (powerWord a (H+1)))=(e : WithOne S) := by
    rw [powerWord_ofList,map_pow,ht,idempotent_pow_succ he']
  have hlong : (2*p.height+1)*T < (powerWord a (H+1)).length := by
    rw [powerWord_length]
    have hl := Nat.mul_le_mul_left (H+1) (show 1≤a.length from ha)
    simp only [Nat.mul_one] at hl
    omega
  obtain ⟨q,v,hq,hK,hidem,hl,hh,hsize⟩ :=
    exists_short_minimal_cells he K s hF onto short p hmin pre a (powerWord a (H+1)) post
      hOld' ht hmid hlong hr (Nat.mul_le_mul_left r (Corner.card_le (e:=e))) hid
  refine ⟨q,v,hq,hK,hidem,hl,hh,?_⟩
  simp only [powerWord_length] at hsize
  have heq : (H+3)*a.length=a.length+(H+1)*a.length+a.length := by
    rw [Nat.add_mul H 3,Nat.add_mul H 1,Nat.one_mul]
    omega
  rwa [Nat.mul_assoc,heq]

end P11.FixedTyping.LocalPeriod
