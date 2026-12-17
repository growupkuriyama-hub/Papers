import P11.LowerTokenRecovery

/-! Token-level observations from equal literal factors. A token
with a previous token has its whole identifying prefix in the
factor. A token with a next token has its whole identifying suffix
in the factor. This avoids reconstructing any unobserved boundary. -/
namespace P11.FixedTyping.LowerTokenLists

open FreeMonoid LowerCodeWords LowerEncodedMarkers LowerTokenRecovery LowerSourceParser

variable {A : Type*}

theorem offset_lt_width {a xi : FreeMonoid A} (hd : 0 < a.length) :
    offset a xi < width a xi :=
  Nat.mul_lt_mul_of_pos_right (by omega) hd

theorem read_codeword {a b xi : FreeMonoid A} (h : a.length = b.length)
    {w : List Letter} {j i : ℕ} (hj : j < w.length) (hi : i < width a xi) :
    read a b xi w (j*width a xi+i) = (code a b xi w[j]).toList[i]? := by
  have hp : (encode a b xi (w.take j)).length = j*width a xi := by
    simp [encode_length h, List.length_take, min_eq_left hj.le]
  unfold LowerEncodedMarkers.read
  rw [encode_split hj, ← hp]
  exact segment_lookup _ _ _ (by rw [code_length h]; exact hi)

private theorem len_toList {a b xi : FreeMonoid A} (h : a.length = b.length) (x : Letter) :
    (code a b xi x).toList.length = width a xi := code_length h x

/-- One and the same token position in the two factor occurrences,
provided an entire identifying prefix or suffix remains in view. -/
theorem aligned_token_value {a b xi : FreeMonoid A} (h : a.length = b.length) (hne : a ≠ b)
    (hd : 0 < a.length) {u v : List Letter} {j l p q e t : ℕ}
    (hj : j < u.length) (hl : l < v.length)
    (h₁ : p+t = j*width a xi+offset a xi)
    (h₂ : q+t = l*width a xi+offset a xi)
    (he : t < e)
    (hvisible : offset a xi ≤ t ∨ t+(width a xi-offset a xi) ≤ e)
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    u[j] = v[l] := by
  let k := width a xi
  let o := offset a xi
  change p+t = j*k+o at h₁
  change q+t = l*k+o at h₂
  have ho : o < k := offset_lt_width hd
  rcases hvisible with hpre | hsuf
  · apply prefix_recovers_token h hne (cut := o) le_rfl
    apply List.ext_getElem?
    intro bidx
    by_cases hbidx : bidx < o
    · have hrel : t-o+bidx < e := by omega
      have hh := hsame (t-o+bidx) hrel
      have hu : p+(t-o+bidx) = j*k+bidx := by omega
      have hv : q+(t-o+bidx) = l*k+bidx := by omega
      rw [hu,hv,read_codeword h hj (hbidx.trans ho),read_codeword h hl (hbidx.trans ho)] at hh
      simpa only [List.getElem?_take_of_lt hbidx] using hh
    · have hn₁ : ((code a b xi u[j]).toList.take o).length ≤ bidx := by
        rw [List.length_take]
        exact (min_le_left _ _).trans (Nat.le_of_not_gt hbidx)
      have hn₂ : ((code a b xi v[l]).toList.take o).length ≤ bidx := by
        rw [List.length_take]
        exact (min_le_left _ _).trans (Nat.le_of_not_gt hbidx)
      rw [List.getElem?_eq_none hn₁, List.getElem?_eq_none hn₂]
  · apply suffix_recovers_token h hne (cut := o) le_rfl
    apply List.ext_getElem?
    intro bidx
    by_cases hbidx : bidx < k-o
    · have hrel : t+bidx < e := by omega
      have hoff : o+bidx < k := by omega
      have hh := hsame (t+bidx) hrel
      have hu : p+(t+bidx) = j*k+(o+bidx) := by omega
      have hv : q+(t+bidx) = l*k+(o+bidx) := by omega
      rw [hu,hv,read_codeword h hj hoff,read_codeword h hl hoff] at hh
      simpa only [List.getElem?_drop] using hh
    · have hn₁ : ((code a b xi u[j]).toList.drop o).length ≤ bidx := by
        rw [List.length_drop, len_toList h]
        exact Nat.le_of_not_gt hbidx
      have hn₂ : ((code a b xi v[l]).toList.drop o).length ≤ bidx := by
        rw [List.length_drop, len_toList h]
        exact Nat.le_of_not_gt hbidx
      rw [List.getElem?_eq_none hn₁, List.getElem?_eq_none hn₂]

/-- Optional token at a literal offset. None indicates a letter
position not tagged as a token. -/
def tokenAt (k o : ℕ) (w : List Letter) (p : ℕ) : Option Letter :=
  if p%k = o then w[p/k]? else none

theorem tokenAt_designated {k o j : ℕ} (h : o < k) (w : List Letter) :
    tokenAt k o w (j*k+o) = w[j]? := by
  have hk : 0 < k := by omega
  have hm : (j*k+o)%k = o := by rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  have hd : (j*k+o)/k = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hk, Nat.div_eq_of_lt h, Nat.add_zero]
  simp [tokenAt,hm,hd]

private theorem token_visible {k o p e j l : ℕ} (ho : o < k)
    (h₀ : p ≤ j*k+o) (h₁ : (j+1)*k+o < p+e)
    (ht₀ : p ≤ l*k+o) :
    o ≤ l*k+o-p ∨ (l*k+o-p)+(k-o) ≤ e := by
  rcases le_or_gt l j with h | h
  · right
    have h' := Nat.mul_le_mul_right k h
    rw [Nat.add_mul, Nat.one_mul] at h₁
    omega
  · left
    have h' : (j+1)*k ≤ l*k := Nat.mul_le_mul_right k h
    rw [Nat.add_mul, Nat.one_mul] at h'
    omega

private theorem token_mod {k o i : ℕ} (hm : i%k = o) :
    i = i/k*k+o := by
  have h := Nat.div_add_mod i k
  rw [hm, Nat.mul_comm] at h
  exact h.symm

/-- At an agreed residue, all visible token values agree. -/
theorem visible_trace_agrees {a b xi : FreeMonoid A}
    (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p q e : ℕ}
    (hu : p+e ≤ (encode a b xi u).length) (hv : q+e ≤ (encode a b xi v).length)
    (hr : p % width a xi = q % width a xi)
    (hvisible : ∀ t < e, (p+t)%width a xi = offset a xi →
      offset a xi ≤ t ∨ t+(width a xi-offset a xi) ≤ e)
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    ∀ t < e, tokenAt (width a xi) (offset a xi) u (p+t) =
      tokenAt (width a xi) (offset a xi) v (q+t) := by
  let k := width a xi
  let o := offset a xi
  have ho : o < k := offset_lt_width hd
  have hk : 0 < k := Nat.zero_le o |>.trans_lt ho
  change p ≡ q [MOD k] at hr
  rw [encode_length h] at hu hv
  change p+e ≤ u.length*k at hu
  change q+e ≤ v.length*k at hv
  intro t ht
  have hr' := hr.add_right t
  change (p+t)%k = (q+t)%k at hr'
  by_cases hm : (p+t)%k = o
  · have hm' : (q+t)%k = o := hr'.symm.trans hm
    let l := (p+t)/k
    let l' := (q+t)/k
    have hx : p+t = l*k+o := token_mod hm
    have hy : q+t = l'*k+o := token_mod hm'
    have hl : l < u.length := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hl' : l' < v.length := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
    have hvis' : o ≤ t ∨ t+(k-o) ≤ e := hvisible t ht hm
    have he := aligned_token_value h hne hd hl hl' hx hy ht hvis' hsame
    change tokenAt k o u (p+t) = tokenAt k o v (q+t)
    rw [hx,hy,tokenAt_designated ho,tokenAt_designated ho,
      List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl', he]
  · have hm' : (q+t)%k ≠ o := fun he => hm (hr'.trans he)
    change tokenAt k o u (p+t) = tokenAt k o v (q+t)
    simp [tokenAt,hm,hm']

/-- Two-token factors have identical optional token traces at every
relative offset in every occurrence of the same literal factor. -/
theorem token_trace_invariance {a b xi : FreeMonoid A}
    (hpr : Primitive a) (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p q e j : ℕ}
    (hu : p+e ≤ (encode a b xi u).length) (hv : q+e ≤ (encode a b xi v).length)
    (h₀ : p ≤ j*width a xi+offset a xi)
    (h₁ : (j+1)*width a xi+offset a xi < p+e)
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    ∀ t < e, tokenAt (width a xi) (offset a xi) u (p+t) =
      tokenAt (width a xi) (offset a xi) v (q+t) := by
  apply visible_trace_agrees hd h hne hu hv
    (equal_factor_start_residue hpr hd h hne hu hv h₀ h₁ hsame) _ hsame
  intro t _ hm
  have hx := token_mod hm
  have hvis := token_visible (offset_lt_width hd) h₀ h₁
    (show p ≤ ((p+t)/width a xi)*width a xi+offset a xi by omega)
  simpa only [← hx, Nat.add_sub_cancel_left] using hvis

def tokens (k o : ℕ) (w : List Letter) (p e : ℕ) : List Letter :=
  (List.range e).filterMap (fun t => tokenAt k o w (p+t))

theorem tokens_eq_of_trace {k o : ℕ} {u v : List Letter} {p q e : ℕ}
    (ht : ∀ t < e, tokenAt k o u (p+t) = tokenAt k o v (q+t)) :
    tokens k o u p e = tokens k o v q e :=
  List.filterMap_congr (fun i hi => ht i (List.mem_range.mp hi))

theorem tokens_append (k o : ℕ) (w : List Letter) (p e f : ℕ) :
    tokens k o w p (e+f) = tokens k o w p e ++ tokens k o w (p+e) f := by
  simp [tokens, List.range_add, List.filterMap_map, Function.comp_def, Nat.add_assoc]

theorem prefix_tokens_agree {a b xi : FreeMonoid A}
    (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {e : ℕ}
    (hu : e ≤ (encode a b xi u).length) (hv : e ≤ (encode a b xi v).length)
    (hsame : ∀ i < e, read a b xi u i = read a b xi v i) :
    tokens (width a xi) (offset a xi) u 0 e = tokens (width a xi) (offset a xi) v 0 e := by
  apply tokens_eq_of_trace
  apply visible_trace_agrees hd h hne (by simpa using hu) (by simpa using hv) rfl _
    (by simpa using hsame)
  intro t _ ht
  left
  rw [← ht, Nat.zero_add]
  exact Nat.mod_le _ _

theorem suffix_tokens_agree {a b xi : FreeMonoid A}
    (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p q e : ℕ}
    (hu : p+e = (encode a b xi u).length) (hv : q+e = (encode a b xi v).length)
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    tokens (width a xi) (offset a xi) u p e = tokens (width a xi) (offset a xi) v q e := by
  have h₁ := hu
  have h₂ := hv
  rw [encode_length h] at h₁ h₂
  have hr := LowerCodePositions.same_right_residue h₁ h₂
  apply tokens_eq_of_trace
  apply visible_trace_agrees hd h hne hu.le hv.le hr _ hsame
  intro t ht hm
  right
  let k := width a xi
  let o := offset a xi
  have ho : o < k := offset_lt_width hd
  have hk := Nat.zero_le o |>.trans_lt ho
  let l := (p+t)/k
  have hx : p+t = l*k+o := token_mod hm
  change p+e = u.length*k at h₁
  have hl : l < u.length := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  have hcut : (l+1)*k ≤ u.length*k := Nat.mul_le_mul_right k hl
  rw [Nat.add_mul, Nat.one_mul] at hcut
  change t+(k-o) ≤ e
  omega

theorem middle_tokens_agree {a b xi : FreeMonoid A}
    (hpr : Primitive a) (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p q e j : ℕ}
    (hu : p+e ≤ (encode a b xi u).length) (hv : q+e ≤ (encode a b xi v).length)
    (h₀ : p ≤ j*width a xi+offset a xi)
    (h₁ : (j+1)*width a xi+offset a xi < p+e)
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    tokens (width a xi) (offset a xi) u p e = tokens (width a xi) (offset a xi) v q e :=
  tokens_eq_of_trace (token_trace_invariance hpr hd h hne hu hv h₀ h₁ hsame)

private theorem filterMap_unique {X Y : Type*} {xs : List X} {f : X → Option Y}
    {x : X} {y : Y} (hd : xs.Nodup) (hx : x ∈ xs) (hy : f x = some y)
    (hf : ∀ z ∈ xs, z ≠ x → f z = none) : xs.filterMap f = [y] := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    obtain ⟨hnot, hd⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with rfl | hx
    · have hh : xs.filterMap f = [] :=
        List.filterMap_eq_nil_iff.mpr (fun u hu => hf u (List.mem_cons_of_mem _ hu)
          (fun eq => hnot (eq ▸ hu)))
      simp [List.filterMap_cons, hy, hh]
    · have hn : z ≠ x := fun he => hnot (he.symm ▸ hx)
      rw [List.filterMap_cons, hf z (by simp) hn]
      exact ih hd hx (fun u hu => hf u (List.mem_cons_of_mem _ hu))

private theorem single_block_tokens {k o : ℕ} (ho : o < k) (a : Letter) (u : List Letter) :
    tokens k o (a::u) 0 k = [a] := by
  unfold tokens
  apply filterMap_unique List.nodup_range (List.mem_range.mpr ho)
  · simp [tokenAt, Nat.mod_eq_of_lt ho, Nat.div_eq_of_lt ho]
  · intro i hi he
    simp [tokenAt, Nat.mod_eq_of_lt (List.mem_range.mp hi), he]

private theorem tokenAt_shift {k o : ℕ} (hk : 0 < k) (a : Letter) (u : List Letter) (i : ℕ) :
    tokenAt k o (a::u) (k+i) = tokenAt k o u i := by
  have hd : (k+i)/k = i/k+1 := calc
    _ = (i+k*1)/k := by simp [Nat.add_comm]
    _ = _ := Nat.add_mul_div_left _ _ hk
  simp [tokenAt, Nat.add_mod_left, hd, List.getElem?_cons_succ]

theorem tokens_full {k o : ℕ} (ho : o < k) (w : List Letter) :
    tokens k o w 0 (w.length*k) = w := by
  induction w with
  | nil => simp [tokens]
  | cons a w ih =>
    have hk : 0 < k := by omega
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (w.length*k),
      tokens_append, Nat.zero_add, single_block_tokens ho]
    have h : tokens k o (a::w) k (w.length*k) = tokens k o w 0 (w.length*k) :=
      List.filterMap_congr (fun i _ => by simpa only [Nat.zero_add] using tokenAt_shift hk a w i)
    rw [h,ih]
    rfl

/-- The three token slices partition the decoded source word,
including when a literal cut lies exactly at a token. -/
theorem partition_tokens {k o : ℕ} (ho : o < k) {w : List Letter}
    {p e f : ℕ} (h : p+e+f = w.length*k) :
    tokens k o w 0 p ++ tokens k o w p e ++ tokens k o w (p+e) f = w := by
  have ht := tokens_full ho w
  rw [← h, tokens_append, tokens_append] at ht
  simpa using ht

/-- Under a common physical exterior, equal middle token lists
force the entire source words to agree, even in the zero-token
or one-token case where the synchronization marker is unavailable. -/
theorem equal_middle_tokens_force_source_equality {a b xi : FreeMonoid A}
    (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p e e' f : ℕ}
    (hu : p+e+f = (encode a b xi u).length)
    (hv : p+e'+f = (encode a b xi v).length)
    (hpre : ∀ i < p, read a b xi u i = read a b xi v i)
    (hsuf : ∀ i < f, read a b xi u (p+e+i) = read a b xi v (p+e'+i))
    (hm : tokens (width a xi) (offset a xi) u p e =
      tokens (width a xi) (offset a xi) v p e') : u = v := by
  have hl := prefix_tokens_agree hd h hne (show p ≤ _ by omega) (show p ≤ _ by omega) hpre
  have hr := suffix_tokens_agree hd h hne hu hv hsuf
  have hu' := hu.trans (encode_length h u)
  have hv' := hv.trans (encode_length h v)
  rw [← partition_tokens (offset_lt_width hd) hu', ← partition_tokens (offset_lt_width hd) hv']
  rw [hl,hm,hr]

private theorem token_occurrence {k o : ℕ} {w : List Letter} {p e : ℕ} {a : Letter}
    (h : a ∈ tokens k o w p e) :
    ∃ t < e, (p+t)%k = o ∧ tokenAt k o w (p+t) = some a := by
  obtain ⟨t, ht, ha⟩ := List.mem_filterMap.mp h
  refine ⟨t, List.mem_range.mp ht, ?_, ha⟩
  by_contra hn
  simp [tokenAt, hn] at ha

theorem consecutive_tokens_of_varied {k o : ℕ} {w : List Letter} {p e : ℕ}
    (h : Varied (tokens k o w p e)) :
    ∃ j, p ≤ j*k+o ∧ (j+1)*k+o < p+e := by
  obtain ⟨a, ha, b, hb, hne⟩ := h
  obtain ⟨t, ht, hmod, hread⟩ := token_occurrence ha
  obtain ⟨t', ht', hmod', hread'⟩ := token_occurrence hb
  have htf : t ≠ t' := by
    intro he
    rw [he,hread'] at hread
    exact hne (Option.some.inj hread.symm)
  have step {x y : ℕ} (hx : x < y) (hy : y < e)
      (hm : (p+x)%k = o) (hm' : (p+y)%k = o) :
      ∃ j, p ≤ j*k+o ∧ (j+1)*k+o < p+e := by
    let j := (p+x)/k
    let j' := (p+y)/k
    have he₁ : p+x = j*k+o := token_mod hm
    have he₂ : p+y = j'*k+o := token_mod hm'
    have hj : j < j' := by
      by_contra! hbad
      have hmul := Nat.mul_le_mul_right k hbad
      omega
    have hmul : (j+1)*k ≤ j'*k := Nat.mul_le_mul_right k hj
    refine ⟨j, by omega, by omega⟩
  rcases lt_or_gt_of_ne htf with hlt | hgt
  · exact step hlt ht' hmod hmod'
  · exact step hgt ht hmod' hmod

/-- The other branch of the exchange proof: whenever the source
lemma yields a varied middle list, all new occurrences of that
literal factor have that same source list. -/
theorem varied_middle_tokens_invariant {a b xi : FreeMonoid A}
    (hpr : Primitive a) (hd : 0 < a.length) (h : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p q e : ℕ}
    (hu : p+e ≤ (encode a b xi u).length) (hv : q+e ≤ (encode a b xi v).length)
    (hvar : Varied (tokens (width a xi) (offset a xi) u p e))
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    tokens (width a xi) (offset a xi) u p e = tokens (width a xi) (offset a xi) v q e := by
  obtain ⟨j,h₀,h₁⟩ := consecutive_tokens_of_varied hvar
  exact middle_tokens_agree hpr hd h hne hu hv h₀ h₁ hsame

end P11.FixedTyping.LowerTokenLists
