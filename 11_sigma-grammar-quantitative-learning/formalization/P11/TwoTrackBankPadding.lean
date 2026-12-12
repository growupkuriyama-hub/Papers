import P11.TwoTrackBlankCensusSeed

/-! Append one high-zero row to a prepared bank using actual tape
moves. Column values do not change. The new right delimiter supplies
a workspace envelope large enough for the preceding blank boot. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker payload value)
open Wide (Row Rows column)

def rightScan : Source 2 1 where
  initial := 0
  action p _ t _ :=
    if p=1 then .next 1 t .stay .stay
    else if t.1 then .next 0 t .stay .right
    else if t=marker then .next 1 t .stay .stay else .reject

def leftScan : Source 2 1 where
  initial := 0
  action p _ t _ :=
    if p=1 then .next 1 t .stay .stay
    else if t.1 then .next 0 t .stay .left
    else if t=marker then .next 1 t .stay .right else .reject

def scanExit (p : Fin 2) : Bool := p==1
def scanAt {n : ℕ} (p : Fin 2) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config 2 n :=
  some (some (p,i,j,t))

private theorem seek_right_once {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (t : ℕ → Symbol) (j l : ℕ)
    (h : ∀ q<l, (t (j+q)).1=true) (hm : t (j+l)=marker) (hk : j+l≤k) :
    ∃ w : List (Fin 1), w.length=l+1 ∧
      FirstExit rightScan inp scanExit (scanAt 0 i j t) w (scanAt 1 i (j+l) t) ∧
      BoundedTrace rightScan inp k (scanAt 0 i j t) w := by
  induction l generalizing j with
  | zero =>
    have hM : t j=marker := by simpa using hm
    have hh : step rightScan inp (scanAt 0 i j t) 0=scanAt 1 i j t := by
      simp [step,rightScan,scanAt,hM,marker,move,moveNat]
      simpa only [hM,marker] using Counter.put_same t j
    refine ⟨[0],rfl,.more rfl ?_,.cons (by simpa using hk) ?_⟩
    · rw [hh]; exact .done rfl
    · rw [hh]; exact .nil (by simpa using hk)
  | succ l ih =>
    have hpos : j+(l+1)=(j+1)+l := by omega
    have hx : (t j).1=true := by simpa using h 0 (by omega)
    have hh : step rightScan inp (scanAt 0 i j t) 0=scanAt 0 i (j+1) t := by
      simp [step,rightScan,scanAt,move,moveNat,Counter.put_same,hx]
    obtain ⟨w,hl,hf,hs⟩ := ih (j+1) (fun q hq => by
      rw [show j+1+q=j+(q+1) by omega]
      exact h (q+1) (by omega)) (by rwa [←hpos]) (by omega)
    refine ⟨0::w,by simp [hl],.more rfl ?_,.cons (by change j≤k; omega) ?_⟩
    · rwa [hh,hpos]
    · rwa [hh]

private theorem seek_left_once {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (t : ℕ → Symbol) (j l : ℕ)
    (h : ∀ q<l, (t (j+1+q)).1=true) (hm : t j=marker) (hk : j+l≤k) (hk' : j+1≤k) :
    ∃ w : List (Fin 1), w.length=l+1 ∧
      FirstExit leftScan inp scanExit (scanAt 0 i (j+l) t) w (scanAt 1 i (j+1) t) ∧
      BoundedTrace leftScan inp k (scanAt 0 i (j+l) t) w := by
  induction l with
  | zero =>
    have hh : step leftScan inp (scanAt 0 i (j+0) t) 0=scanAt 1 i (j+1) t := by
      simp [step,leftScan,scanAt,hm,marker,move,moveNat]
      simpa only [hm,marker] using Counter.put_same t j
    refine ⟨[0],rfl,.more rfl ?_,.cons (by simpa using hk) ?_⟩
    · rw [hh]; exact .done rfl
    · rw [hh]; exact .nil hk'
  | succ l ih =>
    have hx : (t (j+(l+1))).1=true := by
      rw [show j+(l+1)=j+1+l by omega]
      exact h l (by omega)
    have hh : step leftScan inp (scanAt 0 i (j+(l+1)) t) 0=scanAt 0 i (j+l) t := by
      simp [step,leftScan,scanAt,move,moveNat,Counter.put_same,hx,show j+(l+1)≠0 by omega,
        show j+(l+1)-1=j+l by omega]
    obtain ⟨w,hl,hf,hs⟩ := ih (fun q hq => h q (by omega)) (by omega)
    exact ⟨0::w,by simp [hl],.more rfl (hh ▸ hf),.cons hk (hh ▸ hs)⟩

def fillZero : Source (slots+2) 1 where
  initial := 0
  action p _ t _ :=
    if h : p.val<slots then .next ⟨p.val+1,by omega⟩ (payload false) .stay .right
    else if p.val=slots then .next ⟨slots+1,by omega⟩ marker .stay .left
    else .next p t .stay .stay

def fillExit (p : Fin (slots+2)) : Bool := decide (p.val=slots+1)

def fillAt {n : ℕ} (p : Fin (slots+2)) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (slots+2) n := some (some (p,i,j,t))

def zeroInterval (t : ℕ → Symbol) (j m p : ℕ) : Symbol :=
  if j≤p ∧ p<j+m then payload false else t p

def paddedTape (t : ℕ → Symbol) (j : ℕ) : ℕ → Symbol :=
  put (zeroInterval t j slots) (j+slots) marker

private theorem zero_extend (t : ℕ → Symbol) (j m : ℕ) :
    put (zeroInterval t j m) (j+m) (payload false)=zeroInterval t j (m+1) := by
  funext p
  by_cases h : p=j+m
  · subst p
    simp [put,zeroInterval]
  · unfold put zeroInterval
    have he : (j≤p ∧ p<j+(m+1))↔(j≤p ∧ p<j+m) := by omega
    simp [h,he]

private theorem fill_from {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (t : ℕ → Symbol) (j p l : ℕ) (h : p+l=slots) (hk : j+slots≤k) :
    ∃ w : List (Fin 1), w.length=l+1 ∧
      FirstExit fillZero inp fillExit (fillAt ⟨p,by omega⟩ i (j+p) (zeroInterval t j p)) w
        (fillAt ⟨slots+1,by omega⟩ i (j+slots-1) (paddedTape t j)) ∧
      BoundedTrace fillZero inp k (fillAt ⟨p,by omega⟩ i (j+p) (zeroInterval t j p)) w := by
  induction l generalizing p with
  | zero =>
    have hp : p=slots := by omega
    subst p
    have he : step fillZero inp (fillAt ⟨slots,by omega⟩ i (j+slots) (zeroInterval t j slots)) 0=
        fillAt ⟨slots+1,by omega⟩ i (j+slots-1) (paddedTape t j) := by
      have hn : j+slots≠0 := by
        have hh : 0<slots := by decide
        omega
      simp [step,fillZero,fillAt,move,moveNat,paddedTape,hn]
    refine ⟨[0],rfl,.more (by rfl) ?_,.cons hk ?_⟩
    · rw [he]; exact .done rfl
    · rw [he]; exact .nil (by change j+slots-1≤k; omega)
  | succ l ih =>
    have hp : p<slots := by omega
    have hh : step fillZero inp (fillAt ⟨p,by omega⟩ i (j+p) (zeroInterval t j p)) 0=
        fillAt ⟨p+1,by omega⟩ i (j+(p+1)) (zeroInterval t j (p+1)) := by
      simp [step,fillZero,fillAt,move,moveNat,hp,zero_extend,Nat.add_assoc]
    obtain ⟨w,hl,h₁,h₂⟩ := ih (p+1) (by omega)
    refine ⟨0::w,by simp [hl],.more ?_ ?_,.cons (by change j+p≤k; omega) ?_⟩
    · change decide (p=slots+1)=false
      simp [show p≠slots+1 by omega]
    · rwa [hh]
    · rwa [hh]

private theorem padded_before (t : ℕ → Symbol) (j p : ℕ) (h : p<j) :
    paddedTape t j p=t p := by
  have h₁ : p≠j+slots := by omega
  have h₂ : ¬(j≤p ∧ p<j+slots) := by omega
  simp [paddedTape,put,zeroInterval,h₁,h₂]

private theorem padded_row (t : ℕ → Symbol) (j p : ℕ) (h : p<slots) :
    paddedTape t j (j+p)=payload false := by
  simp [paddedTape,put,zeroInterval,show p≠slots by omega,show j+p<j+slots by omega]

@[simp] theorem padded_marker (t : ℕ → Symbol) (j : ℕ) :
    paddedTape t j (j+slots)=marker := by simp [paddedTape,put]

def zeroRow : Row slots := fun _ => false

private theorem append_rows {t : ℕ → Symbol} {j : ℕ} {xs : List (Row slots)} (h : Rows t j xs) :
    Rows (paddedTape t (j+slots*xs.length)) j (xs++[zeroRow]) := by
  induction h with
  | nil j =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.nil_append]
    exact .cons (fun p => padded_row t j p.val p.isLt) (.nil _)
  | @cons k x xs hx ht ih =>
    have hj : k+slots*(x::xs).length=k+slots+slots*xs.length := by simp [Nat.mul_succ]; omega
    rw [hj]
    apply Rows.cons
    · intro p
      rw [padded_before _ _ _ (by have hh := p.isLt; omega)]
      exact hx p
    · exact ih

private theorem payload_range {t : ℕ → Symbol} {j : ℕ} {xs : List (Row slots)}
    (h : Rows t j xs) (p : ℕ) (hp : p<slots*xs.length) : (t (j+p)).1=true := by
  induction h generalizing p with
  | nil => simp at hp
  | @cons k x xs hx ht ih =>
    by_cases hh : p<slots
    · rw [hx ⟨p,hh⟩]
      rfl
    · have hb : p-slots<slots*xs.length := by
        change p<16*(xs.length+1) at hp
        change ¬p<16 at hh
        change p-16<16*xs.length
        omega
      rw [show k+p=k+slots+(p-slots) by omega]
      exact ih _ hb

private theorem value_append_false (xs : List Bool) : value (xs++[false])=value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x then 1 else 0)+2*value (xs++[false])=(if x then 1 else 0)+2*value xs
    rw [ih]

theorem padded_column_value (p : Fin slots) (xs : List (Row slots)) :
    value (column p (xs++[zeroRow]))=value (column p xs) := by
  simpa [column,zeroRow] using value_append_false (column p xs)

abbrev fillLeftSize := (slots+2)+2
def fillLeft : Source fillLeftSize 1 :=
  link fillZero leftScan fillExit (fun _ => leftScan.initial)
def fillLeftExit : Fin fillLeftSize → Bool := finalExit scanExit
abbrev bankPadSize := 2+fillLeftSize
def bankPadUnary : Source bankPadSize 1 := link rightScan fillLeft scanExit (fun _ => fillLeft.initial)
def bankPad : Source bankPadSize 2 := singleChoice bankPadUnary 2
def bankPadExit : Fin bankPadSize → Bool := finalExit fillLeftExit

def padStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config bankPadSize n :=
  mapConfig leftPC (scanAt 0 i (2*(b+1)) t)
def padDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config bankPadSize n :=
  mapConfig rightPC (mapConfig rightPC (scanAt 1 i (2*(b+1)) t))

/-- Extend the live bank by a genuine extra high-zero row, without
changing any existing binary register value. -/
theorem bank_pad_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) :
    ∃ (w : List (Fin 2)) (V : Bank N b (W+1)),
      FirstExit bankPad inp bankPadExit (padStart i b B.tape) w (padDone i b V.tape) ∧
      BoundedTrace bankPad inp (2*(b+1+C*(W+1))+1) (padStart i b B.tape) w ∧
      (∀ p, value (column p V.rows)=value (column p B.rows)) := by
  let j := 2*(b+1)
  let l := slots*B.rows.length
  let r := j+l
  let u := paddedTape B.tape r
  let k := 2*(b+1+C*(W+1))+1
  have hr : r=2*(b+1+C*W) := by
    dsimp [r,j,l]
    rw [B.width]
    change 2*(b+1)+(2*C)*W=2*(b+1+C*W)
    ring
  have hmax : r+slots+1=k := by
    rw [hr]
    change 2*(b+1+C*W)+2*C+1=2*(b+1+C*(W+1))+1
    ring
  have hrows : Rows u j (B.rows++[zeroRow]) := append_rows B.layout
  have hleft : u (2*b)=marker := by
    change paddedTape B.tape r (2*b)=marker
    rw [padded_before _ _ _ (by dsimp [r,j]; omega)]
    exact B.left
  have hleft' : u (2*b+1)=marker := by
    change paddedTape B.tape r (2*b+1)=marker
    rw [padded_before _ _ _ (by dsimp [r,j]; omega)]
    exact B.leftPartner
  have hright : u (2*(b+1+C*(B.rows++[zeroRow]).length))=marker := by
    rw [List.length_append,List.length_singleton,B.width,show 2*(b+1+C*(W+1))=r+slots by dsimp [k] at hmax; omega]
    exact padded_marker _ _
  let V : Bank N b (W+1) := ⟨u,B.rows++[zeroRow],by simp [B.width],hleft,hleft',hrows,hright,
    (padded_column_value _ _).trans B.zeroed,(padded_column_value _ _).trans B.dimension⟩
  obtain ⟨w,_,he,hb⟩ := seek_right_once (k:=k) inp i B.tape j l
    (fun p hp => payload_range B.layout p hp) (by rw [show j+l=r from rfl,hr]; simpa only [B.width] using B.right)
    (by change r≤k; omega)
  obtain ⟨v,_,h₁,hs₁⟩ := fill_from (k:=k) inp i B.tape r 0 slots (by simp) (by omega)
  have hz : zeroInterval B.tape r 0=B.tape := by funext p; simp [zeroInterval]
  rw [hz] at h₁ hs₁
  have hn : (2*b+1)+slots*(B.rows++[zeroRow]).length=r+slots-1 := by
    rw [List.length_append,List.length_singleton]
    dsimp [r,j,l]
    change 2*b+1+(2*C)*(B.rows.length+1)=2*(b+1)+(2*C)*B.rows.length+2*C-1
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hp : 2*b+1+1=j := by dsimp [j]; omega
  obtain ⟨a,_,h₂,hs₂⟩ := seek_left_once (k:=k) inp i u (2*b+1) (slots*(B.rows++[zeroRow]).length)
    (fun p hp' => by rw [hp]; exact payload_range hrows p hp')
    hleft' (by rw [hn]; omega) (by dsimp [r,j,l] at hmax; omega)
  rw [hn,hp] at h₂
  rw [hn] at hs₂
  have hres : resumeConfig (fun (_ : Fin (slots+2)) => leftScan.initial)
      (fillAt ⟨slots+1,by omega⟩ i (r+slots-1) u)=scanAt 0 i (r+slots-1) u := rfl
  obtain ⟨he₁,hs⟩ := h₁.sequential fillZero leftScan fillExit scanExit (fun _ => leftScan.initial)
    inp 0 (hres.symm ▸ h₂) hs₁ (hres.symm ▸ hs₂)
  have he₂ : resumeConfig (fun (_ : Fin 2) => fillLeft.initial) (scanAt 1 i r B.tape)=
      mapConfig leftPC (fillAt 0 i (r+0) B.tape) := rfl
  obtain ⟨he',hs'⟩ := he.sequential rightScan fillLeft scanExit fillLeftExit
    (fun _ => fillLeft.initial) inp 0 (he₂.symm ▸ he₁) hb (he₂.symm ▸ hs)
  obtain ⟨hf,hspace⟩ := he'.singleChoice hs' (0 : Fin 2)
  exact ⟨_,V,hf,hspace,fun p => padded_column_value p B.rows⟩

theorem bank_pad_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    {w : List (Fin 2)} {o : Config bankPadSize n}
    (h : FirstExit bankPad inp bankPadExit (padStart i b B.tape) w o) :
    ∃ V : Bank N b (W+1), o=padDone i b V.tape ∧
      (∀ p, value (column p V.rows)=value (column p B.rows)) := by
  obtain ⟨_,V,he,_,hc⟩ := bank_pad_replay inp i B
  exact ⟨V,h.same_result (fun s a d => by simp [bankPad]) he,hc⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
