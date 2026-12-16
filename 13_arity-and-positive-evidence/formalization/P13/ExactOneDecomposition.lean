import P13.ExactDecompositionTape

/-! The printed shortest-only hypothesis of Lemma 5.6. The greedy
return partition never uses a change whose after-yields are merely
bounded in length in place of being ordinary shortest yields. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N S T : Type*} [Semigroup T] [Fintype T]
variable {G : BinaryCFG N A} {X : N} {p : Parse G X}

def NoOrdinaryShortening (t : PosWord A →ₙ* T) (P : Set T)
    (p : Parse G X) (l r : ℕ) : Prop :=
  ∀ d : ParseChange p l r, d.Ordinary →
    extendTyping t (FreeMonoid.ofList d.factor)∈(fun z : T => (z : WithOne T)) '' P →
    r-l≤d.factor.length

namespace ShorteningTape
variable {n : ℕ} (q : ShorteningTape p n)

noncomputable def record (t : PosWord A →ₙ* T) (j : ℕ) :
    WithOne T × Set (WithOne T) :=
  ⟨PairSelect.clean (q.entries t 0 j),PairSelect.changed (q.entries t 0 j)⟩

theorem equal_return_chunk (t : PosWord A →ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {l r i j : ℕ} (hzero : q.cut 0=l) (hFit : q.cut n≤r) (hr : r≤p.yield.length)
    (hij : i<j) (hjn : j≤n) (heq : q.record t i=q.record t j)
    (optimal : ∀ k (h : k<n), (q.block k h).edit.Ordinary)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (minimal : NoOrdinaryShortening t P p l r) :
    ChunkOK t C 0 (ParseChange.unchanged p (q.cut i) (q.cut j)).factor := by
  let xs := q.entries t 0 i
  let ys := q.entries t i (j-i)
  let endWord := ParseChange.unchanged p (q.cut i) r
  let endType := extendTyping t (FreeMonoid.ofList endWord.factor)
  have hsplit : q.entries t 0 j=xs++ys := by
    have h := q.entries_add t 0 i (j-i)
    rwa [Nat.zero_add,Nat.add_sub_of_le hij.le] at h
  have before : l≤q.cut i := hzero ▸ q.cuts_mono (Nat.zero_le _) (hij.le.trans hjn)
  have fits : q.cut i≤r := (q.cuts_mono (hij.le.trans hjn) le_rfl).trans hFit
  have after : q.cut j≤r := (q.cuts_mono hjn le_rfl).trans hFit
  let mid := ParseChange.unchanged p (q.cut i) (q.cut j)
  obtain ⟨b,hb⟩ := q.block_for_interval t hij hjn
  let c := t (mid.positiveFactor (by
    have hh := b.pos
    exact hh) (after.trans hr))
  have he₁ : (c : WithOne T)=PairSelect.clean ys := by
    rw [q.clean_factor t hij.le hjn]
    exact (extendTyping_pos t _).symm
  let c' := t (b.edit.positiveFactor b.pos b.fit)
  have he₂ : (c' : WithOne T)=(ys.map Prod.snd).prod := by
    rw [q.changed_entries t i (j-i),←hb]
    exact (extendTyping_pos t _).symm
  have good : PairSelect.clean xs*endType∈(fun z : T => (z : WithOne T)) '' P := by
    have hx := q.clean_factor t (Nat.zero_le i) (hij.le.trans hjn)
    rw [Nat.sub_zero,hzero] at hx
    have hf : (ParseChange.unchanged p l r).factor =
        (ParseChange.unchanged p l (q.cut i)).factor++endWord.factor :=
      ParseChange.factor_append (ParseChange.unchanged p l _) endWord before fits
    rw [hf,FreeMonoid.ofList_append,map_mul,←hx] at hOld
    exact hOld
  have sameClean : PairSelect.clean (xs++ys)=PairSelect.clean xs := by
    rw [←hsplit]
    exact (congrArg Prod.fst heq).symm
  have sameMarked : PairSelect.changed (xs++ys)=PairSelect.changed xs := by
    rw [←hsplit]
    exact (congrArg Prod.snd heq).symm
  have bad : ∀ w∈PairSelect.changed (xs++ys),
      w*endType∉(fun z : T => (z : WithOne T)) '' P := by
    intro w hw hp
    rw [sameMarked] at hw
    obtain ⟨v,hv,hvcol⟩ := q.optimal_chain t optimal 0 i (by omega)
    have sel : PairSelect (v.colours t) w true := hvcol.symm ▸ hw
    obtain ⟨d,hd,hTy,_,hLen⟩ := v.selection t hv sel
    have e : q.cut (0+i)=q.cut i := by rw [Nat.zero_add]
    let d' : ParseChange p l (q.cut i) := e ▸ (hzero ▸ d)
    have eq : d'.factor=d.factor := by
      simp only [d']
      generalize q.cut (0+i)=u at e d
      generalize q.cut 0=b at hzero d
      cases e
      cases hzero
      rfl
    have ho : d'.Ordinary := by
      simp only [d']
      generalize q.cut (0+i)=u at e d hd
      generalize q.cut 0=b at hzero d hd
      cases e
      cases hzero
      exact hd
    let all := d'.append endWord before fits
    have hf : all.factor=d.factor++endWord.factor := by
      rw [show all.factor=d'.factor++endWord.factor from ParseChange.factor_append ..,eq]
    have hpass : extendTyping t (FreeMonoid.ofList all.factor)∈
        (fun z : T => (z : WithOne T)) '' P := by
      rw [hf,FreeMonoid.ofList_append,map_mul,hTy]
      exact hp
    have hshort : all.factor.length<r-l := by
      have hLen' := hLen rfl
      have hLen'' := hLen'.trans_le (le_of_eq (congrArg₂ Nat.sub e hzero))
      rw [hf,List.length_append,ParseChange.unchanged_len p hr]
      omega
    exact (Nat.not_le_of_gt hshort) (minimal all (ho.append (ParseChange.ordinary_unchanged p (q.cut i) r) before fits) hpass)
  have hn : 0<j-i := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hy : ys=q.entry t i::q.entries t (i+1) k := by
    simp only [ys,entries,hk,List.range'_succ,List.map_cons]
  rw [hy] at he₁ he₂ sameClean sameMarked bad
  obtain ⟨f,k,hk,hf,hEx⟩ :=
    equal_records_expose C P hP xs (q.entry t i) (q.entries t (i+1) _) endType c c'
      he₁ he₂ sameClean sameMarked good bad
  right
  rintro ⟨v,hSafe,ht⟩
  have hh : extendTyping t (FreeMonoid.ofList mid.factor)=(c : WithOne T) :=
    extendTyping_pos t (mid.positiveFactor b.pos (after.trans hr))
  have hv : v=c := WithOne.coe_inj.mp (ht.symm.trans hh)
  subst v
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply hSafe f hEx ((c : WithOne T)^u) 1
  rw [mul_one,←pow_succ,←hf]

theorem record_chunks (t : PosWord A →ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {l r i m k H : ℕ} (hzero : q.cut 0=l) (hFit : q.cut n≤r) (hr : r≤p.yield.length)
    (optimal : ∀ k (h : k<n), (q.block k h).edit.Ordinary)
    (hSteps : ∀ j<n, q.cut (j+1)-q.cut j≤H+1)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (minimal : NoOrdinaryShortening t P p l r)
    (plan : RecordCuts (q.record t) i m k) (hm : m≤n) :
    ∃ chunks : List (List A), chunks.length≤2*k ∧
      chunks.flatten=(ParseChange.unchanged p (q.cut i) (q.cut m)).factor ∧
      ∀ w∈chunks, ChunkOK t C (H+1) w := by
  have mono {i j : ℕ} (h : i≤j) (hj : j≤n) := q.cuts_mono h hj
  have blank (j : ℕ) : (ParseChange.unchanged p (q.cut j) (q.cut j)).factor=[] := by
    simp only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,List.drop_take_self]
  have lift {w : List A} (h : ChunkOK t C 0 w) : ChunkOK t C (H+1) w :=
    h.imp (fun hh => hh.trans (Nat.zero_le _)) id
  induction plan with
  | done i =>
    exact ⟨[],by simp,(blank i).symm,by simp⟩
  | @finish i m hij hre =>
    let w := (ParseChange.unchanged p (q.cut i) (q.cut m)).factor
    have hw := q.equal_return_chunk t C P hP hzero hFit hr hij hm hre optimal hOld minimal
    exact ⟨[w],by simp,by simp [w],by simpa using lift hw⟩
  | @next i j m k hij hjn heq tail ih =>
    obtain ⟨xs,hc,hflat,hgood⟩ := ih hm
    let u := (ParseChange.unchanged p (q.cut i) (q.cut j)).factor
    let v := (ParseChange.unchanged p (q.cut j) (q.cut (j+1))).factor
    have uv : ChunkOK t C (H+1) u := by
      rcases hij.lt_or_eq with hh | rfl
      · exact lift (q.equal_return_chunk t C P hP hzero hFit hr hh (hjn.le.trans hm) heq optimal hOld minimal)
      · left
        simp [u,blank]
    have vv : ChunkOK t C (H+1) v := by
      left
      unfold v
      rw [ParseChange.unchanged_len p ((mono (hjn.trans_le hm) le_rfl).trans (hFit.trans hr))]
      exact hSteps j (hjn.trans_le hm)
    refine ⟨u::v::xs,by simp only [List.length_cons]; omega,?_,?_⟩
    · simp only [List.flatten_cons,hflat]
      exact ((unchanged_factor_append p (mono hij (hjn.le.trans hm)) (mono hjn.le hm)).trans
        (congrArg (u++·) (unchanged_factor_append p (mono (Nat.le_succ j) (hjn.trans_le hm)) (mono hjn hm)))).symm
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact uv
      rcases List.mem_cons.mp hz with rfl | hz
      · exact vv
      · exact hgood _ hz

end ShorteningTape

/-- The exact current premise: only ordinary shortest replacements,
in arbitrary disjoint subtrees inside the original interval. -/
theorem one_decomposition_shortest_only [Semigroup S] [Fintype S]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ B : Finset (Word A), ∃ D K : ℕ,
    ∀ {Q : Type*} {J : BinaryCFG Q A} {Y : Q} {τ l r : ℕ}
      (p : Parse J Y) (_short : ShortChoice J τ) (_ : l≤r) (_ : r≤p.yield.length)
      (P : Set T), P∈C →
      extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p l r).factor)
        ∈ (fun z : T => (z : WithOne T)) '' P →
      NoOrdinaryShortening t P p l r →
      ∃ ps : List (SlotPart A), ps.length≤K ∧
        (ps.map SlotPart.word).prod=FreeMonoid.ofList (ParseChange.unchanged p l r).factor ∧
        ∀ x∈ps, x.fringe≤max ((2*p.height+1)*τ+1) D ∧ x.verified s t B := by
  classical
  letI : Fintype (WithOne T) := inferInstanceAs (Fintype (Option T))
  let M := WithOne T × Set (WithOne T)
  obtain ⟨B,D,hB⟩ := outside_joint_idempotent_bases s t onto C hFC
  refine ⟨B,D,2*Fintype.card M+1,?_⟩
  intro Q J Y τ l r p short hlr hr P hP hOld hMin
  let H := (2*p.height+1)*τ
  let n := (r-l)/(H+1)
  let cut (i : ℕ) := l+i*(H+1)
  have hnr : cut n≤r := by
    have hh := Nat.div_mul_le_self (r-l) (H+1)
    unfold cut n
    omega
  have step (i : ℕ) : cut (i+1)=cut i+(H+1) := by simp [cut,Nat.succ_mul,Nat.add_assoc]
  have cm : Monotone cut := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have data (i : ℕ) (hi : i<n) :
      ∃ b : ShortBlock p (cut i) (cut (i+1)), b.edit.Ordinary := by
    have hs := step i
    have hf := (cm (Nat.succ_le_of_lt hi)).trans (hnr.trans hr)
    have hp : cut i<cut (i+1) := by omega
    obtain ⟨d,hd,ho⟩ := ordinary_factor_short p short hp.le hf
    exact ⟨⟨hp,hf,d,by change d.factor.length≤H at hd; omega⟩,ho⟩
  let q : ShorteningTape p n := ⟨cut,fun i hi => Classical.choose (data i hi)⟩
  have optimal (i : ℕ) (hi : i<n) : (q.block i hi).edit.Ordinary :=
    Classical.choose_spec (data i hi)
  have hzero : q.cut 0=l := by simp [q,cut]
  have steps (i : ℕ) (hi : i<n) : q.cut (i+1)-q.cut i≤H+1 := by
    change cut (i+1)-cut i≤H+1
    rw [step,Nat.add_sub_cancel_left]
  obtain ⟨k,hk,⟨plan⟩⟩ := greedy_record_cuts (q.record t) (Nat.zero_le n)
  obtain ⟨cs,hc,hflat,hgood⟩ := q.record_chunks t C P hP hzero hnr hr optimal steps hOld hMin plan le_rfl
  let tail := (ParseChange.unchanged p (q.cut n) r).factor
  have htail : ChunkOK t C (H+1) tail := by
    left
    unfold tail
    rw [ParseChange.unchanged_len p hr]
    have hrem := Nat.mod_lt (r-l) (by omega : 0<H+1)
    have hex := Nat.mod_add_div (r-l) (H+1)
    simp only [q,cut,n]
    rw [Nat.mul_comm (H+1)] at hex
    omega
  have hall (w : List A) (hw : w∈cs++[tail]) : ChunkOK t C (H+1) w := by
    rcases List.mem_append.mp hw with hw | hw
    · exact hgood w hw
    · exact (List.mem_singleton.mp hw).symm ▸ htail
  obtain ⟨ps,hps,hSpell,hCert⟩ := pieces_of_chunks s t hB (cs++[tail]) hall
  refine ⟨ps,?_,?_,hCert⟩
  · simp only [hps,List.length_append,List.length_singleton]
    exact Nat.add_le_add_right (hc.trans (Nat.mul_le_mul_left 2 hk)) _
  · rw [hSpell,List.flatten_append,hflat,List.flatten_singleton,hzero]
    exact congrArg FreeMonoid.ofList (unchanged_factor_append p
      (by exact hzero ▸ cm (Nat.zero_le n)) hnr).symm

end P13.OneHole
